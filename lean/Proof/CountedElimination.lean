/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CountedEvaluations
public import Mathlib.Tactic

/-!
# Counted elimination

Correctness of the actual pivot tests and row operations used by Section 1's normal-equation
solver. Stored-row specifications here are mathematical descriptions, not uncounted subroutines
called by `execute`.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def rowRead {R : Type} [Zero R] (row : List R) (j : ℕ) : R := row[j]?.getD 0

def RowEquation {R : Type} [Field R] (d : ℕ) (row : List R) (x : Fin d → R) : Prop :=
  (∑ j, rowRead row j.val * x j) = rowRead row d

def rowScaled {R : Type} [Field R] (d : ℕ) (p : R) (row : List R) : List R :=
  (List.range (d + 1)).map (fun j => rowRead row j / p)

def rowReduced {R : Type} [Field R] (d : ℕ) (c : R) (row pivot : List R) : List R :=
  (List.range (d + 1)).map (fun j => rowRead row j - c * rowRead pivot j)

@[simp] theorem rowScaled_read {R : Type} [Field R] (d : ℕ) (p : R) (row : List R)
    (j : ℕ) (hj : j < d + 1) : rowRead (rowScaled d p row) j = rowRead row j / p := by
  simp [rowRead, rowScaled, hj]

@[simp] theorem rowReduced_read {R : Type} [Field R] (d : ℕ) (c : R) (row pivot : List R)
    (j : ℕ) (hj : j < d + 1) :
    rowRead (rowReduced d c row pivot) j = rowRead row j - c * rowRead pivot j := by
  simp [rowRead, rowReduced, hj]

/-- Dividing a row by a checked nonzero pivot preserves precisely its solutions. -/
theorem rowScaled_equation_iff {R : Type} [Field R] (d : ℕ) (p : R) (hp : p ≠ 0)
    (row : List R) (x : Fin d → R) : RowEquation d (rowScaled d p row) x ↔ RowEquation d row x := by
  have hs : (∑ j : Fin d, rowRead (rowScaled d p row) j.val * x j) =
      (∑ j : Fin d, rowRead row j.val * x j) / p := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [rowScaled_read d p row j.val (Nat.lt_succ_of_lt j.isLt)]
    simp only [div_eq_mul_inv]
    ring
  unfold RowEquation
  rw [hs, rowScaled_read d p row d (Nat.lt_succ_self d)]
  constructor
  · intro h
    have he := congrArg (fun z => z * p) h
    simpa only [div_mul_cancel₀ _ hp] using he
  · intro h
    exact congrArg (fun z => z / p) h

/-- Subtracting a multiple of an already satisfied pivot row preserves the other equation. -/
theorem rowReduced_equation_iff {R : Type} [Field R] (d : ℕ) (c : R)
    (row pivot : List R) (x : Fin d → R) (hp : RowEquation d pivot x) :
    RowEquation d (rowReduced d c row pivot) x ↔ RowEquation d row x := by
  have hs : (∑ j : Fin d, rowRead (rowReduced d c row pivot) j.val * x j) =
      (∑ j : Fin d, rowRead row j.val * x j) -
        c * (∑ j : Fin d, rowRead pivot j.val * x j) := by
    calc
      (∑ j : Fin d, rowRead (rowReduced d c row pivot) j.val * x j) =
          ∑ j : Fin d, (rowRead row j.val - c * rowRead pivot j.val) * x j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [rowReduced_read d c row pivot j.val (Nat.lt_succ_of_lt j.isLt)]
      _ = _ := by simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  unfold RowEquation at hp ⊢
  rw [hs, rowReduced_read d c row pivot d (Nat.lt_succ_self d), hp]
  constructor
  · intro h
    have he := congrArg (fun z => z + c * rowRead pivot d) h
    simpa only [sub_add_cancel] using he
  · intro h
    rw [h]

/-- The counted row-normalization loop returns exactly the specified scaled row. -/
theorem normalizeRow_value {R : Type} [Field R] (d : ℕ) (p : R) (row : List R) (cost : ℕ) :
    (((List.range (d + 1)).mapM (fun j => cDiv (row[j]?.getD 0) p)).run cost).1 =
      rowScaled d p row := by
  apply mapM_value
  intro j c
  rw [cDiv_run]
  rfl

/-- The counted multiply/subtract loop returns exactly the specified reduced row. -/
theorem reduceRow_value {R : Type} [Field R] (d : ℕ) (c : R) (row pivot : List R) (cost : ℕ) :
    (((List.range (d + 1)).mapM (fun j => do
      let z ← cMul c (pivot[j]?.getD 0)
      cSub (row[j]?.getD 0) z)).run cost).1 = rowReduced d c row pivot := by
  apply mapM_value
  intro j counter
  simp only [work_bind_run, cMul_run, cSub_run]
  rfl

/-- A returned pivot is one of the tested candidate rows and its entry is genuinely nonzero. -/
theorem findPivot_some {R : Type} [Zero R] [DecidableEq R]
    (A : List (List R)) (j : ℕ) (is : List ℕ) (i cost : ℕ)
    (h : ((findPivot A j is).run cost).1 = some i) :
    i ∈ is ∧ rowRead (A[i]?.getD []) j ≠ 0 := by
  induction is generalizing cost with
  | nil =>
      simp only [findPivot, work_pure_run] at h
      cases h
  | cons a as ih =>
      change (((cEqZero (rowRead (A[a]?.getD []) j)) >>= fun z =>
        if z then findPivot A j as else pure (some a)).run cost).1 = some i at h
      rw [work_bind_run, cEqZero_run] at h
      by_cases hz : rowRead (A[a]?.getD []) j = 0
      · simp only [hz, decide_true, ite_true] at h
        obtain ⟨hi, hn⟩ := ih (cost + 1) h
        exact ⟨List.mem_cons_of_mem _ hi, hn⟩
      · simp only [hz, decide_false, Bool.false_eq_true, ite_false, work_pure_run] at h
        have hi : a = i := Option.some.inj h
        subst i
        exact ⟨List.mem_cons_self, hz⟩

/-- Pivot failure means that every candidate entry was exactly zero. -/
theorem findPivot_none_iff {R : Type} [Zero R] [DecidableEq R]
    (A : List (List R)) (j : ℕ) (is : List ℕ) (cost : ℕ) :
    ((findPivot A j is).run cost).1 = none ↔
      ∀ i ∈ is, rowRead (A[i]?.getD []) j = 0 := by
  induction is generalizing cost with
  | nil => simp only [findPivot, work_pure_run, List.not_mem_nil, false_implies,
      implies_true, iff_self]
  | cons a as ih =>
      change (((cEqZero (rowRead (A[a]?.getD []) j)) >>= fun z =>
        if z then findPivot A j as else pure (some a)).run cost).1 = none ↔ _
      rw [work_bind_run, cEqZero_run]
      by_cases hz : rowRead (A[a]?.getD []) j = 0
      · simpa [hz] using ih (cost + 1)
      · simp [hz]

/-- A successful solve returns precisely d scalar increments, including at dimension zero. -/
theorem gaussJordan_output_length {R : Type} [Field R] [DecidableEq R]
    (d : ℕ) (js : List ℕ) (A : List (List R)) (cost : ℕ) (delta : List R)
    (hA : A.length = d) (h : ((gaussJordan d js A).run cost).1 = some delta) :
    delta.length = d := by
  induction js generalizing A cost with
  | nil =>
      simp only [gaussJordan, work_pure_run] at h
      have hd := Option.some.inj h
      rw [← hd, List.length_map, hA]
  | cons j js ih =>
      simp only [gaussJordan, work_bind_run] at h
      cases hp : ((findPivot A j (List.range' j (d - j))).run cost).1 with
      | none => simp only [hp, work_pure_run] at h; cases h
      | some i =>
          simp only [hp, work_bind_run] at h
          apply ih _ _ ?_ h
          rw [mapM_length, List.length_range]

/-- Mathematical pivot-selection model; its equality to the counted scan is proved below. -/
def pivotRow {R : Type} [Zero R] [DecidableEq R] (A : List (List R)) (j : ℕ) :
    List ℕ → Option ℕ
  | [] => none
  | i :: is => if rowRead (A[i]?.getD []) j = 0 then pivotRow A j is else some i

theorem findPivot_value {R : Type} [Zero R] [DecidableEq R]
    (A : List (List R)) (j : ℕ) (is : List ℕ) (cost : ℕ) :
    ((findPivot A j is).run cost).1 = pivotRow A j is := by
  induction is generalizing cost with
  | nil => rfl
  | cons a as ih =>
      change (((cEqZero (rowRead (A[a]?.getD []) j)) >>= fun z =>
        if z then findPivot A j as else pure (some a)).run cost).1 = _
      rw [work_bind_run, cEqZero_run]
      by_cases hz : rowRead (A[a]?.getD []) j = 0
      · simpa [pivotRow, hz] using ih (cost + 1)
      · simp only [pivotRow, hz, decide_false, Bool.false_eq_true, ite_false, work_pure_run]

/-- The mathematical matrix after the swap, normalization and simultaneous row reductions. -/
def eliminationMatrix {R : Type} [Field R] (d j i : ℕ) (A : List (List R)) : List (List R) :=
  let rowJ := A[j]?.getD []
  let rowI := A[i]?.getD []
  let swapped := (A.set j rowI).set i rowJ
  let scaled := rowScaled d (rowRead rowI j) rowI
  let normalized := swapped.set j scaled
  (List.range d).map fun a =>
    if a = j then scaled
    else rowReduced d (rowRead (normalized[a]?.getD []) j) (normalized[a]?.getD []) scaled

theorem eliminateRows_value {R : Type} [Field R] (d j : ℕ)
    (normalized : List (List R)) (scaled : List R) (cost : ℕ) :
    (((List.range d).mapM fun a =>
      if a = j then pure scaled
      else
        let row := normalized[a]?.getD []
        let c := row[j]?.getD 0
        (List.range (d + 1)).mapM fun t => do
          let product ← cMul c (scaled[t]?.getD 0)
          cSub (row[t]?.getD 0) product).run cost).1 =
      (List.range d).map (fun a => if a = j then scaled else
        rowReduced d (rowRead (normalized[a]?.getD []) j) (normalized[a]?.getD []) scaled) := by
  apply mapM_value
  intro a c
  by_cases ha : a = j
  · simp only [ha, ite_true, work_pure_run]
  · simp only [ha, ite_false]
    exact reduceRow_value d _ _ _ c

/-- Mathematical value model, used only for reasoning about the actual counted solver. -/
def gaussValue {R : Type} [Field R] [DecidableEq R] (d : ℕ) :
    List ℕ → List (List R) → Option (List R)
  | [], A => some (A.map fun row => rowRead row d)
  | j :: js, A => match pivotRow A j (List.range' j (d - j)) with
      | none => none
      | some i => gaussValue d js (eliminationMatrix d j i A)

/-- The counter does not affect the value: the counted algorithm follows these row operations. -/
theorem gaussJordan_value {R : Type} [Field R] [DecidableEq R]
    (d : ℕ) (js : List ℕ) (A : List (List R)) (cost : ℕ) :
    ((gaussJordan d js A).run cost).1 = gaussValue d js A := by
  induction js generalizing A cost with
  | nil => rfl
  | cons j js ih =>
      simp only [gaussJordan, gaussValue, work_bind_run, findPivot_value]
      cases hp : pivotRow A j (List.range' j (d - j)) with
      | none => simp only [work_pure_run]
      | some i =>
          simp only [work_bind_run, normalizeRow_value, eliminateRows_value, ih]
          rfl

end Proof
