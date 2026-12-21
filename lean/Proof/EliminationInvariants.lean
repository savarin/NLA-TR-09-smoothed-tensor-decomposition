/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CountedElimination
public import Mathlib.Tactic

/-!
# Elimination invariants

Supporting correctness of Section 1's computed normal-equation solve: processed columns are
identity columns, a uniquely solvable system has no nonzero coefficient-kernel vector, and
therefore a required pivot exists. No inverse is computed by these mathematical proofs.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def RowSystem {R : Type} [Field R] (d : ℕ) (A : List (List R)) (x : Fin d → R) : Prop :=
  ∀ a : Fin d, RowEquation d (A[a.val]?.getD []) x

def PrefixIdentity {R : Type} [Field R] (d k : ℕ) (A : List (List R)) : Prop :=
  ∀ a l : Fin d, l.val < k →
    rowRead (A[a.val]?.getD []) l.val = if a = l then 1 else 0

/-- Unique solvability rules out a nonzero homogeneous direction. -/
theorem uniqueSystem_kernel_zero {R : Type} [Field R] (d : ℕ) (A : List (List R))
    (hA : ∃! x, RowSystem d A x) (v : Fin d → R)
    (hv : ∀ a : Fin d, (∑ l, rowRead (A[a.val]?.getD []) l.val * v l) = 0) :
    v = fun _ => 0 := by
  obtain ⟨x, hx, huniq⟩ := hA
  have hxv : RowSystem d A (fun l => x l + v l) := by
    intro a
    change (∑ l, rowRead (A[a.val]?.getD []) l.val * (x l + v l)) =
      rowRead (A[a.val]?.getD []) d
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hx a, hv a, add_zero]
  have he := huniq _ hxv
  funext l
  have hl := congrFun he l
  change x l + v l = x l at hl
  exact add_left_cancel (show x l + v l = x l + 0 by simpa only [add_zero] using hl)

/-- Multiplication by already processed identity columns is coordinate truncation. -/
theorem prefix_column_sum {R : Type} [Field R] (d k q : ℕ) (A : List (List R))
    (hA : PrefixIdentity d k A) (a : Fin d) :
    (∑ l : Fin d, rowRead (A[a.val]?.getD []) l.val *
      (if l.val < k then rowRead (A[l.val]?.getD []) q else 0)) =
        if a.val < k then rowRead (A[a.val]?.getD []) q else 0 := by
  have ht : ∀ l : Fin d,
      rowRead (A[a.val]?.getD []) l.val *
          (if l.val < k then rowRead (A[l.val]?.getD []) q else 0) =
        if l = a ∧ a.val < k then rowRead (A[a.val]?.getD []) q else 0 := by
    intro l
    by_cases hl : l.val < k
    · rw [ite_eq_left hl, hA a l hl]
      by_cases ha : a = l
      · subst l
        simp [hl]
      · simp [ha, Ne.symm ha]
    · rw [ite_eq_right hl, mul_zero]
      by_cases ha : l = a
      · subst l
        simp [hl]
      · simp [ha]
  simp only [ht]
  by_cases ha : a.val < k <;> simp [ha]

/-- A missing pivot would exhibit an explicit nonzero kernel vector, contradicting uniqueness. -/
theorem pivotRow_exists {R : Type} [Field R] [DecidableEq R]
    (d j : ℕ) (hj : j < d) (A : List (List R))
    (hprefix : PrefixIdentity d j A) (hunique : ∃! x, RowSystem d A x) :
    ∃ i, pivotRow A j (List.range' j (d - j)) = some i := by
  classical
  cases hp : pivotRow A j (List.range' j (d - j)) with
  | some i => exact ⟨i, rfl⟩
  | none =>
      exfalso
      have hn : ((findPivot A j (List.range' j (d - j))).run 0).1 = none :=
        (findPivot_value _ _ _ _).trans hp
      have hzero := (findPivot_none_iff A j (List.range' j (d - j)) 0).mp hn
      have hbelow : ∀ a : Fin d, j ≤ a.val → rowRead (A[a.val]?.getD []) j = 0 := by
        intro a ha
        apply hzero a.val
        have had := a.isLt
        simp only [List.mem_range'_1]
        omega
      let jj : Fin d := ⟨j, hj⟩
      let v : Fin d → R := fun l =>
        (if l = jj then 1 else 0) - (if l.val < j then rowRead (A[l.val]?.getD []) j else 0)
      have hv : ∀ a : Fin d, (∑ l, rowRead (A[a.val]?.getD []) l.val * v l) = 0 := by
        intro a
        simp only [v, mul_sub, Finset.sum_sub_distrib]
        have hu : (∑ l : Fin d, rowRead (A[a.val]?.getD []) l.val *
            (if l = jj then 1 else 0)) = rowRead (A[a.val]?.getD []) j := by
          simp [mul_ite, jj]
        rw [hu, prefix_column_sum d j j A hprefix a]
        by_cases ha : a.val < j
        · simp only [ite_eq_left ha, sub_self]
        · rw [ite_eq_right ha, hbelow a (by omega)]
          simp
      have hv0 := uniqueSystem_kernel_zero d A hunique v hv
      have he := congrFun hv0 jj
      simp [v, jj] at he

/-- Replacing a stored row changes exactly the designated row, when that index exists. -/
theorem rowAt_set {R : Type} (A : List (List R)) (i : ℕ) (row : List R)
    (hi : i < A.length) (a : ℕ) :
    ((A.set i row)[a]?.getD []) = if i = a then row else A[a]?.getD [] := by
  rw [List.getElem?_set]
  by_cases h : i = a
  · subst a
    simp [hi]
  · simp [h]

theorem rowSystem_iff_mem {R : Type} [Field R] (d : ℕ) (A : List (List R))
    (hA : A.length = d) (x : Fin d → R) :
    RowSystem d A x ↔ ∀ row ∈ A, RowEquation d row x := by
  rw [List.forall_mem_iff_forall_getElem]
  constructor
  · intro h i hi
    have hid : i < d := by simpa only [hA] using hi
    have hh := h ⟨i, hid⟩
    simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using hh
  · intro h a
    have ha : a.val < A.length := by simpa only [hA] using a.isLt
    simpa only [List.getElem?_eq_getElem ha, Option.getD_some] using h a.val ha

def swapRows {R : Type} (A : List (List R)) (j i : ℕ) : List (List R) :=
  (A.set j (A[i]?.getD [])).set i (A[j]?.getD [])

theorem swapRows_length {R : Type} (A : List (List R)) (j i : ℕ) :
    (swapRows A j i).length = A.length := by simp only [swapRows, List.length_set]

theorem rowSystem_swap_iff {R : Type} [Field R] (d : ℕ) (A : List (List R))
    (hA : A.length = d) (j i : ℕ) (hj : j < d) (hi : i < d) (x : Fin d → R) :
    RowSystem d (swapRows A j i) x ↔ RowSystem d A x := by
  have hj' : j < A.length := by omega
  have hi' : i < A.length := by omega
  have hp : (swapRows A j i).Perm A := by
    simpa only [swapRows, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hi',
      Option.getD_some] using (List.set_set_perm (as := A) hj' hi')
  rw [rowSystem_iff_mem d _ (by rw [swapRows_length, hA]), rowSystem_iff_mem d A hA]
  constructor
  · intro h row hr
    exact h row (hp.mem_iff.mpr hr)
  · intro h row hr
    exact h row (hp.mem_iff.mp hr)

theorem rowSystem_scaled_iff {R : Type} [Field R] (d : ℕ) (A : List (List R))
    (hA : A.length = d) (j : ℕ) (hj : j < d) (p : R) (hp : p ≠ 0) (x : Fin d → R) :
    RowSystem d (A.set j (rowScaled d p (A[j]?.getD []))) x ↔ RowSystem d A x := by
  have hj' : j < A.length := by omega
  let jj : Fin d := ⟨j, hj⟩
  constructor
  · intro h a
    by_cases ha : j = a.val
    · have hh := h jj
      rw [rowAt_set A j _ hj' j, ite_eq_left rfl] at hh
      have he := (rowScaled_equation_iff d p hp (A[j]?.getD []) x).mp hh
      simpa only [← ha] using he
    · have hh := h a
      simpa only [rowAt_set A j _ hj' a.val, ite_eq_right ha] using hh
  · intro h a
    by_cases ha : j = a.val
    · rw [rowAt_set A j _ hj' a.val, ite_eq_left ha]
      apply (rowScaled_equation_iff d p hp (A[j]?.getD []) x).mpr
      simpa only [ha] using h a
    · simpa only [rowAt_set A j _ hj' a.val, ite_eq_right ha] using h a

def reducedRows {R : Type} [Field R] (d j : ℕ) (A : List (List R)) (pivot : List R) :
    List (List R) :=
  (List.range d).map fun a => if a = j then pivot else
    rowReduced d (rowRead (A[a]?.getD []) j) (A[a]?.getD []) pivot

theorem reducedRows_length {R : Type} [Field R] (d j : ℕ)
    (A : List (List R)) (pivot : List R) : (reducedRows d j A pivot).length = d := by
  simp only [reducedRows, List.length_map, List.length_range]

theorem reducedRows_row {R : Type} [Field R] (d j : ℕ)
    (A : List (List R)) (pivot : List R) (a : Fin d) :
    (reducedRows d j A pivot)[a.val]?.getD [] = if a.val = j then pivot else
      rowReduced d (rowRead (A[a.val]?.getD []) j) (A[a.val]?.getD []) pivot := by
  simp [reducedRows, a.isLt]

theorem rowSystem_reduced_iff {R : Type} [Field R] (d j : ℕ) (A : List (List R))
    (pivot : List R) (hj : j < d) (hrow : A[j]?.getD [] = pivot) (x : Fin d → R) :
    RowSystem d (reducedRows d j A pivot) x ↔ RowSystem d A x := by
  let jj : Fin d := ⟨j, hj⟩
  constructor
  · intro h
    have hp := h jj
    rw [reducedRows_row, ite_eq_left rfl] at hp
    intro a
    by_cases ha : a.val = j
    · simpa only [ha, hrow] using hp
    · have hh := h a
      rw [reducedRows_row, ite_eq_right ha] at hh
      exact (rowReduced_equation_iff d _ _ pivot x hp).mp hh
  · intro h
    have hp : RowEquation d pivot x := by
      have hh := h jj
      change RowEquation d (A[j]?.getD []) x at hh
      simpa only [hrow] using hh
    intro a
    rw [reducedRows_row]
    by_cases ha : a.val = j
    · rw [ite_eq_left ha]
      exact hp
    · rw [ite_eq_right ha]
      exact (rowReduced_equation_iff d _ _ pivot x hp).mpr (h a)

theorem swapRows_row_j {R : Type} (A : List (List R)) (j i : ℕ)
    (hj : j < A.length) (hi : i < A.length) :
    (swapRows A j i)[j]?.getD [] = A[i]?.getD [] := by
  unfold swapRows
  rw [rowAt_set _ i _ (by simpa only [List.length_set] using hi) j]
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl]
  · rw [ite_eq_right h, rowAt_set A j _ hj j, ite_eq_left rfl]

def normalizedRows {R : Type} [Field R] (d j i : ℕ) (A : List (List R)) : List (List R) :=
  (swapRows A j i).set j (rowScaled d (rowRead (A[i]?.getD []) j) (A[i]?.getD []))

theorem normalizedRows_length {R : Type} [Field R] (d j i : ℕ) (A : List (List R)) :
    (normalizedRows d j i A).length = A.length := by
  simp only [normalizedRows, List.length_set, swapRows_length]

theorem normalizedRows_row_j {R : Type} [Field R] (d j i : ℕ) (A : List (List R))
    (hj : j < A.length) : (normalizedRows d j i A)[j]?.getD [] =
      rowScaled d (rowRead (A[i]?.getD []) j) (A[i]?.getD []) := by
  unfold normalizedRows
  rw [rowAt_set _ j _ (by simpa only [swapRows_length] using hj) j, ite_eq_left rfl]

theorem normalizedRows_system_iff {R : Type} [Field R] (d j i : ℕ) (A : List (List R))
    (hA : A.length = d) (hj : j < d) (hi : i < d)
    (hp : rowRead (A[i]?.getD []) j ≠ 0) (x : Fin d → R) :
    RowSystem d (normalizedRows d j i A) x ↔ RowSystem d A x := by
  have hj' : j < A.length := by omega
  have hi' : i < A.length := by omega
  have hrow := swapRows_row_j A j i hj' hi'
  unfold normalizedRows
  rw [← hrow]
  exact (rowSystem_scaled_iff d _ (by rw [swapRows_length, hA]) j hj _
    (by simpa only [hrow] using hp) x).trans (rowSystem_swap_iff d A hA j i hj hi x)

theorem eliminationMatrix_eq {R : Type} [Field R] (d j i : ℕ) (A : List (List R)) :
    eliminationMatrix d j i A = reducedRows d j (normalizedRows d j i A)
      (rowScaled d (rowRead (A[i]?.getD []) j) (A[i]?.getD [])) := by rfl

theorem eliminationMatrix_system_iff {R : Type} [Field R] (d j i : ℕ) (A : List (List R))
    (hA : A.length = d) (hj : j < d) (hi : i < d)
    (hp : rowRead (A[i]?.getD []) j ≠ 0) (x : Fin d → R) :
    RowSystem d (eliminationMatrix d j i A) x ↔ RowSystem d A x := by
  rw [eliminationMatrix_eq]
  exact (rowSystem_reduced_iff d j _ _ hj (normalizedRows_row_j d j i A (by omega)) x).trans
    (normalizedRows_system_iff d j i A hA hj hi hp x)

/-- Rows below the processed prefix have zero entries in the processed columns. -/
theorem prefix_row_zero {R : Type} [Field R] (d k : ℕ) (A : List (List R))
    (hp : PrefixIdentity d k A) (a l : Fin d) (ha : k ≤ a.val) (hl : l.val < k) :
    rowRead (A[a.val]?.getD []) l.val = 0 := by
  rw [hp a l hl, ite_eq_right]
  intro h
  subst a
  omega

theorem swapRows_prefix {R : Type} [Field R] (d j i : ℕ) (A : List (List R))
    (hA : A.length = d) (hj : j < d) (hi : i < d) (hij : j ≤ i)
    (hp : PrefixIdentity d j A) : PrefixIdentity d j (swapRows A j i) := by
  intro a l hl
  have hj' : j < A.length := by omega
  have hi' : i < A.length := by omega
  unfold swapRows
  rw [rowAt_set _ i _ (by simpa only [List.length_set] using hi') a.val]
  by_cases hia : i = a.val
  · rw [ite_eq_left hia, prefix_row_zero d j A hp ⟨j, hj⟩ l (by rfl) hl]
    apply Eq.symm
    rw [ite_eq_right]
    intro h
    subst a
    omega
  · rw [ite_eq_right hia, rowAt_set A j _ hj' a.val]
    by_cases hja : j = a.val
    · rw [ite_eq_left hja, prefix_row_zero d j A hp ⟨i, hi⟩ l hij hl]
      apply Eq.symm
      rw [ite_eq_right]
      intro h
      subst a
      omega
    · rw [ite_eq_right hja]
      exact hp a l hl

theorem normalizedRows_prefix {R : Type} [Field R] (d j i : ℕ) (A : List (List R))
    (hA : A.length = d) (hj : j < d) (hi : i < d) (hij : j ≤ i)
    (hp : PrefixIdentity d j A) : PrefixIdentity d j (normalizedRows d j i A) := by
  have hs := swapRows_prefix d j i A hA hj hi hij hp
  intro a l hl
  unfold normalizedRows
  rw [rowAt_set _ j _ (by rw [swapRows_length, hA]; exact hj) a.val]
  by_cases hja : j = a.val
  · rw [ite_eq_left hja, rowScaled_read d _ _ l.val (by omega),
      prefix_row_zero d j A hp ⟨i, hi⟩ l hij hl, zero_div]
    apply Eq.symm
    rw [ite_eq_right]
    intro h
    subst a
    omega
  · rw [ite_eq_right hja]
    exact hs a l hl

theorem reducedRows_prefix {R : Type} [Field R] (d j : ℕ) (A : List (List R))
    (pivot : List R) (hp : PrefixIdentity d j A)
    (hz : ∀ l : Fin d, l.val < j → rowRead pivot l.val = 0) :
    PrefixIdentity d j (reducedRows d j A pivot) := by
  intro a l hl
  rw [reducedRows_row]
  by_cases ha : a.val = j
  · rw [ite_eq_left ha, hz l hl]
    apply Eq.symm
    rw [ite_eq_right]
    intro h
    subst a
    omega
  · rw [ite_eq_right ha, rowReduced_read d _ _ _ l.val (by omega), hz l hl,
      mul_zero, sub_zero]
    exact hp a l hl

theorem reducedRows_pivotColumn {R : Type} [Field R] (d j : ℕ)
    (A : List (List R)) (pivot : List R) (hp : rowRead pivot j = 1) (hj : j < d)
    (a : Fin d) : rowRead ((reducedRows d j A pivot)[a.val]?.getD []) j =
      if a.val = j then 1 else 0 := by
  rw [reducedRows_row]
  by_cases ha : a.val = j
  · rw [ite_eq_left ha, hp, ite_eq_left ha]
  · rw [ite_eq_right ha, rowReduced_read d _ _ _ j (by omega), hp, mul_one, sub_self,
      ite_eq_right ha]

theorem eliminationMatrix_length {R : Type} [Field R] (d j i : ℕ) (A : List (List R)) :
    (eliminationMatrix d j i A).length = d := by
  rw [eliminationMatrix_eq, reducedRows_length]

/-- A successful pivot extends the identity prefix by one column. -/
theorem eliminationMatrix_prefix {R : Type} [Field R] (d j i : ℕ) (A : List (List R))
    (hA : A.length = d) (hj : j < d) (hi : i < d) (hij : j ≤ i)
    (hp : PrefixIdentity d j A) (hn : rowRead (A[i]?.getD []) j ≠ 0) :
    PrefixIdentity d (j + 1) (eliminationMatrix d j i A) := by
  let pivot := rowScaled d (rowRead (A[i]?.getD []) j) (A[i]?.getD [])
  have hz : ∀ l : Fin d, l.val < j → rowRead pivot l.val = 0 := by
    intro l hl
    rw [rowScaled_read d _ _ l.val (by omega),
      prefix_row_zero d j A hp ⟨i, hi⟩ l hij hl, zero_div]
  have ho : rowRead pivot j = 1 := by
    rw [rowScaled_read d _ _ j (by omega), div_self hn]
  have hprefix := reducedRows_prefix d j (normalizedRows d j i A) pivot
    (normalizedRows_prefix d j i A hA hj hi hij hp) hz
  intro a l hl
  by_cases hlj : l.val < j
  · rw [eliminationMatrix_eq]
    exact hprefix a l hlj
  · have he : l.val = j := by omega
    rw [eliminationMatrix_eq, he,
      reducedRows_pivotColumn d j (normalizedRows d j i A) pivot ho hj a]
    simp only [Fin.ext_iff, he]

end Proof
