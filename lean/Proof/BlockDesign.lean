/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockAffine
public import Proof.NormalProgram

/-!
# The stored block design

Value specifications for the actual design and error traversals, with the same observations
and selected coordinates as the counted block update.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def designEntry {n k : ℕ} (b : Block k) (p : Factors n k)
    (a : Fin n × Fin n × Fin n) (v : Fin n × Fin k) : ℝ :=
  if b.mode = 0 then
    if a.1 = v.1 then p 1 a.2.1 v.2 * p 2 a.2.2 v.2 else 0
  else if b.mode = 1 then
    if a.2.1 = v.1 then p 0 a.1 v.2 * p 2 a.2.2 v.2 else 0
  else
    if a.2.2 = v.1 then p 0 a.1 v.2 * p 1 a.2.1 v.2 else 0

theorem designEntryCosted_value {n k : ℕ} (b : Block k) (p : Factors n k)
    (a : Fin n × Fin n × Fin n) (v : Fin n × Fin k) (cost : ℕ) :
    ((designEntryCosted b p a v).run cost).1 = designEntry b p a v := by
  unfold designEntryCosted designEntry
  split_ifs <;> simp only [cMul_run, work_pure_run]

theorem designTraversal_value {n k : ℕ} (b : Block k) (p : Factors n k)
    (rows : List (Fin n × Fin n × Fin n)) (coords : List (Fin n × Fin k)) (cost : ℕ) :
    ((rows.mapM fun a => coords.mapM (designEntryCosted b p a)).run cost).1 =
      rows.map (fun a => coords.map (designEntry b p a)) := by
  apply mapM_value
  intro a c
  exact mapM_value _ _ (designEntryCosted_value b p a) coords c

theorem errorTraversal_value {n k : ℕ} (T : Tensor n) (p : Factors n k)
    (rows : List (Fin n × Fin n × Fin n)) (cost : ℕ) :
    ((rows.mapM (errorCosted T p)).run cost).1 =
      rows.map (fun a => T a.1 a.2.1 a.2.2 - fitted p a.1 a.2.1 a.2.2) := by
  apply mapM_value
  intro a c
  rw [errorCosted_run]

theorem list_map_as_ofFn {α β : Type} (xs : List α) (f : α → β) :
    xs.map f = List.ofFn (fun i : Fin xs.length => f xs[i.val]) := by
  exact (List.ofFn_getElem_eq_map xs f).symm

/-- Transposing the computed rows gives exactly one full observation column per coordinate. -/
theorem stored_columns_of_rows {α β : Type} (rows : List α) (coords : List β)
    (f : α → β → ℝ) :
    ((List.range coords.length).map fun j =>
      (rows.map (fun a => coords.map (f a))).map fun row => row[j]?.getD 0) =
      List.ofFn (fun j : Fin coords.length =>
        List.ofFn (fun i : Fin rows.length => f rows[i.val] coords[j.val])) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.map_map, list_map_as_ofFn]
    congr 1
    funext i
    simp [hj]

@[simp] theorem mem_selectedCoordinates {n k : ℕ} (b : Block k) (i : Fin n) (l : Fin k) :
    (i, l) ∈ selectedCoordinates n b ↔ l ∈ b.columns := by
  simp [selectedCoordinates]

theorem selectedCoordinates_nodup {n k : ℕ} (b : Block k) :
    (selectedCoordinates n b).Nodup := by
  change ((List.finRange n).product ((List.finRange k).filter (fun l => l ∈ b.columns))).Nodup
  exact (List.nodup_finRange n).product ((List.nodup_finRange k).filter _)

def storedDesign {n k : ℕ} (b : Block k) (p : Factors n k) :
    Fin (observations n).length → Fin (selectedCoordinates n b).length → ℝ :=
  fun i j => designEntry b p (observations n)[i.val] (selectedCoordinates n b)[j.val]

def storedError {n k : ℕ} (T : Tensor n) (p : Factors n k) :
    Fin (observations n).length → ℝ := fun i =>
  let a := (observations n)[i.val]
  T a.1 a.2.1 a.2.2 - fitted p a.1 a.2.1 a.2.2

/-- Mathematical value model of the counted increment installer. -/
def applyIncrementValues {n k : ℕ} (m : Fin 3) :
    List (Fin n × Fin k) → List ℝ → Factors n k → Factors n k
  | [], _, p => p
  | v :: vs, delta, p =>
      applyIncrementValues m vs delta.tail
        (store p m v.1 v.2 (p m v.1 v.2 + delta.headD 0))

theorem applyIncrements_value {n k : ℕ} (m : Fin 3) (coords : List (Fin n × Fin k))
    (delta : List ℝ) (p : Factors n k) (cost : ℕ) :
    ((applyIncrements m coords delta p).run cost).1 = applyIncrementValues m coords delta p := by
  induction coords generalizing delta p cost with
  | nil => rfl
  | cons v vs ih =>
      simp only [applyIncrements, applyIncrementValues, work_bind_run, cAdd_run, ih]

/-- The complete computed update follows the verified stored Gram solve and increment installer. -/
theorem blockUpdate_value {n k : ℕ} (T : Tensor n) (b : Block k) (p : Factors n k)
    (cost : ℕ) :
    ((blockUpdate T b p).run cost).1 =
      (gaussValue (selectedCoordinates n b).length (List.range (selectedCoordinates n b).length)
        (augmentedNormal (storedDesign b p) (storedError T p))).map
          (fun delta => applyIncrementValues b.mode (selectedCoordinates n b) delta p) := by
  let coords := selectedCoordinates n b
  let rows := observations n
  let d := coords.length
  change ((do
    let errors ← rows.mapM (errorCosted T p)
    let design ← rows.mapM fun a => coords.mapM (designEntryCosted b p a)
    let normal ← normalProgram
      ((List.range d).map fun j => design.map fun row => row[j]?.getD 0) errors
    match ← gaussJordan d (List.range d) normal with
    | none => pure none
    | some delta => return some (← applyIncrements b.mode coords delta p)).run cost).1 = _
  simp only [work_bind_run, errorTraversal_value, designTraversal_value]
  rw [stored_columns_of_rows rows coords (designEntry b p)]
  rw [list_map_as_ofFn rows (fun a => T a.1 a.2.1 a.2.2 - fitted p a.1 a.2.1 a.2.2)]
  simp only [normalProgram_ofFn, gaussJordan_value]
  change ((match gaussValue d (List.range d)
    (augmentedNormal (storedDesign b p) (storedError T p)) with
    | none => pure none
    | some delta => do return some (← applyIncrements b.mode coords delta p)).run _).1 = _
  cases hg : gaussValue d (List.range d) (augmentedNormal (storedDesign b p) (storedError T p)) with
  | none => simp only [work_pure_run]; rfl
  | some delta => simp only [work_bind_run, work_pure_run, applyIncrements_value]; rfl

/-- Injectivity of the actual stored design guarantees a successful computed proposal. -/
theorem blockUpdate_succeeds {n k : ℕ} (T : Tensor n) (b : Block k) (p : Factors n k)
    (hD : Function.Injective (designImage (storedDesign b p))) :
    ∃ delta : List ℝ, delta.length = (selectedCoordinates n b).length ∧
      NormalEquations (storedDesign b p) (storedError T p) (fun j => delta[j.val]?.getD 0) ∧
      ∀ cost, ((blockUpdate T b p).run cost).1 =
        some (applyIncrementValues b.mode (selectedCoordinates n b) delta p) := by
  let D := storedDesign b p
  let e := storedError T p
  have hu : ∃! x, RowSystem (selectedCoordinates n b).length (augmentedNormal D e) x := by
    obtain ⟨x, hx, hxunique⟩ := normal_equations_exists_unique D e hD
    exact ⟨x, (augmentedNormal_system_iff D e x).mpr hx,
      fun y hy => hxunique y ((augmentedNormal_system_iff D e y).mp hy)⟩
  obtain ⟨delta, hd, hlen, hsol⟩ := gaussJordan_correct _ (augmentedNormal D e)
    (augmentedNormal_length D e) hu 0
  have hvalue : gaussValue (selectedCoordinates n b).length
      (List.range (selectedCoordinates n b).length) (augmentedNormal D e) = some delta :=
    (gaussJordan_value _ _ _ 0).symm.trans hd
  refine ⟨delta, hlen, (augmentedNormal_system_iff D e _).mp hsol, ?_⟩
  intro cost
  rw [blockUpdate_value, hvalue]
  rfl

/-- Installing increments cannot alter a coordinate absent from the update list. -/
theorem applyIncrementValues_freeze {n k : ℕ} (m : Fin 3)
    (coords : List (Fin n × Fin k)) (delta : List ℝ) (p : Factors n k)
    (a : Fin 3) (i : Fin n) (l : Fin k)
    (hf : ∀ v ∈ coords, ¬ (a = m ∧ i = v.1 ∧ l = v.2)) :
    applyIncrementValues m coords delta p a i l = p a i l := by
  induction coords generalizing delta p with
  | nil => rfl
  | cons v vs ih =>
      rw [applyIncrementValues, ih delta.tail _ (fun w hw => hf w (List.mem_cons_of_mem _ hw))]
      exact ite_eq_right (hf v List.mem_cons_self)

theorem computed_update_admissible {n k : ℕ} (b : Block k) (p : Factors n k) (delta : List ℝ) :
    admissible b p (applyIncrementValues b.mode (selectedCoordinates n b) delta p) := by
  intro a i l hfreeze
  apply applyIncrementValues_freeze
  intro v hv hsame
  rcases hsame with ⟨ha, hi, hl⟩
  have hvcol : v.2 ∈ b.columns := (mem_selectedCoordinates b v.1 v.2).mp hv
  rcases hfreeze with hmode | hcol
  · exact hmode ha
  · exact hcol (hl ▸ hvcol)

end Proof
