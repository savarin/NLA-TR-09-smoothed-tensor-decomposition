/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockDesign

/-!
# Coordinates of installed increments

The sequential stores implement an affine factor change, with repeated coordinates summed.
The actual selected-coordinate list has no repetitions.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def coordinateDelta {n k : ℕ} : List (Fin n × Fin k) → List ℝ → (Fin n × Fin k) → ℝ
  | [], _, _ => 0
  | v :: vs, delta, target =>
      (if v = target then delta.headD 0 else 0) + coordinateDelta vs delta.tail target

theorem coordinateDelta_of_not_mem {n k : ℕ} (coords : List (Fin n × Fin k))
    (delta : List ℝ) (target : Fin n × Fin k) (h : target ∉ coords) :
    coordinateDelta coords delta target = 0 := by
  induction coords generalizing delta with
  | nil => rfl
  | cons v vs ih =>
      have hv : v ≠ target := by intro he; exact h (by simp [he])
      have ht : target ∉ vs := fun hh => h (List.mem_cons_of_mem _ hh)
      rw [coordinateDelta, ite_eq_right hv, ih delta.tail ht, add_zero]

/-- Sequential additions give exactly the affine change specified by their coordinate sums. -/
theorem applyIncrementValues_coordinate {n k : ℕ} (m : Fin 3)
    (coords : List (Fin n × Fin k)) (delta : List ℝ) (p : Factors n k)
    (a : Fin 3) (i : Fin n) (l : Fin k) :
    applyIncrementValues m coords delta p a i l =
      p a i l + if a = m then coordinateDelta coords delta (i, l) else 0 := by
  induction coords generalizing delta p with
  | nil => simp [applyIncrementValues, coordinateDelta]
  | cons v vs ih =>
      rw [applyIncrementValues, ih, coordinateDelta]
      by_cases ha : a = m
      · subst a
        by_cases hv : v = (i, l)
        · rcases v with ⟨vi, vl⟩
          simp only [Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩
          simp [store, add_assoc]
        · have hn : ¬ (i = v.1 ∧ l = v.2) := by
            intro he
            exact hv (Prod.ext he.1.symm he.2.symm)
          simp [store, hv, hn]
      · simp [store, ha]

theorem applyIncrementValues_eq_incrementFactors {n k : ℕ} (b : Block k)
    (coords : List (Fin n × Fin k)) (delta : List ℝ) (p : Factors n k) :
    applyIncrementValues b.mode coords delta p =
      incrementFactors b p (fun i l => coordinateDelta coords delta (i, l)) := by
  funext a i l
  rw [applyIncrementValues_coordinate]
  unfold incrementFactors
  by_cases ha : a = b.mode <;> simp [ha]

/-- The installed design increment is zero on every frozen column. -/
theorem selected_coordinateDelta_zero {n k : ℕ} (b : Block k) (delta : List ℝ)
    (i : Fin n) (l : Fin k) (hl : l ∉ b.columns) :
    coordinateDelta (selectedCoordinates n b) delta (i, l) = 0 := by
  exact coordinateDelta_of_not_mem _ _ _ (by simpa using hl)

/-- The sequential coordinate sum is the finite design-coordinate sum, including zero padding. -/
theorem coordinateDelta_sum {n k : ℕ} (coords : List (Fin n × Fin k)) (delta : List ℝ)
    (target : Fin n × Fin k) :
    coordinateDelta coords delta target =
      ∑ j : Fin coords.length, if coords[j.val] = target then delta[j.val]?.getD 0 else 0 := by
  induction coords generalizing delta with
  | nil => simp [coordinateDelta]
  | cons v vs ih =>
      simp only [List.length_cons]
      rw [coordinateDelta, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [ih]
      cases delta <;> simp

/-- At an enumerated coordinate, the installed increment is the corresponding solver entry. -/
theorem coordinateDelta_at_index {n k : ℕ} (coords : List (Fin n × Fin k))
    (hn : coords.Nodup) (delta : List ℝ) (q : Fin coords.length) :
    coordinateDelta coords delta coords[q.val] = delta[q.val]?.getD 0 := by
  rw [coordinateDelta_sum]
  have he : ∀ j : Fin coords.length, coords[j.val] = coords[q.val] ↔ j = q := by
    intro j
    rw [hn.getElem_inj]
    exact Fin.ext_iff.symm
  simp only [he]
  simp

end Proof
