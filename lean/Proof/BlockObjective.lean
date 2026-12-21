/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockIncrements

/-!
# The block objective and stored linear design

Finite-sum identities connecting the selected-coordinate increment installer to the full
fitted tensor and its least-squares objective.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

/-- Reorder installed coordinate increments against any column weight. -/
theorem coordinateDelta_weighted_sum {n k : ℕ} (coords : List (Fin n × Fin k))
    (delta : List ℝ) (i : Fin n) (f : Fin k → ℝ) :
    (∑ l, coordinateDelta coords delta (i, l) * f l) =
      ∑ j : Fin coords.length,
        if coords[j.val].1 = i then delta[j.val]?.getD 0 * f coords[j.val].2 else 0 := by
  simp only [coordinateDelta_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : coords[j.val].1 = i
  · simp [Prod.ext_iff, hi, ite_mul]
  · simp [Prod.ext_iff, hi]

/-- The actual stored design evaluates exactly the full tensor increment at each observation. -/
theorem blockImage_storedDesign {n k : ℕ} (b : Block k) (p : Factors n k)
    (delta : List ℝ) (a : Fin (observations n).length) :
    blockImage b p (fun i l => coordinateDelta (selectedCoordinates n b) delta (i, l))
      (observations n)[a.val].1 (observations n)[a.val].2.1 (observations n)[a.val].2.2 =
      designImage (storedDesign b p) (fun j => delta[j.val]?.getD 0) a := by
  unfold blockImage designImage storedDesign designEntry
  split_ifs with h0 h1
  · simp_rw [mul_assoc]
    rw [coordinateDelta_weighted_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : (selectedCoordinates n b)[j.val].1 = (observations n)[a.val].1
    · simp [he, mul_comm]
    · simp [he, Ne.symm he]
  · have heach : ∀ l,
        p 0 (observations n)[a.val].1 l *
            coordinateDelta (selectedCoordinates n b) delta ((observations n)[a.val].2.1, l) *
            p 2 (observations n)[a.val].2.2 l =
          coordinateDelta (selectedCoordinates n b) delta ((observations n)[a.val].2.1, l) *
            (p 0 (observations n)[a.val].1 l * p 2 (observations n)[a.val].2.2 l) := by
      intro l
      ring
    simp_rw [heach]
    rw [coordinateDelta_weighted_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : (selectedCoordinates n b)[j.val].1 = (observations n)[a.val].2.1
    · simp [he, mul_comm]
    · simp [he, Ne.symm he]
  · have heach : ∀ l,
        p 0 (observations n)[a.val].1 l * p 1 (observations n)[a.val].2.1 l *
            coordinateDelta (selectedCoordinates n b) delta ((observations n)[a.val].2.2, l) =
          coordinateDelta (selectedCoordinates n b) delta ((observations n)[a.val].2.2, l) *
            (p 0 (observations n)[a.val].1 l * p 1 (observations n)[a.val].2.1 l) := by
      intro l
      ring
    simp_rw [heach]
    rw [coordinateDelta_weighted_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : (selectedCoordinates n b)[j.val].1 = (observations n)[a.val].2.2
    · simp [he, mul_comm]
    · simp [he, Ne.symm he]

/-- The stored observation ordering enumerates the entire tensor exactly once. -/
theorem sum_observations {n : ℕ} (f : (Fin n × Fin n × Fin n) → ℝ) :
    (∑ a : Fin (observations n).length, f (observations n)[a.val]) =
      ∑ i, ∑ j, ∑ t, f (i, j, t) := by
  calc
    (∑ a : Fin (observations n).length, f (observations n)[a.val]) =
        (List.ofFn (fun a : Fin (observations n).length => f (observations n)[a.val])).sum := by
          rw [List.ofFn_eq_map, ← Fin.sum_univ_def]
    _ = ((observations n).map f).sum := by rw [List.ofFn_getElem_eq_map]
    _ = _ := by
      simp [observations, List.flatMap_def, List.sum_flatten, List.map_map, ← Fin.sum_univ_def]

/-- The stored least-squares objective is exactly the full residual after installing increments. -/
theorem designLoss_eq_residual {n k : ℕ} (T : Tensor n) (b : Block k) (p : Factors n k)
    (delta : List ℝ) :
    designLoss (storedDesign b p) (storedError T p) (fun j => delta[j.val]?.getD 0) =
      residual T (applyIncrementValues b.mode (selectedCoordinates n b) delta p) := by
  rw [applyIncrementValues_eq_incrementFactors, residual_incrementFactors]
  unfold designLoss
  simp only [← blockImage_storedDesign, storedError]
  exact sum_observations (fun a =>
    (T a.1 a.2.1 a.2.2 - fitted p a.1 a.2.1 a.2.2 -
      blockImage b p (fun i l => coordinateDelta (selectedCoordinates n b) delta (i, l))
        a.1 a.2.1 a.2.2) ^ 2)

end Proof
