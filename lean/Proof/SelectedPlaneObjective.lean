/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SelectedPlaneDesign

/-!
# Exact auxiliary-plane objectives in the stored tensor state

Add back the selected group's old matrix product to identify the fixed base residual.
Every replacement then has the source plane objective, plus the frozen orthogonal remainder.
-/

@[expose] public section

noncomputable section

namespace Proof

/-- A unit g and orthogonal h make g+a h nonzero at some coordinate, for every real a. -/
theorem planeDirection_nonzero {n : ℕ} (g h : Fin n → ℝ) (a : ℝ)
    (hg : vecSq g = 1) (hgh : vecDot g h = 0) : ∃ t, g t + a * h t ≠ 0 := by
  have hhg : vecDot h g = 0 := by simpa only [vecDot, mul_comm] using hgh
  have hd : vecDot (fun t => g t + a * h t) g = 1 := by
    unfold vecDot
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change vecDot g g + a * vecDot h g = 1
    rw [vecDot_self, hg, hhg]
    ring
  by_contra hn
  have hz : ∀ t, g t + a * h t = 0 := by
    intro t
    exact not_not.mp (fun ht => hn ⟨t, ht⟩)
  simp only [vecDot, hz, zero_mul, Finset.sum_const_zero] at hd
  norm_num at hd

/-- The whole actual X-block objective is the matrix plane loss when the base residual matches. -/
theorem selected_plane_objective_x {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns}) (hm : b.mode = 0)
    (R : Tensor n) (g h : Fin n → ℝ) (theta slope a : ℝ) (M : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0)
    (hz : ∀ l t, p 2 t (E l).val = g t + a * h t)
    (hbase : ∀ i j t, T i j t - fitted p i j t +
      factorProduct (selectedFactor b p E) (selectedMode b p E 1) i j * (g t + a * h t) =
        R i j t + theta * M i j * (h t - slope * g t)) (X : Fin n → Fin d → ℝ) :
    residual T (replaceSelected b p E X) = tensorSq R +
      planeFactorLoss theta slope a M X (selectedMode b p E 1) := by
  have he : (fun i j t => T i j t - fitted (replaceSelected b p E X) i j t) =
      (fun i j t => R i j t + theta * M i j * (h t - slope * g t) -
        factorProduct X (selectedMode b p E 1) i j * (g t + a * h t)) := by
    funext i j t
    rw [fitted_replaceSelected_x b p E X hm _ hz, factorProduct_sub_left]
    rw [← hbase]
    ring
  change tensorSq (fun i j t => T i j t - fitted (replaceSelected b p E X) i j t) = _
  rw [he, tensor_plane_loss R g h theta slope a M _ hg hh hgh hRg hRh]
  rfl

/-- The same full-objective identity for an actual selected Y block. -/
theorem selected_plane_objective_y {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns}) (hm : b.mode = 1)
    (R : Tensor n) (g h : Fin n → ℝ) (theta slope a : ℝ) (M : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0)
    (hz : ∀ l t, p 2 t (E l).val = g t + a * h t)
    (hbase : ∀ i j t, T i j t - fitted p i j t +
      factorProduct (selectedMode b p E 0) (selectedFactor b p E) i j * (g t + a * h t) =
        R i j t + theta * M i j * (h t - slope * g t)) (Y : Fin n → Fin d → ℝ) :
    residual T (replaceSelected b p E Y) = tensorSq R +
      planeFactorLoss theta slope a M (selectedMode b p E 0) Y := by
  have he : (fun i j t => T i j t - fitted (replaceSelected b p E Y) i j t) =
      (fun i j t => R i j t + theta * M i j * (h t - slope * g t) -
        factorProduct (selectedMode b p E 0) Y i j * (g t + a * h t)) := by
    funext i j t
    rw [fitted_replaceSelected_y b p E Y hm _ hz, factorProduct_sub_right]
    rw [← hbase]
    ring
  change tensorSq (fun i j t => T i j t - fitted (replaceSelected b p E Y) i j t) = _
  rw [he, tensor_plane_loss R g h theta slope a M _ hg hh hgh hRg hRh]
  rfl

end Proof
