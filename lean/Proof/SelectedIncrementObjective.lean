/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationGeneric

/-!
# Later auxiliary visits as exact matrix increments

The current full residual is a plane residual. A selected replacement changes its matrix
product by new minus old, so the unrestricted projection applies directly to this increment.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem selected_increment_objective_x {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns}) (hm : b.mode = 0)
    (R : Tensor n) (g h : Fin n → ℝ) (theta slope a : ℝ) (M : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0)
    (hz : ∀ l t, p 2 t (E l).val = g t + a * h t)
    (herror : ∀ i j t, T i j t - fitted p i j t = R i j t + theta * M i j * (h t - slope * g t))
    (A : Fin n → Fin d → ℝ) :
    residual T (replaceSelected b p E A) = tensorSq R +
      planeLoss theta slope a M (fun i j => factorProduct A (selectedMode b p E 1) i j -
        factorProduct (selectedFactor b p E) (selectedMode b p E 1) i j) := by
  have he : (fun i j t => T i j t - fitted (replaceSelected b p E A) i j t) =
      (fun i j t => R i j t + theta * M i j * (h t - slope * g t) -
        (factorProduct A (selectedMode b p E 1) i j - factorProduct (selectedFactor b p E)
          (selectedMode b p E 1) i j) * (g t + a * h t)) := by
    funext i j t
    rw [fitted_replaceSelected_x b p E A hm _ hz, factorProduct_sub_left]
    rw [← herror]
    ring
  change tensorSq (fun i j t => T i j t - fitted (replaceSelected b p E A) i j t) = _
  rw [he, tensor_plane_loss R g h theta slope a M _ hg hh hgh hRg hRh]

theorem selected_increment_objective_y {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns}) (hm : b.mode = 1)
    (R : Tensor n) (g h : Fin n → ℝ) (theta slope a : ℝ) (M : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0)
    (hz : ∀ l t, p 2 t (E l).val = g t + a * h t)
    (herror : ∀ i j t, T i j t - fitted p i j t = R i j t + theta * M i j * (h t - slope * g t))
    (A : Fin n → Fin d → ℝ) :
    residual T (replaceSelected b p E A) = tensorSq R +
      planeLoss theta slope a M (fun i j => factorProduct (selectedMode b p E 0) A i j -
        factorProduct (selectedMode b p E 0) (selectedFactor b p E) i j) := by
  have he : (fun i j t => T i j t - fitted (replaceSelected b p E A) i j t) =
      (fun i j t => R i j t + theta * M i j * (h t - slope * g t) -
        (factorProduct (selectedMode b p E 0) A i j - factorProduct (selectedMode b p E 0)
          (selectedFactor b p E) i j) * (g t + a * h t)) := by
    funext i j t
    rw [fitted_replaceSelected_y b p E A hm _ hz, factorProduct_sub_right]
    rw [← herror]
    ring
  change tensorSq (fun i j t => T i j t - fitted (replaceSelected b p E A) i j t) = _
  rw [he, tensor_plane_loss R g h theta slope a M _ hg hh hgh hRg hRh]

end Proof
