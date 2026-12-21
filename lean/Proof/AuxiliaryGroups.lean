/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FactorGeometry

/-!
# Auxiliary-group matrix fits

Section 2: the first auxiliary X fit projects onto F, then the Y fit reaches the unrestricted
plane target. Later visits have unique factor realizations whenever the frozen design is injective.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def planeFactorLoss {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (X Y : Fin n → Fin r → ℝ) : ℝ := planeLoss theta d a M (factorProduct X Y)

/-- With frozen F, the plane objective is a positive multiple of the orthogonal matrix-fit loss. -/
theorem auxiliary_frame_loss {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (F X : Fin n → Fin r → ℝ) :
    planeFactorLoss theta d a M X F = planeLoss theta d a M (planeTarget theta d a M) +
      (1+a^2)*frameLoss (planeTarget theta d a M) F X := by
  unfold planeFactorLoss
  rw [plane_completion, frameLoss_eq_matrixSq]
  congr 1
  congr 1
  simp only [frobSq, matrixSq, vecSq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : factorProduct X F i j = (Matrix.of X * (Matrix.of F).transpose) i j := rfl
  rw [he]
  ring

/-- The first auxiliary X solve has coefficient target M F, where M is the plane target. -/
theorem auxiliary_first_x_minimizes {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (F X : Fin n → Fin r → ℝ) (hF : gramMatrix F = 1) :
    planeFactorLoss theta d a M (frameFit (planeTarget theta d a M) F) F ≤
      planeFactorLoss theta d a M X F := by
  rw [auxiliary_frame_loss, auxiliary_frame_loss]
  have he := mul_le_mul_of_nonneg_left
    (frame_projection_minimizes (planeTarget theta d a M) F X hF) (by positivity : (0 : ℝ) ≤ 1+a^2)
  linarith

theorem auxiliary_first_x_unique {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (F X : Fin n → Fin r → ℝ) (hF : gramMatrix F = 1) :
    planeFactorLoss theta d a M X F =
      planeFactorLoss theta d a M (frameFit (planeTarget theta d a M) F) F ↔
        X = frameFit (planeTarget theta d a M) F := by
  rw [auxiliary_frame_loss, auxiliary_frame_loss]
  constructor
  · intro he
    have hm := add_left_cancel he
    have hp : (1+a^2 : ℝ) ≠ 0 := by positivity
    exact (frame_projection_unique (planeTarget theta d a M) F X hF).mp (mul_left_cancel₀ hp hm)
  · intro he
    subst X
    rfl

theorem auxiliary_first_x_strict {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (F : Fin n → Fin r → ℝ) (hF : gramMatrix F = 1)
    (hfit : frameFit (planeTarget theta d a M) F ≠ 0) :
    planeFactorLoss theta d a M (frameFit (planeTarget theta d a M) F) F <
      planeFactorLoss theta d a M 0 F := by
  rw [auxiliary_frame_loss, auxiliary_frame_loss]
  have he := mul_lt_mul_of_pos_left
    (frame_projection_strict_zero (planeTarget theta d a M) F hF hfit)
    (by positivity : (0 : ℝ) < 1+a^2)
  linarith

/-- An attainable plane target fixes Y uniquely under frozen-X injectivity. -/
theorem auxiliary_y_unique {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (X Q Y : Fin n → Fin r → ℝ) (hX : Function.Injective (designImage X))
    (hfit : factorProduct X Q = planeTarget theta d a M) :
    planeFactorLoss theta d a M X Y = planeFactorLoss theta d a M X Q ↔ Y = Q := by
  unfold planeFactorLoss
  rw [hfit, plane_projection_eq_iff]
  constructor
  · intro he
    exact factorProduct_right_injective X hX (he.trans hfit.symm)
  · intro he
    subst Y
    exact hfit

/-- An attainable plane target fixes X uniquely under frozen-Y injectivity. -/
theorem auxiliary_x_unique {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (P Y X : Fin n → Fin r → ℝ) (hY : Function.Injective (designImage Y))
    (hfit : factorProduct P Y = planeTarget theta d a M) :
    planeFactorLoss theta d a M X Y = planeFactorLoss theta d a M P Y ↔ X = P := by
  unfold planeFactorLoss
  rw [hfit, plane_projection_eq_iff]
  constructor
  · intro he
    exact factorProduct_left_injective Y hY (he.trans hfit.symm)
  · intro he
    subst X
    exact hfit

theorem auxiliary_y_minimizes {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (X Q Y : Fin n → Fin r → ℝ) (hfit : factorProduct X Q = planeTarget theta d a M) :
    planeFactorLoss theta d a M X Q ≤ planeFactorLoss theta d a M X Y := by
  unfold planeFactorLoss
  rw [hfit]
  exact plane_projection_minimizes theta d a M (factorProduct X Y)

theorem auxiliary_x_minimizes {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (P Y X : Fin n → Fin r → ℝ) (hfit : factorProduct P Y = planeTarget theta d a M) :
    planeFactorLoss theta d a M P Y ≤ planeFactorLoss theta d a M X Y := by
  unfold planeFactorLoss
  rw [hfit]
  exact plane_projection_minimizes theta d a M (factorProduct X Y)

theorem auxiliary_y_strict {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (X Q Y : Fin n → Fin r → ℝ) (hfit : factorProduct X Q = planeTarget theta d a M)
    (hne : factorProduct X Y ≠ planeTarget theta d a M) :
    planeFactorLoss theta d a M X Q < planeFactorLoss theta d a M X Y := by
  unfold planeFactorLoss
  rw [hfit]
  exact plane_projection_strict_of_ne theta d a M (factorProduct X Y) hne

theorem auxiliary_x_strict {n r : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (P Y X : Fin n → Fin r → ℝ) (hfit : factorProduct P Y = planeTarget theta d a M)
    (hne : factorProduct X Y ≠ planeTarget theta d a M) :
    planeFactorLoss theta d a M P Y < planeFactorLoss theta d a M X Y := by
  unfold planeFactorLoss
  rw [hfit]
  exact plane_projection_strict_of_ne theta d a M (factorProduct X Y) hne

/-- Rescaling a nonzero auxiliary contribution realizes every scalar target multiple. -/
theorem auxiliary_rescale_x {n r : ℕ} (s : ℝ) (X Y : Fin n → Fin r → ℝ)
    (hY : Function.Injective (designImage Y)) (P : Fin n → Fin r → ℝ) :
    factorProduct P Y = (fun i j => s*factorProduct X Y i j) ↔ P = scaleFactor s X := by
  rw [← factorProduct_scale_left]
  exact ⟨fun h => factorProduct_left_injective Y hY h,
    fun h => congrArg (fun Z => factorProduct Z Y) h⟩

theorem auxiliary_rescale_y {n r : ℕ} (s : ℝ) (X Y : Fin n → Fin r → ℝ)
    (hX : Function.Injective (designImage X)) (Q : Fin n → Fin r → ℝ) :
    factorProduct X Q = (fun i j => s*factorProduct X Y i j) ↔ Q = scaleFactor s Y := by
  rw [← factorProduct_scale_right]
  exact ⟨fun h => factorProduct_right_injective X hX h,
    fun h => congrArg (factorProduct X) h⟩

end Proof
