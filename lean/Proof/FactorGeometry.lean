/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FrameProjection

/-!
# Matrix-factor geometry

Injective frozen factors force unique changing factors. Rank-one adjustments express the
u-slice compensation in Sections 2 and 4 without invoking any algorithmic inverse.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def factorProduct {n r : ℕ} (X Y : Fin n → Fin r → ℝ) : PlaneMatrix n :=
  fun i j => ∑ l, X i l*Y j l

def outerMatrix {n : ℕ} (x y : Fin n → ℝ) : PlaneMatrix n := fun i j => x i*y j

def factorAdjust {n r : ℕ} (Q : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (a : Fin r → ℝ) : Fin n → Fin r → ℝ := fun j l => Q j l-f j*a l

theorem factorProduct_right_value {n r : ℕ} (X Y : Fin n → Fin r → ℝ) (i j : Fin n) :
    factorProduct X Y i j = designImage X (Y j) i := by rfl

theorem factorProduct_left_value {n r : ℕ} (X Y : Fin n → Fin r → ℝ) (i j : Fin n) :
    factorProduct X Y i j = designImage Y (X i) j := by
  unfold factorProduct designImage
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

/-- Full column rank of X makes the second matrix factor identifiable. -/
theorem factorProduct_right_injective {n r : ℕ} (X : Fin n → Fin r → ℝ)
    (hX : Function.Injective (designImage X)) : Function.Injective (factorProduct X) := by
  intro Y Z h
  funext j l
  have he : designImage X (Y j) = designImage X (Z j) := by
    funext i
    exact congrFun (congrFun h i) j
  exact congrFun (hX he) l

/-- Full column rank of Y makes the first matrix factor identifiable. -/
theorem factorProduct_left_injective {n r : ℕ} (Y : Fin n → Fin r → ℝ)
    (hY : Function.Injective (designImage Y)) :
    Function.Injective (fun X => factorProduct X Y) := by
  intro X Z h
  funext i l
  have he : designImage Y (X i) = designImage Y (Z i) := by
    funext j
    rw [← factorProduct_left_value, ← factorProduct_left_value]
    exact congrFun (congrFun h i) j
  exact congrFun (hY he) l

/-- The rank-one adjustment cancels exactly its specified frozen-factor image. -/
theorem factorProduct_adjust {n r : ℕ} (R Q : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (a : Fin r → ℝ) :
    factorProduct R (factorAdjust Q f a) =
      (fun i j => factorProduct R Q i j-outerMatrix (designImage R a) f i j) := by
  funext i j
  simp only [factorProduct, factorAdjust, designImage, outerMatrix, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- An exact matrix fit is a unique global least-squares factor fit under design injectivity. -/
theorem exact_factor_fit_unique {n r : ℕ} (M : PlaneMatrix n) (X Y : Fin n → Fin r → ℝ)
    (hX : Function.Injective (designImage X)) (hfit : factorProduct X Y = M)
    (V : Fin n → Fin r → ℝ) :
    matrixSq (fun i j => M i j-factorProduct X V i j) = 0 ↔ V = Y := by
  constructor
  · intro h
    have he := (matrixSq_sub_eq_zero M (factorProduct X V)).mp h
    exact factorProduct_right_injective X hX (he.symm.trans hfit.symm)
  · intro h
    subst V
    rw [hfit]
    simp only [sub_self, matrixSq, vecSq, zero_pow (by decide : 2≠0), Finset.sum_const_zero]

def scaleFactor {n r : ℕ} (s : ℝ) (X : Fin n → Fin r → ℝ) : Fin n → Fin r → ℝ :=
  fun i l => s*X i l

theorem designImage_scaleFactor {n r : ℕ} (s : ℝ) (X : Fin n → Fin r → ℝ)
    (x : Fin r → ℝ) : designImage (scaleFactor s X) x = (fun i => s*designImage X x i) := by
  funext i
  simp only [designImage, scaleFactor, mul_assoc, Finset.mul_sum]

theorem scaleFactor_injective {n r : ℕ} (s : ℝ) (X : Fin n → Fin r → ℝ)
    (hs : s ≠ 0) (hX : Function.Injective (designImage X)) :
    Function.Injective (designImage (scaleFactor s X)) := by
  intro x y he
  rw [designImage_scaleFactor, designImage_scaleFactor] at he
  apply hX
  funext i
  exact mul_left_cancel₀ hs (congrFun he i)

theorem factorProduct_scale_left {n r : ℕ} (s : ℝ) (X Y : Fin n → Fin r → ℝ) :
    factorProduct (scaleFactor s X) Y = (fun i j => s*factorProduct X Y i j) := by
  funext i j
  simp only [factorProduct, scaleFactor, mul_assoc, Finset.mul_sum]

theorem factorProduct_scale_right {n r : ℕ} (s : ℝ) (X Y : Fin n → Fin r → ℝ) :
    factorProduct X (scaleFactor s Y) = (fun i j => s*factorProduct X Y i j) := by
  funext i j
  simp only [factorProduct, scaleFactor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The left-factor rank-one adjustment cancels its specified frozen-factor image. -/
theorem factorProduct_adjust_left {n r : ℕ} (R Q : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (a : Fin r → ℝ) :
    factorProduct (factorAdjust R f a) Q =
      (fun i j => factorProduct R Q i j-outerMatrix f (designImage Q a) i j) := by
  funext i j
  simp only [factorProduct, factorAdjust, designImage, outerMatrix, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

end Proof
