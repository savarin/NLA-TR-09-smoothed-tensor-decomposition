/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationPreservation

/-!
# Actual later auxiliary rescalings
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def projectionCoefficient (theta d a : ℝ) : ℝ := theta * (a - d) / (1 + a ^ 2)

def rescaleMultiplier (theta d a c : ℝ) : ℝ := 1 + projectionCoefficient theta d a / c

theorem rescale_product_left {n r : ℕ} (theta d a c : ℝ) (hc : c ≠ 0)
    (M : PlaneMatrix n) (X Y : Fin n → Fin r → ℝ)
    (hprod : factorProduct X Y = fun i j => c * M i j) :
    factorProduct (scaleFactor (rescaleMultiplier theta d a c) X) Y =
      fun i j => factorProduct X Y i j + planeTarget theta d a M i j := by
  rw [factorProduct_scale_left, hprod]
  funext i j
  unfold rescaleMultiplier projectionCoefficient planeTarget
  field_simp [hc]

theorem rescale_product_right {n r : ℕ} (theta d a c : ℝ) (hc : c ≠ 0)
    (M : PlaneMatrix n) (X Y : Fin n → Fin r → ℝ)
    (hprod : factorProduct X Y = fun i j => c * M i j) :
    factorProduct X (scaleFactor (rescaleMultiplier theta d a c) Y) =
      fun i j => factorProduct X Y i j + planeTarget theta d a M i j := by
  rw [factorProduct_scale_right, hprod]
  funext i j
  unfold rescaleMultiplier projectionCoefficient planeTarget
  field_simp [hc]

theorem auxiliary_rescale_x_actual {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (T : Tensor n) (p : Factors n (width r)) (hp : p 2 = (initial r s) 2)
    (j : Fin 6) (R : Tensor n) (theta d c : ℝ) (M : PlaneMatrix n)
    (hg : vecSq (initialG (n := n) s) = 1) (hh : vecSq (initialH (n := n) s) = 1)
    (hgh : vecDot (initialG (n := n) s) (initialH s) = 0)
    (hRg : ∀ i j, vecDot (R i j) (initialG s) = 0)
    (hRh : ∀ i j, vecDot (R i j) (initialH s) = 0)
    (herror : ∀ i j t, T i j t - fitted p i j t =
      R i j t + theta * M i j * (initialH s t - d * initialG s t))
    (hc : c ≠ 0)
    (hprod : factorProduct (selectedFactor (auxiliaryBlock r 0 j) p (auxiliarySlotEquiv r hr 0 j))
      (selectedMode (auxiliaryBlock r 0 j) p (auxiliarySlotEquiv r hr 0 j) 1) =
        fun i j => c * M i j)
    (hY : Function.Injective (designImage
      (selectedMode (auxiliaryBlock r 0 j) p (auxiliarySlotEquiv r hr 0 j) 1)))
    (htheta : 0 < theta) (ha : prepSlope j.val ≠ d) (hM : M ≠ 0) :
    let q := replaceSelected (auxiliaryBlock r 0 j) p (auxiliarySlotEquiv r hr 0 j)
      (scaleFactor (rescaleMultiplier theta d (prepSlope j.val) c)
        (selectedFactor (auxiliaryBlock r 0 j) p (auxiliarySlotEquiv r hr 0 j)))
    ActualStep T (auxiliaryBlock r 0 j) p q ∧
      (∀ i v t, T i v t - fitted q i v t = R i v t+
        (theta * projectionFactor d (prepSlope j.val)) * M i v * (initialH s t - prepSlope j.val
          * initialG s t)) := by
  have he := selected_increment_x_actual T (auxiliaryBlock r 0 j) p
    (auxiliarySlotEquiv r hr 0 j) rfl R (initialG s) (initialH s) theta d (prepSlope j.val) M
    hg hh hgh hRg hRh (auxiliary_third_of_frozen hr s p hp 0 j) herror
    (scaleFactor (rescaleMultiplier theta d (prepSlope j.val) c)
      (selectedFactor (auxiliaryBlock r 0 j) p (auxiliarySlotEquiv r hr 0 j))) hY
    (rescale_product_left theta d (prepSlope j.val) c hc M _ _ hprod) htheta ha hM
  exact ⟨⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1⟩, he.2.2.2.2⟩

theorem auxiliary_rescale_y_actual {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (T : Tensor n) (p : Factors n (width r)) (hp : p 2 = (initial r s) 2)
    (j : Fin 6) (R : Tensor n) (theta d c : ℝ) (M : PlaneMatrix n)
    (hg : vecSq (initialG (n := n) s) = 1) (hh : vecSq (initialH (n := n) s) = 1)
    (hgh : vecDot (initialG (n := n) s) (initialH s) = 0)
    (hRg : ∀ i j, vecDot (R i j) (initialG s) = 0)
    (hRh : ∀ i j, vecDot (R i j) (initialH s) = 0)
    (herror : ∀ i j t, T i j t - fitted p i j t =
      R i j t + theta * M i j * (initialH s t - d * initialG s t))
    (hc : c ≠ 0)
    (hprod : factorProduct
      (selectedMode (auxiliaryBlock r 1 j) p (auxiliarySlotEquiv r hr 1 j) 0)
      (selectedFactor (auxiliaryBlock r 1 j) p (auxiliarySlotEquiv r hr 1 j)) =
        fun i j => c * M i j)
    (hX : Function.Injective (designImage
      (selectedMode (auxiliaryBlock r 1 j) p (auxiliarySlotEquiv r hr 1 j) 0)))
    (htheta : 0 < theta) (ha : prepSlope j.val ≠ d) (hM : M ≠ 0) :
    let q := replaceSelected (auxiliaryBlock r 1 j) p (auxiliarySlotEquiv r hr 1 j)
      (scaleFactor (rescaleMultiplier theta d (prepSlope j.val) c)
        (selectedFactor (auxiliaryBlock r 1 j) p (auxiliarySlotEquiv r hr 1 j)))
    ActualStep T (auxiliaryBlock r 1 j) p q ∧
      (∀ i v t, T i v t - fitted q i v t = R i v t+
        (theta * projectionFactor d (prepSlope j.val)) * M i v * (initialH s t - prepSlope j.val
          * initialG s t)) := by
  have he := selected_increment_y_actual T (auxiliaryBlock r 1 j) p
    (auxiliarySlotEquiv r hr 1 j) rfl R (initialG s) (initialH s) theta d (prepSlope j.val) M
    hg hh hgh hRg hRh (auxiliary_third_of_frozen hr s p hp 1 j) herror
    (scaleFactor (rescaleMultiplier theta d (prepSlope j.val) c)
      (selectedFactor (auxiliaryBlock r 1 j) p (auxiliarySlotEquiv r hr 1 j))) hX
    (rescale_product_right theta d (prepSlope j.val) c hc M _ _ hprod) htheta ha hM
  exact ⟨⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1⟩, he.2.2.2.2⟩

theorem rescaleMultiplier_eq_div (theta d a c : ℝ) (hc : c ≠ 0) :
    rescaleMultiplier theta d a c = (c + projectionCoefficient theta d a) / c := by
  unfold rescaleMultiplier
  field_simp [hc]

theorem rescaleMultiplier_ne_zero (theta d a c : ℝ) (hc : c ≠ 0)
    (hnext : c + projectionCoefficient theta d a ≠ 0) :
    rescaleMultiplier theta d a c ≠ 0 := by
  rw [rescaleMultiplier_eq_div theta d a c hc]
  exact div_ne_zero hnext hc

theorem rescaleMultiplier_pos (theta d a c : ℝ)
    (hsign : (0 < c ∧ 0 < projectionCoefficient theta d a) ∨
      (c < 0 ∧ projectionCoefficient theta d a < 0)) :
    0 < rescaleMultiplier theta d a c := by
  have hp : 0 < projectionCoefficient theta d a / c := by
    rcases hsign with h | h
    · exact div_pos h.2 h.1
    · exact div_pos_of_neg_of_neg h.2 h.1
  unfold rescaleMultiplier
  linarith only [hp]

theorem rescaled_product_coefficient {n r : ℕ} (theta d a c : ℝ) (hc : c ≠ 0)
    (M : PlaneMatrix n) (X Y : Fin n → Fin r → ℝ)
    (hprod : factorProduct X Y = fun i j => c * M i j) :
    factorProduct (scaleFactor (rescaleMultiplier theta d a c) X) Y =
      fun i j => (c + projectionCoefficient theta d a) * M i j := by
  rw [rescale_product_left theta d a c hc M X Y hprod, hprod]
  funext i j
  unfold planeTarget projectionCoefficient
  ring

end Proof
