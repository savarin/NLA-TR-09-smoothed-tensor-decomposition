/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryRescaleActual
public import Proof.PreparationCycleStart
public import Proof.PrincipalYActual

/-!
# The two actual H visits before the first principal solve

The full stored preparation state is advanced through H(-1) in Y and H(alpha(bStar)) in X.
Both updates are forced and strict, retaining every frozen principal and recording slot.
-/

@[expose] public section

noncomputable section

namespace Proof

def firstCycleThetaOne : ℝ := prepFinalTheta * projectionFactor 0 (prepSlope 4)
def firstCycleThetaTwo : ℝ := firstCycleThetaOne * projectionFactor (prepSlope 4) (prepSlope 0)

def firstCycleStateOne {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : Factors n (width r) :=
  let p := preparedAll hr s T h
  replaceSelected (auxiliaryBlock r 1 4) p (auxiliarySlotEquiv r hr 1 4)
    (scaleFactor (rescaleMultiplier prepFinalTheta 0 (prepSlope 4) prepExtraFour)
      (selectedFactor (auxiliaryBlock r 1 4) p (auxiliarySlotEquiv r hr 1 4)))

def firstCycleStateTwo {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : Factors n (width r) :=
  let p := firstCycleStateOne hr s T h
  replaceSelected (auxiliaryBlock r 0 0) p (auxiliarySlotEquiv r hr 0 0)
    (scaleFactor (rescaleMultiplier firstCycleThetaOne (prepSlope 4) (prepSlope 0)
      (prepCoefficient 0))
      (selectedFactor (auxiliaryBlock r 0 0) p (auxiliarySlotEquiv r hr 0 0)))

theorem firstCycleThetaOne_pos : 0 < firstCycleThetaOne := by
  have hp := prepFinalTheta_pos
  norm_num [firstCycleThetaOne, prepSlope, projectionFactor]
  linarith only [hp]

theorem firstCycleThetaTwo_pos : 0 < firstCycleThetaTwo := by
  have ha := alpha_pos_lt bStar bStar_pos bStar_lt_one.le
  have hden : 0 < 1 + (alpha bStar) ^ 2 := by positivity
  have hp : 0 < projectionFactor (prepSlope 4) (prepSlope 0) := by
    change 0 < (1 + (-1) * alpha bStar) / (1 + (alpha bStar) ^ 2)
    exact div_pos (by linarith only [ha.2.2]) hden
  exact mul_pos firstCycleThetaOne_pos hp

theorem OpeningCertificate.h_matrix_ne_zero {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T) : tensorContraction T (initialH s) ≠ 0 := by
  intro hz
  apply injective_design_ne_zero (by omega : 0 < r) _ h.rankH
  rw [hz]
  funext i a
  change (∑ j, initialFrame s j a * (0 : ℝ)) = 0
  simp only [mul_zero, Finset.sum_const_zero]

theorem first_cycle_prelude_actual {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) :
    ActualStep T (auxiliaryBlock r 1 4) (preparedAll hr s T h) (firstCycleStateOne hr s T h) ∧
    ActualStep T (auxiliaryBlock r 0 0) (firstCycleStateOne hr s T h) (firstCycleStateTwo hr s T
      h) ∧
    (firstCycleStateTwo hr s T h) 2 = (initial r s) 2 ∧
    ∀ i j t, T i j t - fitted (firstCycleStateTwo hr s T h) i j t =
      threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
        firstCycleThetaTwo * tensorContraction T (initialH s) i j *
          (initialH s t - prepSlope 0 * initialG s t) := by
  let M := tensorContraction T (initialH s)
  let MF := frameFit M (initialFrame s)
  let R := threeSliceRemainder T (initialG s) (initialH s) (initialU s)
  let p17 := preparedAll hr s T h
  let p18 := firstCycleStateOne hr s T h
  let p19 := firstCycleStateTwo hr s T h
  have hs := preparation_extras_actual hr hn s T h hT
  have hthird17 : p17 2 = (initial r s) 2 := hs.2.2.2.1
  have hg := initialG_unit (by omega : 0 < n) s
  have hh := initialH_unit (by omega : 1 < n) s
  have hgh := initialG_H_orthogonal (by omega : 1 < n) s
  have hRg := threeSliceRemainder_g T (initialG s) (initialH s) (initialU s) hg
    (initialG_U_orthogonal (by omega) s) hgh
  have hRh := threeSliceRemainder_h T (initialG s) (initialH s) (initialU s) hh hgh
    (initialH_U_orthogonal (by omega) s)
  have hM : M ≠ 0 := h.h_matrix_ne_zero hr s T
  have hprod : factorProduct MF h.Q = M := h.rightFactors (initialH s)
  have h17 : ∀ i j t, T i j t - fitted p17 i j t =
      R i j t + prepFinalTheta * M i j * (initialH s t - 0 * initialG s t) := by
    intro i j t
    simpa only [zero_mul, sub_zero] using hs.2.2.2.2 i j t
  have h4 := preparedAll_four_modes hr hn s T h hT
  have hX4 : selectedMode (auxiliaryBlock r 1 4) p17 (auxiliarySlotEquiv r hr 1 4) 0 =
      scaleFactor (prepCoefficient 4) MF := h4.1
  have hY4 : selectedFactor (auxiliaryBlock r 1 4) p17 (auxiliarySlotEquiv r hr 1 4) =
      scaleFactor prepExtraYScale h.Q := h4.2
  have hprod4 : factorProduct
      (selectedMode (auxiliaryBlock r 1 4) p17 (auxiliarySlotEquiv r hr 1 4) 0)
      (selectedFactor (auxiliaryBlock r 1 4) p17 (auxiliarySlotEquiv r hr 1 4)) =
        fun i j => prepExtraFour * M i j := by
    rw [hX4, hY4]
    simp only [factorProduct_scale_left, factorProduct_scale_right, hprod]
    funext i j
    unfold prepExtraYScale
    field_simp [ne_of_lt prepCoefficient_four_neg]
  have h18 := auxiliary_rescale_y_actual hr s T p17 hthird17 4 R prepFinalTheta 0
    prepExtraFour M hg hh hgh hRg hRh h17 (ne_of_lt prepExtraFour_neg) hprod4
    (by rw [hX4]; exact scaleFactor_injective _ _ (ne_of_lt prepCoefficient_four_neg) h.rankH)
    prepFinalTheta_pos (by norm_num [prepSlope]) hM
  have hthird18 : p18 2 = (initial r s) 2 := by
    apply Eq.trans ?_ hthird17
    exact replaceSelected_preserves_third (auxiliaryBlock r 1 4) p17
      (auxiliarySlotEquiv r hr 1 4) _ (by change (1 : Fin 3) ≠ 2; decide)
  have herr18 : ∀ i j t, T i j t - fitted p18 i j t =
      R i j t + firstCycleThetaOne * M i j * (initialH s t - prepSlope 4 * initialG s t) :=
    h18.2
  have h0 := preparedAll_zero_modes hr hn s T h hT
  have h0X : selectedFactor (auxiliaryBlock r 0 0) p18 (auxiliarySlotEquiv r hr 0 0) =
      scaleFactor (prepCoefficient 0) MF := by
    dsimp only [p18, firstCycleStateOne]
    change selectedMode (auxiliaryBlock r 0 0) _ _ 0 = _
    rw [selectedMode_auxiliary_other hr 4 0 (by decide) 1 0 0]
    exact h0.1
  have h0Y : selectedMode (auxiliaryBlock r 0 0) p18 (auxiliarySlotEquiv r hr 0 0) 1 = h.Q := by
    dsimp only [p18, firstCycleStateOne]
    rw [selectedMode_auxiliary_other hr 4 0 (by decide) 1 0 1]
    exact h0.2
  have hprod0 : factorProduct
      (selectedMode (auxiliaryBlock r 0 0) p18 (auxiliarySlotEquiv r hr 0 0) 0)
      (selectedMode (auxiliaryBlock r 0 0) p18 (auxiliarySlotEquiv r hr 0 0) 1) =
        fun i j => prepCoefficient 0 * M i j := by
    change factorProduct
      (selectedFactor (auxiliaryBlock r 0 0) p18 (auxiliarySlotEquiv r hr 0 0))
      (selectedMode (auxiliaryBlock r 0 0) p18 (auxiliarySlotEquiv r hr 0 0) 1) = _
    rw [h0X, h0Y, factorProduct_scale_left, hprod]
  have ha0 : prepSlope (0 : Fin 6).val ≠ prepSlope 4 := by
    have ha := alpha_pos_lt bStar bStar_pos bStar_lt_one.le
    change alpha bStar ≠ -1
    linarith only [ha.1]
  have h19 := auxiliary_rescale_x_actual hr s T p18 hthird18 0 R firstCycleThetaOne
    (prepSlope 4) (prepCoefficient 0) M hg hh hgh hRg hRh herr18
    (prepCoefficient_ne_zero 0) hprod0 (by rw [h0Y]; exact h.rankQ hr s T)
    firstCycleThetaOne_pos ha0 hM
  refine ⟨h18.1, h19.1, ?_, ?_⟩
  · exact (replaceSelected_preserves_third (auxiliaryBlock r 0 0) p18
      (auxiliarySlotEquiv r hr 0 0) _ (by change (0 : Fin 3) ≠ 2; decide)).trans hthird18
  · exact h19.2

end Proof
