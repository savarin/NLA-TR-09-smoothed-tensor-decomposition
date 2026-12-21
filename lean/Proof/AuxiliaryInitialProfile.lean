/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryProfile

/-!
# The complete preparation establishes the auxiliary profile
-/

@[expose] public section

noncomputable section

namespace Proof

theorem prepCoefficient_sign (a : Fin 6) (ha : a.val < 5) :
    0 < prepCoefficient a.val * prepSlope a.val := by
  have hd : 0 < (prepSlope a.val - prepPrevious a.val) * prepSlope a.val := by
    fin_cases a <;> norm_num [prepSlope, prepPrevious, alpha, kappa4_formula,
      bStar_value] at *
  have he := div_pos (mul_pos (prepTheta_pos a.val (by have hh := a.isLt; omega)) hd)
    (by positivity : 0 < 1 + (prepSlope a.val) ^ 2)
  simpa only [prepCoefficient, div_mul_eq_mul_div, mul_assoc] using he

theorem preparedPairs_profile {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) :
    AuxiliaryProfile hr s T h (preparedPairs hr s T h 6) := by
  have hi := preparedPairs_invariant hr hn s T h hT 6 le_rfl
  refine ⟨hi.third, ?_⟩
  intro a
  have he := hi.visited a a.isLt
  refine ⟨prepCoefficient a.val, 1, prepCoefficient_ne_zero a, zero_lt_one,
    prepCoefficient_sign a, he.1.trans (prepXTarget_scale s T a), ?_⟩
  rw [scaleFactor_one]
  exact he.2

/-- In particular every H group has both factor ranks when the repeated cycles start. -/
theorem preparedAll_profile {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) :
    AuxiliaryProfile hr s T h (preparedAll hr s T h) := by
  let MF := frameFit (tensorContraction T (initialH s)) (initialFrame s)
  let p6 := preparedPairs hr s T h 6
  let p7 := preparedExtraOne hr s T h
  let p8 := preparedExtraTwo hr s T h
  have hi := preparedPairs_invariant hr hn s T h hT 6 le_rfl
  have h6 : AuxiliaryProfile hr s T h p6 := preparedPairs_profile hr hn s T h hT
  have hX2 : selectedFactor (auxiliaryBlock r 0 2) p6 (auxiliarySlotEquiv r hr 0 2) =
      scaleFactor (prepCoefficient 2) MF :=
    (hi.visited 2 (by decide)).1.trans (prepXTarget_scale s T 2)
  have h7 : AuxiliaryProfile hr s T h p7 := h6.install_x hr s T h p6 2
    (prepCoefficient 2) prepExtraTwo (ne_of_gt prepCoefficient_two_pos) hX2
    (div_pos prepExtraTwo_pos prepCoefficient_two_pos)
  have hY4 : selectedFactor (auxiliaryBlock r 1 4) p7 (auxiliarySlotEquiv r hr 1 4) =
      scaleFactor 1 h.Q := by
    change selectedMode (auxiliaryBlock r 0 4) p7 (auxiliarySlotEquiv r hr 0 4) 1 = _
    dsimp only [p7, preparedExtraOne]
    rw [selectedMode_auxiliary_other hr 2 4 (by decide) 0 0 1]
    rw [scaleFactor_one]
    exact (hi.visited 4 (by decide)).2
  have h8 : AuxiliaryProfile hr s T h p8 := h7.install_y hr s T h p7 4 1
    prepExtraYScale one_ne_zero hY4 (by
      rw [div_one]
      exact div_pos_of_neg_of_neg prepExtraFour_neg prepCoefficient_four_neg)
  have hX5 : selectedFactor (auxiliaryBlock r 0 5) p8 (auxiliarySlotEquiv r hr 0 5) =
      scaleFactor (prepCoefficient 5) MF := by
    change selectedMode (auxiliaryBlock r 0 5) p8 (auxiliarySlotEquiv r hr 0 5) 0 = _
    dsimp only [p8, preparedExtraTwo, p7, preparedExtraOne]
    rw [selectedMode_auxiliary_other hr 4 5 (by decide) 1 0 0,
      selectedMode_auxiliary_other hr 2 5 (by decide) 0 0 0]
    exact (hi.visited 5 (by decide)).1.trans (prepXTarget_scale s T 5)
  exact h8.install_x hr s T h p8 5 (prepCoefficient 5) prepExtraFive
    (ne_of_gt prepCoefficient_five_pos) hX5 (div_pos prepExtraFive_pos prepCoefficient_five_pos)

end Proof
