/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationPreservation

/-!
# Stored auxiliary factors at the cycle start
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem preparedAll_zero_modes {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) :
    selectedMode (auxiliaryBlock r 0 0) (preparedAll hr s T h) (auxiliarySlotEquiv r hr 0 0) 0 =
      scaleFactor (prepCoefficient 0) (frameFit (tensorContraction T (initialH s)) (initialFrame
        s)) ∧
    selectedMode (auxiliaryBlock r 0 0) (preparedAll hr s T h) (auxiliarySlotEquiv r hr 0 0) 1 =
      h.Q := by
  have hi := preparedPairs_invariant hr hn s T h hT 6 le_rfl
  have he := hi.visited (0 : Fin 6) (by decide)
  constructor
  · unfold preparedAll preparedExtraTwo preparedExtraOne
    rw [selectedMode_auxiliary_other hr 5 0 (by decide) 0 0 0,
      selectedMode_auxiliary_other hr 4 0 (by decide) 1 0 0,
      selectedMode_auxiliary_other hr 2 0 (by decide) 0 0 0]
    exact he.1.trans (prepXTarget_scale s T 0)
  · unfold preparedAll preparedExtraTwo preparedExtraOne
    rw [selectedMode_auxiliary_other hr 5 0 (by decide) 0 0 1,
      selectedMode_auxiliary_other hr 4 0 (by decide) 1 0 1,
      selectedMode_auxiliary_other hr 2 0 (by decide) 0 0 1]
    exact he.2

theorem preparedAll_four_modes {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) :
    selectedMode (auxiliaryBlock r 0 4) (preparedAll hr s T h) (auxiliarySlotEquiv r hr 0 4) 0 =
      scaleFactor (prepCoefficient 4) (frameFit (tensorContraction T (initialH s)) (initialFrame
        s)) ∧
    selectedMode (auxiliaryBlock r 0 4) (preparedAll hr s T h) (auxiliarySlotEquiv r hr 0 4) 1 =
      scaleFactor prepExtraYScale h.Q := by
  have hi := preparedPairs_invariant hr hn s T h hT 6 le_rfl
  have he := hi.visited (4 : Fin 6) (by decide)
  constructor
  · unfold preparedAll preparedExtraTwo
    rw [selectedMode_auxiliary_other hr 5 4 (by decide) 0 0 0]
    change selectedMode (auxiliaryBlock r 1 4)
      (replaceSelected (auxiliaryBlock r 1 4) (preparedExtraOne hr s T h)
        (auxiliarySlotEquiv r hr 1 4) (scaleFactor prepExtraYScale h.Q))
        (auxiliarySlotEquiv r hr 1 4) 0 = _
    rw [selectedMode_replace_other _ _ _ _ 0 (by change (0:Fin 3) ≠ 1; decide)]
    unfold preparedExtraOne
    rw [auxiliary_selectedMode_eq hr 4 1 0 0,
      selectedMode_auxiliary_other hr 2 4 (by decide) 0 0 0]
    exact he.1.trans (prepXTarget_scale s T 4)
  · unfold preparedAll preparedExtraTwo
    rw [selectedMode_auxiliary_other hr 5 4 (by decide) 0 0 1]
    change selectedFactor (auxiliaryBlock r 1 4)
      (replaceSelected (auxiliaryBlock r 1 4) (preparedExtraOne hr s T h)
        (auxiliarySlotEquiv r hr 1 4) (scaleFactor prepExtraYScale h.Q))
        (auxiliarySlotEquiv r hr 1 4) = _
    exact selectedFactor_replace _ _ _ _

end Proof
