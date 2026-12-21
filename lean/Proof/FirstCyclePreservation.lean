/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstCyclePrelude

/-!
# Principal and recording slots before the first G visit
-/

@[expose] public section

noncomputable section

namespace Proof

theorem firstCycleStateTwo_outside {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (mode : Fin 3) (i : Fin n) (l : Fin (width r))
    (hl : l.val < 2 * r + 1 ∨ 8 * r + 1 ≤ l.val) :
    firstCycleStateTwo hr s T h mode i l = openingSecondState hr s T h mode i l := by
  unfold firstCycleStateTwo firstCycleStateOne
  rw [auxiliary_replace_outside hr 0 mode 0 _ _ i l hl,
    auxiliary_replace_outside hr 1 mode 4 _ _ i l hl]
  exact preparedAll_outside hr s T h mode i l hl

theorem firstCycleStateTwo_g {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) :
    gFactor hr (firstCycleStateTwo hr s T h) 0 = openingP s T ∧
    gFactor hr (firstCycleStateTwo hr s T h) 1 = h.Q := by
  have hl : ∀ a : Fin r, (slotGroupEquiv r hr (.inl a)).val < 2 * r + 1 := by
    intro a
    change a.val < 2 * r + 1
    have ha := a.isLt
    omega
  constructor
  · funext i a
    change firstCycleStateTwo hr s T h 0 i _ = _
    rw [firstCycleStateTwo_outside hr s T h 0 i _ (Or.inl (hl a))]
    simp only [openingSecondState, firstYState, firstXState,
      show (0 : Fin 3) ≠ 1 by decide, ite_false, ite_true,
      Equiv.symm_apply_apply, firstXGroups]
  · funext i a
    change firstCycleStateTwo hr s T h 1 i _ = _
    rw [firstCycleStateTwo_outside hr s T h 1 i _ (Or.inl (hl a))]
    simp only [openingSecondState, firstYState, ite_true, Equiv.symm_apply_apply, firstYGroups]

theorem firstCycleStateTwo_u {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) :
    uFactor hr (firstCycleStateTwo hr s T h) 0 = openingR hr s T := by
  funext i a
  have hl : (slotGroupEquiv r hr (.inr (.inl a))).val < 2 * r + 1 := by
    change r + a.val < 2 * r + 1
    have ha := a.isLt
    omega
  change firstCycleStateTwo hr s T h 0 i _ = _
  rw [firstCycleStateTwo_outside hr s T h 0 i _ (Or.inl hl)]
  simp only [openingSecondState, firstYState, firstXState,
    show (0 : Fin 3) ≠ 1 by decide, ite_false, ite_true,
    Equiv.symm_apply_apply, firstXGroups]

end Proof
