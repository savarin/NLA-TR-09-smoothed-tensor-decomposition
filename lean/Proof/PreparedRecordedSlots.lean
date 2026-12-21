/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalSupportOpening

/-!
# Every recorded slot is still fresh at the end of preparation
-/

@[expose] public section

noncomputable section

namespace Proof

theorem preparedAll_recorded_modes {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (j : Fin (3 * r - 1)) :
    (fun i => preparedAll hr s T h 0 i (recordedSlot r hr j)) = 0 ∧
      (fun i => preparedAll hr s T h 1 i (recordedSlot r hr j)) = initialExtra s := by
  constructor
  · funext i
    rw [preparedAll_outside hr s T h 0 i _ (recordedSlot_outside hr j)]
    simp only [openingSecondState, firstYState, show (0 : Fin 3) ≠ 1 by decide,
      ite_false, firstXState, ite_true, recordedSlot, Equiv.symm_apply_apply,
      firstXGroups, Pi.zero_apply]
  · funext i
    rw [preparedAll_outside hr s T h 1 i _ (recordedSlot_outside hr j)]
    simp only [openingSecondState, firstYState, ite_true, recordedSlot,
      Equiv.symm_apply_apply, firstYGroups]
    exact initial_L_second hr s i j

end Proof
