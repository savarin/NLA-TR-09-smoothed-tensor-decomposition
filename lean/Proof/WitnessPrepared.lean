/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessSetup
public import Proof.PreparedRecordedSlots

/-!
# The corrected witness's changing bases start at xi=zeta=1 after preparation
-/

@[expose] public section

noncomputable section

namespace Proof

structure WitnessBasisForms {n r : ℕ} (hr : 2 ≤ r)
    (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (xi zeta : ℝ)
    (p : Factors n (width r)) : Prop where
  first : uFactor hr p 0 = scaleOneColumn A (firstIndex r hr) xi
  second : uFactor hr p 1 = witnessYFactor B f (firstIndex r hr) zeta
  extra : vFactor hr p 1 = f

theorem preparedAll_u_modes {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) :
    uFactor hr (preparedAll hr s T h) 0 = openingR hr s T ∧
    uFactor hr (preparedAll hr s T h) 1 = factorAdjust h.Q (initialExtra s) h.c := by
  have hl : ∀ a : Fin r, (slotGroupEquiv r hr (.inr (.inl a))).val < 2 * r + 1 := by
    intro a
    change r + a.val < 2 * r + 1
    have ha := a.isLt
    omega
  constructor
  · funext i a
    change preparedAll hr s T h 0 i _ = _
    rw [preparedAll_outside hr s T h 0 i _ (Or.inl (hl a))]
    simp only [openingSecondState, firstYState, firstXState,
      show (0 : Fin 3) ≠ 1 by decide, ite_false, ite_true,
      Equiv.symm_apply_apply, firstXGroups]
  · funext i a
    change preparedAll hr s T h 1 i _ = _
    rw [preparedAll_outside hr s T h 1 i _ (Or.inl (hl a))]
    simp only [openingSecondState, firstYState, ite_true,
      Equiv.symm_apply_apply, firstYGroups]

theorem preparedAll_v_second {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) :
    vFactor hr (preparedAll hr s T h) 1 = initialExtra s := by
  funext i
  change preparedAll hr s T h 1 i (vSlot r hr) = _
  rw [preparedAll_outside hr s T h 1 i _ (Or.inl (by
    rw [vSlot_val]
    omega))]
  simp only [openingSecondState, firstYState, ite_true, vSlot,
    Equiv.symm_apply_apply, firstYGroups]
  exact initial_V_second hr s i

theorem WitnessSetup.prepared_bases {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) :
    WitnessBasisForms hr (fun i a => witnessA n r i a)
      (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) (initialExtra s) 1 1
      (preparedAll hr s (inputTensor v.context.w) v.opening) := by
  have hu := preparedAll_u_modes hr s (inputTensor v.context.w) v.opening
  refine ⟨?_, ?_, preparedAll_v_second hr s (inputTensor v.context.w) v.opening⟩
  · have hR : openingR hr s (inputTensor v.context.w) =
        (fun i a => witnessA n r i a) := witnessPoint_R hr hn s v.delta
    rw [hu.1, hR]
    funext i a
    simp only [scaleOneColumn, one_mul, ite_self]
  · rw [hu.2, v.right, v.coordinate]
    exact witness_firstY_U _ _ _

end Proof
