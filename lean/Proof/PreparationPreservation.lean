/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationComplete

/-!
# Preparation preserves G,U,V and all recorded L slots

Every preparation replacement lies inside the six H intervals. Outside their union the
stored factors agree exactly with the second opening state, including all first-G u couplings.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem auxiliary_not_mem_outside {r : ℕ} (m : Fin 3) (a : Fin 6) (l : Fin (width r))
    (hl : l.val < 2 * r + 1 ∨ 8 * r + 1 ≤ l.val) : l ∉ (auxiliaryBlock r m a).columns := by
  intro hmem
  have hm := (auxiliaryBlock_mem r m a l).mp hmem
  have ha : a.val + 1 ≤ 6 := by omega
  have hp := Nat.mul_le_mul_right r ha
  have hend : 2 * r + 1 + a.val * r + r ≤ 8 * r + 1 := by nlinarith
  omega

theorem auxiliary_replace_outside {n r : ℕ} (hr : 2 ≤ r) (m mode : Fin 3) (a : Fin 6)
    (p : Factors n (width r)) (X : Fin n → Fin r → ℝ) (i : Fin n) (l : Fin (width r))
    (hl : l.val < 2 * r + 1 ∨ 8 * r + 1 ≤ l.val) :
    replaceSelected (auxiliaryBlock r m a) p (auxiliarySlotEquiv r hr m a) X mode i l = p mode i l
      := by
  exact replaceSelected_admissible _ _ _ X mode i l (Or.inr (auxiliary_not_mem_outside m a l hl))

/-- This preservation identity is structural and does not require any rank or genericity
  hypothesis. -/
theorem preparedPairs_outside {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (j : ℕ) (mode : Fin 3) (i : Fin n) (l : Fin (width r))
    (hl : l.val < 2 * r + 1 ∨ 8 * r + 1 ≤ l.val) :
    preparedPairs hr s T h j mode i l = openingSecondState hr s T h mode i l := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simp only [preparedPairs]
      split_ifs with hj
      · unfold preparationYState preparationXState
        rw [auxiliary_replace_outside hr 1 mode ⟨j, hj⟩ _ _ i l hl,
          auxiliary_replace_outside hr 0 mode ⟨j, hj⟩ _ _ i l hl]
        exact ih
      · exact ih

/-- All non-H slots keep their actual second-opening values through the full preparation. -/
theorem preparedAll_outside {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (mode : Fin 3) (i : Fin n) (l : Fin (width r))
    (hl : l.val < 2 * r + 1 ∨ 8 * r + 1 ≤ l.val) :
    preparedAll hr s T h mode i l = openingSecondState hr s T h mode i l := by
  unfold preparedAll preparedExtraTwo preparedExtraOne
  rw [auxiliary_replace_outside hr 0 mode 5 _ _ i l hl,
    auxiliary_replace_outside hr 1 mode 4 _ _ i l hl,
    auxiliary_replace_outside hr 0 mode 2 _ _ i l hl]
  exact preparedPairs_outside hr s T h 6 mode i l hl

/-- In particular preparation starts the principal cycles at their prescribed P,Q factors. -/
theorem preparedAll_principal {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (i : Fin n) (a : Fin r) :
    preparedAll hr s T h 0 i (slotGroupEquiv r hr (.inl a)) = openingP s T i a ∧
    preparedAll hr s T h 1 i (slotGroupEquiv r hr (.inl a)) = h.Q i a := by
  have hl : (slotGroupEquiv r hr (.inl a)).val < 2 * r + 1 := by
    change a.val < 2 * r + 1
    have ha := a.isLt
    omega
  rw [preparedAll_outside hr s T h 0 i _ (Or.inl hl),
    preparedAll_outside hr s T h 1 i _ (Or.inl hl)]
  simp only [openingSecondState, firstYState, firstXState,
    show (0 : Fin 3) ≠ 1 by decide, ite_false, ite_true,
    Equiv.symm_apply_apply, firstXGroups, firstYGroups, and_self]

end Proof
