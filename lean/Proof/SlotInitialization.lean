/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SlotGeometry

/-!
# The frozen initializer in all five slot groups

Supporting the higher-rank trajectory in Section 2.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem initial_U_second {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (i : Fin n) (a : Fin r) :
    initial r s 1 i (slotGroupEquiv r hr (.inr (.inl a))) = signedAxis s a.val a.val i := by
  have hrne : r ≠ 1 := by omega
  have ha := a.isLt
  have hl : (slotGroupEquiv r hr (.inr (.inl a))).val = r + a.val := rfl
  have hsmall : r + a.val < 2 * r := by omega
  simp [initial, hrne, hl, hsmall, Nat.mod_eq_of_lt ha]

theorem initial_U_third {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (i : Fin n) (a : Fin r) :
    initial r s 2 i (slotGroupEquiv r hr (.inr (.inl a))) = signedAxis s (r + 3) 2 i := by
  have hrne : r ≠ 1 := by omega
  have ha := a.isLt
  have hl : (slotGroupEquiv r hr (.inr (.inl a))).val = r + a.val := rfl
  have hG : ¬(r + a.val < r) := by omega
  have hU : r + a.val < 2 * r + 1 := by omega
  simp [initial, hrne, hl, hG, hU]

theorem initial_V_second {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (i : Fin n) :
    initial r s 1 i (slotGroupEquiv r hr (.inr (.inr (.inl ())))) = signedAxis s r r i := by
  have hrne : r ≠ 1 := by omega
  have hl : (slotGroupEquiv r hr (.inr (.inr (.inl ())))).val = 2 * r := rfl
  simp [initial, hrne, hl]

theorem initial_V_third {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (i : Fin n) :
    initial r s 2 i (slotGroupEquiv r hr (.inr (.inr (.inl ())))) = signedAxis s (r + 3) 2 i := by
  have hrne : r ≠ 1 := by omega
  have hl : (slotGroupEquiv r hr (.inr (.inr (.inl ())))).val = 2 * r := rfl
  have hG : ¬(2 * r < r) := by omega
  simp [initial, hrne, hl, hG]

theorem initial_H_second {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (i : Fin n) (a : Fin (6 * r)) :
    initial r s 1 i (slotGroupEquiv r hr (.inr (.inr (.inr (.inl a))))) =
      signedAxis s (a.val % r) (a.val % r) i := by
  have hrne : r ≠ 1 := by omega
  have ha := a.isLt
  have hl : (slotGroupEquiv r hr (.inr (.inr (.inr (.inl a))))).val = 2 * r + 1 + a.val := rfl
  have hG : ¬(2 * r + 1 + a.val < 2 * r) := by omega
  have hV : ¬(2 * r + 1 + a.val = 2 * r) := by omega
  have hH : 2 * r + 1 + a.val < 8 * r + 1 := by omega
  simp [initial, hrne, hl, hG, hV, hH]

theorem initial_H_third {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (i : Fin n) (a : Fin (6 * r)) :
    initial r s 2 i (slotGroupEquiv r hr (.inr (.inr (.inr (.inl a))))) =
      signedAxis s (r + 1) 0 i + prepSlope (a.val / r) * signedAxis s (r + 2) 1 i := by
  have hrne : r ≠ 1 := by omega
  have ha := a.isLt
  have hl : (slotGroupEquiv r hr (.inr (.inr (.inr (.inl a))))).val = 2 * r + 1 + a.val := rfl
  have hG : ¬(2 * r + 1 + a.val < r) := by omega
  have hU : ¬(2 * r + 1 + a.val < 2 * r + 1) := by omega
  have hH : 2 * r + 1 + a.val < 8 * r + 1 := by omega
  simp [initial, hrne, hl, hG, hU, hH]

theorem initial_L_second {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (i : Fin n) (a : Fin (3 * r - 1)) :
    initial r s 1 i (slotGroupEquiv r hr (.inr (.inr (.inr (.inr a))))) = signedAxis s r r i := by
  have hrne : r ≠ 1 := by omega
  have hl : (slotGroupEquiv r hr (.inr (.inr (.inr (.inr a))))).val = 8 * r + 1 + a.val := rfl
  have hG : ¬(8 * r + 1 + a.val < 2 * r) := by omega
  have hV : ¬(8 * r + 1 + a.val = 2 * r) := by omega
  have hH : ¬(8 * r + 1 + a.val < 8 * r + 1) := by omega
  simp [initial, hrne, hl, hG, hV, hH]

theorem initial_L_third {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (i : Fin n) (a : Fin (3 * r - 1)) :
    initial r s 2 i (slotGroupEquiv r hr (.inr (.inr (.inr (.inr a))))) =
      signedAxis s (r + 3) 2 i := by
  have hrne : r ≠ 1 := by omega
  have hl : (slotGroupEquiv r hr (.inr (.inr (.inr (.inr a))))).val = 8 * r + 1 + a.val := rfl
  have hG : ¬(8 * r + 1 + a.val < r) := by omega
  have hU : ¬(8 * r + 1 + a.val < 2 * r + 1) := by omega
  have hH : ¬(8 * r + 1 + a.val < 8 * r + 1) := by omega
  simp [initial, hrne, hl, hG, hU, hH]

end Proof
