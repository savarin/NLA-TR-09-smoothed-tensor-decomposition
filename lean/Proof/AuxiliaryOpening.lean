/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ThreeSliceRemainder

/-!
# All auxiliary groups remain untouched in the opening two solves

The selected H slots lie outside both opening blocks. This derives their stored initializer
values from admissibility, rather than replacing frozen factors by desired proof values.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem auxiliary_initial_second {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (m : Fin 3) (a : Fin 6) (j : Fin r) (i : Fin n) :
    initial r s 1 i (auxiliarySlotEquiv r hr m a j).val = initialFrame s i j := by
  have hrne : r ≠ 1 := by omega
  have hj := j.isLt
  have ha : a.val + 1 ≤ 6 := by omega
  have hp := Nat.mul_le_mul_right r ha
  have hl : (auxiliarySlotEquiv r hr m a j).val.val = 2 * r + 1 + a.val * r + j.val := rfl
  have hG : ¬(2 * r + 1 + a.val * r + j.val < 2 * r) := by omega
  have hV : ¬(2 * r + 1 + a.val * r + j.val = 2 * r) := by omega
  have hH : 2 * r + 1 + a.val * r + j.val < 8 * r + 1 := by nlinarith
  have hs : 2 * r + 1 + a.val * r + j.val - (2 * r + 1) = a.val * r + j.val := by omega
  have hd : (a.val * r + j.val)%r = j.val := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hj]
  simp only [initial, show (1 : Fin 3) ≠ 0 by decide, ite_false, hrne, ite_true,
    hl, hG, hV, hH, hs, hd, initialFrame]

/-- Both opening updates freeze every scalar entry of every auxiliary group. -/
theorem firstY_auxiliary_untouched {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (P R Y U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (m mode : Fin 3) (a : Fin 6) (j : Fin r) (i : Fin n) :
    firstYState hr s P R v Y U mode i (auxiliarySlotEquiv r hr m a j).val =
      initial r s mode i (auxiliarySlotEquiv r hr m a j).val := by
  have hx := firstXState_admissible hr s P R v
  have hy := firstYState_admissible hr s P R Y U v
  have hl : (auxiliarySlotEquiv r hr m a j).val.val = 2 * r + 1 + a.val * r + j.val := rfl
  have hnotX : (auxiliarySlotEquiv r hr m a j).val ∉ (firstXBlock r).columns := by
    intro h
    have hh := (firstXBlock_mem r _).mp h
    rw [hl] at hh
    omega
  have hnotY : (auxiliarySlotEquiv r hr m a j).val ∉ (firstYBlock r).columns := by
    intro h
    have hh := (firstYBlock_mem r _).mp h
    rw [hl] at hh
    omega
  rw [hy mode i _ (Or.inr hnotY), hx mode i _ (Or.inr hnotX)]

/-- The first auxiliary group starts with zero X coordinates in the actual second state. -/
theorem firstY_auxiliary_X_zero {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (P R Y U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (a : Fin 6) :
    selectedFactor (auxiliaryBlock r 0 a) (firstYState hr s P R v Y U)
      (auxiliarySlotEquiv r hr 0 a) = 0 := by
  funext i j
  change firstYState hr s P R v Y U 0 i (auxiliarySlotEquiv r hr 0 a j).val = 0
  rw [firstY_auxiliary_untouched]
  simp only [initial, ite_true]

theorem firstY_auxiliary_Y_frame {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (P R Y U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (a : Fin 6) :
    selectedMode (auxiliaryBlock r 0 a) (firstYState hr s P R v Y U)
      (auxiliarySlotEquiv r hr 0 a) 1 = initialFrame s := by
  funext i j
  change firstYState hr s P R v Y U 1 i (auxiliarySlotEquiv r hr 0 a j).val = _
  rw [firstY_auxiliary_untouched, auxiliary_initial_second]

end Proof
