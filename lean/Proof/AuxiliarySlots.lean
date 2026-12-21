/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SelectedMinimizer

/-!
# The actual auxiliary-group slot blocks

Each H group has exactly r selected columns. The equivalence gives their real stored indices,
and the frozen initializer's third factors agree with the group's prescribed plane direction.
-/

@[expose] public section

noncomputable section

namespace Proof

def auxiliaryBlock (r : ℕ) (m : Fin 3) (a : Fin 6) : Block (width r) :=
  block r m (hSlots r a.val)

theorem auxiliaryBlock_mem (r : ℕ) (m : Fin 3) (a : Fin 6) (l : Fin (width r)) :
    l ∈ (auxiliaryBlock r m a).columns ↔
      2 * r + 1 + a.val * r ≤ l.val ∧ l.val < 2 * r + 1 + a.val * r + r := by
  simp only [auxiliaryBlock, block, Finset.mem_filter, Finset.mem_univ, true_and,
    hSlots, List.mem_range'_1]

/-- The actual H_a columns are indexed by precisely the r group columns. -/
def auxiliarySlotEquiv (r : ℕ) (hr : 2 ≤ r) (m : Fin 3) (a : Fin 6) :
    Fin r ≃ {l : Fin (width r) // l ∈ (auxiliaryBlock r m a).columns} where
  toFun j := ⟨⟨2 * r + 1 + a.val * r + j.val, by
    have hrne : r ≠ 1 := by omega
    rw [width, ite_eq_right hrne]
    have hj := j.isLt
    have ha : a.val + 1 ≤ 6 := by omega
    have hp := Nat.mul_le_mul_right r ha
    nlinarith⟩, (auxiliaryBlock_mem r m a _).mpr (by
      change 2 * r + 1 + a.val * r ≤ 2 * r + 1 + a.val * r + j.val ∧
        2 * r + 1 + a.val * r + j.val < 2 * r + 1 + a.val * r + r
      have hj := j.isLt
      omega)⟩
  invFun l := ⟨l.val.val - (2 * r + 1 + a.val * r), by
    have hm := (auxiliaryBlock_mem r m a l.val).mp l.property
    omega⟩
  left_inv j := by
    apply Fin.ext
    dsimp
    omega
  right_inv l := by
    apply Subtype.ext
    apply Fin.ext
    have hm := (auxiliaryBlock_mem r m a l.val).mp l.property
    dsimp
    omega

theorem auxiliaryBlock_card (r : ℕ) (hr : 2 ≤ r) (m : Fin 3) (a : Fin 6) :
    (auxiliaryBlock r m a).columns.card = r := by
  have he := Fintype.card_congr (auxiliarySlotEquiv r hr m a)
  simpa only [Fintype.card_fin, Fintype.card_coe] using he.symm

/-- The initializer's selected H third factors are exactly g+prepSlope(a)h. -/
theorem auxiliary_initial_third {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (m : Fin 3) (a : Fin 6) (j : Fin r) (t : Fin n) :
    initial r s 2 t (auxiliarySlotEquiv r hr m a j).val =
      initialG s t + prepSlope a.val * signedAxis s (r + 2) 1 t := by
  have hrne : r ≠ 1 := by omega
  have hj := j.isLt
  have ha : a.val + 1 ≤ 6 := by omega
  have hp := Nat.mul_le_mul_right r ha
  have hl : (auxiliarySlotEquiv r hr m a j).val.val = 2 * r + 1 + a.val * r + j.val := rfl
  have hG : ¬(2 * r + 1 + a.val * r + j.val < r) := by omega
  have hU : ¬(2 * r + 1 + a.val * r + j.val < 2 * r + 1) := by omega
  have hH : 2 * r + 1 + a.val * r + j.val < 8 * r + 1 := by nlinarith
  have hs : 2 * r + 1 + a.val * r + j.val - (2 * r + 1) = a.val * r + j.val := by omega
  have hd : (a.val * r + j.val) / r = a.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < r),
      Nat.div_eq_of_lt hj, zero_add]
  simp only [initial, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ite_false, hrne, hl, hG, hU, hH, ite_true,
    hs, hd, initialG]

end Proof
