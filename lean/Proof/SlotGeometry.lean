/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LastSlots

/-!
# The actual full-width slot partition

The frozen 11r slots split into G, U, V, all auxiliary H slots, and the recorded L slots.
This equivalence lets full tensor sums be evaluated group by group without dropping frozen slots.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

abbrev SlotGroup (r : ℕ) :=
  Fin r ⊕ (Fin r ⊕ (Unit ⊕ (Fin (6*r) ⊕ Fin (3*r-1))))

def slotGroupValue (r : ℕ) : SlotGroup r → ℕ
  | .inl l => l.val
  | .inr (.inl l) => r+l.val
  | .inr (.inr (.inl _)) => 2*r
  | .inr (.inr (.inr (.inl l))) => 2*r+1+l.val
  | .inr (.inr (.inr (.inr l))) => 8*r+1+l.val

theorem slotGroupValue_lt (r : ℕ) (hr : 2 ≤ r) (a : SlotGroup r) :
    slotGroupValue r a < width r := by
  have hrne : r ≠ 1 := by omega
  rw [width, ite_eq_right hrne]
  rcases a with a | a
  · simp only [slotGroupValue]
    have ha := a.isLt
    omega
  · rcases a with a | a
    · simp only [slotGroupValue]
      have ha := a.isLt
      omega
    · rcases a with a | a
      · simp only [slotGroupValue]
        omega
      · rcases a with a | a <;> simp only [slotGroupValue] <;> have ha := a.isLt <;> omega

def slotGroupInverse (r : ℕ) (hr : 2 ≤ r) (l : Fin (width r)) : SlotGroup r :=
  if hG : l.val < r then .inl ⟨l.val, hG⟩
  else if hU : l.val < 2*r then .inr (.inl ⟨l.val-r, by omega⟩)
  else if hV : l.val = 2*r then .inr (.inr (.inl ()))
  else if hH : l.val < 8*r+1 then
    .inr (.inr (.inr (.inl ⟨l.val-(2*r+1), by omega⟩)))
  else .inr (.inr (.inr (.inr ⟨l.val-(8*r+1), by
    have hl := l.isLt
    have hrne : r ≠ 1 := by omega
    simp only [width, ite_eq_right hrne] at hl
    omega⟩)))

/-- Every frozen slot occurs exactly once in the five-group partition. -/
def slotGroupEquiv (r : ℕ) (hr : 2 ≤ r) : SlotGroup r ≃ Fin (width r) where
  toFun a := ⟨slotGroupValue r a, slotGroupValue_lt r hr a⟩
  invFun := slotGroupInverse r hr
  left_inv a := by
    rcases a with a | a
    · simp [slotGroupInverse, slotGroupValue, a.isLt]
    · rcases a with a | a
      · have ha := a.isLt
        have hG : ¬(r+a.val < r) := by omega
        have hU : r+a.val < 2*r := by omega
        simp [slotGroupInverse, slotGroupValue, hG, hU]
      · rcases a with a | a
        · cases a
          simp [slotGroupInverse, slotGroupValue]
          omega
        · rcases a with a | a
          · have ha := a.isLt
            have hG : ¬(2*r+1+a.val < r) := by omega
            have hU : ¬(2*r+1+a.val < 2*r) := by omega
            have hV : ¬(2*r+1+a.val = 2*r) := by omega
            have hH : 2*r+1+a.val < 8*r+1 := by omega
            simp [slotGroupInverse, slotGroupValue, hG, hU, hV, hH]
          · have ha := a.isLt
            have hG : ¬(8*r+1+a.val < r) := by omega
            have hU : ¬(8*r+1+a.val < 2*r) := by omega
            have hV : ¬(8*r+1+a.val = 2*r) := by omega
            have hH : ¬(8*r+1+a.val < 8*r+1) := by omega
            simp [slotGroupInverse, slotGroupValue, hG, hU, hV, hH]
  right_inv l := by
    apply Fin.ext
    simp only [slotGroupInverse]
    split_ifs <;> simp only [slotGroupValue] <;> omega

/-- Full slot sums split into the five prescribed groups, including all frozen groups. -/
theorem sum_slot_groups (r : ℕ) (hr : 2 ≤ r) (f : Fin (width r) → ℝ) :
    (∑ l, f l) =
      (∑ a : Fin r, f (slotGroupEquiv r hr (.inl a))) +
      ((∑ a : Fin r, f (slotGroupEquiv r hr (.inr (.inl a))))) +
      f (slotGroupEquiv r hr (.inr (.inr (.inl ())))) +
      (∑ a : Fin (6*r), f (slotGroupEquiv r hr (.inr (.inr (.inr (.inl a)))))) +
      (∑ a : Fin (3*r-1), f (slotGroupEquiv r hr (.inr (.inr (.inr (.inr a)))))) := by
  rw [← (slotGroupEquiv r hr).sum_comp f]
  simp only [SlotGroup, Fintype.sum_sum_type, Fintype.sum_unique]
  ring

/-- The actual initializer has zero fitted tensor, before any selected block is touched. -/
theorem fitted_initial_zero {n : ℕ} (r : ℕ) (s : Signs r) :
    fitted (initial (n := n) r s) = 0 := by
  funext i j t
  simp only [fitted, initial, ite_true, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

/-- The principal second factors are exactly the signed frame columns. -/
theorem initial_G_second {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (i : Fin n) (a : Fin r) :
    initial r s 1 i (slotGroupEquiv r hr (.inl a)) = signedAxis s a.val a.val i := by
  have hrne : r ≠ 1 := by omega
  have hl : (slotGroupEquiv r hr (.inl a)).val = a.val := rfl
  have ha := a.isLt
  have hsmall : a.val < 2*r := by omega
  simp only [initial, show (1 : Fin 3) ≠ 0 by decide, ite_false, hrne, ite_true,
    hl, hsmall, Nat.mod_eq_of_lt ha]

/-- The principal third factors have the one prescribed u coupling. -/
theorem initial_G_third {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (i : Fin n) (a : Fin r) :
    initial r s 2 i (slotGroupEquiv r hr (.inl a)) =
      signedAxis s (r+1) 0 i + (if a.val = 0 then signedAxis s (r+3) 2 i else 0) := by
  have hrne : r ≠ 1 := by omega
  have hl : (slotGroupEquiv r hr (.inl a)).val = a.val := rfl
  simp only [initial, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ite_false, hrne, hl, a.isLt, ite_true]

end Proof
