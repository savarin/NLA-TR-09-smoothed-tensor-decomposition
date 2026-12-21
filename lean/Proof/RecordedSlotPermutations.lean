/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ColumnPermutations
public import Proof.PrincipalXActual

/-!
# The two actual exceptional selected sets

Swapping V with L gives the exceptional X solve. Swapping the first U column with L gives
the exceptional Y solve. In both cases the entire frozen third factor is preserved.
-/

@[expose] public section

noncomputable section

namespace Proof

def vSlot (r : ℕ) (hr : 2 ≤ r) : Fin (width r) :=
  slotGroupEquiv r hr (.inr (.inr (.inl ())))

def recordedSlot (r : ℕ) (hr : 2 ≤ r) (j : Fin (3 * r - 1)) : Fin (width r) :=
  slotGroupEquiv r hr (.inr (.inr (.inr (.inr j))))

def uFirstSlot (r : ℕ) (hr : 2 ≤ r) : Fin (width r) :=
  slotGroupEquiv r hr (.inr (.inl (firstIndex r hr)))

theorem vSlot_val (r : ℕ) (hr : 2 ≤ r) : (vSlot r hr).val = 2 * r := by rfl

theorem recordedSlot_val (r : ℕ) (hr : 2 ≤ r) (j : Fin (3 * r - 1)) :
    (recordedSlot r hr j).val = 8 * r + 1 + j.val := by rfl

theorem uFirstSlot_val (r : ℕ) (hr : 2 ≤ r) : (uFirstSlot r hr).val = r := by
  change r + 0 = r
  omega

theorem permuteFactors_swap_mode {n k : ℕ} (p : Factors n k) (a b : Fin k) (m : Fin 3)
    (hab : ∀ i, p m i a = p m i b) :
    permuteFactors (Equiv.swap a b) p m = p m := by
  classical
  funext i l
  by_cases ha : l = a
  · subst l
    simp only [permuteFactors, Equiv.swap_apply_left]
    exact (hab i).symm
  · by_cases hb : l = b
    · subst l
      simp only [permuteFactors, Equiv.swap_apply_right]
      exact hab i
    · simp only [permuteFactors, Equiv.swap_apply_of_ne_of_ne ha hb]

theorem recorded_x_third {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2) (j : Fin (3 * r - 1)) :
    permuteFactors (Equiv.swap (vSlot r hr) (recordedSlot r hr j)) p 2 = (initial r s) 2 := by
  apply Eq.trans (permuteFactors_swap_mode p _ _ 2 ?_) hp
  intro i
  rw [hp]
  exact (initial_V_third hr s i).trans (initial_L_third hr s i j).symm

theorem recorded_y_third {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2) (j : Fin (3 * r - 1)) :
    permuteFactors (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr j)) p 2 =
      (initial r s) 2 := by
  apply Eq.trans (permuteFactors_swap_mode p _ _ 2 ?_) hp
  intro i
  rw [hp]
  exact (initial_U_third hr s i (firstIndex r hr)).trans (initial_L_third hr s i j).symm

theorem recorded_x_block (r : ℕ) (hr : 2 ≤ r) (j : Fin (3 * r - 1)) :
    permuteBlock (Equiv.swap (vSlot r hr) (recordedSlot r hr j)) (firstXBlock r) =
      block r 0 (gSlots r ++ uSlots r ++ [lSlot r j.val]) := by
  classical
  apply congrArg (Block.mk 0)
  ext l
  simp only [Finset.mem_preimage]
  rw [firstXBlock_mem]
  have htarget : l ∈ (block r 0 (gSlots r ++ uSlots r ++ [lSlot r j.val])).columns ↔
      l.val < 2 * r ∨ l = recordedSlot r hr j := by
    simp only [block, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
      gSlots, uSlots, List.mem_range, List.mem_range'_1, List.mem_cons, List.not_mem_nil,
      or_false, lSlot]
    rw [Fin.ext_iff, recordedSlot_val]
    omega
  refine Iff.trans ?_ htarget.symm
  by_cases hv : l = vSlot r hr
  · subst l
    rw [Equiv.swap_apply_left, recordedSlot_val, vSlot_val]
    have hne : vSlot r hr ≠ recordedSlot r hr j := by
      intro he
      have hh := congrArg Fin.val he
      rw [vSlot_val, recordedSlot_val] at hh
      omega
    simp only [hne, or_false]
    omega
  · by_cases hl : l = recordedSlot r hr j
    · subst l
      rw [Equiv.swap_apply_right, vSlot_val]
      exact iff_of_true (by omega) (Or.inr rfl)
    · rw [Equiv.swap_apply_of_ne_of_ne hv hl]
      have hvv : l.val ≠ 2 * r := by
        intro he
        exact hv (Fin.ext (he.trans (vSlot_val r hr).symm))
      simp only [hl, or_false]
      omega

theorem recorded_y_block (r : ℕ) (hr : 2 ≤ r) (j : Fin (3 * r - 1)) :
    permuteBlock (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr j)) (firstYBlock r) =
      block r 1 (gSlots r ++ (List.range' (r + 1) (r - 1) ++ [lSlot r j.val])) := by
  classical
  apply congrArg (Block.mk 1)
  ext l
  simp only [Finset.mem_preimage]
  rw [firstYBlock_mem]
  have htarget : l ∈ (block r 1
      (gSlots r ++ (List.range' (r + 1) (r - 1) ++ [lSlot r j.val]))).columns ↔
      (l.val < r ∨ (r < l.val ∧ l.val < 2 * r)) ∨ l = recordedSlot r hr j := by
    simp only [block, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
      gSlots, List.mem_range, List.mem_range'_1, List.mem_cons, List.not_mem_nil,
      or_false, lSlot]
    rw [Fin.ext_iff, recordedSlot_val]
    omega
  refine Iff.trans ?_ htarget.symm
  by_cases hu : l = uFirstSlot r hr
  · subst l
    rw [Equiv.swap_apply_left, recordedSlot_val, uFirstSlot_val]
    have hne : uFirstSlot r hr ≠ recordedSlot r hr j := by
      intro he
      have hh := congrArg Fin.val he
      rw [uFirstSlot_val, recordedSlot_val] at hh
      omega
    simp only [hne, or_false]
    omega
  · by_cases hl : l = recordedSlot r hr j
    · subst l
      rw [Equiv.swap_apply_right, uFirstSlot_val]
      exact iff_of_true (by omega) (Or.inr rfl)
    · rw [Equiv.swap_apply_of_ne_of_ne hu hl]
      have huu : l.val ≠ r := by
        intro he
        exact hu (Fin.ext (he.trans (uFirstSlot_val r hr).symm))
      simp only [hl, or_false]
      omega

end Proof
