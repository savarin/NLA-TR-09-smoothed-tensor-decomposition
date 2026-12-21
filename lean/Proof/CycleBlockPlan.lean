/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleAuxiliaryActual
public import Proof.PermutationInverses

/-!
# The exact eleven frozen blocks and their two replacement permutations
-/

@[expose] public section

noncomputable section

namespace Proof

def cycleEntry (star : Bool) (j : Fin 11) : Bool × ℕ :=
  (cycleVisits star)[j.val]?.getD (true, 0)

def cycleMode (star : Bool) (j : Fin 11) : Fin 3 :=
  if (j.val + if star then 0 else 11) % 2 = 0 then 1 else 0

def cycleBlockAt (r pair : ℕ) (star : Bool) (j : Fin 11) : Block (width r) :=
  block r (cycleMode star j)
    (if (cycleEntry star j).1 then
      principalSlots r pair (cycleEntry star j).2 star (cycleMode star j)
    else hSlots r (cycleEntry star j).2)

theorem cycleBlocks_ofFn (r pair : ℕ) (star : Bool) :
    cycleBlocks r pair star = List.ofFn (cycleBlockAt r pair star) := by
  cases star <;> rfl

theorem cycleMode_cases (star : Bool) (j : Fin 11) :
    cycleMode star j = 0 ∨ cycleMode star j = 1 := by
  unfold cycleMode
  split_ifs <;> first | exact Or.inr rfl | exact Or.inl rfl

theorem cycleBlockAt_auxiliary (r pair : ℕ) (star : Bool) (j : Fin 11)
    (hj : (cycleEntry star j).1 = false) :
    cycleBlockAt r pair star j = auxiliaryBlock r (cycleMode star j) (cycleAuxIndex star j) := by
  cases star <;> fin_cases j <;>
    norm_num [cycleBlockAt, cycleEntry, cycleAuxIndex, cycleMode, cycleVisits,
      auxiliaryBlock] at *

def cyclePermutation (r : ℕ) (hr : 2 ≤ r) (pair : Fin (3 * r - 1))
    (star : Bool) (j : Fin 11) : Equiv.Perm (Fin (width r)) :=
  if j.val = 5 then
    if star then Equiv.swap (vSlot r hr) (recordedSlot r hr pair)
    else if r ≤ pair.val then Equiv.swap (uFirstSlot r hr) (recordedSlot r hr pair)
    else Equiv.refl _
  else Equiv.refl _

theorem permuteBlock_refl {k : ℕ} (b : Block k) : permuteBlock (Equiv.refl _) b = b := by
  cases b with
  | mk mode columns =>
      apply congrArg (Block.mk mode)
      ext l
      simp only [Finset.mem_preimage, Equiv.refl_apply]

theorem cycleBlockAt_principal (r : ℕ) (hr : 2 ≤ r) (pair : Fin (3 * r - 1))
    (star : Bool) (j : Fin 11) (hj : (cycleEntry star j).1 = true) :
    cycleBlockAt r pair.val star j =
      permuteBlock (cyclePermutation r hr pair star j).symm
        (if cycleMode star j = 0 then firstXBlock r else firstYBlock r) := by
  cases star <;> fin_cases j <;>
    norm_num [cycleEntry, cycleMode, cycleVisits, cycleBlockAt, cyclePermutation] at *
  all_goals try simp only [permuteBlock_refl]
  all_goals try (simp [principalSlots, firstXBlock, firstYBlock, List.append_assoc]; done)
  · by_cases hp : r ≤ pair.val
    · simpa only [ite_eq_left hp] using (recorded_y_schedule_block r hr pair hp).symm
    · simp [principalSlots, firstYBlock, hp, permuteBlock_refl]
  · exact (recorded_x_schedule_block r hr pair).symm

end Proof
