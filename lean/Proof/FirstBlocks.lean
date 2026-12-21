/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SlotInitialization

/-!
# The first two actual selected-column blocks

Supporting the higher-rank trajectory in Section 2.
-/

@[expose] public section

noncomputable section

namespace Proof

def firstXBlock (r : ℕ) : Block (width r) :=
  block r 0 (gSlots r ++ uSlots r ++ [2 * r])

def firstYBlock (r : ℕ) : Block (width r) :=
  block r 1 (gSlots r ++ uSlots r)

theorem firstXBlock_mem (r : ℕ) (l : Fin (width r)) :
    l ∈ (firstXBlock r).columns ↔ l.val ≤ 2 * r := by
  simp only [firstXBlock, block, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_append, gSlots, uSlots, List.mem_range, List.mem_range'_1,
    List.mem_singleton]
  omega

theorem firstYBlock_mem (r : ℕ) (l : Fin (width r)) :
    l ∈ (firstYBlock r).columns ↔ l.val < 2 * r := by
  simp only [firstYBlock, block, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_append, gSlots, uSlots, List.mem_range, List.mem_range'_1]
  omega

theorem schedule_first_block (r : ℕ) (hr : 2 ≤ r) :
    (schedule r).head? = some (firstXBlock r) := by
  have hrne : r ≠ 1 := by omega
  simp [schedule, hrne, firstXBlock]

theorem schedule_second_block (r : ℕ) (hr : 2 ≤ r) :
    (schedule r).tail.head? = some (firstYBlock r) := by
  have hrne : r ≠ 1 := by omega
  simp [schedule, hrne, firstYBlock]

end Proof
