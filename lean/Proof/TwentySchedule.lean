/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.TwentyStepGeneric

/-!
# The first twenty entries of the frozen schedule
-/

@[expose] public section

noncomputable section

namespace Proof

def preparationBlocks (r : ℕ) : List (Block (width r)) :=
  [firstXBlock r, firstYBlock r] ++
    (List.finRange 6).flatMap (fun a => [auxiliaryBlock r 0 a, auxiliaryBlock r 1 a]) ++
      [auxiliaryBlock r 0 2, auxiliaryBlock r 1 4, auxiliaryBlock r 0 5]

theorem preparationBlocks_length (r : ℕ) : (preparationBlocks r).length = 17 := by rfl

theorem schedule_eq_preparation_append (r : ℕ) (hr : 2 ≤ r) :
    schedule r = preparationBlocks r ++
      ((List.range (3 * r - 1)).flatMap (fun j => cycleBlocks r j true ++ cycleBlocks r j false) ++
        [block r 2 ((List.range (3 * r - 1)).map (lSlot r))]) := by
  have hne : r ≠ 1 := by omega
  simp only [schedule, ite_eq_right hne]
  rfl

theorem schedule_twenty_prefix (r : ℕ) (hr : 2 ≤ r) :
    (schedule r).take 20 = preparationBlocks r ++
      [auxiliaryBlock r 1 4, auxiliaryBlock r 0 0, firstYBlock r] := by
  rw [schedule_eq_preparation_append r hr]
  have hc : 3 * r - 1 = (3 * r - 2) + 1 := by omega
  rw [hc, List.range_succ_eq_map]
  simp only [List.flatMap_cons, List.append_assoc]
  rw [List.take_append]
  have hprep : (preparationBlocks r).take 20 = preparationBlocks r :=
    List.take_of_length_le (by rw [preparationBlocks_length]; omega)
  rw [hprep, preparationBlocks_length]
  change preparationBlocks r ++ _ = _
  change preparationBlocks r ++ List.take 3 (cycleBlocks r 0 true ++ _) = _
  rw [List.take_append_of_le_length (by rw [cycleBlocks_length]; omega :
    3 ≤ (cycleBlocks r 0 true).length), first_cycle_three_blocks]

end Proof
