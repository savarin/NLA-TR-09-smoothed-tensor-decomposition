/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreFinalGeometry

/-!
# Appending the exact final block completes the frozen schedule
-/

@[expose] public section

namespace Proof

theorem schedule_dropLast_append_final (r : ℕ) (hr : 2 ≤ r) :
    (schedule r).dropLast ++ [finalBlock r] = schedule r := by
  rw [schedule_pre_final r hr, schedule_eq_preparation_append r hr]
  simp only [cyclePairBlocks, finalBlock, List.append_assoc]

end Proof
