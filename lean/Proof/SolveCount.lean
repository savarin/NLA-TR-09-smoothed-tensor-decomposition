/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Tactic

/-!
# Solve count

Section 7: exact lengths of the explicit Section 1 schedule, including the rank-one case.
-/

@[expose] public section

namespace Proof

@[simp] theorem cycleVisits_length (star : Bool) : (cycleVisits star).length = 11 := by
  simp [cycleVisits]

@[simp] theorem cycleBlocks_length (r j : ℕ) (star : Bool) :
    (cycleBlocks r j star).length = 11 := by
  simp [cycleBlocks]

/-- The schedule has exactly three or 66r-4 blocks, with no asymptotic interpretation. -/
theorem schedule_length (r : ℕ) (hr : 1 ≤ r) : (schedule r).length = solveCount r := by
  by_cases h : r = 1
  · subst r; simp [schedule, solveCount]
  · simp [schedule, solveCount, h, List.length_flatMap, List.sum_replicate]
    omega

/-- Both declared widths lie below the same linear bound. -/
theorem width_le (r : ℕ) (_hr : 1 ≤ r) : width r ≤ 11 * r := by
  unfold width
  split_ifs with h
  · omega
  · rfl

/-- A uniform linear bound also includes the rank-one branch. -/
theorem solveCount_le (r : ℕ) (hr : 1 ≤ r) : solveCount r ≤ 66 * r := by
  unfold solveCount
  split_ifs with h
  · omega
  · omega

end Proof
