/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationPreservation

/-!
# The exact cycle slope transitions
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def cycleSlope (star : Bool) (j : Fin 11) : ℝ :=
  let v := (cycleVisits star)[j.val]?.getD (true, 0)
  if v.1 then 0 else prepSlope v.2

def cyclePrevious (star : Bool) (j : Fin 11) : ℝ :=
  if hj : j.val = 0 then 0 else cycleSlope star ⟨j.val - 1, by omega⟩

theorem cycle_transitions (star : Bool) (j : Fin 11) :
    cycleSlope star j ≠ cyclePrevious star j ∧
      0 < projectionFactor (cyclePrevious star j) (cycleSlope star j) := by
  cases star <;> fin_cases j <;>
    norm_num [cycleSlope, cyclePrevious, cycleVisits, prepSlope, bStar, tau, alpha, kappa4,
      cycleFactor, projectionFactor]

theorem auxiliary_transition_direction (star : Bool) (j : Fin 11)
    (hj : ((cycleVisits star)[j.val]?.getD (true, 0)).1 = false) :
    0 < (cycleSlope star j - cyclePrevious star j) * cycleSlope star j := by
  cases star <;> fin_cases j <;>
    norm_num [cycleSlope, cyclePrevious, cycleVisits, prepSlope, bStar, tau, alpha, kappa4,
      cycleFactor, projectionFactor] at *

end Proof
