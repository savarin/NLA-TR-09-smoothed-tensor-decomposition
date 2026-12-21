/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleTransitions
public import Proof.CycleScalars

/-!
# Residual and principal-product coefficients along all eleven cycle visits
-/

@[expose] public section

noncomputable section

namespace Proof

def cyclePosition (j : ℕ) : Fin 11 := ⟨j % 11, Nat.mod_lt _ (by decide)⟩

def cycleWeight (star : Bool) : ℕ → ℝ
  | 0 => 1
  | j + 1 => cycleWeight star j *
      projectionFactor (cyclePrevious star (cyclePosition j)) (cycleSlope star (cyclePosition j))

def cyclePrincipalWeight (star : Bool) : ℕ → ℝ
  | 0 => 0
  | j + 1 => cyclePrincipalWeight star j +
      if ((cycleVisits star)[j]?.getD (true, 0)).1 then
        -cycleWeight star j * cyclePrevious star (cyclePosition j) else 0

theorem cycleWeight_pos (star : Bool) (j : ℕ) : 0 < cycleWeight star j := by
  induction j with
  | zero => norm_num [cycleWeight]
  | succ j ih => exact mul_pos ih (cycle_transitions star (cyclePosition j)).2

theorem cycleWeight_end (star : Bool) :
    cycleWeight star 11 = tau (if star then bStar else 1) := by
  cases star <;>
    norm_num [cycleWeight, cyclePosition, cyclePrevious, cycleSlope, cycleVisits,
      prepSlope, bStar, tau, alpha, kappa4, cycleFactor, projectionFactor]

theorem cyclePrincipalWeight_first (star : Bool) :
    cyclePrincipalWeight star 3 = cycleD1 (if star then bStar else 1) := by
  cases star <;>
    norm_num [cyclePrincipalWeight, cycleWeight, cyclePosition, cyclePrevious, cycleSlope,
      cycleVisits, cycleD1, kappa1, prepSlope, bStar, tau, alpha, kappa4, cycleFactor,
      projectionFactor]

theorem cyclePrincipalWeight_second (star : Bool) :
    cyclePrincipalWeight star 6 =
      cycleD1 (if star then bStar else 1) + cycleD2 (if star then bStar else 1) := by
  cases star <;>
    norm_num [cyclePrincipalWeight, cycleWeight, cyclePosition, cyclePrevious, cycleSlope,
      cycleVisits, cycleD1, cycleD2, kappa1, kappa2, prepSlope, bStar, tau, alpha,
      kappa4, cycleFactor, projectionFactor]

theorem cyclePrincipalWeight_third (star : Bool) :
    cyclePrincipalWeight star 8 = cycleD1 (if star then bStar else 1) := by
  cases star <;>
    norm_num [cyclePrincipalWeight, cycleWeight, cyclePosition, cyclePrevious, cycleSlope,
      cycleVisits, cycleD1, kappa1, prepSlope, bStar, tau, alpha, kappa4, cycleFactor,
      projectionFactor]

theorem cyclePrincipalWeight_end (star : Bool) : cyclePrincipalWeight star 11 = 0 := by
  cases star <;>
    norm_num [cyclePrincipalWeight, cycleWeight, cyclePosition, cyclePrevious, cycleSlope,
      cycleVisits, prepSlope, bStar, tau, alpha, kappa4, cycleFactor, projectionFactor]

theorem cyclePrincipalWeight_table (star : Bool) (j : Fin 12) :
    cyclePrincipalWeight star j.val =
      if j.val < 3 then 0 else if j.val < 6 then cycleD1 (if star then bStar else 1)
      else if j.val < 8 then
        cycleD1 (if star then bStar else 1) + cycleD2 (if star then bStar else 1)
      else if j.val < 11 then cycleD1 (if star then bStar else 1) else 0 := by
  cases star <;> fin_cases j <;>
    norm_num [cyclePrincipalWeight, cycleWeight, cyclePosition, cyclePrevious, cycleSlope,
      cycleVisits, cycleD1, cycleD2, kappa1, kappa2, prepSlope, bStar, tau, alpha,
      kappa4, cycleFactor, projectionFactor]

end Proof
