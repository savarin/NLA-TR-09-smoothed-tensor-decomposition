/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryPrincipalPreservation

/-!
# Actual H updates at every auxiliary position in both frozen cycles
-/

@[expose] public section

noncomputable section

namespace Proof

def cycleAuxIndex (star : Bool) (j : Fin 11) : Fin 6 :=
  ⟨(((cycleVisits star)[j.val]?.getD (true, 0)).2) % 6, Nat.mod_lt _ (by decide)⟩

theorem cycle_auxiliary_index (star : Bool) (j : Fin 11)
    (hj : ((cycleVisits star)[j.val]?.getD (true, 0)).1 = false) :
    (cycleAuxIndex star j).val < 5 ∧
      cycleSlope star j = prepSlope (cycleAuxIndex star j).val := by
  cases star <;> fin_cases j <;> norm_num [cycleAuxIndex, cycleSlope, cycleVisits] at *

/-- This is the source cycle's selected H index, in either allowed changing mode. -/
theorem cycle_auxiliary_actual {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T) (p : Factors n (width r))
    (hp : AuxiliaryProfile hr s T h p) (star : Bool) (j : Fin 11)
    (hj : ((cycleVisits star)[j.val]?.getD (true, 0)).1 = false)
    (m : Fin 3) (hm : m = 0 ∨ m = 1) (theta : ℝ) (htheta : 0 < theta)
    (herror : ∀ i k t, T i k t - fitted p i k t =
      threeSliceRemainder T (initialG s) (initialH s) (initialU s) i k t +
        theta * tensorContraction T (initialH s) i k *
          (initialH s t - cyclePrevious star j * initialG s t)) :
    ∃ q, ActualStep T (auxiliaryBlock r m (cycleAuxIndex star j)) p q ∧
      AuxiliaryProfile hr s T h q ∧
      ∀ i k t, T i k t - fitted q i k t =
        threeSliceRemainder T (initialG s) (initialH s) (initialU s) i k t +
          (theta * projectionFactor (cyclePrevious star j) (cycleSlope star j)) *
            tensorContraction T (initialH s) i k * (initialH s t - cycleSlope star j * initialG s
              t) := by
  have hi := cycle_auxiliary_index star j hj
  have hdiff := auxiliary_transition_direction star j hj
  have hL := (cycle_transitions star j).2
  rw [hi.2] at hdiff hL
  obtain ⟨q, ha, hprof, _, herr⟩ := auxiliary_profile_visit hr hn s T h p hp
    (cycleAuxIndex star j) hi.1 m hm theta (cyclePrevious star j) herror htheta hdiff hL
  refine ⟨q, ha, hprof, ?_⟩
  simpa only [hi.2] using herr

end Proof
