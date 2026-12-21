/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RankManyConditional
public import Proof.WitnessAllPairs
public import Proof.RankOneRecovery

/-!
# Smoothed tensor recovery with every scheduled minimizer unique and strictly improving

The corrected full matrix witness discharges the rational pre-final regularity and
recorded-vector tests. The common generic event, final interpolation and counted
history assembly give the complete higher-rank theorem; rank one uses three solves.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

theorem main_theorem (n r : ℕ) (hr : 1 ≤ r) (hn : r + 1 ≤ n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    (∀ (T : Tensor n) (s : Signs r), (execute r T s).2 ≤ arithmeticBound n r) ∧
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        ∃ p : Fin (solveCount r + 1) → Factors n (width r),
          (execute r (inputTensor w) s).1 = some (List.ofFn p) ∧
          (schedule r).length = solveCount r ∧ p 0 = initial r s ∧
          residual (inputTensor w) (p (Fin.last (solveCount r))) = 0 ∧
          ∀ t : Fin (solveCount r), ∃ b : Block (width r),
            (schedule r)[t.val]? = some b ∧ designInjective b (p t.castSucc) ∧
            uniqueMinimizer (inputTensor w) b (p t.castSucc) (p t.succ) ∧
            residual (inputTensor w) (p t.succ) < residual (inputTensor w) (p t.castSucc) := by
  by_cases hone : r = 1
  · subst r
    exact rankOne_main n (by omega) base rho hrho
  · have hrank : 2 ≤ r := by omega
    have hdim : r < n := by omega
    exact rankMany_of_recording_witness n r hrank hdim base rho hrho
      (full_recording_witness hrank hdim)


end Proof
