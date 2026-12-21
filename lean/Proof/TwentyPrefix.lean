/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationPrefix

/-!
# The actual first twenty schedule entries form one certified prefix
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

/-- All twenty certificates are chained on their actual full stored arrays and frozen blocks. -/
theorem twenty_prefix_generic {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        ∃ q : Factors n (width r),
          CertifiedPrefix (inputTensor w) ((schedule r).take 20) (initial r s) q ∧
          q 2 = (initial r s) 2 ∧
          ∀ i j t, inputTensor w i j t - fitted q i j t =
            threeSliceRemainder (inputTensor w) (initialG s) (initialH s) (initialU s) i j t +
              firstCycleThetaTwo * tensorContraction (inputTensor w) (initialH s) i j *
                initialH s t := by
  obtain ⟨N, hm, hnull, hg⟩ := twenty_step_generic hr hn base rho hrho
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw s
  obtain ⟨h, hpairs, hextras, h18, h19, q, h20, hthird, herror⟩ := hg w hw s
  have hprep := preparation_prefix hr hn s (inputTensor w) h hpairs hextras
  have htail : CertifiedPrefix (inputTensor w)
      [auxiliaryBlock r 1 4, auxiliaryBlock r 0 0, firstYBlock r]
      (preparedAll hr s (inputTensor w) h) q :=
    .step _ _ _ _ _ h18 (.step _ _ _ _ _ h19 (.single h20))
  refine ⟨q, ?_, hthird, herror⟩
  rw [schedule_twenty_prefix r hr]
  exact hprep.append htail

end Proof
