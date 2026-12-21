/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstPrincipal

/-!
# A common Gaussian event through the first principal G solve

The complete preparation and the first three cycle visits are actual full-array updates.
The remaining cycles and the final main-theorem bridge are still separate obligations.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

/-- Twenty strict, unique, counted proposals share one event for every initialization sign. -/
theorem twenty_step_generic {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        ∃ h : OpeningCertificate hr s (inputTensor w),
          (∀ j : Fin 6, PreparationPairSuccess hr s (inputTensor w) h j
            (preparedPairs hr s (inputTensor w) h j.val)) ∧
          PreparationExtrasSuccess hr s (inputTensor w) h ∧
          ActualStep (inputTensor w) (auxiliaryBlock r 1 4)
            (preparedAll hr s (inputTensor w) h) (firstCycleStateOne hr s (inputTensor w) h) ∧
          ActualStep (inputTensor w) (auxiliaryBlock r 0 0)
            (firstCycleStateOne hr s (inputTensor w) h) (firstCycleStateTwo hr s (inputTensor w)
              h) ∧
          ∃ q, ActualStep (inputTensor w) (firstYBlock r)
            (firstCycleStateTwo hr s (inputTensor w) h) q ∧
            q 2 = (initial r s) 2 ∧
            ∀ i j t, inputTensor w i j t - fitted q i j t =
              threeSliceRemainder (inputTensor w) (initialG s) (initialH s) (initialU s) i j t +
                firstCycleThetaTwo * tensorContraction (inputTensor w) (initialH s) i j *
                  initialH s t := by
  obtain ⟨Np, hmp, hnp, hgp⟩ := full_preparation_generic hr hn base rho hrho
  obtain ⟨Ne, hme, hne, hge⟩ := smoothed_tensor_entry_nonzero (by omega : 0 < r)
    base rho hrho ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩
  refine ⟨Np ∪ Ne, hmp.union hme, ?_, ?_⟩
  · apply le_antisymm ?_ bot_le
    calc
      smoothedLaw base rho (Np ∪ Ne) ≤ smoothedLaw base rho Np + smoothedLaw base rho Ne :=
        measure_union_le Np Ne
      _ = 0 := by rw [hnp, hne, zero_add]
  · intro w hw s
    have hwp : w ∉ Np := fun h => hw (Or.inl h)
    have hwe : w ∉ Ne := fun h => hw (Or.inr h)
    obtain ⟨h, hpairs, hextras⟩ := hgp w hwp s
    have hpre := first_cycle_prelude_actual hr hn s (inputTensor w) h (hge w hwe)
    exact ⟨h, hpairs, hextras, hpre.1, hpre.2.1,
      first_principal_actual hr hn s w h (hge w hwe)⟩

end Proof
