/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstCyclePreservation

/-!
# The first actual principal G visit

The stored G and U first factors are the opening signal bases. Their coordinates therefore
attain the required principal increment and the simultaneous u compensation uniquely.
-/

@[expose] public section

noncomputable section

namespace Proof

/-- The twentieth solve is a unique strict actual G/U update, with the full next residual. -/
theorem first_principal_actual {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (w : Draw n r) (h : OpeningCertificate hr s (inputTensor w))
    (hT : inputTensor w ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) :
    ∃ q : Factors n (width r),
      ActualStep (inputTensor w) (firstYBlock r)
        (firstCycleStateTwo hr s (inputTensor w) h) q ∧
      q 2 = (initial r s) 2 ∧
      ∀ i j t, inputTensor w i j t - fitted q i j t =
        threeSliceRemainder (inputTensor w) (initialG s) (initialH s) (initialU s) i j t +
          firstCycleThetaTwo * tensorContraction (inputTensor w) (initialH s) i j * initialH s t
            := by
  let T := inputTensor w
  let p := firstCycleStateTwo hr s T h
  let A := fun i a => w (0, i, a)
  let M := tensorContraction T (initialH s)
  let R := threeSliceRemainder T (initialG s) (initialH s) (initialU s)
  let S := LinearMap.range (designLinearMap A)
  have hpG : gFactor hr p 0 = openingP s T := (firstCycleStateTwo_g hr s T h).1
  have hpU : uFactor hr p 0 = openingR hr s T := firstCycleStateTwo_u hr s T h
  have hG : Function.Injective (designImage (gFactor hr p 0)) := by
    rw [hpG]
    exact h.rankP
  have hU : Function.Injective (designImage (uFactor hr p 0)) := by
    rw [hpU]
    exact h.rankR
  have hGc : ∀ a, (fun i => gFactor hr p 0 i a) ∈ S := by
    rw [hpG]
    intro a
    exact frameFit_columns_mem S _ _ (input_contraction_column_mem w (initialG s)) a
  have hUc : ∀ a, (fun i => uFactor hr p 0 i a) ∈ S := by
    rw [hpU]
    exact openingR_columns_mem hr s w
  have hMc : ∀ j, (fun i => M i j) ∈ S := input_contraction_column_mem w (initialH s)
  obtain ⟨G, c, hfit, hc⟩ := principalY_coordinates hr p A firstCycleThetaTwo (prepSlope 0) M
    hG hU hGc hUc hMc
  have hp := first_cycle_prelude_actual hr hn s T h hT
  have hg := initialG_unit (by omega : 0 < n) s
  have hh := initialH_unit (by omega : 1 < n) s
  have hu := initialU_unit (by omega : 2 < n) s
  have hgh := initialG_H_orthogonal (by omega : 1 < n) s
  have hgu := initialG_U_orthogonal (by omega : 2 < n) s
  have hhu := initialH_U_orthogonal (by omega : 2 < n) s
  have hRg := threeSliceRemainder_g T (initialG s) (initialH s) (initialU s) hg hgu hgh
  have hRh := threeSliceRemainder_h T (initialG s) (initialH s) (initialU s) hh hgh hhu
  have hRu := threeSliceRemainder_u T (initialG s) (initialH s) (initialU s) hu hgu hhu
  have hd : prepSlope 0 ≠ 0 := ne_of_gt (alpha_pos_lt bStar bStar_pos bStar_lt_one.le).1
  have he := principalY_actual hr (by omega : 2 < n) s T p hp.2.2.1 R
    firstCycleThetaTwo (prepSlope 0) M hRg hRh hRu hp.2.2.2 G c hfit hc hG hU
    firstCycleThetaTwo_pos hd (h.h_matrix_ne_zero hr s T)
  let q := principalYStep hr p G (principalYCompensation hr G c)
  refine ⟨q, ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1⟩, ?_, he.2.2.2.2⟩
  exact (principalYStep_other hr p G (principalYCompensation hr G c) 2 (by decide)).trans hp.2.2.1

/-- This G/U block is exactly the third entry of the first star cycle. -/
theorem first_cycle_three_blocks (r j : ℕ) :
    (cycleBlocks r j true).take 3 =
      [auxiliaryBlock r 1 4, auxiliaryBlock r 0 0, firstYBlock r] := by
  simp [cycleBlocks, cycleVisits, principalSlots, auxiliaryBlock, firstYBlock]

end Proof
