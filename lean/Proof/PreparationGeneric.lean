/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationLoop

/-!
# The first fourteen scheduled solves on one Gaussian event

The opening two solves and all six initial H pairs are certified for every sign choice.
The remaining three preparation visits and the principal cycles are separate obligations.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

/-- The first fourteen actual schedule entries are exactly the certified opening and H pairs. -/
theorem schedule_preparation_prefix (r : ℕ) (hr : 2 ≤ r) :
    (schedule r).take 14 = [firstXBlock r, firstYBlock r] ++
      (List.finRange 6).flatMap (fun a => [auxiliaryBlock r 0 a, auxiliaryBlock r 1 a]) := by
  have hrne : r ≠ 1 := by omega
  simp only [schedule, ite_eq_right hrne]
  rfl

/-- A common event certifies all six actual preparation pairs as well as the opening solves. -/
theorem preparation_generic_certificate {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        ∃ h : OpeningCertificate hr s (inputTensor w),
          (∀ j : Fin 6, PreparationPairSuccess hr s (inputTensor w) h j
            (preparedPairs hr s (inputTensor w) h j.val)) ∧
          PreparationInvariant hr s (inputTensor w) h 6 (preparedPairs hr s (inputTensor w) h 6)
            := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ir : Fin n := ⟨r, hn⟩
  let i1 : Fin n := ⟨1, by omega⟩
  obtain ⟨No, hmo, hno, hgo⟩ := opening_generic_certificate hr hn base rho hrho
  obtain ⟨Ne, hme, hne, hge⟩ := smoothed_tensor_entry_nonzero (by omega : 0 < r)
    base rho hrho i0 ir i1
  refine ⟨No ∪ Ne, hmo.union hme, ?_, ?_⟩
  · apply le_antisymm ?_ bot_le
    calc
      smoothedLaw base rho (No ∪ Ne) ≤ smoothedLaw base rho No + smoothedLaw base rho Ne :=
        measure_union_le No Ne
      _ = 0 := by rw [hno, hne, zero_add]
  · intro w hw s
    have hwo : w ∉ No := fun h => hw (Or.inl h)
    have hwe : w ∉ Ne := fun h => hw (Or.inr h)
    obtain ⟨h⟩ := hgo w hwo s
    exact ⟨h, preparation_all_pairs hr hn s (inputTensor w) h (hge w hwe),
      preparedPairs_invariant hr hn s (inputTensor w) h (hge w hwe) 6 le_rfl⟩

end Proof
