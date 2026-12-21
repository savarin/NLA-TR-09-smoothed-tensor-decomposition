/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PencilFrameRanks

/-!
# Generic rank of both actual factors in every principal pencil product
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

/-- Any countable fixed pencil family forces both factor ranks, uniformly over its realizations. -/
theorem principal_pencil_ranks_generic {n r : ℕ} {J : Type} [Countable J]
    (hr : 2 ≤ r) (hn : r < n) (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (z : J → ℝ) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        ∃ _h : OpeningCertificate hr s (inputTensor w), ∀ j : J,
          ∀ X Y : Fin n → Fin r → ℝ,
            factorProduct X Y = tensorPencil s (inputTensor w) (z j) →
              Function.Injective (designImage X) ∧ Function.Injective (designImage Y) := by
  obtain ⟨No, hmo, hno, hgo⟩ := opening_generic_certificate hr hn base rho hrho
  obtain ⟨Np, hmp, hnp, hgp⟩ := slice_pencils_generic (by omega : 1 < n) base rho hrho z
  refine ⟨No ∪ Np, hmo.union hmp, ?_, ?_⟩
  · apply le_antisymm ?_ bot_le
    calc
      smoothedLaw base rho (No ∪ Np) ≤ smoothedLaw base rho No + smoothedLaw base rho Np :=
        measure_union_le No Np
      _ = 0 := by rw [hno, hnp, zero_add]
  · intro w hw s
    have hwo : w ∉ No := fun h => hw (Or.inl h)
    have hwp : w ∉ Np := fun h => hw (Or.inr h)
    obtain ⟨h⟩ := hgo w hwo s
    refine ⟨h, ?_⟩
    intro j X Y hprod
    exact principal_factors_rank_of_pencil s w h.rankP (z j)
      (fun a => (hgp w hwp s a).2.2 j) X Y hprod

end Proof
