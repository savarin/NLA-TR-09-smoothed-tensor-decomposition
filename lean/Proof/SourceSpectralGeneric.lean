/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SourceSpectralData
public import Proof.PrincipalDiagonalGeneric

/-!
# One Gaussian event supplies all static spectral data for every cycle and sign
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

theorem source_spectral_data_generic {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        ∀ _h : OpeningCertificate hr s (inputTensor w), Nonempty (SourceSpectralData s w) := by
  obtain ⟨N, hm, hnull, hg⟩ := principal_diagonals_generic (by omega : 1 < n) base rho hrho
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw s h
  have hd := hg w hw s
  obtain ⟨V, hSV⟩ := opening_right_inverse s w h.rankP
  refine ⟨{ V := V
            inverse := hSV
            cg := sliceCg_nonzero_of_lambda s w hd.2.1
            H := fun pair => (hd.2.2 pair).1
            He := fun pair => (hd.2.2 pair).2.1
            W := ?_ }⟩
  intro pair star
  have hW := ((hd.2.2 pair).2.2 star).2
  cases star <;> exact hW

end Proof
