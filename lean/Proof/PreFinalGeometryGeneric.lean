/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreFinalGeometry
public import Proof.SourceSpectralGeneric
public import Proof.CaptureNonvanishing
public import Proof.PreFinalCaptures

/-!
# The full actual pre-final geometry and nonzero recording tests on one Gaussian event

Only the full corrected matrix witness and the explicit stored capture formulas remain.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

theorem pre_final_geometry_generic {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (hwitness : ∀ s : Signs r, ∃ w : Draw n r, RationalRecordingWitness hr s w) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        let q := rationalFactorsEval (rationalPreFinalState n r s) w
        ∃ h : OpeningCertificate hr s (inputTensor w), ∃ d : SourceSpectralData s w,
          let c : SourceContext n r := ⟨hr, hn, s, w, h, d⟩
          PairInvariant c (3 * r - 1) q ∧
          CertifiedPrefix (inputTensor w) ((schedule r).dropLast) (initial r s) q ∧
          RecordedNonzero hr q (initialExtra s) ∧
          ∃ a : Fin r → ℝ, ∃ cl dl : Fin (2 * r - 1) → ℝ,
            RationalCaptured hr q (fun i l => w (0, i, l)) (fun i l => w (1, i, l))
              (sourceLeftEndpoint c) (sourceRightEndpoint c) (sliceLambda s w) (initialExtra s)
              (firstPairNodes r) (laterPairNodes r) a cl dl := by
  obtain ⟨No, hmo, hno, hgo⟩ := opening_generic_certificate hr hn base rho hrho
  obtain ⟨Ne, hme, hne, hge⟩ := smoothed_tensor_entry_nonzero (by omega : 0 < r) base rho hrho
    (⟨0, by omega⟩ : Fin n) (⟨r, hn⟩ : Fin n) (⟨1, by omega⟩ : Fin n)
  obtain ⟨Ns, hms, hns, hgs⟩ := source_spectral_data_generic hr hn base rho hrho
  obtain ⟨Nr, hmr, hnr, hgr⟩ := frozen_pre_final_recording_generic hr (by omega : 0 < n)
    base rho hrho hwitness
  refine ⟨No ∪ (Ne ∪ (Ns ∪ Nr)), hmo.union (hme.union (hms.union hmr)),
    measure_union_null hno (measure_union_null hne (measure_union_null hns hnr)), ?_⟩
  intro w hw s q
  have hwo : w ∉ No := fun h => hw (Or.inl h)
  have hwe : w ∉ Ne := fun h => hw (Or.inr (Or.inl h))
  have hws : w ∉ Ns := fun h => hw (Or.inr (Or.inr (Or.inl h)))
  have hwr : w ∉ Nr := fun h => hw (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨h⟩ := hgo w hwo s
  obtain ⟨d⟩ := hgs w hws s h
  have hprefix := hgr w hwr s
  have hnz := recordedNonzero_of_initial_difference hr s q hprefix.2
  let c : SourceContext n r := ⟨hr, hn, s, w, h, d⟩
  have hgeometry := pre_final_geometry c q (hge w hwe) hprefix.1
  have hcaptures := pre_final_rational_captured c q (hge w hwe) hprefix.1
  exact ⟨h, d, hgeometry, hprefix.1, hnz, hcaptures⟩

end Proof
