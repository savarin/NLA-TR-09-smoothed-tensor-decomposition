/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreFinalGeometry
public import Proof.CaptureInduction
public import Proof.FinalStaticGenericity
public import Proof.CaptureNonvanishing

/-!
# Every actual final recorded column has the source rational capture formula
-/

@[expose] public section

noncomputable section

namespace Proof

theorem pre_final_completed_captures {n r : ℕ} (c : SourceContext n r)
    (q : Factors n (width r))
    (hT : inputTensor c.w ⟨0, by have hr := c.hr; have hn := c.hn; omega⟩ ⟨r, c.hn⟩
      ⟨1, by have hr := c.hr; have hn := c.hn; omega⟩ ≠ 0)
    (hpath : CertifiedPrefix (inputTensor c.w) ((schedule r).dropLast) (initial r c.s) q) :
    ∀ rec : Fin (3 * r - 1), CompletedCapture c rec q := by
  rw [schedule_pre_final r c.hr] at hpath
  obtain ⟨start, hprep, hpairs⟩ := hpath.split_append _ _
  have hstart : start = preparedAll c.hr c.s (inputTensor c.w) c.opening :=
    hprep.target_unique (c.preparation hT)
  rw [hstart] at hpairs
  obtain ⟨_, hrecorded⟩ := all_pairs_captures c (3 * r - 1) le_rfl _ q
    (c.prepared_pair_start hT) (preparedAll_capturedThrough c) hpairs
  intro rec
  exact (hrecorded rec).1 rec.isLt

theorem rationalCaptured_of_completed {n r : ℕ} (c : SourceContext n r)
    (q : Factors n (width r)) (h : ∀ rec : Fin (3 * r - 1), CompletedCapture c rec q) :
    ∃ a : Fin r → ℝ, ∃ cl dl : Fin (2 * r - 1) → ℝ,
      RationalCaptured c.hr q (fun i l => c.w (0, i, l)) (fun i l => c.w (1, i, l))
        (sourceLeftEndpoint c) (sourceRightEndpoint c) (sliceLambda c.s c.w) (initialExtra c.s)
        (firstPairNodes r) (laterPairNodes r) a cl dl := by
  have hfirst : ∀ j : Fin r, ∃ a : ℝ,
      ((fun i => q 0 i (finalRecordedEquiv r c.hr (.inl j)).val) = fun i => a *
        rationalSpectralVector (fun i l => c.w (0, i, l)) (sourceLeftEndpoint c)
          (sliceLambda c.s c.w) (firstPairNodes r j) i) ∧
      (fun i => q 1 i (finalRecordedEquiv r c.hr (.inl j)).val) = initialExtra c.s := by
    intro j
    let idx : Fin (3 * r - 1) := ⟨j.val, by have hr := c.hr; have hj := j.isLt; omega⟩
    obtain ⟨a, hx, hy, _⟩ := h idx
    refine ⟨a, ?_, ?_⟩
    · simpa only [idx, finalRecorded_first_slot, firstPairNodes] using hx
    · simpa only [idx, finalRecorded_first_slot] using hy j.isLt
  have hlater : ∀ j : Fin (2 * r - 1), ∃ a b : ℝ,
      ((fun i => q 0 i (finalRecordedEquiv r c.hr (.inr j)).val) = fun i => a *
        rationalSpectralVector (fun i l => c.w (0, i, l)) (sourceLeftEndpoint c)
          (sliceLambda c.s c.w) (laterPairNodes r j) i) ∧
      (fun i => q 1 i (finalRecordedEquiv r c.hr (.inr j)).val) = fun i =>
        initialExtra c.s i + b *
          rationalSpectralVector (fun i l => c.w (1, i, l)) (sourceRightEndpoint c)
            (sliceLambda c.s c.w) (laterPairNodes r j) i := by
    intro j
    let idx : Fin (3 * r - 1) := ⟨r + j.val, by have hj := j.isLt; omega⟩
    obtain ⟨a, hx, _, hy⟩ := h idx
    obtain ⟨b, hb⟩ := hy (by change r ≤ r + j.val; omega)
    refine ⟨a, b, ?_, ?_⟩
    · simpa only [idx, finalRecorded_later_slot, laterPairNodes] using hx
    · simpa only [idx, finalRecorded_later_slot, laterPairNodes] using hb
  choose a hax hay using hfirst
  choose cl dl hlx hly using hlater
  refine ⟨a, cl, dl, ?_, ?_⟩
  · intro j i
    exact ⟨congrFun (hax j) i, congrFun (hay j) i⟩
  · intro j i
    exact ⟨congrFun (hlx j) i, congrFun (hly j) i⟩

theorem pre_final_rational_captured {n r : ℕ} (c : SourceContext n r)
    (q : Factors n (width r))
    (hT : inputTensor c.w ⟨0, by have hr := c.hr; have hn := c.hn; omega⟩ ⟨r, c.hn⟩
      ⟨1, by have hr := c.hr; have hn := c.hn; omega⟩ ≠ 0)
    (hpath : CertifiedPrefix (inputTensor c.w) ((schedule r).dropLast) (initial r c.s) q) :
    ∃ a : Fin r → ℝ, ∃ cl dl : Fin (2 * r - 1) → ℝ,
      RationalCaptured c.hr q (fun i l => c.w (0, i, l)) (fun i l => c.w (1, i, l))
        (sourceLeftEndpoint c) (sourceRightEndpoint c) (sliceLambda c.s c.w) (initialExtra c.s)
        (firstPairNodes r) (laterPairNodes r) a cl dl := by
  exact rationalCaptured_of_completed c q (pre_final_completed_captures c q hT hpath)

end Proof
