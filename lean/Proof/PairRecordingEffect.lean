/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SourceCycleCapture
public import Proof.PairGeometry

/-!
# A complete actual pair records its own slot and preserves every other recorded slot
-/

@[expose] public section

noncomputable section

namespace Proof

structure PairRecordingEffect {n r : ℕ} (c : SourceContext n r) (pair : Fin (3 * r - 1))
    (p q : Factors n (width r)) : Prop where
  other : ∀ rec, rec ≠ pair →
    (fun i => q 0 i (recordedSlot r c.hr rec)) = (fun i => p 0 i (recordedSlot r c.hr rec)) ∧
    (fun i => q 1 i (recordedSlot r c.hr rec)) = (fun i => p 1 i (recordedSlot r c.hr rec))
  xCapture : ∃ a : ℝ, (fun i => q 0 i (recordedSlot r c.hr pair)) = fun i =>
    p 0 i (recordedSlot r c.hr pair) + a *
      rationalSpectralVector (fun i l => c.w (0, i, l)) (sourceLeftEndpoint c)
        (sliceLambda c.s c.w) (pairNode prepFinalTheta pair.val) i
  earlyY : pair.val < r →
    (fun i => q 1 i (recordedSlot r c.hr pair)) = (fun i => p 1 i (recordedSlot r c.hr pair))
  lateY : r ≤ pair.val → ∃ a : ℝ, (fun i => q 1 i (recordedSlot r c.hr pair)) = fun i =>
    p 1 i (recordedSlot r c.hr pair) + a *
      rationalSpectralVector (fun i l => c.w (1, i, l)) (sourceRightEndpoint c)
        (sliceLambda c.s c.w) (pairNode prepFinalTheta pair.val) i

theorem pair_recording_effect {n r : ℕ} (c : SourceContext n r) (pair : Fin (3 * r - 1))
    (p mid q : Factors n (width r)) (hp : PairInvariant c pair.val p)
    (hstar : CertifiedPrefix (inputTensor c.w) (cycleBlocks r pair.val true) p mid)
    (hone : CertifiedPrefix (inputTensor c.w) (cycleBlocks r pair.val false) mid q) :
    PairRecordingEffect c pair p q := by
  obtain ⟨f, hfp, hfm, hfi, hfs⟩ := cycle_geometry_of_prefix (c.cycle pair.val true) pair p mid
    (CycleInvariant.start _ p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2) hstar
  obtain ⟨hs, ha, hplane, hx, hy⟩ := source_cycle_endpoint c pair true p mid
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hstar
  have hmid : PlaneInvariant c.s (inputTensor c.w) mid (cycleStartTheta pair.val false) 0 := by
    change PlaneInvariant c.s (inputTensor c.w) mid
      (cycleStartTheta pair.val true * tau bStar) 0 at hplane
    rw [cycleStartTheta_star_end] at hplane
    exact hplane
  obtain ⟨g, hgm, hgq, hgi, hgs⟩ := cycle_geometry_of_prefix (c.cycle pair.val false) pair mid q
    (CycleInvariant.start _ mid hs ha hmid hx hy) hone
  have hfm' : f 11 = mid := hfm
  have hgq' : g 11 = q := hgq
  obtain ⟨a, hxa, hya⟩ := source_star_cycle_capture c pair f hfi hfs
  have hxa' : (fun i => mid 0 i (recordedSlot r c.hr pair)) = fun i =>
      p 0 i (recordedSlot r c.hr pair) + a *
        rationalSpectralVector (fun i l => c.w (0, i, l)) (sourceLeftEndpoint c)
          (sliceLambda c.s c.w) (pairNode prepFinalTheta pair.val) i := by
    simpa only [hfp, hfm'] using hxa
  have hya' : (fun i => mid 1 i (recordedSlot r c.hr pair)) =
      (fun i => p 1 i (recordedSlot r c.hr pair)) := by
    simpa only [hfp, hfm'] using hya
  have hxq : (fun i => q 0 i (recordedSlot r c.hr pair)) =
      (fun i => mid 0 i (recordedSlot r c.hr pair)) := by
    simpa only [hgm, hgq', Bool.false_eq_true, ite_false] using
      cycle_trace_recorded_opposite_mode c.hr (inputTensor c.w) pair pair false g hgs
  have hother : ∀ rec, rec ≠ pair → ∀ m : Fin 3,
      (fun i => q m i (recordedSlot r c.hr rec)) = (fun i => p m i (recordedSlot r c.hr rec)) :=
      by
    intro rec hrec m
    have hf := cycle_trace_recorded_other_pair c.hr (inputTensor c.w) pair rec hrec true f hfs m
    have hg := cycle_trace_recorded_other_pair c.hr (inputTensor c.w) pair rec hrec false g hgs m
    have hf' : (fun i => mid m i (recordedSlot r c.hr rec)) =
        (fun i => p m i (recordedSlot r c.hr rec)) := by simpa only [hfp, hfm'] using hf
    have hg' : (fun i => q m i (recordedSlot r c.hr rec)) =
        (fun i => mid m i (recordedSlot r c.hr rec)) := by simpa only [hgm, hgq'] using hg
    exact hg'.trans hf'
  refine { other := fun rec hr => ⟨hother rec hr 0, hother rec hr 1⟩
           xCapture := ⟨a, hxq.trans hxa'⟩
           earlyY := ?_
           lateY := ?_ }
  · intro hearly
    have hyq := cycle_trace_recorded_early_one c.hr (inputTensor c.w) pair pair hearly g hgs 1
    have hyq' : (fun i => q 1 i (recordedSlot r c.hr pair)) =
        (fun i => mid 1 i (recordedSlot r c.hr pair)) := by simpa only [hgm, hgq'] using hyq
    exact hyq'.trans hya'
  · intro hlate
    obtain ⟨b, hyb, _⟩ := source_one_cycle_capture c pair hlate g hgi hgs
    have hyb' : (fun i => q 1 i (recordedSlot r c.hr pair)) = fun i =>
        mid 1 i (recordedSlot r c.hr pair) + b *
          rationalSpectralVector (fun i l => c.w (1, i, l)) (sourceRightEndpoint c)
            (sliceLambda c.s c.w) (pairNode prepFinalTheta pair.val) i := by
      simpa only [hgm, hgq'] using hyb
    refine ⟨b, hyb'.trans ?_⟩
    funext i
    rw [congrFun hya' i]

end Proof
