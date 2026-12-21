/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PairRecordingEffect
public import Proof.PreparedRecordedSlots

/-!
# The joint induction of completed captures and still-fresh future slots
-/

@[expose] public section

noncomputable section

namespace Proof

def CompletedCapture {n r : ℕ} (c : SourceContext n r) (rec : Fin (3 * r - 1))
    (p : Factors n (width r)) : Prop := ∃ a : ℝ,
  ((fun i => p 0 i (recordedSlot r c.hr rec)) = fun i => a *
    rationalSpectralVector (fun i l => c.w (0, i, l)) (sourceLeftEndpoint c)
      (sliceLambda c.s c.w) (pairNode prepFinalTheta rec.val) i) ∧
  (rec.val < r → (fun i => p 1 i (recordedSlot r c.hr rec)) = initialExtra c.s) ∧
  (r ≤ rec.val → ∃ b : ℝ, (fun i => p 1 i (recordedSlot r c.hr rec)) = fun i =>
    initialExtra c.s i + b *
      rationalSpectralVector (fun i l => c.w (1, i, l)) (sourceRightEndpoint c)
        (sliceLambda c.s c.w) (pairNode prepFinalTheta rec.val) i)

def CapturedThrough {n r : ℕ} (c : SourceContext n r) (pairs : ℕ)
    (p : Factors n (width r)) : Prop := ∀ rec : Fin (3 * r - 1),
  (rec.val < pairs → CompletedCapture c rec p) ∧
  (pairs ≤ rec.val → (fun i => p 0 i (recordedSlot r c.hr rec)) = 0 ∧
    (fun i => p 1 i (recordedSlot r c.hr rec)) = initialExtra c.s)

theorem CompletedCapture.of_columns {n r : ℕ} (c : SourceContext n r)
    (rec : Fin (3 * r - 1)) (p q : Factors n (width r)) (h : CompletedCapture c rec p)
    (hx : (fun i => q 0 i (recordedSlot r c.hr rec)) = (fun i => p 0 i (recordedSlot r c.hr rec)))
    (hy : (fun i => q 1 i (recordedSlot r c.hr rec)) = (fun i => p 1 i (recordedSlot r c.hr rec))) :
    CompletedCapture c rec q := by
  obtain ⟨a, hax, hay, hby⟩ := h
  refine ⟨a, hx.trans hax, fun hr => hy.trans (hay hr), ?_⟩
  intro hr
  obtain ⟨b, hb⟩ := hby hr
  exact ⟨b, hy.trans hb⟩

theorem CapturedThrough.step {n r : ℕ} (c : SourceContext n r)
    (pair : Fin (3 * r - 1)) (p q : Factors n (width r))
    (hp : CapturedThrough c pair.val p) (he : PairRecordingEffect c pair p q) :
    CapturedThrough c (pair.val + 1) q := by
  intro rec
  constructor
  · intro hrec
    by_cases hsame : rec = pair
    · subst rec
      obtain ⟨hx, hy⟩ := (hp pair).2 le_rfl
      obtain ⟨a, hax⟩ := he.xCapture
      refine ⟨a, hax.trans ?_, ?_, ?_⟩
      · funext i
        rw [congrFun hx i]
        exact zero_add _
      · intro hearly
        exact (he.earlyY hearly).trans hy
      · intro hlate
        obtain ⟨b, hb⟩ := he.lateY hlate
        refine ⟨b, hb.trans ?_⟩
        funext i
        rw [congrFun hy i]
    · have hval : rec.val ≠ pair.val := fun hh => hsame (Fin.ext hh)
      have hold := (hp rec).1 (by omega)
      exact hold.of_columns c rec p q (he.other rec hsame).1 (he.other rec hsame).2
  · intro hrec
    have hsame : rec ≠ pair := by
      intro hh
      subst rec
      omega
    have hold := (hp rec).2 (by omega)
    exact ⟨(he.other rec hsame).1.trans hold.1, (he.other rec hsame).2.trans hold.2⟩

theorem preparedAll_capturedThrough {n r : ℕ} (c : SourceContext n r) :
    CapturedThrough c 0 (preparedAll c.hr c.s (inputTensor c.w) c.opening) := by
  intro rec
  constructor
  · intro h
    omega
  · intro _
    exact preparedAll_recorded_modes c.hr c.s (inputTensor c.w) c.opening rec

theorem all_pairs_captures {n r : ℕ} (c : SourceContext n r) (pairs : ℕ)
    (hbound : pairs ≤ 3 * r - 1) (p q : Factors n (width r))
    (hp : PairInvariant c 0 p) (hc : CapturedThrough c 0 p)
    (hpath : CertifiedPrefix (inputTensor c.w) (cyclePairBlocks r pairs) p q) :
    PairInvariant c pairs q ∧ CapturedThrough c pairs q := by
  induction pairs generalizing q with
  | zero => cases hpath; exact ⟨hp, hc⟩
  | succ pairs ih =>
      rw [cyclePairBlocks_succ] at hpath
      obtain ⟨start, hfront, hpair⟩ := hpath.split_append _ _
      obtain ⟨mid, hstar, hone⟩ := hpair.split_append _ _
      obtain ⟨hstart, hrecorded⟩ := ih (by omega) start hfront
      let j : Fin (3 * r - 1) := ⟨pairs, by omega⟩
      have he := pair_recording_effect c j start mid q hstart hstar hone
      exact ⟨pair_geometry c j start mid q hstart hstar hone,
        hrecorded.step c j start q he⟩

end Proof
