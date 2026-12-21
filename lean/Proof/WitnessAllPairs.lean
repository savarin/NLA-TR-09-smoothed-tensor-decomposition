/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessPair
public import Proof.CaptureInduction
public import Proof.WitnessFromTrajectory
public import Proof.PreFinalGeometry

/-!
# The full corrected matrix witness for every sign string and every higher rank
-/

@[expose] public section

noncomputable section

namespace Proof

structure WitnessPairsData {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pairs : ℕ) (q : Factors n (width r)) where
  xi : ℝ
  zeta : ℝ
  xiPositive : 0 < xi
  zetaPositive : 0 < zeta
  geometry : PairInvariant v.context pairs q
  bases : WitnessBasisForms hr (fun i a => witnessA n r i a)
    (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) (initialExtra s) xi zeta q
  budget : witnessRemaining r v.delta pairs < xi * zeta
  path : CertifiedPrefix (inputTensor v.context.w) (cyclePairBlocks r pairs)
    (preparedAll hr s (inputTensor v.context.w) v.opening) q
  captures : CapturedThrough v.context pairs q
  recorded : ∀ rec : Fin (3 * r - 1), rec.val < pairs →
    (fun i => q 0 i (recordedSlot r hr rec)) ≠ 0 ∧
      (r ≤ rec.val → (fun i => q 1 i (recordedSlot r hr rec) - initialExtra s i) ≠ 0)

theorem WitnessSetup.all_pairs_witness {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pairs : ℕ) (hbound : pairs ≤ 3 * r - 1) :
    ∃ q, Nonempty (WitnessPairsData v pairs q) := by
  induction pairs with
  | zero =>
      let p := preparedAll hr s (inputTensor v.context.w) v.opening
      refine ⟨p, ⟨⟨1, 1, zero_lt_one, zero_lt_one, v.pair_start, v.prepared_bases,
        ?_, CertifiedPrefix.nil p, preparedAll_capturedThrough v.context, ?_⟩⟩⟩
      · simpa only [mul_one] using v.remaining_initial
      · intro rec hrec
        omega
  | succ pairs ih =>
      obtain ⟨p, ⟨d⟩⟩ := ih (by omega)
      let pair : Fin (3 * r - 1) := ⟨pairs, by omega⟩
      have hmargin : r ≤ pair.val →
          witnessH v.delta pair.val * (1 - witnessW v.delta pair.val false) < d.xi * d.zeta := by
        intro _
        rw [v.pair_decrement pair]
        exact witness_remaining_margin v.delta v.positive.le pair d.xi d.zeta d.budget
      have hfresh := (d.captures pair).2 le_rfl
      obtain ⟨q, ⟨step⟩⟩ := v.pair_witness pair d.xi d.zeta d.xiPositive d.zetaPositive
        hmargin p d.geometry d.bases hfresh.1 hfresh.2
      have hbudget : witnessRemaining r v.delta (pairs+1) < step.xi * step.zeta := by
        have hb := d.budget
        have he := witness_remaining_step v.delta pair
        change witnessRemaining r v.delta pairs = witnessPairDecrement v.delta pairs +
          witnessRemaining r v.delta (pairs+1) at he
        rw [he] at hb
        have hh : witnessRemaining r v.delta (pairs+1) <
            d.xi * d.zeta - witnessPairDecrement v.delta pairs := by linarith only [hb]
        exact lt_of_lt_of_le hh step.productLower
      have hpath : CertifiedPrefix (inputTensor v.context.w) (cyclePairBlocks r (pairs+1))
          (preparedAll hr s (inputTensor v.context.w) v.opening) q := by
        rw [cyclePairBlocks_succ]
        exact d.path.append step.path
      have hcaptures : CapturedThrough v.context (pairs+1) q :=
        d.captures.step v.context pair p q step.effect
      have hrecorded : ∀ rec : Fin (3 * r - 1), rec.val < pairs+1 →
          (fun i => q 0 i (recordedSlot r hr rec)) ≠ 0 ∧
          (r ≤ rec.val → (fun i => q 1 i (recordedSlot r hr rec) - initialExtra s i) ≠ 0) := by
        intro rec hrec
        by_cases he : rec = pair
        · subst rec
          exact ⟨step.firstRecorded, step.laterRecorded⟩
        · have hne : rec.val ≠ pairs := fun hv => he (Fin.ext hv)
          have hold := d.recorded rec (by omega)
          have hcolumns := step.effect.other rec he
          constructor
          · rw [hcolumns.1]
            exact hold.1
          · intro hlate
            have hy : (fun i => q 1 i (recordedSlot r hr rec) - initialExtra s i) =
                (fun i => p 1 i (recordedSlot r hr rec) - initialExtra s i) := by
              funext i
              rw [congrFun hcolumns.2 i]
            rw [hy]
            exact hold.2 hlate
      exact ⟨q, ⟨⟨step.xi, step.zeta, step.xiPositive, step.zetaPositive,
        step.geometry, step.bases, hbudget, hpath, hcaptures, hrecorded⟩⟩⟩

theorem WitnessSetup.recording_witness {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) : RationalRecordingWitness hr s v.context.w := by
  obtain ⟨q, ⟨d⟩⟩ := v.all_pairs_witness (3 * r - 1) le_rfl
  have hprefix : CertifiedPrefix (inputTensor v.context.w) ((schedule r).dropLast)
      (initial r s) q := by
    rw [schedule_pre_final r hr]
    exact v.preparation.append d.path
  have hnonzero : RecordedNonzero hr q (initialExtra s) := by
    intro rec
    exact d.recorded rec rec.isLt
  exact recordingWitness_of_actual_prefix hr s v.context.w q hprefix hnonzero

theorem full_recording_witness {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) :
    ∀ s : Signs r, ∃ w : Draw n r, RationalRecordingWitness hr s w := by
  intro s
  obtain ⟨v⟩ := exists_witnessSetup hr hn s
  exact ⟨v.context.w, v.recording_witness⟩

end Proof
