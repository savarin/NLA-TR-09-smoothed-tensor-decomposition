/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessRecordedTransitions
public import Proof.PrefixComposition

/-!
# Full stored witness state during one eleven-visit cycle
-/

@[expose] public section

noncomputable section

namespace Proof

def witnessRecordedEll (xi zeta h w : ℝ) : ℝ :=
  -(2 * h / witnessStarZeta xi zeta h) * (w - 1)

def witnessRecordedKappa (ell h w : ℝ) : ℝ := -(h / ell) * (w - 1)

def witnessCycleRecordedX {n r : ℕ} (hr : 2 ≤ r) (star : Bool) (k : ℕ)
    (A : Fin n → Fin r → ℝ) (ell : ℝ) : Fin n → ℝ :=
  if star = true ∧ k < 6 then 0 else fun i => ell * A i (firstIndex r hr)

def witnessCycleRecordedY {n r : ℕ} (hr : 2 ≤ r) (star late : Bool) (k : ℕ)
    (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (kappa : ℝ) : Fin n → ℝ :=
  if star = false ∧ late = true ∧ 6 ≤ k then
    fun i => f i + kappa * B i (firstIndex r hr) else f

structure WitnessCycleRecords {n r : ℕ} (hr : 2 ≤ r) (pair : Fin (3 * r - 1))
    (star late : Bool) (k : ℕ) (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (ell kappa : ℝ) (p : Factors n (width r)) : Prop where
  first : (fun i => p 0 i (recordedSlot r hr pair)) = witnessCycleRecordedX hr star k A ell
  second : (fun i => p 1 i (recordedSlot r hr pair)) =
    witnessCycleRecordedY hr star late k B f kappa

structure WitnessCycleState {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool)
    (xi zeta ell : ℝ) (k : ℕ) (p : Factors n (width r)) : Prop where
  bound : k < 12
  geometry : CycleInvariant (v.context.cycle pair.val star) ⟨k, bound⟩ p
  bases : WitnessBasisForms hr (fun i a => witnessA n r i a)
    (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) (initialExtra s)
    (witnessCycleXi star (decide (r ≤ pair.val)) k xi zeta
      (witnessH v.delta pair.val) (witnessW v.delta pair.val star))
    (witnessCycleZeta star (decide (r ≤ pair.val)) k xi zeta
      (witnessH v.delta pair.val) (witnessW v.delta pair.val star)) p
  records : WitnessCycleRecords hr pair star (decide (r ≤ pair.val)) k
    (fun i a => witnessA n r i a)
    (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) (initialExtra s)
    ell (witnessRecordedKappa ell (witnessH v.delta pair.val) (witnessW v.delta pair.val star)) p

theorem WitnessCycleRecords.other_position {n r : ℕ} (hr : 2 ≤ r)
    (pair : Fin (3 * r - 1)) (star late : Bool) (j : Fin 11) (hj : j.val ≠ 5)
    (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (ell kappa : ℝ)
    (p q : Factors n (width r))
    (hp : WitnessCycleRecords hr pair star late j.val A B f ell kappa p)
    (ha : admissible (cycleBlockAt r pair.val star j) p q) :
    WitnessCycleRecords hr pair star late (j.val+1) A B f ell kappa q := by
  have hx : j.val + 1 < 6 ↔ j.val < 6 := by omega
  have hy : 6 ≤ j.val + 1 ↔ 6 ≤ j.val := by omega
  constructor
  · have he : (fun i => q 0 i (recordedSlot r hr pair)) =
        (fun i => p 0 i (recordedSlot r hr pair)) := by
      funext i
      exact cycle_recorded_other_position hr pair pair star j hj p q ha 0 i
    simpa only [witnessCycleRecordedX, hx] using he.trans hp.first
  · have he : (fun i => q 1 i (recordedSlot r hr pair)) =
        (fun i => p 1 i (recordedSlot r hr pair)) := by
      funext i
      exact cycle_recorded_other_position hr pair pair star j hj p q ha 1 i
    simpa only [witnessCycleRecordedY, hy] using he.trans hp.second

theorem witness_recorded_ell_positive (xi zeta h w : ℝ) (hxi : 0 < xi) (hzeta : 0 < zeta)
    (hh : 0 < h) (hh1 : h < 1) (hw : w < 1) : 0 < witnessRecordedEll xi zeta h w := by
  have hs := (witness_star_positive xi zeta h w hxi hzeta hh hh1 hw).1
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos (by positivity) hs)) (by linarith)

theorem witness_recorded_kappa_positive (ell h w : ℝ) (hell : 0 < ell)
    (hh : 0 < h) (hw : w < 1) : 0 < witnessRecordedKappa ell h w := by
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos hh hell)) (by linarith)

theorem cycle_prefix_of_state_steps {n r : ℕ} (T : Tensor n) (pair : ℕ) (star : Bool)
    (I : ℕ → Factors n (width r) → Prop) (p : Factors n (width r)) (hp : I 0 p)
    (hstep : ∀ j : Fin 11, ∀ state, I j.val state →
      ∃ q, ActualStep T (cycleBlockAt r pair star j) state q ∧ I (j.val+1) q) :
    ∃ q, I 11 q ∧ CertifiedPrefix T (cycleBlocks r pair star) p q := by
  have hs : ∀ j : Fin (List.ofFn (cycleBlockAt r pair star)).length,
      ∀ state, I j.val state → ∃ q,
        ActualStep T (List.ofFn (cycleBlockAt r pair star))[j.val] state q ∧ I (j.val+1) q := by
    intro j state hj
    let idx : Fin 11 := ⟨j.val, by simpa only [List.length_ofFn] using j.isLt⟩
    simpa only [List.getElem_ofFn] using hstep idx state hj
  obtain ⟨q, hq, hpath⟩ := certified_prefix_of_indexed_steps T
    (List.ofFn (cycleBlockAt r pair star)) I p hp hs
  exact ⟨q, by simpa only [List.length_ofFn] using hq,
    by simpa only [← cycleBlocks_ofFn] using hpath⟩

theorem WitnessSetup.cycle_w_bounds {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool) :
    0 < witnessW v.delta pair.val star ∧ witnessW v.delta pair.val star < 1 := by
  have hh := v.cycle_scalars pair
  cases star
  · exact ⟨hh.2.2.2.2.1, hh.2.2.2.2.2⟩
  · exact ⟨hh.2.2.1, hh.2.2.2.1⟩

theorem WitnessSetup.cycle_bases_positive {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool)
    (xi zeta : ℝ) (hxi : 0 < xi) (hzeta : 0 < zeta)
    (hmargin : star = false → r ≤ pair.val →
      witnessH v.delta pair.val * (1 - witnessW v.delta pair.val star) < xi * zeta) (k : ℕ) :
    0 < witnessCycleXi star (decide (r ≤ pair.val)) k xi zeta
      (witnessH v.delta pair.val) (witnessW v.delta pair.val star) ∧
    0 < witnessCycleZeta star (decide (r ≤ pair.val)) k xi zeta
      (witnessH v.delta pair.val) (witnessW v.delta pair.val star) := by
  have hh := v.cycle_scalars pair
  have hw := v.cycle_w_bounds pair star
  exact witness_cycle_bases_positive star (decide (r ≤ pair.val)) k xi zeta
    (witnessH v.delta pair.val) (witnessW v.delta pair.val star)
    hxi hzeta hh.1 hh.2.1 hw.2 (fun hs hl => hmargin hs (by simpa using hl))

end Proof
