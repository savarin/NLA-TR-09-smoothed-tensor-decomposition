/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessSpectralData
public import Proof.WitnessCoordinates
public import Proof.PreparedPairStart

/-!
# A single corrected witness point starts the actual repeated-cycle induction
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

structure WitnessSetup (n r : ℕ) (hr : 2 ≤ r) (hn : r < n) (s : Signs r) where
  delta : ℝ
  positive : 0 < delta
  budget : delta * (∑ i : Fin (3 * r - 1),
    (cycleW 1 - 1) * (-pairNode prepFinalTheta i.val)) < 1
  scalars : ∀ i : Fin (3 * r - 1),
    0 < 1 + pairNode prepFinalTheta i.val * delta ∧
    1 + pairNode prepFinalTheta i.val * delta < 1 ∧
    0 < (1 + cycleW bStar * pairNode prepFinalTheta i.val * delta) /
      (1 + pairNode prepFinalTheta i.val * delta) ∧
    (1 + cycleW bStar * pairNode prepFinalTheta i.val * delta) /
      (1 + pairNode prepFinalTheta i.val * delta) < 1 ∧
    0 < (1 + cycleW 1 * pairNode prepFinalTheta i.val * delta) /
      (1 + pairNode prepFinalTheta i.val * delta) ∧
    (1 + cycleW 1 * pairNode prepFinalTheta i.val * delta) /
      (1 + pairNode prepFinalTheta i.val * delta) < 1
  opening : OpeningCertificate hr s (inputTensor (witnessPoint n r hr s delta))
  right : opening.Q = witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)
  coordinate : opening.c = oneCoordinate (firstIndex r hr) 2
  spectral : SourceSpectralData s (witnessPoint n r hr s delta)

def WitnessSetup.context {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) : SourceContext n r :=
  ⟨hr, hn, s, witnessPoint n r hr s v.delta, v.opening, v.spectral⟩

theorem exists_witnessSetup {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r) :
    Nonempty (WitnessSetup n r hr hn s) := by
  obtain ⟨delta, hd, hb, hall⟩ :=
    exists_pair_witness_parameter prepFinalTheta prepFinalTheta_pos (3 * r - 1)
  let i0 : Fin (3 * r - 1) := ⟨0, by omega⟩
  have hh := (hall i0).1
  have hj : ∀ star : Bool,
      0 < 1 + cycleW (if star then bStar else 1) * pairNode prepFinalTheta 0 * delta := by
    intro star
    cases star
    · change 0 < 1 + cycleW 1 * pairNode prepFinalTheta 0 * delta
      have he := (lt_div_iff₀ hh).mp (hall i0).2.2.2.2.1
      simpa only [zero_mul] using he
    · change 0 < 1 + cycleW bStar * pairNode prepFinalTheta 0 * delta
      have he := (lt_div_iff₀ hh).mp (hall i0).2.2.1
      simpa only [zero_mul] using he
  obtain ⟨h, hQ, hc⟩ := witnessPoint_opening hr hn s delta (ne_of_gt hd)
  obtain ⟨d⟩ := witnessPoint_spectral hr hn s delta hd hh hj
  exact ⟨⟨delta, hd, hb, hall, h, hQ, hc, d⟩⟩

theorem WitnessSetup.preparation {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) :
    CertifiedPrefix (inputTensor v.context.w) (preparationBlocks r) (initial r s)
      (preparedAll hr s (inputTensor v.context.w) v.opening) := by
  exact v.context.preparation
    (witnessPoint_preparation_entry hr hn s v.delta (ne_of_gt v.positive))

theorem WitnessSetup.pair_start {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) :
    PairInvariant v.context 0 (preparedAll hr s (inputTensor v.context.w) v.opening) := by
  exact v.context.prepared_pair_start
    (witnessPoint_preparation_entry hr hn s v.delta (ne_of_gt v.positive))

end Proof
