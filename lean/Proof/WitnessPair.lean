/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessBudget
public import Proof.PairRecordingEffect

/-!
# A complete actual corrected-witness pair with positive bases and nonzero physical captures
-/

@[expose] public section

noncomputable section

namespace Proof

theorem injective_design_column_ne_zero {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (hA : Function.Injective (designImage A)) (e : Fin r) : (fun i => A i e) ≠ 0 := by
  intro hz
  have he : designImage A (oneCoordinate e 1) = designImage A 0 := by
    rw [designImage_oneCoordinate, designImage_zero]
    simpa only [mul_one] using hz
  have hh := congrFun (hA he) e
  norm_num [oneCoordinate] at hh

theorem scaled_design_column_ne_zero {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (hA : Function.Injective (designImage A)) (e : Fin r) (a : ℝ) (ha : a ≠ 0) :
    (fun i => a * A i e) ≠ 0 := by
  intro hz
  apply injective_design_column_ne_zero A hA e
  funext i
  have hh : a * A i e = 0 := congrFun hz i
  exact (mul_eq_zero.mp hh).resolve_left ha

structure WitnessPairData {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (oldXi oldZeta : ℝ)
    (p q : Factors n (width r)) where
  xi : ℝ
  zeta : ℝ
  xiPositive : 0 < xi
  zetaPositive : 0 < zeta
  geometry : PairInvariant v.context (pair.val+1) q
  bases : WitnessBasisForms hr (fun i a => witnessA n r i a)
    (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) (initialExtra s) xi zeta q
  productLower : oldXi * oldZeta - witnessPairDecrement v.delta pair.val ≤ xi * zeta
  path : CertifiedPrefix (inputTensor v.context.w)
    (cycleBlocks r pair.val true ++ cycleBlocks r pair.val false) p q
  effect : PairRecordingEffect v.context pair p q
  firstRecorded : (fun i => q 0 i (recordedSlot r hr pair)) ≠ 0
  laterRecorded : r ≤ pair.val → (fun i => q 1 i (recordedSlot r hr pair) - initialExtra s i) ≠ 0

theorem WitnessSetup.pair_witness {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1))
    (xi zeta : ℝ) (hxi : 0 < xi) (hzeta : 0 < zeta)
    (hmargin : r ≤ pair.val →
      witnessH v.delta pair.val * (1 - witnessW v.delta pair.val false) < xi * zeta)
    (p : Factors n (width r)) (hp : PairInvariant v.context pair.val p)
    (hbases : WitnessBasisForms hr (fun i a => witnessA n r i a)
      (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) (initialExtra s) xi zeta p)
    (hfreshX : (fun i => p 0 i (recordedSlot r hr pair)) = 0)
    (hfreshY : (fun i => p 1 i (recordedSlot r hr pair)) = initialExtra s) :
    ∃ q, Nonempty (WitnessPairData v pair xi zeta p q) := by
  let c := v.context
  let A := fun i a => witnessA n r i a
  let B : Fin n → Fin r → ℝ :=
    witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)
  let h := witnessH v.delta pair.val
  let ws := witnessW v.delta pair.val true
  let wo := witnessW v.delta pair.val false
  let ell := witnessRecordedEll xi zeta h ws
  have hh := v.cycle_scalars pair
  have hws := v.cycle_w_bounds pair true
  have hwo := v.cycle_w_bounds pair false
  have hell : 0 < ell := witness_recorded_ell_positive xi zeta h ws hxi hzeta hh.1 hh.2.1 hws.2
  have hgeoStar : CycleInvariant (c.cycle pair.val true) 0 p :=
    CycleInvariant.start _ p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  have hstartStar : WitnessCycleState v pair true xi zeta ell 0 p := by
    apply WitnessCycleState.start v pair true xi zeta ell p hgeoStar hbases
    · simpa [witnessCycleRecordedX] using hfreshX
    · exact hfreshY
  obtain ⟨mid, hm, hstar⟩ := v.cycle_prefix pair true xi zeta ell hxi hzeta (ne_of_gt hell)
    (by intro he; cases he) (by intro _; rfl) p hstartStar
  obtain ⟨hs, ha, hplane, hX, hY⟩ := source_cycle_endpoint c pair true p mid
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hstar
  have hmidPlane : PlaneInvariant c.s (inputTensor c.w) mid (cycleStartTheta pair.val false) 0 := by
    change PlaneInvariant c.s (inputTensor c.w) mid
      (cycleStartTheta pair.val true * tau bStar) 0 at hplane
    rw [cycleStartTheta_star_end] at hplane
    exact hplane
  have hgeoOne : CycleInvariant (c.cycle pair.val false) 0 mid :=
    CycleInvariant.start _ mid hs ha hmidPlane hX hY
  have hmidBases : WitnessBasisForms hr A B (initialExtra s) xi zeta mid := by
    simpa [witnessCycleXi, witnessCycleZeta] using hm.bases
  have hmidX : (fun i => mid 0 i (recordedSlot r hr pair)) =
      fun i => ell * A i (firstIndex r hr) := hm.final_X v pair true xi zeta ell mid
  have hmidY : (fun i => mid 1 i (recordedSlot r hr pair)) = initialExtra s := by
    simpa [witnessCycleRecordedY] using hm.records.second
  have hstartOne : WitnessCycleState v pair false xi zeta ell 0 mid := by
    apply WitnessCycleState.start v pair false xi zeta ell mid hgeoOne hmidBases
    · simpa [witnessCycleRecordedX] using hmidX
    · exact hmidY
  obtain ⟨q, hq, hone⟩ := v.cycle_prefix pair false xi zeta ell hxi hzeta (ne_of_gt hell)
    (fun _ hr => hmargin hr) (by intro he; cases he) mid hstartOne
  let outXi := witnessCycleXi false (decide (r ≤ pair.val)) 11 xi zeta h wo
  let outZeta := witnessCycleZeta false (decide (r ≤ pair.val)) 11 xi zeta h wo
  have hout := v.cycle_bases_positive pair false xi zeta hxi hzeta (fun _ hr => hmargin hr) 11
  have hproduct : xi * zeta - witnessPairDecrement v.delta pair.val ≤ outXi * outZeta := by
    by_cases hlate : r ≤ pair.val
    · have he := witness_exceptional_positive xi zeta h wo hxi hzeta hh.2.1 (hmargin hlate)
      have heq := witness_exceptional_product xi zeta h wo (ne_of_gt hzeta)
        (ne_of_gt he.1) (ne_of_gt he.2.1)
      rw [← v.pair_decrement pair]
      simpa [outXi, outZeta, witnessCycleXi, witnessCycleZeta, hlate] using le_of_eq heq.symm
    · have hd := witness_pair_decrement_nonneg v.delta v.positive.le pair.val
      have he : xi * zeta - witnessPairDecrement v.delta pair.val ≤ xi * zeta := by linarith
      simpa [outXi, outZeta, witnessCycleXi, witnessCycleZeta, hlate] using he
  have hxq := hq.final_X v pair false xi zeta ell q
  have hfirst : (fun i => q 0 i (recordedSlot r hr pair)) ≠ 0 := by
    rw [hxq]
    exact scaled_design_column_ne_zero A (witnessA_injective hn.le) (firstIndex r hr) ell
      (ne_of_gt hell)
  have hlater : r ≤ pair.val →
      (fun i => q 1 i (recordedSlot r hr pair) - initialExtra s i) ≠ 0 := by
    intro hlate
    have hk : 0 < witnessRecordedKappa ell h wo :=
      witness_recorded_kappa_positive ell h wo hell hh.1 hwo.2
    have hy : (fun i => q 1 i (recordedSlot r hr pair)) =
        fun i => initialExtra s i + witnessRecordedKappa ell h wo * B i (firstIndex r hr) := by
      simpa [witnessCycleRecordedY, hlate] using hq.records.second
    have hchange : (fun i => q 1 i (recordedSlot r hr pair) - initialExtra s i) =
        fun i => witnessRecordedKappa ell h wo * B i (firstIndex r hr) := by
      funext i
      rw [congrFun hy i]
      ring
    rw [hchange]
    exact scaled_design_column_ne_zero B
      (witnessB_injective _ _ _ (initialFrame_gram hn.le s) (initialFrame_extra_orthogonal hn s))
      (firstIndex r hr) _ (ne_of_gt hk)
  exact ⟨q, ⟨⟨outXi, outZeta, hout.1, hout.2,
    pair_geometry c pair p mid q hp hstar hone, hq.bases, hproduct, hstar.append hone,
    pair_recording_effect c pair p mid q hp hstar hone, hfirst, hlater⟩⟩⟩

end Proof
