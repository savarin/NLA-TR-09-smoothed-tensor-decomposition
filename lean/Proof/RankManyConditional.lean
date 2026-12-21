/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreFinalGeometryGeneric
public import Proof.ScheduleClose
public import Proof.RecoveryFromPrefix
public import Proof.OperationCount

/-!
# The complete higher-rank result reduced to the corrected full matrix witness

All cycle, capture, final interpolation and counted-run obligations are discharged here.
The matrix-witness premise remains open and is not an added axiom.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

theorem rankMany_of_recording_witness (n r : ℕ) (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (hwitness : ∀ s : Signs r, ∃ w : Draw n r, RationalRecordingWitness hr s w) :
    (∀ (T : Tensor n) (s : Signs r), (execute r T s).2 ≤ arithmeticBound n r) ∧
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        ∃ p : Fin (solveCount r + 1) → Factors n (width r),
          (execute r (inputTensor w) s).1 = some (List.ofFn p) ∧
          (schedule r).length = solveCount r ∧ p 0 = initial r s ∧
          residual (inputTensor w) (p (Fin.last (solveCount r))) = 0 ∧
          ∀ t : Fin (solveCount r), ∃ b : Block (width r),
            (schedule r)[t.val]? = some b ∧ designInjective b (p t.castSucc) ∧
            uniqueMinimizer (inputTensor w) b (p t.castSucc) (p t.succ) ∧
            residual (inputTensor w) (p t.succ) < residual (inputTensor w) (p t.castSucc) := by
  refine ⟨fun T s => execute_cost_le n r (by omega) T s, ?_⟩
  obtain ⟨Ng, hmg, hng, hgg⟩ := pre_final_geometry_generic hr hn base rho hrho hwitness
  obtain ⟨Nf, hmf, hnf, hgf⟩ := final_static_generic hr hn base rho hrho
  refine ⟨Ng ∪ Nf, hmg.union hmf, measure_union_null hng hnf, ?_⟩
  intro w hw s
  have hwg : w ∉ Ng := fun h => hw (Or.inl h)
  have hwf : w ∉ Nf := fun h => hw (Or.inr h)
  let q := rationalFactorsEval (rationalPreFinalState n r s) w
  obtain ⟨h, d, hgeometry, hprefix, hnz, a, cl, dl, hcapture⟩ := hgg w hwg s
  let c : SourceContext n r := ⟨hr, hn, s, w, h, d⟩
  change PairInvariant c (3 * r - 1) q at hgeometry
  have hscales := RationalCaptured.scales_ne_zero hr q (fun i l => w (0, i, l))
    (fun i l => w (1, i, l)) (sourceLeftEndpoint c) (sourceRightEndpoint c)
    (sliceLambda s w) (initialExtra s) (firstPairNodes r) (laterPairNodes r)
    a cl dl hcapture hnz
  let S := openingS s w
  let D := Matrix.diagonal (contractionWeights (drawMatrix w 2) (initialG s))
  let pv : Fin r → ℝ := fun l => (D * S) l (firstIndex r hr)
  let qv : Fin r → ℝ := fun l => d.V.transpose l (firstIndex r hr)
  have hpv : pv = sourceLeftEndpoint c := by
    funext l
    change (Matrix.diagonal (contractionWeights (drawMatrix w 2) (initialG s)) * S)
      l (firstIndex r hr) = _
    rw [Matrix.diagonal_mul]
    rfl
  have hqv : qv = sourceRightEndpoint c := by rfl
  have hcapture' : RationalCaptured hr q (drawMatrix w 0) (drawMatrix w 1) pv qv
      (sliceLambda s w) (initialExtra s) (firstPairNodes r) (laterPairNodes r) a cl dl := by
    rw [hpv, hqv]
    exact hcapture
  have herr : ∀ i j t, inputTensor w i j t - fitted q i j t =
      threeSliceRemainder (inputTensor w) (initialG s) (initialH s) (initialU s) i j t +
        cycleStartTheta (3 * r - 1) true * tensorContraction (inputTensor w) (initialH s) i j *
          initialH s t := by
    have he := hgeometry.2.2.1
    simpa only [PlaneInvariant, zero_mul, sub_zero] using he
  obtain ⟨next, hactual, hzero⟩ := hgf w hwf s d.V d.inverse q
    (cycleStartTheta (3 * r - 1) true) (cycleStartTheta_pos _ true) herr a cl dl
    hscales.1 hscales.2.1 hscales.2.2 hcapture'
  have hfull : CertifiedPrefix (inputTensor w) (schedule r) (initial r s) next := by
    have hp := hprefix.append (CertifiedPrefix.single hactual)
    rw [schedule_dropLast_append_final r hr] at hp
    exact hp
  exact recovery_of_complete_prefix (by omega) (inputTensor w) s next hfull hzero

end Proof
