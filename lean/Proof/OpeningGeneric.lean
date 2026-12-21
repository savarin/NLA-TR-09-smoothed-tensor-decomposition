/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.OpeningCoordinates

/-!
# Generic certificates for both actual opening solves

All rank and coordinate hypotheses are discharged on one measurable Gaussian event common
to every allowed sign string. The certificate describes actual full-width states and counted
  updates.
-/

@[expose] public section

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace Proof

def openingP {n r : ℕ} (s : Signs r) (T : Tensor n) : Fin n → Fin r → ℝ :=
  frameFit (tensorContraction T (initialG s)) (initialFrame s)

def openingR {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n) : Fin n → Fin r → ℝ :=
  firstXTargetU (tensorContraction T (initialG s)) (tensorContraction T (initialU s))
    (initialFrame s) (firstIndex r hr)

def openingV {n r : ℕ} (s : Signs r) (T : Tensor n) : Fin n → ℝ :=
  firstXTargetV (tensorContraction T (initialU s)) (initialExtra s)

theorem initialFrame_extra_row {n r : ℕ} (hn : r < n) (s : Signs r) (a : Fin r) :
    initialFrame s ⟨r, hn⟩ a = 0 := by
  have ha := a.isLt
  have hne : r ≠ a.val := by omega
  simp only [initialFrame, signedAxis, show a.val < r + 4 by omega, dite_true,
    ite_eq_right hne]

theorem factorProduct_frame_extra_row {n r : ℕ} (hn : r < n) (s : Signs r)
    (P : Fin n → Fin r → ℝ) (i : Fin n) :
    factorProduct P (initialFrame s) i ⟨r, hn⟩ = 0 := by
  simp only [factorProduct, initialFrame_extra_row hn s, mul_zero, Finset.sum_const_zero]

/-- A tensor entry outside the frame's row support forces a change in the second fit. -/
theorem opening_second_changes {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (Q : Fin n → Fin r → ℝ)
    (hG : tensorContraction T (initialG s) = factorProduct (openingP s T) Q)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨0, by omega⟩ ≠ 0) :
    factorProduct (openingP s T) (initialFrame s) ≠ factorProduct (openingP s T) Q := by
  intro he
  let i0 : Fin n := ⟨0, by omega⟩
  have hx := congrFun (congrFun he i0) ⟨r, hn⟩
  have hg := congrFun (congrFun hG i0) ⟨r, hn⟩
  have hz := factorProduct_frame_extra_row hn s (openingP s T) i0
  have hc := initialG_contraction_entry (by omega : 0 < n) s T i0 ⟨r, hn⟩
  have hne : T i0 ⟨r, hn⟩ i0 * signScalar s ⟨r + 1, by omega⟩ ≠ 0 :=
    mul_ne_zero hT (signScalar_ne_zero s _)
  apply hne
  linarith only [hx, hg, hz, hc]

theorem injective_design_ne_zero {n r : ℕ} (hr : 0 < r) (P : Fin n → Fin r → ℝ)
    (hP : Function.Injective (designImage P)) : P ≠ 0 := by
  let a : Fin r := ⟨0, hr⟩
  let c : Fin r → ℝ := Pi.single a 1
  have hc : c ≠ 0 := by
    intro he
    have hh := congrFun he a
    exact one_ne_zero (by simpa only [c, Pi.single_eq_same, Pi.zero_apply] using hh)
  intro hz
  apply hc
  apply hP
  rw [hz]
  funext i
  change (∑ a : Fin r, (0 : ℝ) * c a) = ∑ a : Fin r, (0 : ℝ) * 0
  simp only [zero_mul, Finset.sum_const_zero]

structure OpeningCertificate {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n) where
  Q : Fin n → Fin r → ℝ
  c : Fin r → ℝ
  rankP : Function.Injective (designImage (openingP s T))
  rankR : Function.Injective (designImage (openingR hr s T))
  rankH : Function.Injective (designImage (frameFit (tensorContraction T (initialH s))
    (initialFrame s)))
  coordinate : designImage (openingR hr s T) c = openingV s T
  gFit : tensorContraction T (initialG s) = factorProduct (openingP s T) Q
  uFit : tensorContraction T (initialU s) =
    (fun i j => openingP s T i (firstIndex r hr) * Q j (firstIndex r hr) +
      factorProduct (openingR hr s T) Q i j)
  rightFactors : ∀ v : Fin n → ℝ,
    factorProduct (frameFit (tensorContraction T v) (initialFrame s)) Q = tensorContraction T v
  changeY : factorProduct (openingP s T) (initialFrame s) ≠ factorProduct (openingP s T) Q

/-- This event discharges all conditions for both actual opening solves, before quantifying signs.
-/
theorem opening_generic_certificate {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r, Nonempty (OpeningCertificate hr s (inputTensor w)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ir : Fin n := ⟨r, hn⟩
  obtain ⟨Nr, hmr, hnr, hgr⟩ := opening_ranks_generic hr hn base rho hrho
  obtain ⟨Ne, hme, hne, hge⟩ := smoothed_tensor_entry_nonzero (by omega : 0 < r)
    base rho hrho i0 ir i0
  refine ⟨Nr ∪ Ne, hmr.union hme, ?_, ?_⟩
  · apply le_antisymm ?_ bot_le
    calc
      smoothedLaw base rho (Nr ∪ Ne) ≤ smoothedLaw base rho Nr + smoothedLaw base rho Ne :=
        measure_union_le Nr Ne
      _ = 0 := by rw [hnr, hne, zero_add]
  · intro w hw s
    have hwr : w ∉ Nr := fun h => hw (Or.inl h)
    have hwe : w ∉ Ne := fun h => hw (Or.inr h)
    obtain ⟨hP, hR, hH⟩ := hgr w hwr s
    obtain ⟨Q, hG, hU, hQ⟩ := opening_slice_coordinates hr s w hP
    obtain ⟨c, hc⟩ := opening_coordinate_exists hr s w hR
    refine ⟨⟨Q, c, hP, hR, hH, hc, hG, hU, hQ, ?_⟩⟩
    exact opening_second_changes hr hn s (inputTensor w) Q hG (hge w hwe)

/-- The generic certificate entails both actual unique strict blocks and their counted proposals. -/
theorem OpeningCertificate.actual_steps {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (T : Tensor n) (h : OpeningCertificate hr s T) :
    let p1 := firstXSolution hr s T
    let p2 := firstYState hr s (openingP s T) (openingR hr s T) (openingV s T)
      h.Q (factorAdjust h.Q (initialExtra s) h.c)
    (designInjective (firstXBlock r) (initial (n := n) r s) ∧
      uniqueMinimizer T (firstXBlock r) (initial r s) p1 ∧ residual T p1 < residual T (initial r
        s)) ∧
    (designInjective (firstYBlock r) p1 ∧ uniqueMinimizer T (firstYBlock r) p1 p2 ∧
      residual T p2 < residual T p1) ∧
    (∀ cost, ((blockUpdate T (firstXBlock r) (initial r s)).run cost).1 = some p1) ∧
    (∀ cost, ((blockUpdate T (firstYBlock r) p1).run cost).1 = some p2) ∧
    ∀ i j t, T i j t - fitted p2 i j t =
      threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
        tensorContraction T (initialH s) i j * initialH s t := by
  have hp : openingP s T ≠ 0 := injective_design_ne_zero (by omega) _ h.rankP
  refine ⟨⟨firstX_initial_designInjective hr hn s, firstXSolution_unique hr hn s T,
    firstX_strict_actual hr hn s T hp⟩, ?_, firstX_counted_update hr hn s T, ?_, ?_⟩
  · exact ⟨firstY_designInjective hr hn s _ _ _ h.rankP h.rankR,
      firstYSolution_unique hr hn s T _ _ _ _ _ h.rankP h.rankR h.coordinate h.gFit h.uFit,
      firstY_strict_actual hr hn s T _ _ _ _ _ h.rankP h.rankR h.coordinate h.gFit h.uFit h.changeY⟩
  · exact firstY_counted_update hr hn s T _ _ _ _ _ h.rankP h.rankR h.coordinate h.gFit h.uFit
  · exact firstY_plane_residual hr s T _ _ _ _ _ h.coordinate h.gFit h.uFit

end Proof
