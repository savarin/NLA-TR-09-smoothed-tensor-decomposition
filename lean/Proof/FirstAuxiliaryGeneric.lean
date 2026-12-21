/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.OpeningGeneric

/-!
# The first four actual solves on one Gaussian event

The opening certificate supplies T(h)F rank and its common right factor. A nonzero tensor
entry outside the frame forces strictness of the auxiliary Y fit; its X target has nonzero scale.
-/

@[expose] public section

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace Proof

theorem frameFit_scale {n r : ℕ} (c : ℝ) (M : PlaneMatrix n) (F : Fin n → Fin r → ℝ) :
    frameFit (fun i j => c * M i j) F = scaleFactor c (frameFit M F) := by
  funext i a
  simp only [frameFit, normalRhs, scaleFactor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem initialH_contraction_entry {n r : ℕ} (hn : 1 < n) (s : Signs r)
    (T : Tensor n) (i j : Fin n) :
    tensorContraction T (initialH s) i j = T i j ⟨1, hn⟩ * signScalar s ⟨r + 2, by omega⟩ := by
  change vecDot (T i j) (signedAxis s (⟨r + 2, by omega⟩ : Fin (r + 4)).val
    (⟨1, hn⟩ : Fin n).val) = _
  rw [signedAxis_eq_axisVector, vecDot_axisVector]

theorem firstAuxiliary_scale_pos : 0 < prepSlope 0 / (1 + (prepSlope 0)^2) := by
  have ha : 0 < prepSlope 0 := by
    exact (alpha_pos_lt bStar bStar_pos bStar_lt_one.le).1
  exact div_pos ha (by positivity)

theorem firstAuxiliary_frame_scale {n r : ℕ} (s : Signs r) (T : Tensor n) :
    frameFit (planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s))) (initialFrame s) =
      scaleFactor (prepSlope 0 / (1 + (prepSlope 0)^2))
        (frameFit (tensorContraction T (initialH s)) (initialFrame s)) := by
  unfold planeTarget
  simp only [one_mul, sub_zero]
  exact frameFit_scale _ _ _

/-- All matrix-side conditions of the first auxiliary pair follow from the opening certificate. -/
theorem OpeningCertificate.first_auxiliary_conditions {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) :
    let X := frameFit (planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s)))
      (initialFrame s)
    X ≠ 0 ∧ Function.Injective (designImage X) ∧
      factorProduct X h.Q = planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s)) ∧
      factorProduct X (initialFrame s) ≠ planeTarget 1 0 (prepSlope 0) (tensorContraction T
        (initialH s)) := by
  let alpha := prepSlope 0
  let c := alpha / (1 + alpha^2)
  let M : PlaneMatrix n := fun i j => tensorContraction T (initialH s) i j
  let F := initialFrame (n := n) s
  let X := frameFit (planeTarget 1 0 alpha M) F
  have hc : c ≠ 0 := ne_of_gt firstAuxiliary_scale_pos
  have hX : X = scaleFactor c (frameFit M F) := firstAuxiliary_frame_scale s T
  have hi : Function.Injective (designImage X) := by
    rw [hX]
    exact scaleFactor_injective c (frameFit M F) hc h.rankH
  have hfit : factorProduct X h.Q = planeTarget 1 0 alpha M := by
    rw [hX, factorProduct_scale_left, h.rightFactors (initialH s)]
    funext i j
    simp only [planeTarget, one_mul, sub_zero]
    rfl
  refine ⟨injective_design_ne_zero (by omega) X hi, hi, hfit, ?_⟩
  intro he
  let i0 : Fin n := ⟨0, by omega⟩
  let ir : Fin n := ⟨r, hn⟩
  have ht : M i0 ir ≠ 0 := by
    change tensorContraction T (initialH s) i0 ir ≠ 0
    rw [initialH_contraction_entry (by omega) s]
    exact mul_ne_zero hT (signScalar_ne_zero s _)
  have hh := congrFun (congrFun he i0) ir
  have hz := factorProduct_frame_extra_row hn s X i0
  have hp : planeTarget 1 0 alpha M i0 ir = c * M i0 ir := by
    simp only [planeTarget, one_mul, sub_zero]
    rfl
  apply mul_ne_zero hc ht
  linarith only [hh, hz, hp]

def openingSecondState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : Factors n (width r) :=
  firstYState hr s (openingP s T) (openingR hr s T) (openingV s T)
    h.Q (factorAdjust h.Q (initialExtra s) h.c)

def firstAuxiliaryXState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : Factors n (width r) :=
  replaceSelected (auxiliaryBlock r 0 0) (openingSecondState hr s T h) (auxiliarySlotEquiv r hr 0 0)
    (frameFit (planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s))) (initialFrame s))

def firstAuxiliaryYState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : Factors n (width r) :=
  replaceSelected (auxiliaryBlock r 1 0) (firstAuxiliaryXState hr s T h) (auxiliarySlotEquiv r hr
    1 0) h.Q

def FirstAuxiliarySuccess {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : Prop :=
  let p := openingSecondState hr s T h
  let p1 := firstAuxiliaryXState hr s T h
  let p2 := firstAuxiliaryYState hr s T h
  let bx := auxiliaryBlock r 0 0
  let byBlock := auxiliaryBlock r 1 0
  (designInjective bx p ∧ uniqueMinimizer T bx p p1 ∧ residual T p1 < residual T p) ∧
  (designInjective byBlock p1 ∧ uniqueMinimizer T byBlock p1 p2 ∧ residual T p2 < residual T p1) ∧
  (∀ cost, ((blockUpdate T bx p).run cost).1 = some p1) ∧
  (∀ cost, ((blockUpdate T byBlock p1).run cost).1 = some p2) ∧
  ∀ i j t, T i j t - fitted p2 i j t =
    threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
      projectionFactor 0 (prepSlope 0) * tensorContraction T (initialH s) i j *
        (initialH s t - prepSlope 0 * initialG s t)

theorem OpeningCertificate.first_auxiliary_success {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) :
    FirstAuxiliarySuccess hr s T h := by
  obtain ⟨hX, hi, hQ, hc⟩ := h.first_auxiliary_conditions hr hn s T hT
  exact opening_to_first_auxiliary hr hn s T _ _ _ _ _ h.coordinate h.gFit h.uFit hX hi hQ hc

/-- One event certifies the opening two solves and the following first H pair for every sign
  choice. -/
theorem first_four_generic_certificate {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        ∃ h : OpeningCertificate hr s (inputTensor w), FirstAuxiliarySuccess hr s (inputTensor w)
          h := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ir : Fin n := ⟨r, hn⟩
  let i1 : Fin n := ⟨1, by omega⟩
  obtain ⟨No, hmo, hno, hgo⟩ := opening_generic_certificate hr hn base rho hrho
  obtain ⟨Ne, hme, hne, hge⟩ := smoothed_tensor_entry_nonzero (by omega : 0 < r)
    base rho hrho i0 ir i1
  refine ⟨No ∪ Ne, hmo.union hme, ?_, ?_⟩
  · apply le_antisymm ?_ bot_le
    calc
      smoothedLaw base rho (No ∪ Ne) ≤ smoothedLaw base rho No + smoothedLaw base rho Ne :=
        measure_union_le No Ne
      _ = 0 := by rw [hno, hne, zero_add]
  · intro w hw s
    have hwo : w ∉ No := fun h => hw (Or.inl h)
    have hwe : w ∉ Ne := fun h => hw (Or.inr h)
    obtain ⟨h⟩ := hgo w hwo s
    exact ⟨h, h.first_auxiliary_success hr hn s (inputTensor w) (hge w hwe)⟩

end Proof
