/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FinalActualFromPlane
public import Proof.RecordedProductFormulas

/-!
# The frozen final solve directly from the source rational capture formulas
-/

@[expose] public section

noncomputable section

namespace Proof

def RationalCaptured {n r : ℕ} (hr : 2 ≤ r) (state : Factors n (width r))
    (A B : Fin n → Fin r → ℝ) (p q lambda : Fin r → ℝ) (f : Fin n → ℝ)
    (first : Fin r → ℝ) (later : Fin (2 * r - 1) → ℝ)
    (c : Fin r → ℝ) (cl dl : Fin (2 * r - 1) → ℝ) : Prop :=
  (∀ j i, state 0 i (finalRecordedEquiv r hr (.inl j)).val =
      c j * rationalSpectralVector A p lambda (first j) i ∧
    state 1 i (finalRecordedEquiv r hr (.inl j)).val = f i) ∧
  (∀ j i, state 0 i (finalRecordedEquiv r hr (.inr j)).val =
      cl j * rationalSpectralVector A p lambda (later j) i ∧
    state 1 i (finalRecordedEquiv r hr (.inr j)).val =
      f i + dl j * rationalSpectralVector B q lambda (later j) i)

/-- The source's physical capture formulas supply every recorded-product interpolation premise. -/
theorem final_from_rational_captures {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (w : Draw n r) (h : OpeningCertificate hr s (inputTensor w))
    (state : Factors n (width r)) (theta : ℝ) (htheta : 0 < theta)
    (herror : ∀ i j t, inputTensor w i j t - fitted state i j t =
      threeSliceRemainder (inputTensor w) (initialG s) (initialH s) (initialU s) i j t +
        theta * tensorContraction (inputTensor w) (initialH s) i j * initialH s t)
    (p q lambda : Fin r → ℝ) (hp : ∀ a, p a ≠ 0) (hq : ∀ a, q a ≠ 0)
    (hinj : Function.Injective lambda) (hnz : ∀ a, lambda a ≠ 0)
    (first : Fin r → ℝ) (hfirst : Function.Injective first)
    (later : Fin (2 * r - 1) → ℝ) (hlater : Function.Injective later)
    (hdf : ∀ j a, 1 + first j * lambda a ≠ 0)
    (hdl : ∀ j a, 1 + later j * lambda a ≠ 0)
    (c : Fin r → ℝ) (cl dl : Fin (2 * r - 1) → ℝ)
    (hc : ∀ a, c a ≠ 0) (hcl : ∀ a, cl a ≠ 0) (hdl0 : ∀ a, dl a ≠ 0)
    (hcap : RationalCaptured hr state (drawMatrix w 0) (drawMatrix w 1)
      p q lambda (initialExtra s) first later c cl dl) :
    ∃ next, ActualStep (inputTensor w) (finalBlock r) state next ∧
      residual (inputTensor w) next = 0 := by
  let k := fun j => c j / spectralDenominator lambda (first j)
  let mu := fun j => cl j / spectralDenominator lambda (later j)
  let eta := fun j => cl j * dl j / (spectralDenominator lambda (later j)) ^ 2
  have hk : ∀ j, k j ≠ 0 := fun j =>
    rational_capture_scale_ne_zero lambda (first j) (c j) (hdf j) (hc j)
  have heta : ∀ j, eta j ≠ 0 := fun j =>
    rational_later_scale_ne_zero lambda (later j) (cl j) (dl j) (hdl j) (hcl j) (hdl0 j)
  apply final_actual_from_plane hr hn s w h state theta htheta herror p q lambda hp hq
    hinj hnz first hfirst later hlater k mu eta hk heta
  intro a
  have hselected : selectedZColumn (finalBlock r).columns state (finalRecordedEquiv r hr a).val =
      outerMatrix (fun i => state 0 i (finalRecordedEquiv r hr a).val)
        (fun j => state 1 j (finalRecordedEquiv r hr a).val) := by
    funext i j
    simp only [selectedZColumn, (finalRecordedEquiv r hr a).property, ite_true, outerMatrix]
  rw [hselected]
  rcases a with j | j
  · have hx : (fun i => state 0 i (finalRecordedEquiv r hr (.inl j)).val) =
        fun i => c j * rationalSpectralVector (drawMatrix w 0) p lambda (first j) i :=
      funext (fun i => (hcap.1 j i).1)
    have hy : (fun i => state 1 i (finalRecordedEquiv r hr (.inl j)).val) = initialExtra s :=
      funext (fun i => (hcap.1 j i).2)
    rw [hx, hy]
    exact rational_first_recorded_product (drawMatrix w 0) p lambda (initialExtra s)
      (first j) (c j) (hdf j)
  · have hx : (fun i => state 0 i (finalRecordedEquiv r hr (.inr j)).val) =
        fun i => cl j * rationalSpectralVector (drawMatrix w 0) p lambda (later j) i :=
      funext (fun i => (hcap.2 j i).1)
    have hy : (fun i => state 1 i (finalRecordedEquiv r hr (.inr j)).val) =
        fun i => initialExtra s i + dl j * rationalSpectralVector (drawMatrix w 1) q lambda
          (later j) i := funext (fun i => (hcap.2 j i).2)
    rw [hx, hy]
    exact rational_later_recorded_product (drawMatrix w 0) (drawMatrix w 1) p q lambda
      (initialExtra s) (later j) (cl j) (dl j) (hdl j)

end Proof
