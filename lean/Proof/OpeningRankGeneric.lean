/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.OpeningWitness

/-!
# One Gaussian event gives all opening matrix ranks for all signs

The fixed first-r-row minor is nonzero at the corrected witness for P, R0 and T(h)F.
The finite family includes every initialization sign string before choosing the exceptional set.
-/

@[expose] public section

open scoped NNReal

noncomputable section

namespace Proof

def firstRows {n r : ℕ} (hn : r ≤ n) : Fin r → Fin n :=
  fun i => ⟨i.val, by have hi := i.isLt; omega⟩

def coordinateFrame {n r : ℕ} (_hn : r ≤ n) : Fin n → Fin r → ℝ :=
  fun i a => if i.val = a.val then 1 else 0

theorem coordinateFrame_minor {n r : ℕ} (hn : r ≤ n) :
    (Matrix.of fun i a => coordinateFrame hn (firstRows hn i) a) =
      (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext i a
  simp only [coordinateFrame, firstRows, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> simp_all

def openingTestPolynomial {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (j : Fin 3) :
    Fin n → Fin r → MvPolynomial (Entry n r) ℝ :=
  ![openingPPolynomial s, openingRPolynomial hr s, openingHPolynomial s] j

/-- A single corrected witness realizes the identity selected minor for all three tests. -/
theorem opening_minor_witness {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r) :
    ∃ w : Draw n r, ∀ j : Fin 3,
      Matrix.det (Matrix.of fun i a =>
        polynomialMatrixEval (openingTestPolynomial hr s j) w (firstRows hn.le i) a) ≠ 0 := by
  obtain ⟨w, hP, hR, hH⟩ := opening_witness_matrices hr hn s (coordinateFrame hn.le)
  refine ⟨w, ?_⟩
  intro j
  have he : polynomialMatrixEval (openingTestPolynomial hr s j) w = coordinateFrame hn.le := by
    fin_cases j
    · exact hP
    · exact hR
    · exact hH
  have hm : (Matrix.of fun i a =>
      polynomialMatrixEval (openingTestPolynomial hr s j) w (firstRows hn.le i) a) =
        (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [he]
    exact coordinateFrame_minor hn.le
  rw [hm, Matrix.det_one]
  exact one_ne_zero

/-- All three opening matrices have full column rank on one event common to every sign choice. -/
theorem opening_ranks_generic {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        Function.Injective (designImage
          (frameFit (tensorContraction (inputTensor w) (initialG s)) (initialFrame s))) ∧
        Function.Injective (designImage
          (firstXTargetU (tensorContraction (inputTensor w) (initialG s))
            (tensorContraction (inputTensor w) (initialU s)) (initialFrame s) (firstIndex r hr))) ∧
        Function.Injective (designImage
          (frameFit (tensorContraction (inputTensor w) (initialH s)) (initialFrame s))) := by
  let J := Signs r × Fin 3
  let D := fun j : J => openingTestPolynomial (n := n) hr j.1 j.2
  have hw : ∀ j : J, ∃ w : Draw n r,
      Matrix.det (Matrix.of fun i a => polynomialMatrixEval (D j) w (firstRows hn.le i) a) ≠ 0 := by
    intro j
    obtain ⟨w, hw⟩ := opening_minor_witness hr hn j.1
    exact ⟨w, hw j.2⟩
  obtain ⟨N, hm, hnull, hgood⟩ := polynomial_design_family_event (by omega : 0 < n)
    base rho hrho (fun _ : J => r) D (fun _ => firstRows hn.le) hw
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw s
  have hP := hgood w hw (s, 0)
  have hR := hgood w hw (s, 1)
  have hH := hgood w hw (s, 2)
  change Function.Injective (designImage (polynomialMatrixEval (openingPPolynomial s) w)) at hP
  change Function.Injective (designImage (polynomialMatrixEval (openingRPolynomial hr s) w)) at hR
  change Function.Injective (designImage (polynomialMatrixEval (openingHPolynomial s) w)) at hH
  rw [openingPPolynomial_eval] at hP
  rw [openingRPolynomial_eval] at hR
  rw [openingHPolynomial_eval] at hH
  exact ⟨hP, hR, hH⟩

end Proof
