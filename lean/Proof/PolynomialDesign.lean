/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstXGeneric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial minor witnesses give generic full column rank

A nonzero selected minor is a nonzero polynomial in the actual smoothed entries. Each
member of a countable family may use its own witness; one common Gaussian null set excludes all
  failures.
-/

@[expose] public section

open scoped NNReal

noncomputable section

namespace Proof

def polynomialMatrixEval {n r d : ℕ} (D : Fin n → Fin d → MvPolynomial (Entry n r) ℝ)
    (w : Draw n r) : Fin n → Fin d → ℝ := fun i a => MvPolynomial.eval w (D i a)

def polynomialMinor {n r d : ℕ} (D : Fin n → Fin d → MvPolynomial (Entry n r) ℝ)
    (rows : Fin d → Fin n) : MvPolynomial (Entry n r) ℝ :=
  Matrix.det (Matrix.of fun i a => D (rows i) a)

theorem polynomialMinor_eval {n r d : ℕ} (D : Fin n → Fin d → MvPolynomial (Entry n r) ℝ)
    (rows : Fin d → Fin n) (w : Draw n r) :
    MvPolynomial.eval w (polynomialMinor D rows) =
      Matrix.det (Matrix.of fun i a => polynomialMatrixEval D w (rows i) a) := by
  unfold polynomialMinor
  rw [RingHom.map_det]
  rfl

/-- A single nonzero evaluation certifies that the determinant test is not the zero polynomial. -/
theorem polynomialMinor_ne_zero {n r d : ℕ} (D : Fin n → Fin d → MvPolynomial (Entry n r) ℝ)
    (rows : Fin d → Fin n) (w : Draw n r)
    (hw : Matrix.det (Matrix.of fun i a => polynomialMatrixEval D w (rows i) a) ≠ 0) :
    polynomialMinor D rows ≠ 0 := by
  intro hz
  have he := polynomialMinor_eval D rows w
  rw [hz, map_zero] at he
  exact hw he.symm

/-- An invertible selected square minor forces the entire rectangular design to be injective. -/
theorem designImage_injective_of_minor {n d : ℕ} (D : Fin n → Fin d → ℝ)
    (rows : Fin d → Fin n)
    (hdet : Matrix.det (Matrix.of fun i a => D (rows i) a) ≠ 0) :
    Function.Injective (designImage D) := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i a => D (rows i) a
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hi : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hu
  intro x y he
  apply hi
  funext i
  exact congrFun he (rows i)

/-- Arbitrary-mean smoothing simultaneously avoids every minor with a concrete nonzero witness. -/
theorem polynomial_design_family_event {n r : ℕ} {J : Type} [Countable J]
    (hn : 0 < n) (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (d : J → ℕ) (D : (j : J) → Fin n → Fin (d j) → MvPolynomial (Entry n r) ℝ)
    (rows : (j : J) → Fin (d j) → Fin n)
    (hw : ∀ j, ∃ w : Draw n r,
      Matrix.det (Matrix.of fun i a => polynomialMatrixEval (D j) w (rows j i) a) ≠ 0) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ j, Function.Injective (designImage (polynomialMatrixEval (D j) w)) := by
  have hp : ∀ j, polynomialMinor (D j) (rows j) ≠ 0 := by
    intro j
    obtain ⟨w, hj⟩ := hw j
    exact polynomialMinor_ne_zero (D j) (rows j) w hj
  obtain ⟨N, hm, hnull, hgood⟩ := smoothed_polynomial_family_event hn base rho hrho
    (fun j => polynomialMinor (D j) (rows j)) hp
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw j
  apply designImage_injective_of_minor _ (rows j)
  have he := hgood w hw j
  rwa [polynomialMinor_eval] at he

end Proof
