/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SlicePolynomials

/-!
# Polynomial tests for distinct signed slice ratios
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

def sliceCrossPolynomial {n r : ℕ} (hn : 1 < n) (s : Signs r) (a b : Fin r) :
    MvPolynomial (Entry n r) ℝ :=
  sliceWeightPolynomial s ⟨r + 1, by omega⟩ ⟨0, by omega⟩ a *
    sliceWeightPolynomial s ⟨r + 2, by omega⟩ ⟨1, hn⟩ b -
  sliceWeightPolynomial s ⟨r + 2, by omega⟩ ⟨1, hn⟩ a *
    sliceWeightPolynomial s ⟨r + 1, by omega⟩ ⟨0, by omega⟩ b

theorem sliceCrossPolynomial_eval {n r : ℕ} (hn : 1 < n) (s : Signs r)
    (a b : Fin r) (w : Draw n r) :
    MvPolynomial.eval w (sliceCrossPolynomial hn s a b) =
      contractionWeights (drawMatrix w 2) (initialG s) a *
        contractionWeights (drawMatrix w 2) (initialH s) b -
      contractionWeights (drawMatrix w 2) (initialH s) a *
        contractionWeights (drawMatrix w 2) (initialG s) b := by
  simp only [sliceCrossPolynomial, map_sub, map_mul, sliceWeightPolynomial_eval]
  rfl

/-- Two signal columns can be assigned different h/g ratios, so the cross test is nonzero. -/
theorem sliceCrossPolynomial_ne_zero {n r : ℕ} (hn : 1 < n) (s : Signs r)
    (a b : Fin r) (hab : a ≠ b) : sliceCrossPolynomial hn s a b ≠ 0 := by
  let w : Draw n r := fun e => if e.2.1.val = 0 then signScalar s ⟨r + 1, by omega⟩
    else if e.2.1.val = 1 ∧ e.2.2 = a then signScalar s ⟨r + 2, by omega⟩ else 0
  have he : MvPolynomial.eval w (sliceCrossPolynomial hn s a b) = -1 := by
    simp [sliceCrossPolynomial, sliceWeightPolynomial, w, Ne.symm hab,
      ← pow_two, signScalar_sq]
  intro hz
  rw [hz, map_zero] at he
  norm_num at he

/-- One common Gaussian event separates all ratios for every allowed sign string. -/
theorem slice_cross_generic {n r : ℕ} (hn : 1 < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r, ∀ a b : Fin r, a ≠ b →
        contractionWeights (drawMatrix w 2) (initialG s) a *
          contractionWeights (drawMatrix w 2) (initialH s) b -
        contractionWeights (drawMatrix w 2) (initialH s) a *
          contractionWeights (drawMatrix w 2) (initialG s) b ≠ 0 := by
  let p := fun q : Signs r × {ab : Fin r × Fin r // ab.1 ≠ ab.2} =>
    sliceCrossPolynomial hn q.1 q.2.val.1 q.2.val.2
  have hp : ∀ q, p q ≠ 0 := fun q =>
    sliceCrossPolynomial_ne_zero hn q.1 _ _ q.2.property
  obtain ⟨N, hm, hnull, hg⟩ := smoothed_polynomial_family_event (by omega : 0 < n)
    base rho hrho p hp
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw s a b hab
  have he := hg w hw (s, ⟨(a, b), hab⟩)
  change MvPolynomial.eval w (sliceCrossPolynomial hn s a b) ≠ 0 at he
  rw [sliceCrossPolynomial_eval] at he
  exact he

end Proof
