/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalSpectralVectors
public import Proof.RecordedColumns

/-!
# Converting the actual rational capture formulas to the interpolation family
-/

@[expose] public section

noncomputable section

namespace Proof

/-- Every first-family capture is the required nonzero-scaled polynomial f product. -/
theorem rational_first_recorded_product {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (p lambda : Fin r → ℝ) (f : Fin n → ℝ) (t c : ℝ)
    (ht : ∀ a, 1 + t * lambda a ≠ 0) :
    outerMatrix (fun i => c * rationalSpectralVector A p lambda t i) f =
      (c / spectralDenominator lambda t) • fSpectralMatrix A p lambda f t := by
  rw [rationalSpectralVector_eq A p lambda t ht]
  funext i j
  simp only [outerMatrix, fSpectralMatrix, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Every later capture is the precise mixed f/spectral product used by final interpolation. -/
theorem rational_later_recorded_product {n r : ℕ} (A B : Fin n → Fin r → ℝ)
    (p q lambda : Fin r → ℝ) (f : Fin n → ℝ) (t c d : ℝ)
    (ht : ∀ a, 1 + t * lambda a ≠ 0) :
    outerMatrix (fun i => c * rationalSpectralVector A p lambda t i)
      (fun j => f j + d * rationalSpectralVector B q lambda t j) =
      (c / spectralDenominator lambda t) • fSpectralMatrix A p lambda f t +
        (c * d / (spectralDenominator lambda t) ^ 2) • spectralMatrix A B p q lambda t := by
  rw [rationalSpectralVector_eq A p lambda t ht, rationalSpectralVector_eq B q lambda t ht]
  funext i j
  simp only [outerMatrix, fSpectralMatrix, spectralMatrix, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

theorem rational_later_scale_ne_zero {r : ℕ} (lambda : Fin r → ℝ) (t c d : ℝ)
    (ht : ∀ a, 1 + t * lambda a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    c * d / (spectralDenominator lambda t) ^ 2 ≠ 0 := by
  exact div_ne_zero (mul_ne_zero hc hd)
    (pow_ne_zero 2 (spectralDenominator_ne_zero lambda t ht))

end Proof
