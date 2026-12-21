/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SignalSpaces

/-!
# Clearing the common spectral denominator in the recorded vector formulas
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def spectralDenominator {r : ℕ} (lambda : Fin r → ℝ) (t : ℝ) : ℝ :=
  ∏ i, (1 + t * lambda i)

def rationalSpectralVector {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (p lambda : Fin r → ℝ) (t : ℝ) : Fin n → ℝ :=
  designImage A (fun i => p i * lambda i / (1 + t * lambda i))

theorem spectralDenominator_ne_zero {r : ℕ} (lambda : Fin r → ℝ) (t : ℝ)
    (ht : ∀ i, 1 + t * lambda i ≠ 0) : spectralDenominator lambda t ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => ht i)

theorem spectralDenominator_factor {r : ℕ} (lambda : Fin r → ℝ) (t : ℝ) (i : Fin r) :
    spectralDenominator lambda t = (1 + t * lambda i) * (spectralEll lambda i).eval t := by
  rw [spectralEll_eval]
  exact (Finset.mul_prod_erase Finset.univ (fun j => 1 + t * lambda j)
    (Finset.mem_univ i)).symm

/-- The rational source vector is exactly its polynomial vector divided by the common product. -/
theorem rationalSpectralVector_eq {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (p lambda : Fin r → ℝ) (t : ℝ) (ht : ∀ i, 1 + t * lambda i ≠ 0) :
    rationalSpectralVector A p lambda t =
      fun v => (spectralDenominator lambda t)⁻¹ * spectralVector A p lambda t v := by
  have hD := spectralDenominator_ne_zero lambda t ht
  have hcoeff : (fun i => p i * lambda i / (1 + t * lambda i)) =
      (fun i => (spectralDenominator lambda t)⁻¹ *
        (p i * lambda i * (spectralEll lambda i).eval t)) := by
    funext i
    have he := spectralDenominator_factor lambda t i
    rw [inv_mul_eq_div]
    apply (eq_div_iff hD).mpr
    rw [he]
    calc
      _ = (p i * lambda i * (spectralEll lambda i).eval t) *
          ((1 + t * lambda i) / (1 + t * lambda i)) := by ring
      _ = _ := by rw [div_self (ht i), mul_one]
  unfold rationalSpectralVector
  rw [hcoeff, designImage_scale_input]
  rfl

/-- Every captured nonzero scalar remains nonzero after clearing this denominator. -/
theorem rational_capture_scale_ne_zero {r : ℕ} (lambda : Fin r → ℝ) (t c : ℝ)
    (ht : ∀ i, 1 + t * lambda i ≠ 0) (hc : c ≠ 0) :
    c / spectralDenominator lambda t ≠ 0 := by
  exact div_ne_zero hc (spectralDenominator_ne_zero lambda t ht)

end Proof
