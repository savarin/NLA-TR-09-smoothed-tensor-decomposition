/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PolynomialNullSet

/-!
# Explicit nonzero polynomials for input tensor entries

Every tensor coordinate is a polynomial in the actual perturbed factor entries. A one-column
witness proves that polynomial nonzero, so its zero set is null for every allowed Gaussian law.
-/

@[expose] public section

open scoped BigOperators NNReal

noncomputable section

namespace Proof

def tensorEntryPolynomial {n r : ℕ} (i j t : Fin n) : MvPolynomial (Entry n r) ℝ :=
  ∑ a : Fin r, MvPolynomial.X (0, i, a) * MvPolynomial.X (1, j, a) * MvPolynomial.X (2, t, a)

theorem tensorEntryPolynomial_eval {n r : ℕ} (i j t : Fin n) (w : Draw n r) :
    MvPolynomial.eval w (tensorEntryPolynomial (r := r) i j t) = inputTensor w i j t := by
  simp only [tensorEntryPolynomial, map_sum, map_mul, MvPolynomial.eval_X, inputTensor]

/-- Repeated or zero signal columns are allowed in this single-polynomial witness. -/
theorem tensorEntryPolynomial_ne_zero {n r : ℕ} (hr : 0 < r) (i j t : Fin n) :
    tensorEntryPolynomial (r := r) i j t ≠ 0 := by
  classical
  let a0 : Fin r := ⟨0, hr⟩
  let w : Draw n r := fun e => if e.2.2 = a0 then 1 else 0
  have hT : inputTensor w i j t = 1 := by
    have he : ∀ a : Fin r, w (0, i, a) * w (1, j, a) * w (2, t, a) =
        if a = a0 then 1 else 0 := by
      intro a
      by_cases ha : a = a0 <;> simp only [w, ha, ite_true, ite_false, one_mul, zero_mul]
    simp only [inputTensor, he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  intro hz
  have he := tensorEntryPolynomial_eval i j t w
  rw [hz, map_zero, hT] at he
  norm_num at he

/-- An actual input entry is nonzero off one measurable Gaussian null set. -/
theorem smoothed_tensor_entry_nonzero {n r : ℕ} (hr : 0 < r) (base : Factors n r)
    (rho : ℝ≥0) (hrho : 0 < rho) (i j t : Fin n) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → inputTensor w i j t ≠ 0 := by
  let p := tensorEntryPolynomial (r := r) i j t
  have hp : p ≠ 0 := tensorEntryPolynomial_ne_zero hr i j t
  have hn : 0 < n := by have hi := i.isLt; omega
  refine ⟨{w | MvPolynomial.eval w p = 0}, polynomial_zero_set_measurable p,
    smoothed_polynomial_zero_set_null hn base rho hrho p hp, ?_⟩
  intro w hw
  simpa only [Set.mem_ofPred_eq, p, tensorEntryPolynomial_eval] using hw

end Proof
