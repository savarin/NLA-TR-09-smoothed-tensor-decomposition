/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.InterpolationPolynomials

/-!
# Independence of polynomial evaluation samples

A linear relation on samples that annihilates a spanning family of low-degree polynomials
also annihilates each nodal Lagrange polynomial. Consequently every relation coefficient is zero.
-/

@[expose] public section

open scoped BigOperators
open Polynomial

noncomputable section

namespace Proof

def sampleFunctional {m : ℕ} (nodes weights : Fin m → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∑ j, weights j * p.eval (nodes j)
  map_add' p q := by
    simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Samples at m distinct nodes are separated by any family spanning degree less than m. -/
theorem polynomial_samples_separate {m : ℕ} {I : Type} (nodes : Fin m → ℝ)
    (hnodes : Function.Injective nodes) (family : I → ℝ[X])
    (hspan : Polynomial.degreeLT ℝ m ≤ Submodule.span ℝ (Set.range family))
    (weights : Fin m → ℝ)
    (hzero : ∀ i, (∑ j, weights j * (family i).eval (nodes j)) = 0) : weights = 0 := by
  classical
  let L := sampleFunctional nodes weights
  have hker : Submodule.span ℝ (Set.range family) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro p ⟨i, rfl⟩
    exact hzero i
  funext j
  have hm : 0 < m := by have hj := j.isLt; omega
  have hb : Lagrange.basis Finset.univ nodes j ∈ Polynomial.degreeLT ℝ m := by
    apply Polynomial.mem_degreeLT.mpr
    rw [Lagrange.degree_basis hnodes.injOn (Finset.mem_univ j)]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show m-1 < m by omega)
  have hval : L (Lagrange.basis Finset.univ nodes j) = 0 := hker (hspan hb)
  have he : L (Lagrange.basis Finset.univ nodes j) = weights j := by
    change (∑ i, weights i * (Lagrange.basis Finset.univ nodes j).eval (nodes i)) = weights j
    rw [Finset.sum_eq_single j]
    · rw [Lagrange.eval_basis_self hnodes.injOn (Finset.mem_univ j), mul_one]
    · intro i _ hij
      rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i), mul_zero]
    · simp
  exact he.symm.trans hval

/-- The r spectral coordinates distinguish a relation among r distinct evaluation nodes. -/
theorem spectral_samples_separate {r : ℕ} (hr : 1 ≤ r) (lambda : Fin r → ℝ)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (nodes : Fin r → ℝ) (hnodes : Function.Injective nodes) (weights : Fin r → ℝ)
    (hzero : ∀ i, (∑ j, weights j * (spectralEll lambda i).eval (nodes j)) = 0) : weights = 0 := by
  exact polynomial_samples_separate nodes hnodes (spectralEll lambda)
    (spectralEll_spans_degreeLT hr lambda hinj hnz) weights hzero

/-- The pairwise spectral products distinguish the 2r - 1 nodes of the final interpolation block. -/
theorem spectral_product_samples_separate {r : ℕ} (hr : 1 ≤ r) (lambda : Fin r → ℝ)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (nodes : Fin (2 * r - 1) → ℝ) (hnodes : Function.Injective nodes)
    (weights : Fin (2 * r - 1) → ℝ)
    (hzero : ∀ i l, (∑ j, weights j *
      ((spectralEll lambda i) * (spectralEll lambda l)).eval (nodes j)) = 0) : weights = 0 := by
  exact polynomial_samples_separate nodes hnodes
    (fun p : Fin r × Fin r => spectralEll lambda p.1 * spectralEll lambda p.2)
    (spectralEll_products_span hr lambda hinj hnz) weights (fun p => hzero p.1 p.2)

end Proof
