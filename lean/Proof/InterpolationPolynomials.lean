/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalCycle
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Algebra.Operations

/-!
# The spectral interpolation polynomials

Section 5: ell_i(t)=product over m not equal to i of (1+t lambda_m). Distinct nonzero
ratios make these a scaled Lagrange basis of the polynomials of degree less than r.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Polynomial

noncomputable section

namespace Proof

def spectralNode {r : ℕ} (lambda : Fin r → ℝ) (i : Fin r) : ℝ := -(lambda i)⁻¹

def spectralEll {r : ℕ} (lambda : Fin r → ℝ) (i : Fin r) : ℝ[X] :=
  ∏ j ∈ (Finset.univ.erase i), (1+Polynomial.X*Polynomial.C (lambda j))

theorem spectralNode_injective {r : ℕ} (lambda : Fin r → ℝ)
    (hinj : Function.Injective lambda) : Function.Injective (spectralNode lambda) := by
  intro i j h
  apply hinj
  exact inv_injective (neg_injective h)

theorem spectralEll_eval {r : ℕ} (lambda : Fin r → ℝ) (i : Fin r) (t : ℝ) :
    (spectralEll lambda i).eval t = ∏ j ∈ (Finset.univ.erase i), (1+t*lambda j) := by
  simp only [spectralEll, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

theorem spectralEll_eval_other {r : ℕ} (lambda : Fin r → ℝ)
    (hnz : ∀ i, lambda i ≠ 0) (i j : Fin r) (hij : i ≠ j) :
    (spectralEll lambda i).eval (spectralNode lambda j) = 0 := by
  rw [spectralEll_eval, Finset.prod_eq_zero_iff]
  refine ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩, ?_⟩
  simp [spectralNode, hnz j]

theorem spectralEll_eval_self_ne_zero {r : ℕ} (lambda : Fin r → ℝ)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0) (i : Fin r) :
    (spectralEll lambda i).eval (spectralNode lambda i) ≠ 0 := by
  rw [spectralEll_eval, Finset.prod_ne_zero_iff]
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  have hl : lambda j ≠ lambda i := fun h => hji (hinj h)
  intro hz
  dsimp only [spectralNode] at hz
  field_simp [hnz i] at hz
  apply hl
  linarith

theorem spectralEll_ne_zero {r : ℕ} (lambda : Fin r → ℝ)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0) (i : Fin r) :
    spectralEll lambda i ≠ 0 := by
  intro h
  apply spectralEll_eval_self_ne_zero lambda hinj hnz i
  rw [h, Polynomial.eval_zero]

theorem spectralEll_natDegree_le {r : ℕ} (lambda : Fin r → ℝ) (i : Fin r) :
    (spectralEll lambda i).natDegree ≤ r-1 := by
  have hlin : ∀ j : Fin r,
      (1+Polynomial.X*Polynomial.C (lambda j) : ℝ[X]).natDegree ≤ 1 := by
    intro j
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact (Polynomial.natDegree_mul_le (p := (Polynomial.X : ℝ[X]))
        (q := Polynomial.C (lambda j))).trans (by simp)
  calc
    _ ≤ ∑ j ∈ (Finset.univ.erase i),
        (1+Polynomial.X*Polynomial.C (lambda j) : ℝ[X]).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ.erase i), 1 := Finset.sum_le_sum (fun j _ => hlin j)
    _ = r-1 := by simp

theorem spectralEll_degree_lt {r : ℕ} (hr : 1 ≤ r) (lambda : Fin r → ℝ)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0) (i : Fin r) :
    (spectralEll lambda i).degree < r := by
  apply (Polynomial.natDegree_lt_iff_degree_lt (spectralEll_ne_zero lambda hinj hnz i)).mp
  have hd := spectralEll_natDegree_le lambda i
  omega

/-- Each spectral polynomial is a nonzero scalar times the Lagrange basis at reciprocal nodes. -/
theorem spectralEll_eq_scaled_basis {r : ℕ} (hr : 1 ≤ r) (lambda : Fin r → ℝ)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0) (i : Fin r) :
    spectralEll lambda i = (spectralEll lambda i).eval (spectralNode lambda i) •
      Lagrange.basis Finset.univ (spectralNode lambda) i := by
  have hnode : Set.InjOn (spectralNode lambda) (↑(Finset.univ : Finset (Fin r))) :=
    (spectralNode_injective lambda hinj).injOn
  have hbdeg : (Lagrange.basis Finset.univ (spectralNode lambda) i).degree < r := by
    rw [Lagrange.degree_basis hnode (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show r-1 < r by omega)
  have hsdeg := (Polynomial.degree_smul_le
    ((spectralEll lambda i).eval (spectralNode lambda i))
    (Lagrange.basis Finset.univ (spectralNode lambda) i)).trans_lt hbdeg
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hnode
    (by simpa using spectralEll_degree_lt hr lambda hinj hnz i) (by simpa using hsdeg)
  intro j _
  by_cases hij : i = j
  · subst j
    simp only [Polynomial.eval_smul, Lagrange.eval_basis_self hnode (Finset.mem_univ i),
      smul_eq_mul, mul_one]
  · simp only [spectralEll_eval_other lambda hnz i j hij, Polynomial.eval_smul,
      Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), smul_eq_mul, mul_zero]

/-- The source's ell polynomials span every polynomial of degree less than r. -/
theorem spectralEll_spans_degreeLT {r : ℕ} (hr : 1 ≤ r) (lambda : Fin r → ℝ)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0) :
    Polynomial.degreeLT ℝ r ≤ Submodule.span ℝ (Set.range (spectralEll lambda)) := by
  let S := Submodule.span ℝ (Set.range (spectralEll lambda))
  have hb : ∀ i : Fin r, Lagrange.basis Finset.univ (spectralNode lambda) i ∈ S := by
    intro i
    have he := spectralEll_eq_scaled_basis hr lambda hinj hnz i
    have hn := spectralEll_eval_self_ne_zero lambda hinj hnz i
    have hrepr : Lagrange.basis Finset.univ (spectralNode lambda) i =
        ((spectralEll lambda i).eval (spectralNode lambda i))⁻¹ • spectralEll lambda i := by
      calc
        _ = ((spectralEll lambda i).eval (spectralNode lambda i))⁻¹ •
            ((spectralEll lambda i).eval (spectralNode lambda i) •
              Lagrange.basis Finset.univ (spectralNode lambda) i) := by
                rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
        _ = _ := congrArg
          (fun p : ℝ[X] => ((spectralEll lambda i).eval (spectralNode lambda i))⁻¹ • p) he.symm
    rw [hrepr]
    exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  intro p hp
  have hd : p.degree < (Finset.univ : Finset (Fin r)).card := by
    simpa using Polynomial.mem_degreeLT.mp hp
  rw [Lagrange.eq_interpolate (spectralNode_injective lambda hinj).injOn hd,
    Lagrange.interpolate_apply]
  apply S.sum_mem
  intro i _
  rw [Polynomial.C_mul']
  exact S.smul_mem _ (hb i)

/-- Products of the spectral basis span every polynomial of degree at most 2r-2. -/
theorem spectralEll_products_span {r : ℕ} (hr : 1 ≤ r) (lambda : Fin r → ℝ)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0) :
    Polynomial.degreeLT ℝ (2*r-1) ≤ Submodule.span ℝ
      (Set.range (fun p : Fin r × Fin r => spectralEll lambda p.1*spectralEll lambda p.2)) := by
  let S := Submodule.span ℝ (Set.range (spectralEll lambda))
  let P := Submodule.span ℝ
    (Set.range (fun p : Fin r × Fin r => spectralEll lambda p.1*spectralEll lambda p.2))
  have hmul : S*S ≤ P := by
    change Submodule.span ℝ (Set.range (spectralEll lambda)) *
      Submodule.span ℝ (Set.range (spectralEll lambda)) ≤ P
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro q ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  rw [Polynomial.degreeLT_eq_span_X_pow]
  apply Submodule.span_le.mpr
  intro q hq
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
  have hk' : k < 2*r-1 := Finset.mem_range.mp hk
  let a := min k (r-1)
  let b := k-a
  have ha : a < r := by dsimp [a]; omega
  have hb : b < r := by dsimp [a, b]; omega
  have hab : a+b = k := by dsimp [a, b]; omega
  have hPa : (Polynomial.X : ℝ[X])^a ∈ S := by
    apply spectralEll_spans_degreeLT hr lambda hinj hnz
    apply Polynomial.mem_degreeLT.mpr
    exact (Polynomial.degree_X_pow_le a).trans_lt (by exact_mod_cast ha)
  have hPb : (Polynomial.X : ℝ[X])^b ∈ S := by
    apply spectralEll_spans_degreeLT hr lambda hinj hnz
    apply Polynomial.mem_degreeLT.mpr
    exact (Polynomial.degree_X_pow_le b).trans_lt (by exact_mod_cast hb)
  rw [← hab, pow_add]
  exact hmul (Submodule.mul_mem_mul hPa hPb)

end Proof
