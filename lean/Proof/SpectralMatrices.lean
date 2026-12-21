/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralVectors

/-!
# Spectral matrix samples

Section 5: the 2r - 1 matrices X(t_j) Y(t_j) transpose are independent. Entrywise Lagrange
interpolation also places every X(t) Y(t) transpose in their span.
-/

@[expose] public section

open scoped BigOperators
open Polynomial

noncomputable section

namespace Proof

def spectralMatrix {n r : ℕ} (A B : Fin n → Fin r → ℝ) (p q lambda : Fin r → ℝ) (t : ℝ) :
    PlaneMatrix n := outerMatrix (spectralVector A p lambda t) (spectralVector B q lambda t)

/-- The spectral matrix evaluations have no nontrivial linear relation. -/
theorem spectralMatrix_relation_zero {n r : ℕ} (hr : 1 ≤ r) (A B : Fin n → Fin r → ℝ)
    (hA : Function.Injective (designImage A)) (hB : Function.Injective (designImage B))
    (p q lambda : Fin r → ℝ) (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (nodes : Fin (2 * r - 1) → ℝ) (hnodes : Function.Injective nodes)
    (weights : Fin (2 * r - 1) → ℝ)
    (hzero : (fun i k => ∑ j, weights j * spectralMatrix A B p q lambda (nodes j) i k) = 0) :
    weights = 0 := by
  let K := fun j : Fin (2 * r - 1) => fun l s =>
    (p l * lambda l * (spectralEll lambda l).eval (nodes j)) *
      (q s * lambda s * (spectralEll lambda s).eval (nodes j))
  have hK : ∀ j, bilinearImage A B (K j) = spectralMatrix A B p q lambda (nodes j) := by
    intro j
    exact (outer_designImage A B _ _).symm
  have he : bilinearImage A B (fun l s => ∑ j, weights j * K j l s) = 0 := by
    rw [bilinearImage_weighted_sum]
    simp_rw [hK]
    exact hzero
  have hc : (fun l s => ∑ j, weights j * K j l s) = 0 :=
    bilinearImage_injective A B hA hB (he.trans (bilinearImage_zero A B).symm)
  apply spectral_product_samples_separate hr lambda hinj hnz nodes hnodes weights
  intro l s
  have hl := congrFun (congrFun hc l) s
  have hh : (p l * lambda l * q s * lambda s) *
      (∑ j, weights j * ((spectralEll lambda l) * (spectralEll lambda s)).eval (nodes j)) = 0 := by
    rw [Finset.mul_sum]
    convert hl using 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [K, Polynomial.eval_mul]
    ring
  exact (mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hp l) (hnz l)) (hq s)) (hnz s))

/-- Entrywise polynomial interpolation supplies one common set of scalar reconstruction weights. -/
theorem polynomialMatrix_interpolation {n m : ℕ} (nodes : Fin m → ℝ)
    (hnodes : Function.Injective nodes) (P : Fin n → Fin n → ℝ[X])
    (hdeg : ∀ i j, (P i j).degree < m) (t : ℝ) :
    (fun i j => (P i j).eval t) = ∑ k : Fin m,
      (Lagrange.basis Finset.univ nodes k).eval t • (fun i j => (P i j).eval (nodes k)) := by
  funext i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hd : (P i j).degree < (Finset.univ : Finset (Fin m)).card := by simpa using hdeg i j
  have he := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate hnodes.injOn hd)
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem polynomialMatrix_eval_mem_span {n m : ℕ} (nodes : Fin m → ℝ)
    (hnodes : Function.Injective nodes) (P : Fin n → Fin n → ℝ[X])
    (hdeg : ∀ i j, (P i j).degree < m) (t : ℝ) :
    (fun i j => (P i j).eval t) ∈ Submodule.span ℝ
      (Set.range (fun k : Fin m => (fun i j => (P i j).eval (nodes k)))) := by
  rw [polynomialMatrix_interpolation nodes hnodes P hdeg t]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

def spectralCoordinate {n r : ℕ} (A : Fin n → Fin r → ℝ) (p lambda : Fin r → ℝ)
    (i : Fin n) : ℝ[X] := ∑ l, (A i l * p l * lambda l) • spectralEll lambda l

theorem spectralCoordinate_eval {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (p lambda : Fin r → ℝ) (i : Fin n) (t : ℝ) :
    (spectralCoordinate A p lambda i).eval t = spectralVector A p lambda t i := by
  simp only [spectralCoordinate, Polynomial.eval_finsetSum, Polynomial.eval_smul,
    smul_eq_mul, spectralVector, designImage]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem spectralCoordinate_degree_lt {n r : ℕ} (hr : 1 ≤ r)
    (A : Fin n → Fin r → ℝ) (p lambda : Fin r → ℝ)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0) (i : Fin n) :
    (spectralCoordinate A p lambda i).degree < r := by
  apply Polynomial.mem_degreeLT.mp
  apply (Polynomial.degreeLT ℝ r).sum_mem
  intro l _
  apply Submodule.smul_mem
  exact Polynomial.mem_degreeLT.mpr (spectralEll_degree_lt hr lambda hinj hnz l)

/-- Multiplying two polynomials of degree less than r gives degree less than 2r - 1. -/
theorem polynomial_product_degree_lt {r : ℕ} (hr : 1 ≤ r) (p q : ℝ[X])
    (hp : p.degree < r) (hq : q.degree < r) : (p * q).degree < ((2 * r - 1 : ℕ) : WithBot ℕ) := by
  have hpn : p.natDegree ≤ r - 1 := by
    by_cases hz : p = 0
    · simp [hz]
    · have h := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hp
      omega
  have hqn : q.natDegree ≤ r - 1 := by
    by_cases hz : q = 0
    · simp [hz]
    · have h := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hq
      omega
  have hn : (p * q).natDegree < 2 * r - 1 := by
    have h := (Polynomial.natDegree_mul_le (p := p) (q := q)).trans (Nat.add_le_add hpn hqn)
    omega
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hn)

/-- Every spectral matrix lies in the span of its 2r - 1 distinct node evaluations. -/
theorem spectralMatrix_mem_sample_span {n r : ℕ} (hr : 1 ≤ r) (A B : Fin n → Fin r → ℝ)
    (p q lambda : Fin r → ℝ) (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (nodes : Fin (2 * r - 1) → ℝ) (hnodes : Function.Injective nodes) (t : ℝ) :
    spectralMatrix A B p q lambda t ∈ Submodule.span ℝ
      (Set.range (fun j => spectralMatrix A B p q lambda (nodes j))) := by
  let P := fun i j => spectralCoordinate A p lambda i * spectralCoordinate B q lambda j
  have he : ∀ t, (fun i j => (P i j).eval t) = spectralMatrix A B p q lambda t := by
    intro t
    funext i j
    simp only [P, Polynomial.eval_mul, spectralCoordinate_eval, spectralMatrix, outerMatrix]
  have hd : ∀ i j, (P i j).degree < ((2 * r - 1 : ℕ) : WithBot ℕ) := by
    intro i j
    exact polynomial_product_degree_lt hr _ _
      (spectralCoordinate_degree_lt hr A p lambda hinj hnz i)
      (spectralCoordinate_degree_lt hr B q lambda hinj hnz j)
  have hm := polynomialMatrix_eval_mem_span nodes hnodes P hd t
  rw [he t] at hm
  have hsamples : (fun k : Fin (2 * r - 1) => (fun i j => (P i j).eval (nodes k))) =
      (fun k => spectralMatrix A B p q lambda (nodes k)) := by
    funext k
    exact he (nodes k)
  rw [hsamples] at hm
  exact hm

/-- The spectral matrix samples span each individual diagonal signal outer product. -/
theorem diagonal_signal_mem_spectral_span {n r : ℕ} (hr : 1 ≤ r)
    (A B : Fin n → Fin r → ℝ) (p q lambda : Fin r → ℝ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (nodes : Fin (2 * r - 1) → ℝ) (hnodes : Function.Injective nodes) (i : Fin r) :
    outerMatrix (fun v => A v i) (fun v => B v i) ∈ Submodule.span ℝ
      (Set.range (fun j => spectralMatrix A B p q lambda (nodes j))) := by
  let c := (spectralEll lambda i).eval (spectralNode lambda i)
  let k := (p i*lambda i*c)*(q i*lambda i*c)
  have hc : c ≠ 0 := spectralEll_eval_self_ne_zero lambda hinj hnz i
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hp i) (hnz i)) hc)
    (mul_ne_zero (mul_ne_zero (hq i) (hnz i)) hc)
  have he : spectralMatrix A B p q lambda (spectralNode lambda i) =
      k • outerMatrix (fun v => A v i) (fun v => B v i) := by
    unfold spectralMatrix
    rw [spectralVector_at_node A p lambda hnz i, spectralVector_at_node B q lambda hnz i]
    funext v w
    simp only [outerMatrix, Pi.smul_apply, smul_eq_mul]
    dsimp only [k, c]
    ring
  have hm := spectralMatrix_mem_sample_span hr A B p q lambda hinj hnz nodes hnodes
    (spectralNode lambda i)
  have hscale : k⁻¹ • spectralMatrix A B p q lambda (spectralNode lambda i) =
      outerMatrix (fun v => A v i) (fun v => B v i) := by
    rw [he, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hs := (Submodule.span ℝ
    (Set.range (fun j => spectralMatrix A B p q lambda (nodes j)))).smul_mem k⁻¹ hm
  rw [hscale] at hs
  exact hs

/-- Every diagonal signal slice is in the span needed by the final interpolation block. -/
theorem signalSlice_mem_spectral_span {n r : ℕ} (hr : 1 ≤ r)
    (A B : Matrix (Fin n) (Fin r) ℝ) (p q lambda : Fin r → ℝ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (nodes : Fin (2 * r - 1) → ℝ) (hnodes : Function.Injective nodes) (d : Fin r → ℝ) :
    signalSlice A B d ∈ Submodule.span ℝ
      (Set.range (fun j => spectralMatrix A B p q lambda (nodes j))) := by
  have he : signalSlice A B d = ∑ i, d i • outerMatrix (fun v => A v i) (fun v => B v i) := by
    funext v w
    simp only [signalSlice_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outerMatrix]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _
    (diagonal_signal_mem_spectral_span hr A B p q lambda hp hq hinj hnz nodes hnodes i)

end Proof
