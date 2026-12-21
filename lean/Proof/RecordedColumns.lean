/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MixedColumns

/-!
# The recorded L-column products

Section 5: r products span the f part, and 2r-1 mixed products add independent spectral
matrix samples. Their common span contains every diagonal signal slice.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def fSpectralMatrix {n r : ℕ} (A : Fin n → Fin r → ℝ) (p lambda : Fin r → ℝ)
    (f : Fin n → ℝ) (t : ℝ) : PlaneMatrix n := outerMatrix (spectralVector A p lambda t) f

/-- The first r evaluations span every subsequent f outer product in the trajectory. -/
theorem fSpectralMatrix_mem_sample_span {n r : ℕ} (hr : 1 ≤ r) (A : Fin n → Fin r → ℝ)
    (p lambda : Fin r → ℝ) (f : Fin n → ℝ)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (nodes : Fin r → ℝ) (hnodes : Function.Injective nodes) (t : ℝ) :
    fSpectralMatrix A p lambda f t ∈ Submodule.span ℝ
      (Set.range (fun j => fSpectralMatrix A p lambda f (nodes j))) := by
  let P := fun i j => f j • spectralCoordinate A p lambda i
  have he : ∀ t, (fun i j => (P i j).eval t) = fSpectralMatrix A p lambda f t := by
    intro t
    funext i j
    simp only [P, Polynomial.eval_smul, smul_eq_mul, spectralCoordinate_eval,
      fSpectralMatrix, outerMatrix]
    exact mul_comm _ _
  have hd : ∀ i j, (P i j).degree < r := by
    intro i j
    exact (Polynomial.degree_smul_le _ _).trans_lt
      (spectralCoordinate_degree_lt hr A p lambda hinj hnz i)
  have hm := polynomialMatrix_eval_mem_span nodes hnodes P hd t
  rw [he t] at hm
  have hnodes' : (fun k : Fin r => (fun i j => (P i j).eval (nodes k))) =
      (fun k => fSpectralMatrix A p lambda f (nodes k)) := funext (fun k => he (nodes k))
  rw [hnodes'] at hm
  exact hm

def recordedProducts {n r : ℕ} (A B : Fin n → Fin r → ℝ) (p q lambda : Fin r → ℝ)
    (f : Fin n → ℝ) (first : Fin r → ℝ) (later : Fin (2 * r - 1) → ℝ)
    (k : Fin r → ℝ) (mu eta : Fin (2 * r - 1) → ℝ) : Fin r ⊕ Fin (2 * r - 1) → PlaneMatrix n :=
  Sum.elim (fun j => k j • fSpectralMatrix A p lambda f (first j))
    (fun j => mu j • fSpectralMatrix A p lambda f (later j)+
      eta j • spectralMatrix A B p q lambda (later j))

/-- The complete 3r-1 recorded products are linearly independent under the source conditions. -/
theorem recordedProducts_independent {n r : ℕ} (hr : 1 ≤ r)
    (A B : Fin n → Fin r → ℝ)
    (hA : Function.Injective (designImage A)) (hB : Function.Injective (designImage B))
    (p q lambda : Fin r → ℝ) (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (f : Fin n → ℝ) (hf : f ∉ Set.range (designImage B))
    (first : Fin r → ℝ) (hfirst : Function.Injective first)
    (later : Fin (2 * r - 1) → ℝ) (hlater : Function.Injective later)
    (k : Fin r → ℝ) (mu eta : Fin (2 * r - 1) → ℝ)
    (hk : ∀ i, k i ≠ 0) (heta : ∀ i, eta i ≠ 0) :
    LinearIndependent ℝ (recordedProducts A B p q lambda f first later k mu eta) := by
  let S := LinearMap.range (outerLinearMap f)
  let T := LinearMap.range (bilinearLinearMap A B)
  have hf0 : f ≠ 0 := by
    intro hz
    apply hf
    exact ⟨0, (designImage_zero B).trans hz.symm⟩
  have hF : LinearIndependent ℝ (fun j => fSpectralMatrix A p lambda f (first j)) := by
    have hv := spectralVectors_linearIndependent hr A hA p lambda hp hinj hnz first hfirst
    exact hv.map' (outerLinearMap f) (LinearMap.ker_eq_bot.mpr (outerLinearMap_injective f hf0))
  have hM := spectralMatrices_linearIndependent hr A B hA hB p q lambda hp hq hinj hnz
    later hlater
  apply mixed_columns_independent S T (outer_signal_spaces_disjoint A B f hf)
    (fun j => fSpectralMatrix A p lambda f (first j))
    (fun j => spectralMatrix A B p q lambda (later j))
    (fun j => mu j • fSpectralMatrix A p lambda f (later j)) k eta hF hM
  · intro j
    exact ⟨spectralVector A p lambda (first j), rfl⟩
  · intro j
    exact S.smul_mem _ ⟨spectralVector A p lambda (later j), rfl⟩
  · intro j
    refine ⟨fun l s =>
      (p l*lambda l*(spectralEll lambda l).eval (later j))*
        (q s*lambda s*(spectralEll lambda s).eval (later j)), ?_⟩
    exact (outer_designImage A B _ _).symm
  · exact hk
  · exact heta

/-- The complete recorded-product span contains every diagonal signal slice. -/
theorem recordedProducts_span_signal {n r : ℕ} (hr : 1 ≤ r)
    (A B : Matrix (Fin n) (Fin r) ℝ) (p q lambda : Fin r → ℝ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (f : Fin n → ℝ) (first : Fin r → ℝ) (hfirst : Function.Injective first)
    (later : Fin (2 * r - 1) → ℝ) (hlater : Function.Injective later)
    (k : Fin r → ℝ) (mu eta : Fin (2 * r - 1) → ℝ)
    (hk : ∀ i, k i ≠ 0) (heta : ∀ i, eta i ≠ 0) (d : Fin r → ℝ) :
    signalSlice A B d ∈ Submodule.span ℝ
      (Set.range (recordedProducts A B p q lambda f first later k mu eta)) := by
  have hU : ∀ j, mu j • fSpectralMatrix A p lambda f (later j) ∈
      Submodule.span ℝ (Set.range (fun i => fSpectralMatrix A p lambda f (first i))) := by
    intro j
    exact Submodule.smul_mem _ _
      (fSpectralMatrix_mem_sample_span hr A p lambda f hinj hnz first hfirst (later j))
  unfold recordedProducts
  rw [mixed_columns_span _ _ _ _ _ hU hk heta]
  have hm : (signalSlice A B d : PlaneMatrix n) ∈ Submodule.span ℝ
      (Set.range (fun j => spectralMatrix A B p q lambda (later j))) :=
    signalSlice_mem_spectral_span hr A B p q lambda hp hq hinj hnz later hlater d
  exact Submodule.mem_sup_right (M := PlaneMatrix n) hm

end Proof
