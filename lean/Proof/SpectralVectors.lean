/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.InterpolationSamples

/-!
# Independence of the sampled spectral vectors

Section 5: full-rank A and nonzero p_i lambda_i transfer polynomial sample independence
to X(t_1),...,X(t_r). The bilinear image lemma is used for the matrix samples M(t).
-/

@[expose] public section

open scoped BigOperators
open Polynomial

noncomputable section

namespace Proof

@[simp] theorem designImage_zero {n r : ℕ} (A : Fin n → Fin r → ℝ) :
    designImage A 0 = 0 := by
  funext i
  simp [designImage]

/-- Moving a finite weighted sum through the exact design image. -/
theorem designImage_weighted_sum {n r m : ℕ} (A : Fin n → Fin r → ℝ)
    (vectors : Fin m → Fin r → ℝ) (weights : Fin m → ℝ) :
    designImage A (fun l => ∑ j, weights j * vectors j l) =
      (fun i => ∑ j, weights j * designImage A (vectors j) i) := by
  funext i
  simp only [designImage, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

def spectralVector {n r : ℕ} (A : Fin n → Fin r → ℝ) (p lambda : Fin r → ℝ) (t : ℝ) :
    Fin n → ℝ := designImage A (fun l => p l * lambda l * (spectralEll lambda l).eval t)

/-- A relation among r sampled spectral vectors has only zero coefficients. -/
theorem spectralVector_relation_zero {n r : ℕ} (hr : 1 ≤ r) (A : Fin n → Fin r → ℝ)
    (hA : Function.Injective (designImage A)) (p lambda : Fin r → ℝ)
    (hp : ∀ i, p i ≠ 0) (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (nodes : Fin r → ℝ) (hnodes : Function.Injective nodes) (weights : Fin r → ℝ)
    (hzero : (fun i => ∑ j, weights j * spectralVector A p lambda (nodes j) i) = 0) :
    weights = 0 := by
  have he : designImage A (fun l => ∑ j,
      weights j * (p l * lambda l * (spectralEll lambda l).eval (nodes j))) = 0 := by
    rw [designImage_weighted_sum]
    exact hzero
  have hc : (fun l => ∑ j,
      weights j * (p l * lambda l * (spectralEll lambda l).eval (nodes j))) = 0 :=
    hA (he.trans (designImage_zero A).symm)
  apply spectral_samples_separate hr lambda hinj hnz nodes hnodes weights
  intro l
  have hl := congrFun hc l
  have hh : (p l * lambda l) * (∑ j, weights j * (spectralEll lambda l).eval (nodes j)) = 0 := by
    rw [Finset.mul_sum]
    convert hl using 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (hp l) (hnz l))

/-- The bilinear signal coordinates, represented without an inverse or tensor-product oracle. -/
def bilinearImage {n r : ℕ} (A B : Fin n → Fin r → ℝ) (K : Fin r → Fin r → ℝ) : PlaneMatrix n :=
  fun i j => designImage A (fun l => designImage B (K l) j) i

@[simp] theorem bilinearImage_zero {n r : ℕ} (A B : Fin n → Fin r → ℝ) :
    bilinearImage A B 0 = 0 := by
  funext i j
  simp [bilinearImage, designImage]

/-- The two full column ranks make all a_i b_l transpose coordinates identifiable. -/
theorem bilinearImage_injective {n r : ℕ} (A B : Fin n → Fin r → ℝ)
    (hA : Function.Injective (designImage A)) (hB : Function.Injective (designImage B)) :
    Function.Injective (bilinearImage A B) := by
  intro K L h
  funext l s
  have hcols : ∀ j, (fun l => designImage B (K l) j) =
      (fun l => designImage B (L l) j) := by
    intro j
    apply hA
    funext i
    exact congrFun (congrFun h i) j
  have hrow : designImage B (K l) = designImage B (L l) := by
    funext j
    exact congrFun (hcols j) l
  exact congrFun (hB hrow) s

theorem outer_designImage {n r : ℕ} (A B : Fin n → Fin r → ℝ) (x y : Fin r → ℝ) :
    outerMatrix (designImage A x) (designImage B y) = bilinearImage A B (fun l s => x l * y s) := by
  funext i j
  simp only [outerMatrix, designImage, bilinearImage, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem bilinearImage_weighted_sum {n r m : ℕ} (A B : Fin n → Fin r → ℝ)
    (K : Fin m → Fin r → Fin r → ℝ) (weights : Fin m → ℝ) :
    bilinearImage A B (fun l s => ∑ k, weights k * K k l s) =
      (fun i j => ∑ k, weights k * bilinearImage A B (K k) i j) := by
  funext i j
  unfold bilinearImage
  simp_rw [designImage_weighted_sum]

/-- At a reciprocal spectral node, only its matching signal column survives. -/
theorem spectralVector_at_node {n r : ℕ} (A : Fin n → Fin r → ℝ) (p lambda : Fin r → ℝ)
    (hnz : ∀ i, lambda i ≠ 0) (i : Fin r) :
    spectralVector A p lambda (spectralNode lambda i) =
      (fun v => (p i*lambda i*(spectralEll lambda i).eval (spectralNode lambda i))*A v i) := by
  funext v
  unfold spectralVector designImage
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    simp only [spectralEll_eval_other lambda hnz j i hji, mul_zero]
  · simp

end Proof
