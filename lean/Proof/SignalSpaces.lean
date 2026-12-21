/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FinalInterpolation

/-!
# The two final-block matrix spaces

Section 5 separates outer products with f from the bilinear signal space. If f is outside
the second-factor column space, their intersection is zero.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def outerLinearMap {n : ℕ} (f : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] PlaneMatrix n where
  toFun x := outerMatrix x f
  map_add' x y := by
    funext i j
    simp only [outerMatrix, Pi.add_apply, add_mul]
  map_smul' a x := by
    funext i j
    simp only [outerMatrix, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]

def bilinearLinearMap {n r : ℕ} (A B : Fin n → Fin r → ℝ) :
    (Fin r → Fin r → ℝ) →ₗ[ℝ] PlaneMatrix n where
  toFun K := bilinearImage A B K
  map_add' K L := by
    funext i j
    simp only [bilinearImage, designImage, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a K := by
    funext i j
    simp only [bilinearImage, designImage, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro s _
    ring

theorem bilinearImage_row {n r : ℕ} (A B : Fin n → Fin r → ℝ)
    (K : Fin r → Fin r → ℝ) (i : Fin n) :
    bilinearImage A B K i = designImage B (fun s => ∑ l, A i l*K l s) := by
  funext j
  simp only [bilinearImage, designImage, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem designImage_scale_input {n r : ℕ} (B : Fin n → Fin r → ℝ)
    (a : ℝ) (v : Fin r → ℝ) :
    designImage B (fun l => a*v l) = (fun i => a*designImage B v i) := by
  funext i
  simp only [designImage, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- An outer product with f can lie in the signal space only when its first vector is zero. -/
theorem outer_signal_zero {n r : ℕ} (A B : Fin n → Fin r → ℝ) (f u : Fin n → ℝ)
    (hf : f ∉ Set.range (designImage B)) (K : Fin r → Fin r → ℝ)
    (he : outerMatrix u f = bilinearImage A B K) : u = 0 := by
  classical
  funext i
  by_contra hi
  apply hf
  let c := fun s => ∑ l, A i l*K l s
  refine ⟨fun s => (u i)⁻¹*c s, ?_⟩
  rw [designImage_scale_input]
  funext j
  have hh := congrFun (congrFun he i) j
  rw [bilinearImage_row] at hh
  change u i*f j = designImage B c j at hh
  rw [← hh, ← mul_assoc, inv_mul_cancel₀ hi, one_mul]

/-- The f-outer-product space and the bilinear signal space are disjoint. -/
theorem outer_signal_spaces_disjoint {n r : ℕ} (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (hf : f ∉ Set.range (designImage B)) :
    Disjoint (LinearMap.range (outerLinearMap f)) (LinearMap.range (bilinearLinearMap A B)) := by
  apply Submodule.disjoint_def.mpr
  intro M hM hN
  obtain ⟨u, hu⟩ := hM
  obtain ⟨K, hK⟩ := hN
  have he : outerMatrix u f = bilinearImage A B K := hu.trans hK.symm
  have hz := outer_signal_zero A B f u hf K he
  rw [← hu, hz]
  funext i j
  exact zero_mul _

/-- A nonzero f makes the outer-product embedding injective. -/
theorem outerLinearMap_injective {n : ℕ} (f : Fin n → ℝ) (hf : f ≠ 0) :
    Function.Injective (outerLinearMap f) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hf
  intro u v he
  funext i
  have hh := congrFun (congrFun he i) j
  exact mul_right_cancel₀ hj hh

end Proof
