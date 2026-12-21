/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalStoredFactors
public import Proof.WitnessBases

/-!
# Actual joint design rank forces the compensation basis rank

A kernel vector in the extra columns would give an admissible nonzero single-row
perturbation with zero fitted tensor. This is excluded by the frozen design specification.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem principalY_extra_rank {n r : ℕ} (hr : 2 ≤ r) (hn : 0 < n) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2)
    (hd : designInjective (firstYBlock r) p) :
    Function.Injective (designImage (uFactor hr p 0)) := by
  apply designImage_injective_of_kernel
  intro c hc
  let i0 : Fin n := ⟨0, hn⟩
  let U : Fin n → Fin r → ℝ := fun j a => if j = i0 then c a else 0
  have hprod : factorProduct (uFactor hr p 0) U = 0 := by
    funext i j
    by_cases hj : j = i0
    · subst j
      have he := congrFun hc i
      simpa only [factorProduct, U, ite_true, designImage, Pi.zero_apply] using he
    · simp only [factorProduct, U, ite_eq_right hj, mul_zero, Finset.sum_const_zero,
        Pi.zero_apply]
  have hfit : fitted (principalYStep hr p 0 U) = fitted p := by
    funext i j t
    unfold principalYStep
    rw [fitted_incrementFactors, principalY_image hr s p hp]
    have hg : factorProduct (gFactor hr p 0) (0 : Fin n → Fin r → ℝ) = 0 := by
      funext i j
      simp only [factorProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [hg, hprod]
    simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]
  have heq := hd _ (principalYStep_admissible hr p 0 U) hfit
  have hu := congrArg (fun q => uFactor hr q 1) heq
  rw [principalYStep_u] at hu
  funext a
  have he := congrFun (congrFun hu i0) a
  change uFactor hr p 1 i0 a + c a = uFactor hr p 1 i0 a at he
  change c a = 0
  linarith only [he]

theorem principalX_extra_rank {n r : ℕ} (hr : 2 ≤ r) (hn : 0 < n) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2)
    (hd : designInjective (firstXBlock r) p) :
    Function.Injective (designImage (augmentFrame (uFactor hr p 1) (vFactor hr p 1))) := by
  apply designImage_injective_of_kernel
  intro c hc
  let i0 : Fin n := ⟨0, hn⟩
  let U : Fin n → Fin r → ℝ := fun i a => if i = i0 then c a.castSucc else 0
  let v : Fin n → ℝ := fun i => if i = i0 then c (Fin.last r) else 0
  have hslice : principalXUSlice hr p 0 U v = 0 := by
    funext i j
    by_cases hi : i = i0
    · subst i
      have he := congrFun hc j
      simp only [designImage, augmentFrame, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, Pi.zero_apply] at he
      simpa only [principalXUSlice, Pi.zero_apply, zero_mul, zero_add, factorProduct,
        U, v, ite_true, mul_comm] using he
    · simp only [principalXUSlice, Pi.zero_apply, zero_mul, zero_add, factorProduct,
        U, v, ite_eq_right hi, Finset.sum_const_zero]
  have hfit : fitted (principalXStep hr p 0 U v) = fitted p := by
    funext i j t
    unfold principalXStep
    rw [fitted_incrementFactors, principalX_image hr s p hp]
    have he := congrFun (congrFun hslice i) j
    simp only [factorProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      he, add_zero]
  have heq := hd _ (principalXStep_admissible hr p 0 U v) hfit
  have hu := congrArg (fun q => uFactor hr q 0) heq
  have hv := congrArg (fun q => vFactor hr q 0) heq
  rw [principalXStep_u] at hu
  rw [principalXStep_v] at hv
  have hfirst : ∀ a : Fin r, c a.castSucc = 0 := by
    intro a
    have he := congrFun (congrFun hu i0) a
    change uFactor hr p 0 i0 a + c a.castSucc = uFactor hr p 0 i0 a at he
    linarith only [he]
  have hlast : c (Fin.last r) = 0 := by
    have he := congrFun hv i0
    change vFactor hr p 0 i0 + c (Fin.last r) = vFactor hr p 0 i0 at he
    linarith only [he]
  funext a
  exact Fin.lastCases hlast hfirst a

end Proof
