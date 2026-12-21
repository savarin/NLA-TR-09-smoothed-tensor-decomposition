/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.OpeningCoordinates

/-!
# Full-rank rectangular factors and their projected products
-/

@[expose] public section

noncomputable section

namespace Proof

theorem right_product_injective {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ) (hA : Function.Injective (designImage (fun i a => A i a)))
    (hR : IsUnit R) : Function.Injective (designImage (fun i a => (A * R) i a)) := by
  intro x y he
  have hRi := Matrix.mulVec_injective_iff_isUnit.mpr hR
  apply hRi
  apply hA
  change A.mulVec (R.mulVec x) = A.mulVec (R.mulVec y)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact he

theorem left_factor_injective {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ)
    (hP : Function.Injective (designImage (fun i a => (A * R) i a))) :
    Function.Injective (designImage (fun i a => A i a)) := by
  have hR := Matrix.mulVec_injective_iff_isUnit.mp (square_right_factor_injective A R hP)
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr hR
  intro x y he
  obtain ⟨u, hu⟩ := hsurj x
  obtain ⟨v, hv⟩ := hsurj y
  have huv : u = v := by
    apply hP
    change (A * R).mulVec u = (A * R).mulVec v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, hv]
    exact he
  exact hu.symm.trans ((congrArg R.mulVec huv).trans hv)

/-- An r-column projected tensor product of full rank forces both of its factor ranks. -/
theorem factorProduct_ranks_of_frameFit {n r : ℕ} (X Y F : Fin n → Fin r → ℝ)
    (hfit : Function.Injective (designImage (frameFit (factorProduct X Y) F))) :
    Function.Injective (designImage X) ∧ Function.Injective (designImage Y) := by
  let A := Matrix.of X
  let B := Matrix.of Y
  let FF := Matrix.of F
  let S := B.transpose * FF
  have he : frameFit (factorProduct X Y) F = (fun i a => (A * S) i a) := by
    have hf := frameFit_eq_mul (factorProduct X Y) F
    have hXY : Matrix.of (factorProduct X Y) = A * B.transpose := by rfl
    rw [hXY] at hf
    exact hf.trans (by funext i a; rw [Matrix.mul_assoc])
  have hprod : Function.Injective (designImage (fun i a => (A * S) i a)) := by
    rw [← he]
    exact hfit
  have hA := left_factor_injective A S hprod
  have hS := Matrix.mulVec_injective_iff_isUnit.mp (square_right_factor_injective A S hprod)
  have hST : IsUnit S.transpose := (Matrix.isUnit_transpose S).mpr hS
  refine ⟨hA, ?_⟩
  intro x y hxy
  apply Matrix.mulVec_injective_iff_isUnit.mpr hST
  change (B.transpose * FF).transpose.mulVec x = (B.transpose * FF).transpose.mulVec y
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact congrArg FF.transpose.mulVec hxy

end Proof
