/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ColumnBasis

/-!
# Recovering factor column-space containment from a full-rank opposite factor
-/

@[expose] public section

noncomputable section

namespace Proof

theorem factorProduct_columns_mem {n r : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (X Y : Fin n → Fin r → ℝ) (hY : Function.Injective (designImage Y))
    (hprod : ∀ j, (fun i => factorProduct X Y i j) ∈ S) :
    ∀ a, (fun i => X i a) ∈ S := by
  have hG : IsUnit (gramMatrix Y) :=
    Matrix.mulVec_injective_iff_isUnit.mp (gram_injective Y hY)
  obtain ⟨V, hV⟩ := hG.exists_right_inv
  let F : Fin n → Fin r → ℝ := fun i a => (Matrix.of Y * V) i a
  have hmatrix : (Matrix.of X * (Matrix.of Y).transpose) * (Matrix.of Y * V) =
      Matrix.of X := by
    calc
      _ = Matrix.of X * (((Matrix.of Y).transpose * Matrix.of Y) * V) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.of X * (gramMatrix Y * V) := by rfl
      _ = Matrix.of X := by rw [hV, Matrix.mul_one]
  have hframe : frameFit (factorProduct X Y) F = X := by
    have he := frameFit_eq_mul (factorProduct X Y) F
    change frameFit (factorProduct X Y) F =
      (fun i a => ((Matrix.of X * (Matrix.of Y).transpose) * (Matrix.of Y * V)) i a) at he
    rw [hmatrix] at he
    exact he
  intro a
  have he := frameFit_columns_mem S (factorProduct X Y) F hprod a
  rw [hframe] at he
  exact he

theorem factorProduct_rows_mem {n r : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (X Y : Fin n → Fin r → ℝ) (hX : Function.Injective (designImage X))
    (hprod : ∀ i, (fun j => factorProduct X Y i j) ∈ S) :
    ∀ a, (fun j => Y j a) ∈ S := by
  apply factorProduct_columns_mem S Y X hX
  intro i
  have he : (fun j => factorProduct Y X j i) = (fun j => factorProduct X Y i j) := by
    funext j
    simp only [factorProduct, mul_comm]
  rw [he]
  exact hprod i

end Proof
