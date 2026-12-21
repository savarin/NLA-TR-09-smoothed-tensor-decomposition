/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RectangularRanks
public import Proof.PrincipalCycle

/-!
# Unique principal factor sequences and exact cycle reset

The actual products H,J,H,I force every stored principal factor. This transfers the source's
matrix product identities to any actual sequence with the specified changing modes.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem principal_star_forced_cycle {n r : ℕ} (P Q : Matrix (Fin n) (Fin r) ℝ)
    (H J W : Matrix (Fin r) (Fin r) ℝ)
    (hP : Function.Injective (designImage (fun i a => P i a)))
    (hQ : Function.Injective (designImage (fun i a => Q i a)))
    (hH : IsUnit H) (hWH : W * H = J)
    (Y1 X2 X3 Y4 : Matrix (Fin n) (Fin r) ℝ)
    (h1 : P * Y1.transpose = P * H * Q.transpose)
    (h2 : X2 * Y1.transpose = P * J * Q.transpose)
    (h3 : X3 * Y1.transpose = P * H * Q.transpose)
    (h4 : X3 * Y4.transpose = P * Q.transpose) :
    Y1 = Q * H.transpose ∧ X2 = P * W ∧ X3 = P ∧ Y4 = Q := by
  have hy1 : Y1 = Q * H.transpose := by
    have he : P * Y1.transpose = P * (Q * H.transpose).transpose :=
      h1.trans (principal_H_product P Q H).symm
    exact factorProduct_right_injective (fun i a => P i a) hP he
  have hY1 : Function.Injective (designImage (fun i a => Y1 i a)) := by
    rw [hy1]
    exact right_product_injective Q H.transpose hQ ((Matrix.isUnit_transpose H).mpr hH)
  have hx2 : X2 = P * W := by
    have ht : (P * W) * Y1.transpose = P * J * Q.transpose := by
      rw [hy1, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc
        _ = (P * (W * H)) * Q.transpose := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWH]
    exact factorProduct_left_injective (fun i a => Y1 i a) hY1 (h2.trans ht.symm)
  have hx3 : X3 = P :=
    factorProduct_left_injective (fun i a => Y1 i a) hY1 (h3.trans h1.symm)
  have hy4 : Y4 = Q := by
    rw [hx3] at h4
    exact factorProduct_right_injective (fun i a => P i a) hP h4
  exact ⟨hy1, hx2, hx3, hy4⟩

theorem principal_one_forced_cycle {n r : ℕ} (P Q : Matrix (Fin n) (Fin r) ℝ)
    (H J W : Matrix (Fin r) (Fin r) ℝ)
    (hP : Function.Injective (designImage (fun i a => P i a)))
    (hQ : Function.Injective (designImage (fun i a => Q i a)))
    (hH : IsUnit H) (hHW : H * W = J)
    (X1 Y2 Y3 X4 : Matrix (Fin n) (Fin r) ℝ)
    (h1 : X1 * Q.transpose = P * H * Q.transpose)
    (h2 : X1 * Y2.transpose = P * J * Q.transpose)
    (h3 : X1 * Y3.transpose = P * H * Q.transpose)
    (h4 : X4 * Y3.transpose = P * Q.transpose) :
    X1 = P * H ∧ Y2 = Q * W.transpose ∧ Y3 = Q ∧ X4 = P := by
  have hx1 : X1 = P * H :=
    factorProduct_left_injective (fun i a => Q i a) hQ h1
  have hX1 : Function.Injective (designImage (fun i a => X1 i a)) := by
    rw [hx1]
    exact right_product_injective P H hP hH
  have hy2 : Y2 = Q * W.transpose := by
    have ht : X1 * (Q * W.transpose).transpose = P * J * Q.transpose := by
      rw [hx1, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc
        _ = (P * (H * W)) * Q.transpose := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hHW]
    exact factorProduct_right_injective (fun i a => X1 i a) hX1 (h2.trans ht.symm)
  have hy3 : Y3 = Q :=
    factorProduct_right_injective (fun i a => X1 i a) hX1 (h3.trans h1.symm)
  have hx4 : X4 = P := by
    rw [hy3] at h4
    exact factorProduct_left_injective (fun i a => Q i a) hQ h4
  exact ⟨hx1, hy2, hy3, hx4⟩

end Proof
