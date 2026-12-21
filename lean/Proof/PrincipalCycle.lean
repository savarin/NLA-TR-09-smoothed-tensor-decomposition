/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleScalars

/-!
# Principal-cycle matrix identities

Section 3: diagonal H,J and W satisfy WH=HW=J, including after conjugation by S.
The two principal mode orders therefore attain products H,J,H,I and restore P,Q.
-/

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace Proof

def cycleH {r : ℕ} (lambda : Fin r → ℝ) (t : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun i => 1 + t * lambda i

def cycleJ {r : ℕ} (lambda : Fin r → ℝ) (t w : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun i => 1 + w * t * lambda i

def cycleWMatrix {r : ℕ} (lambda : Fin r → ℝ) (t w : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal fun i => (1 + w * t * lambda i)/(1 + t * lambda i)

def conjugate {r : ℕ} (S V R : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  V * R * S

theorem cycleWH {r : ℕ} (lambda : Fin r → ℝ) (t w : ℝ)
    (hH : ∀ i, 1 + t * lambda i ≠ 0) :
    cycleWMatrix lambda t w * cycleH lambda t = cycleJ lambda t w := by
  unfold cycleWMatrix cycleH cycleJ
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact div_mul_cancel₀ _ (hH i)

theorem cycleHW {r : ℕ} (lambda : Fin r → ℝ) (t w : ℝ)
    (hH : ∀ i, 1 + t * lambda i ≠ 0) :
    cycleH lambda t * cycleWMatrix lambda t w = cycleJ lambda t w := by
  unfold cycleWMatrix cycleH cycleJ
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_comm, div_mul_cancel₀ _ (hH i)]

theorem cycleW_minus_one {r : ℕ} (lambda : Fin r → ℝ) (t w : ℝ)
    (hH : ∀ i, 1 + t * lambda i ≠ 0) : cycleWMatrix lambda t w-1 =
      Matrix.diagonal (fun i => (w-1)*t * lambda i/(1 + t * lambda i)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [cycleWMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    field_simp [hH i]
    ring
  · simp [cycleWMatrix, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

theorem conjugate_mul {r : ℕ} (S V R T : Matrix (Fin r) (Fin r) ℝ) (hSV : S * V = 1) :
    conjugate S V R * conjugate S V T = conjugate S V (R * T) := by
  calc
    _ = V * R*(S * V)*T * S := by simp only [conjugate, Matrix.mul_assoc]
    _ = _ := by rw [hSV]; simp [conjugate, Matrix.mul_assoc]

theorem conjugate_one {r : ℕ} (S V : Matrix (Fin r) (Fin r) ℝ) (hVS : V * S = 1) :
    conjugate S V 1 = 1 := by simp [conjugate, hVS]

theorem conjugate_cycleWH {r : ℕ} (S V : Matrix (Fin r) (Fin r) ℝ)
    (lambda : Fin r → ℝ) (t w : ℝ) (hSV : S * V = 1) (hH : ∀ i, 1 + t * lambda i ≠ 0) :
    conjugate S V (cycleWMatrix lambda t w) * conjugate S V (cycleH lambda t) =
      conjugate S V (cycleJ lambda t w) := by
  rw [conjugate_mul S V _ _ hSV, cycleWH lambda t w hH]

theorem conjugate_cycleHW {r : ℕ} (S V : Matrix (Fin r) (Fin r) ℝ)
    (lambda : Fin r → ℝ) (t w : ℝ) (hSV : S * V = 1) (hH : ∀ i, 1 + t * lambda i ≠ 0) :
    conjugate S V (cycleH lambda t) * conjugate S V (cycleWMatrix lambda t w) =
      conjugate S V (cycleJ lambda t w) := by
  rw [conjugate_mul S V _ _ hSV, cycleHW lambda t w hH]

/-- The exceptional X visit in the first cycle attains the J product. -/
theorem principal_star_middle {n r : ℕ} (P Q : Matrix (Fin n) (Fin r) ℝ)
    (S V : Matrix (Fin r) (Fin r) ℝ) (lambda : Fin r → ℝ) (t w : ℝ)
    (hSV : S * V = 1) (hH : ∀ i, 1 + t * lambda i ≠ 0) :
    (P * conjugate S V (cycleWMatrix lambda t w)) *
      (Q*(conjugate S V (cycleH lambda t)).transpose).transpose =
        P * conjugate S V (cycleJ lambda t w)*Q.transpose := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = P*(conjugate S V (cycleWMatrix lambda t w)*
        conjugate S V (cycleH lambda t))*Q.transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [conjugate_cycleWH S V lambda t w hSV hH]

/-- The exceptional Y visit in the second cycle attains the same J product. -/
theorem principal_one_middle {n r : ℕ} (P Q : Matrix (Fin n) (Fin r) ℝ)
    (S V : Matrix (Fin r) (Fin r) ℝ) (lambda : Fin r → ℝ) (t w : ℝ)
    (hSV : S * V = 1) (hH : ∀ i, 1 + t * lambda i ≠ 0) :
    (P * conjugate S V (cycleH lambda t)) *
      (Q*(conjugate S V (cycleWMatrix lambda t w)).transpose).transpose =
        P * conjugate S V (cycleJ lambda t w)*Q.transpose := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = P*(conjugate S V (cycleH lambda t)*
        conjugate S V (cycleWMatrix lambda t w))*Q.transpose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [conjugate_cycleHW S V lambda t w hSV hH]

/-- The other two principal targets are H and I; the final pair is the original P,Q. -/
theorem principal_H_product {n r : ℕ} (P Q : Matrix (Fin n) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin r) ℝ) :
    P*(Q * H.transpose).transpose = (P * H)*Q.transpose := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The first-factor change simplifies before taking its first column in equation (3). -/
theorem principal_x_difference {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (D S V R : Matrix (Fin r) (Fin r) ℝ) (hSV : S * V = 1) :
    (A * D * S)*conjugate S V R-A * D * S = A * D*(R-1)*S := by
  have he : (A * D * S)*conjugate S V R = A * D * R * S := by
    calc
      _ = A * D*(S * V)*R * S := by simp only [conjugate, Matrix.mul_assoc]
      _ = _ := by rw [hSV]; simp
  rw [he, Matrix.mul_sub, Matrix.sub_mul]
  simp

end Proof
