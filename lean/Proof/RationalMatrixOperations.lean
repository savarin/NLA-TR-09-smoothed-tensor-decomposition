/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalFiniteOperations

/-!
# Determinants, adjugates and inverses as finite rational expressions

Exact matrix inversion uses only the finite arithmetic-expression language. Its validity
requires the stated nonsingular determinant, with every earlier division retained.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def rationalMatrixEval {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) (x : ι → ℝ) :
    Matrix (Fin r) (Fin r) ℝ := fun i j => (M i j).eval x

def rationalDeterminant {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) : RationalExpr ι :=
  RationalExpr.sumFinite (fun sigma : Equiv.Perm (Fin r) =>
    .mul (.const ((sigma.sign : ℤ) : ℝ))
      (RationalExpr.productFinite (fun i => M (sigma i) i)))

theorem rationalDeterminant_eval {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) (x : ι → ℝ) :
    (rationalDeterminant M).eval x = (rationalMatrixEval M x).det := by
  rw [rationalDeterminant, RationalExpr.eval_sumFinite, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro sigma _
  simp only [RationalExpr.eval, RationalExpr.eval_productFinite, rationalMatrixEval]

theorem rationalDeterminant_valid {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) (x : ι → ℝ)
    (hM : ∀ i j, (M i j).ValidAt x) : (rationalDeterminant M).ValidAt x := by
  apply RationalExpr.valid_sumFinite
  intro sigma
  refine ⟨True.intro, ?_⟩
  exact RationalExpr.valid_productFinite _ x (fun i => hM (sigma i) i)

def rationalAdjugate {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) :
    Matrix (Fin r) (Fin r) (RationalExpr ι) := fun i j =>
  rationalDeterminant (fun a b => if a = j then
    (if b = i then .const 1 else .const 0) else M a b)

theorem rationalAdjugate_eval {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) (x : ι → ℝ) :
    rationalMatrixEval (rationalAdjugate M) x = (rationalMatrixEval M x).adjugate := by
  ext i j
  let K : Matrix (Fin r) (Fin r) (RationalExpr ι) := fun a b =>
    if a = j then (if b = i then .const 1 else .const 0) else M a b
  change (rationalDeterminant K).eval x = _
  apply (rationalDeterminant_eval K x).trans
  rw [Matrix.adjugate_apply]
  congr 1
  ext a b
  by_cases ha : a = j
  · subst a
    rw [Matrix.updateRow_self]
    change (if j = j then (if b = i then RationalExpr.const 1 else .const 0)
      else M j b).eval x = (Pi.single i (1 : ℝ) : Fin r → ℝ) b
    simp only [ite_true]
    by_cases hb : b = i <;> simp [hb, RationalExpr.eval]
  · rw [Matrix.updateRow_ne ha]
    change (if a = j then (if b = i then RationalExpr.const 1 else .const 0)
      else M a b).eval x = (M a b).eval x
    rw [ite_eq_right ha]

theorem rationalAdjugate_valid {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) (x : ι → ℝ)
    (hM : ∀ i j, (M i j).ValidAt x) : ∀ i j, (rationalAdjugate M i j).ValidAt x := by
  intro i j
  apply rationalDeterminant_valid
  intro a b
  by_cases ha : a = j
  · rw [ite_eq_left ha]
    split_ifs <;> trivial
  · rw [ite_eq_right ha]
    exact hM a b

def rationalInverse {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) :
    Matrix (Fin r) (Fin r) (RationalExpr ι) := fun i j =>
  .div (rationalAdjugate M i j) (rationalDeterminant M)

theorem rationalInverse_valid {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) (x : ι → ℝ)
    (hM : ∀ i j, (M i j).ValidAt x) (hdet : (rationalMatrixEval M x).det ≠ 0) :
    ∀ i j, (rationalInverse M i j).ValidAt x := by
  intro i j
  refine ⟨rationalAdjugate_valid M x hM i j, rationalDeterminant_valid M x hM, ?_⟩
  rwa [rationalDeterminant_eval]

theorem rationalInverse_eval {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) (x : ι → ℝ) :
    rationalMatrixEval (rationalInverse M) x =
      (rationalMatrixEval M x).det⁻¹ • (rationalMatrixEval M x).adjugate := by
  ext i j
  change (rationalAdjugate M i j).eval x / (rationalDeterminant M).eval x = _
  rw [rationalDeterminant_eval]
  have he := congrFun (congrFun (rationalAdjugate_eval M x) i) j
  change (rationalAdjugate M i j).eval x = (rationalMatrixEval M x).adjugate i j at he
  rw [he]
  simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The expression inverse is both a left and right inverse on every nonsingular evaluation. -/
theorem rationalInverse_correct {ι : Type} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (RationalExpr ι)) (x : ι → ℝ)
    (hdet : (rationalMatrixEval M x).det ≠ 0) :
    rationalMatrixEval M x * rationalMatrixEval (rationalInverse M) x = 1 ∧
      rationalMatrixEval (rationalInverse M) x * rationalMatrixEval M x = 1 := by
  rw [rationalInverse_eval]
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]

end Proof
