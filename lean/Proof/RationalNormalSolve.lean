/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalMatrixOperations
public import Proof.NormalSolve

/-!
# Rational expressions for the actual counted normal-equation solution

An injective evaluated design supplies the nonsingular Gram determinant. The expression
solution satisfies the normal equations and equals the coordinates computed by Gauss-Jordan.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def rationalGram {ι : Type} {m d : ℕ} (D : Fin m → Fin d → RationalExpr ι) :
    Matrix (Fin d) (Fin d) (RationalExpr ι) := fun j l =>
  RationalExpr.sumFinite (fun i => .mul (D i j) (D i l))

def rationalRhs {ι : Type} {m d : ℕ} (D : Fin m → Fin d → RationalExpr ι)
    (e : Fin m → RationalExpr ι) : Fin d → RationalExpr ι := fun j =>
  RationalExpr.sumFinite (fun i => .mul (D i j) (e i))

def rationalNormalSolution {ι : Type} {m d : ℕ} (D : Fin m → Fin d → RationalExpr ι)
    (e : Fin m → RationalExpr ι) : Fin d → RationalExpr ι := fun j =>
  RationalExpr.sumFinite (fun l => .mul (rationalInverse (rationalGram D) j l) (rationalRhs D e l))

theorem rationalGram_eval {ι : Type} {m d : ℕ} (D : Fin m → Fin d → RationalExpr ι)
    (x : ι → ℝ) : rationalMatrixEval (rationalGram D) x =
      gramMatrix (fun i j => (D i j).eval x) := by
  ext j l
  simp only [rationalMatrixEval, rationalGram, RationalExpr.eval_sumFinite,
    RationalExpr.eval, gramMatrix]

theorem rationalRhs_eval {ι : Type} {m d : ℕ} (D : Fin m → Fin d → RationalExpr ι)
    (e : Fin m → RationalExpr ι) (x : ι → ℝ) :
    (fun j => (rationalRhs D e j).eval x) =
      normalRhs (fun i j => (D i j).eval x) (fun i => (e i).eval x) := by
  funext j
  simp only [rationalRhs, RationalExpr.eval_sumFinite, RationalExpr.eval, normalRhs]

theorem rationalNormalSolution_eval {ι : Type} {m d : ℕ}
    (D : Fin m → Fin d → RationalExpr ι) (e : Fin m → RationalExpr ι) (x : ι → ℝ) :
    (fun j => (rationalNormalSolution D e j).eval x) =
      (rationalMatrixEval (rationalInverse (rationalGram D)) x).mulVec
        (normalRhs (fun i j => (D i j).eval x) (fun i => (e i).eval x)) := by
  rw [← rationalRhs_eval D e x]
  funext j
  simp only [rationalNormalSolution, RationalExpr.eval_sumFinite, RationalExpr.eval,
    Matrix.mulVec, dotProduct, rationalMatrixEval]

/-- Every solution coordinate is valid and satisfies the exact normal equations. -/
theorem rational_normal_solution {ι : Type} {m d : ℕ}
    (D : Fin m → Fin d → RationalExpr ι) (e : Fin m → RationalExpr ι) (x : ι → ℝ)
    (hD : ∀ i j, (D i j).ValidAt x) (he : ∀ i, (e i).ValidAt x)
    (hinj : Function.Injective (designImage (fun i j => (D i j).eval x))) :
    (∀ j, (rationalNormalSolution D e j).ValidAt x) ∧
      NormalEquations (fun i j => (D i j).eval x) (fun i => (e i).eval x)
        (fun j => (rationalNormalSolution D e j).eval x) := by
  let DD := fun i j => (D i j).eval x
  let ee := fun i => (e i).eval x
  have hG : IsUnit (gramMatrix DD) :=
    Matrix.mulVec_injective_iff_isUnit.mp (gram_injective DD hinj)
  have hdet : (rationalMatrixEval (rationalGram D) x).det ≠ 0 := by
    rw [rationalGram_eval]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  have hGV : ∀ j l, (rationalGram D j l).ValidAt x := by
    intro j l
    exact RationalExpr.valid_sumFinite _ x (fun i => ⟨hD i j, hD i l⟩)
  have hIV := rationalInverse_valid (rationalGram D) x hGV hdet
  have hRV : ∀ j, (rationalRhs D e j).ValidAt x := by
    intro j
    exact RationalExpr.valid_sumFinite _ x (fun i => ⟨hD i j, he i⟩)
  constructor
  · intro j
    exact RationalExpr.valid_sumFinite _ x (fun l => ⟨hIV j l, hRV l⟩)
  · apply (normalEquations_iff_gram DD ee _).mpr
    rw [rationalNormalSolution_eval]
    have hi := (rationalInverse_correct (rationalGram D) x hdet).1
    rw [rationalGram_eval] at hi
    rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]

/-- The stored counted elimination returns exactly these rational-expression coordinates. -/
theorem counted_rational_normal_solve {ι : Type} {m d : ℕ}
    (D : Fin m → Fin d → RationalExpr ι) (e : Fin m → RationalExpr ι) (x : ι → ℝ)
    (hD : ∀ i j, (D i j).ValidAt x) (he : ∀ i, (e i).ValidAt x)
    (hinj : Function.Injective (designImage (fun i j => (D i j).eval x))) (cost : ℕ) :
    ∃ delta : List ℝ,
      ((gaussJordan d (List.range d)
        (augmentedNormal (fun i j => (D i j).eval x) (fun i => (e i).eval x))).run cost).1 =
          some delta ∧ delta.length = d ∧
      ∀ j : Fin d, delta[j.val]?.getD 0 = (rationalNormalSolution D e j).eval x := by
  let DD := fun i j => (D i j).eval x
  let ee := fun i => (e i).eval x
  let target := fun j => (rationalNormalSolution D e j).eval x
  have hN := (rational_normal_solution D e x hD he hinj).2
  obtain ⟨delta, hrun, hlen, hmin, huniq⟩ := counted_normal_solve DD ee hinj cost
  have htarget := normal_equations_minimizes DD ee target
    (fun j => delta[j.val]?.getD 0) hN
  have heq : designLoss DD ee target = designLoss DD ee (fun j => delta[j.val]?.getD 0) :=
    le_antisymm htarget (hmin target)
  have hc := (huniq target).mp heq
  exact ⟨delta, hrun, hlen, fun j => (congrFun hc j).symm⟩

end Proof
