/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PolynomialDesign

/-!
# Polynomial entries of the opening matrices

P=T(g)F, R0=T(u)F-Pee transpose, and T(h)F use no divisions. Their exact entries are
explicit polynomials in the actual input factor draw, with the signs as fixed real constants.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def slicePolynomial {n r : ℕ} (v : Fin n → ℝ) (i j : Fin n) : MvPolynomial (Entry n r) ℝ :=
  ∑ t, tensorEntryPolynomial (r := r) i j t * MvPolynomial.C (v t)

def framePolynomial {n r : ℕ} (M : Fin n → Fin n → MvPolynomial (Entry n r) ℝ)
    (F : Fin n → Fin r → ℝ) (i : Fin n) (a : Fin r) : MvPolynomial (Entry n r) ℝ :=
  ∑ j, MvPolynomial.C (F j a) * M i j

def openingPPolynomial {n r : ℕ} (s : Signs r) :
    Fin n → Fin r → MvPolynomial (Entry n r) ℝ :=
  framePolynomial (slicePolynomial (initialG s)) (initialFrame s)

def openingRPolynomial {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (i : Fin n) (a : Fin r) :
    MvPolynomial (Entry n r) ℝ :=
  framePolynomial (slicePolynomial (initialU s)) (initialFrame s) i a -
    (if a = firstIndex r hr then openingPPolynomial s i (firstIndex r hr) else 0)

def openingHPolynomial {n r : ℕ} (s : Signs r) :
    Fin n → Fin r → MvPolynomial (Entry n r) ℝ :=
  framePolynomial (slicePolynomial (initialH s)) (initialFrame s)

theorem slicePolynomial_eval {n r : ℕ} (v : Fin n → ℝ) (w : Draw n r) (i j : Fin n) :
    MvPolynomial.eval w (slicePolynomial v i j) = tensorContraction (inputTensor w) v i j := by
  simp only [slicePolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    tensorEntryPolynomial_eval, tensorContraction, Matrix.of_apply]

theorem framePolynomial_eval {n r : ℕ} (M : Fin n → Fin n → MvPolynomial (Entry n r) ℝ)
    (F : Fin n → Fin r → ℝ) (w : Draw n r) (i : Fin n) (a : Fin r) :
    MvPolynomial.eval w (framePolynomial M F i a) =
      frameFit (fun i j => MvPolynomial.eval w (M i j)) F i a := by
  simp only [framePolynomial, map_sum, map_mul, MvPolynomial.eval_C, frameFit, normalRhs]

theorem openingPPolynomial_eval {n r : ℕ} (s : Signs r) (w : Draw n r) :
    polynomialMatrixEval (openingPPolynomial s) w =
      frameFit (tensorContraction (inputTensor w) (initialG s)) (initialFrame s) := by
  funext i a
  simp only [polynomialMatrixEval, openingPPolynomial, framePolynomial_eval,
    slicePolynomial_eval]

theorem openingRPolynomial_eval {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (w : Draw n r) :
    polynomialMatrixEval (openingRPolynomial hr s) w =
      firstXTargetU (tensorContraction (inputTensor w) (initialG s))
        (tensorContraction (inputTensor w) (initialU s)) (initialFrame s) (firstIndex r hr) := by
  funext i a
  simp only [polynomialMatrixEval, openingRPolynomial, map_sub, framePolynomial_eval,
    slicePolynomial_eval, firstXTargetU, firstCoupling]
  by_cases ha : a = firstIndex r hr
  · simp only [ite_eq_left ha]
    have he := congrFun (congrFun (openingPPolynomial_eval s w) i) (firstIndex r hr)
    exact congrArg (fun x => frameFit (tensorContraction (inputTensor w) (initialU s))
      (initialFrame s) i a - x) he
  · simp only [ite_eq_right ha, map_zero]

theorem openingHPolynomial_eval {n r : ℕ} (s : Signs r) (w : Draw n r) :
    polynomialMatrixEval (openingHPolynomial s) w =
      frameFit (tensorContraction (inputTensor w) (initialH s)) (initialFrame s) := by
  funext i a
  simp only [polynomialMatrixEval, openingHPolynomial, framePolynomial_eval,
    slicePolynomial_eval]

end Proof
