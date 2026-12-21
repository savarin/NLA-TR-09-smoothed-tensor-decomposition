/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalNormalSolve
public import Proof.BlockIncrements

/-!
# Rational expressions for the actual block design and full current error
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def rationalFactorsEval {ι : Type} {n k : ℕ}
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ) : Factors n k :=
  fun m i l => (p m i l).eval x

def rationalTensorEval {ι : Type} {n : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) (x : ι → ℝ) : Tensor n :=
  fun i j t => (T i j t).eval x

def rationalFitted {ι : Type} {n k : ℕ} (p : Fin 3 → Fin n → Fin k → RationalExpr ι)
    (i j t : Fin n) : RationalExpr ι :=
  RationalExpr.sumFinite (fun l => .mul (.mul (p 0 i l) (p 1 j l)) (p 2 t l))

def rationalDesignEntry {ι : Type} {n k : ℕ} (b : Block k)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι)
    (a : Fin n × Fin n × Fin n) (v : Fin n × Fin k) : RationalExpr ι :=
  if b.mode = 0 then
    if a.1 = v.1 then .mul (p 1 a.2.1 v.2) (p 2 a.2.2 v.2) else .const 0
  else if b.mode = 1 then
    if a.2.1 = v.1 then .mul (p 0 a.1 v.2) (p 2 a.2.2 v.2) else .const 0
  else
    if a.2.2 = v.1 then .mul (p 0 a.1 v.2) (p 1 a.2.1 v.2) else .const 0

def rationalStoredDesign {ι : Type} {n k : ℕ} (b : Block k)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) :
    Fin (observations n).length → Fin (selectedCoordinates n b).length → RationalExpr ι :=
  fun i j => rationalDesignEntry b p (observations n)[i.val] (selectedCoordinates n b)[j.val]

def rationalStoredError {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) :
    Fin (observations n).length → RationalExpr ι := fun i =>
  let a := (observations n)[i.val]
  .sub (T a.1 a.2.1 a.2.2) (rationalFitted p a.1 a.2.1 a.2.2)

theorem rationalFitted_eval {ι : Type} {n k : ℕ}
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ) (i j t : Fin n) :
    (rationalFitted p i j t).eval x = fitted (rationalFactorsEval p x) i j t := by
  simp only [rationalFitted, RationalExpr.eval_sumFinite, RationalExpr.eval,
    fitted, rationalFactorsEval]

theorem rationalStoredDesign_eval {ι : Type} {n k : ℕ} (b : Block k)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ) :
    (fun i j => (rationalStoredDesign b p i j).eval x) =
      storedDesign b (rationalFactorsEval p x) := by
  funext i j
  unfold rationalStoredDesign storedDesign rationalDesignEntry designEntry
  split_ifs <;> rfl

theorem rationalStoredError_eval {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ) :
    (fun i => (rationalStoredError T p i).eval x) =
      storedError (rationalTensorEval T x) (rationalFactorsEval p x) := by
  funext i
  simp only [rationalStoredError, RationalExpr.eval, rationalFitted_eval,
    storedError, rationalTensorEval]

theorem rationalStoredData_valid {ι : Type} {n k : ℕ} (b : Block k)
    (T : Fin n → Fin n → Fin n → RationalExpr ι)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ)
    (hT : ∀ i j t, (T i j t).ValidAt x) (hp : ∀ m i l, (p m i l).ValidAt x) :
    (∀ i j, (rationalStoredDesign b p i j).ValidAt x) ∧
      ∀ i, (rationalStoredError T p i).ValidAt x := by
  constructor
  · intro i j
    unfold rationalStoredDesign rationalDesignEntry
    split_ifs <;> first | exact ⟨hp _ _ _, hp _ _ _⟩ | trivial
  · intro i
    refine ⟨hT _ _ _, ?_⟩
    exact RationalExpr.valid_sumFinite _ x (fun l => ⟨⟨hp _ _ _, hp _ _ _⟩, hp _ _ _⟩)

end Proof
