/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalPathGenericity

/-!
# The frozen input, signs and pre-final block schedule in the rational recursion

A regular pre-final witness for each sign string is the remaining premise of this generic
nondegeneracy reduction. It is not supplied by the scalar witness lemmas alone.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

def rationalInputTensor (n r : ℕ) (i j t : Fin n) : RationalExpr (Entry n r) :=
  RationalExpr.sumFinite (fun a : Fin r =>
    .mul (.mul (.var (0, i, a)) (.var (1, j, a))) (.var (2, t, a)))

def rationalInitialState (n r : ℕ) (s : Signs r) :
    Fin 3 → Fin n → Fin (width r) → RationalExpr (Entry n r) :=
  fun m i l => .const (initial r s m i l)

theorem rationalInputTensor_eval (n r : ℕ) (w : Draw n r) :
    rationalTensorEval (rationalInputTensor n r) w = inputTensor w := by
  funext i j t
  simp only [rationalTensorEval, rationalInputTensor, RationalExpr.eval_sumFinite,
    RationalExpr.eval, inputTensor]

theorem rationalInitialState_eval (n r : ℕ) (s : Signs r) (w : Draw n r) :
    rationalFactorsEval (rationalInitialState n r s) w = initial r s := by rfl

/-- One regular full witness per sign certifies the frozen pre-final schedule's proposal designs. -/
theorem frozen_pre_final_rational_generic {n r : ℕ} (hn : 0 < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (hwitness : ∀ s : Signs r, ∃ w : Draw n r,
      RationalPathRegular (rationalInputTensor n r) ((schedule r).dropLast) (rationalInitialState
        n r s) w) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        RationalPathRegular (rationalInputTensor n r) ((schedule r).dropLast)
          (rationalInitialState n r s) w ∧
        RationalComputedPath (rationalInputTensor n r) ((schedule r).dropLast)
          (rationalInitialState n r s) w := by
  apply rational_schedule_generic hn base rho hrho (rationalInputTensor n r) ((schedule r).dropLast)
    (rationalInitialState n r) ?_ ?_ hwitness
  · intro w i j t
    exact RationalExpr.valid_sumFinite _ w (fun a => ⟨⟨True.intro, True.intro⟩, True.intro⟩)
  · intro s w m i l
    trivial

end Proof
