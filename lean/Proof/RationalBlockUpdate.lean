/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalBlockData

/-!
# A complete actual block update is represented by rational expressions

The expression design and full error use the exact frozen observation/coordinate lists.
The counted updater installs precisely the expression solution on every injective design.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def rationalCoordinateDelta {ι : Type} {n k : ℕ} (b : Block k)
    (delta : Fin (selectedCoordinates n b).length → RationalExpr ι)
    (i : Fin n) (l : Fin k) : RationalExpr ι :=
  RationalExpr.sumFinite (fun j => if (selectedCoordinates n b)[j.val] = (i, l)
    then delta j else .const 0)

def rationalBlockState {ι : Type} {n k : ℕ} (b : Block k)
    (T : Fin n → Fin n → Fin n → RationalExpr ι)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) :
    Fin 3 → Fin n → Fin k → RationalExpr ι :=
  let delta := rationalNormalSolution (rationalStoredDesign b p) (rationalStoredError T p)
  fun m i l => if m = b.mode then .add (p m i l) (rationalCoordinateDelta b delta i l)
    else p m i l

/-- The source-specific rational recursion can use this actual computed block transformation. -/
theorem rational_block_update {ι : Type} {n k : ℕ} (b : Block k)
    (T : Fin n → Fin n → Fin n → RationalExpr ι)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ)
    (hT : ∀ i j t, (T i j t).ValidAt x) (hp : ∀ m i l, (p m i l).ValidAt x)
    (hinj : Function.Injective (designImage (storedDesign b (rationalFactorsEval p x)))) :
    (∀ m i l, (rationalBlockState b T p m i l).ValidAt x) ∧
      ∀ cost, ((blockUpdate (rationalTensorEval T x) b (rationalFactorsEval p x)).run cost).1 =
        some (rationalFactorsEval (rationalBlockState b T p) x) := by
  let DD := rationalStoredDesign b p
  let ee := rationalStoredError T p
  let ds := rationalNormalSolution DD ee
  let pp := rationalFactorsEval p x
  let TT := rationalTensorEval T x
  have hv := rationalStoredData_valid b T p x hT hp
  have hD : Function.Injective (designImage (fun i j => (DD i j).eval x)) := by
    rw [show (fun i j => (DD i j).eval x) = storedDesign b pp from
      rationalStoredDesign_eval b p x]
    exact hinj
  have hnormal := rational_normal_solution DD ee x hv.1 hv.2 hD
  have hnew : ∀ m i l, (rationalBlockState b T p m i l).ValidAt x := by
    intro m i l
    unfold rationalBlockState
    split_ifs
    · refine ⟨hp m i l, ?_⟩
      apply RationalExpr.valid_sumFinite
      intro j
      split_ifs
      · exact hnormal.1 j
      · trivial
    · exact hp m i l
  refine ⟨hnew, ?_⟩
  obtain ⟨delta, hlen, hdelta, hrun⟩ := blockUpdate_succeeds TT b pp hinj
  have hnormal' : NormalEquations (storedDesign b pp) (storedError TT pp)
      (fun j => (ds j).eval x) := by
    have he := hnormal.2
    change NormalEquations (fun i j => (rationalStoredDesign b p i j).eval x)
      (fun i => (rationalStoredError T p i).eval x) (fun j => (ds j).eval x) at he
    rw [rationalStoredDesign_eval, rationalStoredError_eval] at he
    exact he
  have hcoords : (fun j => (ds j).eval x) = (fun j => delta[j.val]?.getD 0) := by
    apply gram_injective (storedDesign b pp) hinj
    rw [(normalEquations_iff_gram _ _ _).mp hnormal',
      (normalEquations_iff_gram _ _ _).mp hdelta]
  have hsum : ∀ i l, coordinateDelta (selectedCoordinates n b) delta (i, l) =
      (rationalCoordinateDelta b ds i l).eval x := by
    intro i l
    rw [coordinateDelta_sum, rationalCoordinateDelta, RationalExpr.eval_sumFinite]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : (selectedCoordinates n b)[j.val] = (i, l)
    · simp only [ite_eq_left he]
      exact (congrFun hcoords j).symm
    · simp only [ite_eq_right he, RationalExpr.eval]
  have hstate : applyIncrementValues b.mode (selectedCoordinates n b) delta pp =
      rationalFactorsEval (rationalBlockState b T p) x := by
    funext m i l
    rw [applyIncrementValues_coordinate]
    change pp m i l + (if m = b.mode then _ else 0) =
      (if m = b.mode then RationalExpr.add (p m i l) (rationalCoordinateDelta b ds i l)
        else p m i l).eval x
    by_cases hm : m = b.mode
    · rw [ite_eq_left hm, ite_eq_left hm]
      change (p m i l).eval x + coordinateDelta (selectedCoordinates n b) delta (i, l) =
        (p m i l).eval x + (rationalCoordinateDelta b ds i l).eval x
      rw [hsum]
    · rw [ite_eq_right hm, ite_eq_right hm, add_zero]
      rfl
  intro cost
  rw [hrun cost, hstate]

end Proof
