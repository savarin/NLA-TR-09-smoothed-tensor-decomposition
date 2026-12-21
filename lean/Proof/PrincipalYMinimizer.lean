/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalYDesign

/-!
# Unique minimization over every G/U competitor
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def principalYLoss {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (theta d : ℝ) (M : PlaneMatrix n) (G U : Fin n → Fin r → ℝ) : ℝ :=
  planeLoss theta d 0 M (factorProduct (gFactor hr p 0) G) + frobSq (principalYUSlice hr p G U)

theorem principalY_loss_minimizes {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (theta d : ℝ) (M : PlaneMatrix n) (G0 U0 : Fin n → Fin r → ℝ)
    (hfit : factorProduct (gFactor hr p 0) G0 = planeTarget theta d 0 M)
    (hzero : principalYUSlice hr p G0 U0 = 0) (G U : Fin n → Fin r → ℝ) :
    principalYLoss hr p theta d M G0 U0 ≤ principalYLoss hr p theta d M G U := by
  have hmin := plane_projection_minimizes theta d 0 M (factorProduct (gFactor hr p 0) G)
  have hn := frobSq_nonneg (principalYUSlice hr p G U)
  unfold principalYLoss
  rw [hfit, hzero]
  have hz : frobSq (0 : PlaneMatrix n) = 0 := (frobSq_eq_zero_iff _).mpr rfl
  rw [hz]
  linarith only [hmin, hn]

theorem principalY_loss_unique {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (theta d : ℝ) (M : PlaneMatrix n) (G0 U0 : Fin n → Fin r → ℝ)
    (hfit : factorProduct (gFactor hr p 0) G0 = planeTarget theta d 0 M)
    (hzero : principalYUSlice hr p G0 U0 = 0)
    (hG : Function.Injective (designImage (gFactor hr p 0)))
    (hU : Function.Injective (designImage (uFactor hr p 0)))
    (G U : Fin n → Fin r → ℝ)
    (he : principalYLoss hr p theta d M G U = principalYLoss hr p theta d M G0 U0) :
    G = G0 ∧ U = U0 := by
  have hmin := plane_projection_minimizes theta d 0 M (factorProduct (gFactor hr p 0) G)
  have hn := frobSq_nonneg (principalYUSlice hr p G U)
  unfold principalYLoss at he
  rw [hfit, hzero] at he
  have hz : frobSq (0 : PlaneMatrix n) = 0 := (frobSq_eq_zero_iff _).mpr rfl
  rw [hz, add_zero] at he
  have hnorm : frobSq (principalYUSlice hr p G U) = 0 := by linarith only [he, hmin, hn]
  have hplane : planeLoss theta d 0 M (factorProduct (gFactor hr p 0) G) =
      planeLoss theta d 0 M (planeTarget theta d 0 M) := by linarith only [he, hnorm]
  have hprod := (plane_projection_eq_iff theta d 0 M _).mp hplane
  have hGG : G = G0 := factorProduct_right_injective _ hG (hprod.trans hfit.symm)
  refine ⟨hGG, ?_⟩
  apply factorProduct_right_injective _ hU
  have heU : principalYUSlice hr p G U = principalYUSlice hr p G0 U0 :=
    ((frobSq_eq_zero_iff _).mp hnorm).trans hzero.symm
  funext i j
  have hh := congrFun (congrFun heU i) j
  dsimp only [principalYUSlice] at hh
  rw [hGG] at hh
  exact add_left_cancel hh

theorem principalY_unique_of_loss {n r : ℕ} (hr : 2 ≤ r) (T : Tensor n)
    (p : Factors n (width r)) (theta d : ℝ) (M : PlaneMatrix n) (K : ℝ)
    (hobj : ∀ G U, residual T (principalYStep hr p G U) =
      K + principalYLoss hr p theta d M G U)
    (G0 U0 : Fin n → Fin r → ℝ)
    (hfit : factorProduct (gFactor hr p 0) G0 = planeTarget theta d 0 M)
    (hzero : principalYUSlice hr p G0 U0 = 0)
    (hG : Function.Injective (designImage (gFactor hr p 0)))
    (hU : Function.Injective (designImage (uFactor hr p 0))) :
    uniqueMinimizer T (firstYBlock r) p (principalYStep hr p G0 U0) := by
  have hadm := principalYStep_admissible hr p G0 U0
  have hminAll : ∀ q, admissible (firstYBlock r) p q →
      residual T (principalYStep hr p G0 U0) ≤ residual T q := by
    intro q hq
    rw [← principalYStep_reconstruct hr p q hq, hobj, hobj]
    have hh := principalY_loss_minimizes hr p theta d M G0 U0 hfit hzero
      (fun i a => gFactor hr q 1 i a - gFactor hr p 1 i a)
      (fun i a => uFactor hr q 1 i a - uFactor hr p 1 i a)
    linarith only [hh]
  refine ⟨⟨hadm, hminAll⟩, ?_⟩
  intro q hq
  have hrq : residual T q = residual T (principalYStep hr p G0 U0) :=
    le_antisymm (hq.2 _ hadm) (hminAll q hq.1)
  have heq := principalYStep_reconstruct hr p q hq.1
  rw [← heq, hobj, hobj] at hrq
  have he := principalY_loss_unique hr p theta d M G0 U0 hfit hzero hG hU _ _
    (add_left_cancel hrq)
  rw [← heq, he.1, he.2]

end Proof
