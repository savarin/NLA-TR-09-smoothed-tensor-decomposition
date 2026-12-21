/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalXDesign

/-!
# Unique minimization over every G/U/V competitor
-/

@[expose] public section

noncomputable section

namespace Proof

def principalXLoss {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (theta d : ℝ) (M : PlaneMatrix n) (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) : ℝ :=
  planeLoss theta d 0 M (factorProduct G (gFactor hr p 1)) +
    frobSq (principalXUSlice hr p G U v)

theorem principalX_loss_minimizes {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (theta d : ℝ) (M : PlaneMatrix n) (G0 U0 : Fin n → Fin r → ℝ) (v0 : Fin n → ℝ)
    (hfit : factorProduct G0 (gFactor hr p 1) = planeTarget theta d 0 M)
    (hzero : principalXUSlice hr p G0 U0 v0 = 0)
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    principalXLoss hr p theta d M G0 U0 v0 ≤ principalXLoss hr p theta d M G U v := by
  have hmin := plane_projection_minimizes theta d 0 M (factorProduct G (gFactor hr p 1))
  have hn := frobSq_nonneg (principalXUSlice hr p G U v)
  unfold principalXLoss
  rw [hfit, hzero]
  have hz : frobSq (0 : PlaneMatrix n) = 0 := (frobSq_eq_zero_iff _).mpr rfl
  rw [hz]
  linarith only [hmin, hn]

theorem principalX_loss_unique {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (theta d : ℝ) (M : PlaneMatrix n) (G0 U0 : Fin n → Fin r → ℝ) (v0 : Fin n → ℝ)
    (hfit : factorProduct G0 (gFactor hr p 1) = planeTarget theta d 0 M)
    (hzero : principalXUSlice hr p G0 U0 v0 = 0)
    (hG : Function.Injective (designImage (gFactor hr p 1)))
    (hE : Function.Injective (designImage (augmentFrame (uFactor hr p 1) (vFactor hr p 1))))
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (he : principalXLoss hr p theta d M G U v = principalXLoss hr p theta d M G0 U0 v0) :
    G = G0 ∧ U = U0 ∧ v = v0 := by
  have hmin := plane_projection_minimizes theta d 0 M (factorProduct G (gFactor hr p 1))
  have hn := frobSq_nonneg (principalXUSlice hr p G U v)
  unfold principalXLoss at he
  rw [hfit, hzero] at he
  have hz : frobSq (0 : PlaneMatrix n) = 0 := (frobSq_eq_zero_iff _).mpr rfl
  rw [hz, add_zero] at he
  have hnorm : frobSq (principalXUSlice hr p G U v) = 0 := by linarith only [he, hmin, hn]
  have hplane : planeLoss theta d 0 M (factorProduct G (gFactor hr p 1)) =
      planeLoss theta d 0 M (planeTarget theta d 0 M) := by linarith only [he, hnorm]
  have hprod := (plane_projection_eq_iff theta d 0 M _).mp hplane
  have hGG : G = G0 := factorProduct_left_injective _ hG (hprod.trans hfit.symm)
  have heU : principalXUSlice hr p G U v = principalXUSlice hr p G0 U0 v0 :=
    ((frobSq_eq_zero_iff _).mp hnorm).trans hzero.symm
  rw [hGG] at heU
  have hUv : (U, v) = (U0, v0) := principalXUSlice_injective hr p G0 hE heU
  exact ⟨hGG, congrArg Prod.fst hUv, congrArg Prod.snd hUv⟩

theorem principalX_unique_of_loss {n r : ℕ} (hr : 2 ≤ r) (T : Tensor n)
    (p : Factors n (width r)) (theta d : ℝ) (M : PlaneMatrix n) (K : ℝ)
    (hobj : ∀ G U v, residual T (principalXStep hr p G U v) =
      K + principalXLoss hr p theta d M G U v)
    (G0 U0 : Fin n → Fin r → ℝ) (v0 : Fin n → ℝ)
    (hfit : factorProduct G0 (gFactor hr p 1) = planeTarget theta d 0 M)
    (hzero : principalXUSlice hr p G0 U0 v0 = 0)
    (hG : Function.Injective (designImage (gFactor hr p 1)))
    (hE : Function.Injective (designImage (augmentFrame (uFactor hr p 1) (vFactor hr p 1)))) :
    uniqueMinimizer T (firstXBlock r) p (principalXStep hr p G0 U0 v0) := by
  have hadm := principalXStep_admissible hr p G0 U0 v0
  have hminAll : ∀ q, admissible (firstXBlock r) p q →
      residual T (principalXStep hr p G0 U0 v0) ≤ residual T q := by
    intro q hq
    rw [← principalXStep_reconstruct hr p q hq, hobj, hobj]
    have hh := principalX_loss_minimizes hr p theta d M G0 U0 v0 hfit hzero
      (fun i a => gFactor hr q 0 i a - gFactor hr p 0 i a)
      (fun i a => uFactor hr q 0 i a - uFactor hr p 0 i a)
      (fun i => vFactor hr q 0 i - vFactor hr p 0 i)
    linarith only [hh]
  refine ⟨⟨hadm, hminAll⟩, ?_⟩
  intro q hq
  have hrq : residual T q = residual T (principalXStep hr p G0 U0 v0) :=
    le_antisymm (hq.2 _ hadm) (hminAll q hq.1)
  have heq := principalXStep_reconstruct hr p q hq.1
  rw [← heq, hobj, hobj] at hrq
  have he := principalX_loss_unique hr p theta d M G0 U0 v0 hfit hzero hG hE _ _ _
    (add_left_cancel hrq)
  rw [← heq, he.1, he.2.1, he.2.2]

end Proof
