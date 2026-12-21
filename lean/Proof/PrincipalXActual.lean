/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalXMinimizer

/-!
# The actual counted principal X solve

The U columns and extra V column compensate for the same solve's principal first-column change.
-/

@[expose] public section

noncomputable section

namespace Proof

def principalXCompensationU {n r : ℕ} (hr : 2 ≤ r) (G : Fin n → Fin r → ℝ)
    (c : Fin r → ℝ) : Fin n → Fin r → ℝ := fun i a => -G i (firstIndex r hr) * c a

def principalXCompensationV {n r : ℕ} (hr : 2 ≤ r) (G : Fin n → Fin r → ℝ)
    (gamma : ℝ) : Fin n → ℝ := fun i => -gamma * G i (firstIndex r hr)

theorem principalX_compensation_zero {n r : ℕ} (hr : 2 ≤ r)
    (p : Factors n (width r)) (G : Fin n → Fin r → ℝ) (c : Fin r → ℝ) (gamma : ℝ)
    (hy : (fun j => gFactor hr p 1 j (firstIndex r hr)) =
      fun j => designImage (uFactor hr p 1) c j + gamma * vFactor hr p 1 j)
    (hE : Function.Injective (designImage (augmentFrame (uFactor hr p 1) (vFactor hr p 1)))) :
    principalXUSlice hr p G (principalXCompensationU hr G c)
      (principalXCompensationV hr G gamma) = 0 := by
  have he := (joint_x_correction_unique (uFactor hr p 1) (vFactor hr p 1)
    (fun i => G i (firstIndex r hr)) (fun j => gFactor hr p 1 j (firstIndex r hr)) c gamma hy hE
    (principalXCompensationU hr G c) (principalXCompensationV hr G gamma)).mpr ⟨rfl, rfl⟩
  funext i j
  have hh := congrFun (congrFun he i) j
  change factorProduct (principalXCompensationU hr G c) (uFactor hr p 1) i j +
    principalXCompensationV hr G gamma i * vFactor hr p 1 j =
      -G i (firstIndex r hr) * gFactor hr p 1 j (firstIndex r hr) at hh
  change G i (firstIndex r hr) * gFactor hr p 1 j (firstIndex r hr) +
    factorProduct (principalXCompensationU hr G c) (uFactor hr p 1) i j +
      principalXCompensationV hr G gamma i * vFactor hr p 1 j = 0
  linarith only [hh]

theorem principalX_actual {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n)
    (s : Signs r) (T : Tensor n) (p : Factors n (width r))
    (hp : p 2 = (initial r s) 2) (R : Tensor n) (theta d : ℝ) (M : PlaneMatrix n)
    (hRg : ∀ i j, vecDot (R i j) (initialG s) = 0)
    (hRh : ∀ i j, vecDot (R i j) (initialH s) = 0)
    (hRu : ∀ i j, vecDot (R i j) (initialU s) = 0)
    (herror : ∀ i j t, T i j t - fitted p i j t =
      R i j t + theta * M i j * (initialH s t - d * initialG s t))
    (G : Fin n → Fin r → ℝ) (c : Fin r → ℝ) (gamma : ℝ)
    (hfit : factorProduct G (gFactor hr p 1) = planeTarget theta d 0 M)
    (hy : (fun j => gFactor hr p 1 j (firstIndex r hr)) =
      fun j => designImage (uFactor hr p 1) c j + gamma * vFactor hr p 1 j)
    (hG : Function.Injective (designImage (gFactor hr p 1)))
    (hE : Function.Injective (designImage (augmentFrame (uFactor hr p 1) (vFactor hr p 1))))
    (htheta : 0 < theta) (hd : d ≠ 0) (hM : M ≠ 0) :
    let q := principalXStep hr p G (principalXCompensationU hr G c)
      (principalXCompensationV hr G gamma)
    ActualStep T (firstXBlock r) p q ∧
      ∀ i j t, T i j t - fitted q i j t = R i j t + theta * M i j * initialH s t := by
  let U := principalXCompensationU hr G c
  let v := principalXCompensationV hr G gamma
  have hzero := principalX_compensation_zero hr p G c gamma hy hE
  have hobj : ∀ G U v, residual T (principalXStep hr p G U v) =
      tensorSq R + principalXLoss hr p theta d M G U v := by
    intro G U v
    have he := principalX_objective hr hn s T p hp R theta d M hRg hRh hRu herror G U v
    dsimp only [principalXLoss]
    linarith only [he]
  have hdesign := principalX_design hr hn s p hp hG hE
  have huniq := principalX_unique_of_loss hr T p theta d M (tensorSq R) hobj
    G U v hfit hzero hG hE
  have hstrict : residual T (principalXStep hr p G U v) < residual T p := by
    have ht := hobj G U v
    have hold := hobj 0 0 0
    rw [principalXStep_zero] at hold
    have hs := plane_projection_strict theta d 0 M htheta (Ne.symm hd) hM
    have h0 : principalXUSlice hr p (0 : Fin n → Fin r → ℝ) 0 0 = 0 := by
      funext i j
      simp [principalXUSlice, factorProduct]
    have hf0 : factorProduct (0 : Fin n → Fin r → ℝ) (gFactor hr p 1) = 0 := by
      funext i j
      simp [factorProduct]
    dsimp only [principalXLoss] at ht hold
    rw [hfit, hzero] at ht
    rw [hf0, h0] at hold
    have hz : frobSq (0 : PlaneMatrix n) = 0 := (frobSq_eq_zero_iff _).mpr rfl
    rw [hz, add_zero] at ht hold
    linarith only [ht, hold, hs]
  refine ⟨⟨hdesign, huniq, ?_, hstrict⟩, ?_⟩
  · intro cost
    exact blockUpdate_of_uniqueMinimizer T _ _ _ hdesign huniq cost
  · intro i j t
    change T i j t - fitted (principalXStep hr p G U v) i j t = _
    unfold principalXStep
    rw [fitted_incrementFactors, principalX_image hr s p hp]
    have hfitij := congrFun (congrFun hfit i) j
    have hzeroij := congrFun (congrFun hzero i) j
    change principalXUSlice hr p G U v i j = 0 at hzeroij
    have he := herror i j t
    dsimp only [planeTarget] at hfitij
    norm_num only [zero_sub, zero_pow (by decide : 2 ≠ 0), add_zero, div_one] at hfitij
    rw [hzeroij, zero_mul, add_zero, hfitij]
    linarith only [he]

end Proof
