/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalYMinimizer

/-!
# The strict counted principal Y update and its coordinates
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem principalYStep_zero {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r)) :
    principalYStep hr p 0 0 = p := by
  funext m i l
  unfold principalYStep incrementFactors principalYDelta
  have hz : firstXGroups (0 : Fin n → Fin r → ℝ) 0 0 i
      ((slotGroupEquiv r hr).symm l) = 0 := by
    rcases (slotGroupEquiv r hr).symm l with a | a
    · rfl
    · rcases a with a | a
      · rfl
      · rcases a with a | a <;> rfl
  rw [hz, add_zero, ite_self]

def principalYCompensation {n r : ℕ} (hr : 2 ≤ r) (G : Fin n → Fin r → ℝ)
    (c : Fin r → ℝ) : Fin n → Fin r → ℝ := fun j a => -G j (firstIndex r hr) * c a

theorem principalY_compensation_zero {n r : ℕ} (hr : 2 ≤ r)
    (p : Factors n (width r)) (G : Fin n → Fin r → ℝ) (c : Fin r → ℝ)
    (hc : designImage (uFactor hr p 0) c = fun i => gFactor hr p 0 i (firstIndex r hr))
    (hU : Function.Injective (designImage (uFactor hr p 0))) :
    principalYUSlice hr p G (principalYCompensation hr G c) = 0 := by
  have he := (joint_y_correction_unique (uFactor hr p 0)
    (fun i => gFactor hr p 0 i (firstIndex r hr)) (fun j => G j (firstIndex r hr)) c hc hU
      (principalYCompensation hr G c)).mpr rfl
  funext i j
  have hh := congrFun (congrFun he i) j
  dsimp only [principalYUSlice]
  rw [hh]
  change gFactor hr p 0 i (firstIndex r hr) * G j (firstIndex r hr)+
    -(gFactor hr p 0 i (firstIndex r hr)) * G j (firstIndex r hr) = 0
  ring

theorem principalY_actual {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n)
    (s : Signs r) (T : Tensor n) (p : Factors n (width r))
    (hp : p 2 = (initial r s) 2) (R : Tensor n) (theta d : ℝ) (M : PlaneMatrix n)
    (hRg : ∀ i j, vecDot (R i j) (initialG s) = 0)
    (hRh : ∀ i j, vecDot (R i j) (initialH s) = 0)
    (hRu : ∀ i j, vecDot (R i j) (initialU s) = 0)
    (herror : ∀ i j t, T i j t - fitted p i j t =
      R i j t + theta * M i j * (initialH s t - d * initialG s t))
    (G : Fin n → Fin r → ℝ) (c : Fin r → ℝ)
    (hfit : factorProduct (gFactor hr p 0) G = planeTarget theta d 0 M)
    (hc : designImage (uFactor hr p 0) c = fun i => gFactor hr p 0 i (firstIndex r hr))
    (hG : Function.Injective (designImage (gFactor hr p 0)))
    (hU : Function.Injective (designImage (uFactor hr p 0)))
    (htheta : 0 < theta) (hd : d ≠ 0) (hM : M ≠ 0) :
    let q := principalYStep hr p G (principalYCompensation hr G c)
    designInjective (firstYBlock r) p ∧ uniqueMinimizer T (firstYBlock r) p q ∧
      (∀ cost, ((blockUpdate T (firstYBlock r) p).run cost).1 = some q) ∧
      residual T q < residual T p ∧
      ∀ i j t, T i j t - fitted q i j t = R i j t + theta * M i j * initialH s t := by
  let U := principalYCompensation hr G c
  have hzero := principalY_compensation_zero hr p G c hc hU
  have hobj : ∀ G U, residual T (principalYStep hr p G U) =
      tensorSq R + principalYLoss hr p theta d M G U := by
    intro G U
    have he := principalY_objective hr hn s T p hp R theta d M hRg hRh hRu herror G U
    dsimp only [principalYLoss]
    linarith only [he]
  have hdesign := principalY_design hr hn s p hp hG hU
  have huniq := principalY_unique_of_loss hr T p theta d M (tensorSq R) hobj
    G U hfit hzero hG hU
  refine ⟨hdesign, huniq, ?_, ?_, ?_⟩
  · intro cost
    exact blockUpdate_of_uniqueMinimizer T (firstYBlock r) p _ hdesign huniq cost
  · have ht := hobj G U
    have hold := hobj 0 0
    rw [principalYStep_zero] at hold
    have hstrict := plane_projection_strict theta d 0 M htheta (Ne.symm hd) hM
    have h0 : principalYUSlice hr p (0 : Fin n → Fin r → ℝ) 0 = 0 := by
      funext i j
      simp [principalYUSlice, factorProduct]
    have hf0 : factorProduct (gFactor hr p 0) (0 : Fin n → Fin r → ℝ) = 0 := by
      funext i j
      simp [factorProduct]
    dsimp only [principalYLoss] at ht hold
    rw [hfit, hzero] at ht
    rw [hf0, h0] at hold
    have hz : frobSq (0 : PlaneMatrix n) = 0 := (frobSq_eq_zero_iff _).mpr rfl
    rw [hz, add_zero] at ht hold
    linarith only [ht, hold, hstrict]
  · intro i j t
    change T i j t - fitted (principalYStep hr p G U) i j t = _
    unfold principalYStep
    rw [fitted_incrementFactors, principalY_image hr s p hp]
    have hfitij := congrFun (congrFun hfit i) j
    have hzeroij := congrFun (congrFun hzero i) j
    change gFactor hr p 0 i (firstIndex r hr) * G j (firstIndex r hr)+
      factorProduct (uFactor hr p 0) U i j = 0 at hzeroij
    have he := herror i j t
    dsimp only [planeTarget] at hfitij
    norm_num only [zero_sub, zero_pow (by decide : 2 ≠ 0), add_zero, div_one] at hfitij
    rw [hzeroij, zero_mul, add_zero, hfitij]
    linarith only [he]


theorem principalY_coordinates {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (A : Fin n → Fin r → ℝ) (theta d : ℝ) (M : PlaneMatrix n)
    (hG : Function.Injective (designImage (gFactor hr p 0)))
    (hU : Function.Injective (designImage (uFactor hr p 0)))
    (hGc : ∀ a, (fun i => gFactor hr p 0 i a) ∈ LinearMap.range (designLinearMap A))
    (hUc : ∀ a, (fun i => uFactor hr p 0 i a) ∈ LinearMap.range (designLinearMap A))
    (hMc : ∀ j, (fun i => M i j) ∈ LinearMap.range (designLinearMap A)) :
    ∃ G c, factorProduct (gFactor hr p 0) G = planeTarget theta d 0 M ∧
      designImage (uFactor hr p 0) c = fun i => gFactor hr p 0 i (firstIndex r hr) := by
  let S := LinearMap.range (designLinearMap A)
  have hsubG : Set.range (designImage (gFactor hr p 0)) ⊆ Set.range (designImage A) := by
    rintro x ⟨c, rfl⟩
    exact designImage_mem_of_columns S _ hGc c
  have hsubU : Set.range (designImage (uFactor hr p 0)) ⊆ Set.range (designImage A) := by
    rintro x ⟨c, rfl⟩
    exact designImage_mem_of_columns S _ hUc c
  have hcoords : ∀ j, ∃ c, designImage (gFactor hr p 0) c =
      fun i => planeTarget theta d 0 M i j := by
    intro j
    apply signal_coordinate_exists _ A hG hsubG
    have hm := S.smul_mem (theta * (0 - d) / (1 + (0:ℝ) ^ 2)) (hMc j)
    exact hm
  choose G hGfit using hcoords
  obtain ⟨c, hc⟩ := signal_coordinate_exists (uFactor hr p 0) A hU hsubU
    (fun i => gFactor hr p 0 i (firstIndex r hr)) (hGc (firstIndex r hr))
  refine ⟨G, c, ?_, hc⟩
  funext i j
  exact congrFun (hGfit j) i

theorem principalYStep_g {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) :
    gFactor hr (principalYStep hr p G U) 1 = fun i a => gFactor hr p 1 i a + G i a := by
  funext i a
  simp only [gFactor, principalYStep, incrementFactors, firstYBlock, block, ite_true,
    principalYDelta, Equiv.symm_apply_apply, firstXGroups]

theorem principalYStep_u {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) :
    uFactor hr (principalYStep hr p G U) 1 = fun i a => uFactor hr p 1 i a + U i a := by
  funext i a
  simp only [uFactor, principalYStep, incrementFactors, firstYBlock, block, ite_true,
    principalYDelta, Equiv.symm_apply_apply, firstXGroups]

theorem principalYStep_other {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) (m : Fin 3) (hm : m ≠ 1) :
    (principalYStep hr p G U) m = p m := by
  funext i l
  simp only [principalYStep, incrementFactors, firstYBlock, block]
  exact ite_eq_right hm

end Proof
