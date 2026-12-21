/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RecordedSlotPermutations

/-!
# The actual exceptional principal solves

Relabeling the full current state gives exactly the selected sets required by the frozen
schedule. The unique minimizers and counted computation transport back to physical L slots.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem recorded_x_schedule_block (r : ℕ) (hr : 2 ≤ r) (j : Fin (3 * r - 1)) :
    permuteBlock (Equiv.swap (vSlot r hr) (recordedSlot r hr j)).symm (firstXBlock r) =
      block r 0 (principalSlots r j.val 2 true 0) := by
  have hs : (Equiv.swap (vSlot r hr) (recordedSlot r hr j)).symm =
      Equiv.swap (vSlot r hr) (recordedSlot r hr j) := by rfl
  rw [hs, recorded_x_block]
  simp only [principalSlots, ite_true, and_self,
    List.append_assoc]

theorem recorded_y_schedule_block (r : ℕ) (hr : 2 ≤ r) (j : Fin (3 * r - 1))
    (hj : r ≤ j.val) :
    permuteBlock (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr j)).symm (firstYBlock r) =
      block r 1 (principalSlots r j.val 2 false 1) := by
  have hs : (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr j)).symm =
      Equiv.swap (uFirstSlot r hr) (recordedSlot r hr j) := by rfl
  rw [hs, recorded_y_block]
  simp only [principalSlots, show (1 : Fin 3) ≠ 0 by decide, ite_false,
    Bool.false_eq_true, and_self, hj, and_true, ite_true]

theorem recorded_x_actual {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n)
    (s : Signs r) (T : Tensor n) (p : Factors n (width r))
    (hp : p 2 = (initial r s) 2) (j : Fin (3 * r - 1))
    (R : Tensor n) (theta d : ℝ) (M : PlaneMatrix n)
    (hRg : ∀ i j, vecDot (R i j) (initialG s) = 0)
    (hRh : ∀ i j, vecDot (R i j) (initialH s) = 0)
    (hRu : ∀ i j, vecDot (R i j) (initialU s) = 0)
    (herror : ∀ i j t, T i j t - fitted p i j t =
      R i j t + theta * M i j * (initialH s t - d * initialG s t))
    (G : Fin n → Fin r → ℝ) (c : Fin r → ℝ) (gamma : ℝ) :
    let e := Equiv.swap (vSlot r hr) (recordedSlot r hr j)
    let P := permuteFactors e p
    factorProduct G (gFactor hr P 1) = planeTarget theta d 0 M →
    ((fun j => gFactor hr P 1 j (firstIndex r hr)) =
      fun j => designImage (uFactor hr P 1) c j + gamma * vFactor hr P 1 j) →
    Function.Injective (designImage (gFactor hr P 1)) →
    Function.Injective (designImage (augmentFrame (uFactor hr P 1) (vFactor hr P 1))) →
    0 < theta → d ≠ 0 → M ≠ 0 →
    let q := permuteFactors e.symm (principalXStep hr P G
      (principalXCompensationU hr G c) (principalXCompensationV hr G gamma))
    ActualStep T (block r 0 (principalSlots r j.val 2 true 0)) p q ∧
      ∀ i j t, T i j t - fitted q i j t = R i j t + theta * M i j * initialH s t := by
  intro e P hfit hy hG hE htheta hd hM
  have herrorP : ∀ i j t, T i j t - fitted P i j t =
      R i j t + theta * M i j * (initialH s t - d * initialG s t) := by
    simpa only [P, fitted_permute] using herror
  have he := principalX_actual hr hn s T P (recorded_x_third hr s p hp j)
    R theta d M hRg hRh hRu herrorP G c gamma hfit hy hG hE htheta hd hM
  have ha := he.1.permute e.symm T (firstXBlock r) P _
  have hb : permuteBlock e.symm (firstXBlock r) =
      block r 0 (principalSlots r j.val 2 true 0) := recorded_x_schedule_block r hr j
  have hrestore : permuteFactors e.symm P = p := permuteFactors_inverse e p
  refine ⟨?_, ?_⟩
  · simpa only [hb, hrestore] using ha
  · simpa only [fitted_permute] using he.2

theorem recorded_y_actual {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n)
    (s : Signs r) (T : Tensor n) (p : Factors n (width r))
    (hp : p 2 = (initial r s) 2) (j : Fin (3 * r - 1)) (hj : r ≤ j.val)
    (R : Tensor n) (theta d : ℝ) (M : PlaneMatrix n)
    (hRg : ∀ i j, vecDot (R i j) (initialG s) = 0)
    (hRh : ∀ i j, vecDot (R i j) (initialH s) = 0)
    (hRu : ∀ i j, vecDot (R i j) (initialU s) = 0)
    (herror : ∀ i j t, T i j t - fitted p i j t =
      R i j t + theta * M i j * (initialH s t - d * initialG s t))
    (G : Fin n → Fin r → ℝ) (c : Fin r → ℝ) :
    let e := Equiv.swap (uFirstSlot r hr) (recordedSlot r hr j)
    let P := permuteFactors e p
    factorProduct (gFactor hr P 0) G = planeTarget theta d 0 M →
    designImage (uFactor hr P 0) c = (fun i => gFactor hr P 0 i (firstIndex r hr)) →
    Function.Injective (designImage (gFactor hr P 0)) →
    Function.Injective (designImage (uFactor hr P 0)) →
    0 < theta → d ≠ 0 → M ≠ 0 →
    let q := permuteFactors e.symm (principalYStep hr P G (principalYCompensation hr G c))
    ActualStep T (block r 1 (principalSlots r j.val 2 false 1)) p q ∧
      ∀ i j t, T i j t - fitted q i j t = R i j t + theta * M i j * initialH s t := by
  intro e P hfit hc hG hU htheta hd hM
  have herrorP : ∀ i j t, T i j t - fitted P i j t =
      R i j t + theta * M i j * (initialH s t - d * initialG s t) := by
    simpa only [P, fitted_permute] using herror
  have he := principalY_actual hr hn s T P (recorded_y_third hr s p hp j)
    R theta d M hRg hRh hRu herrorP G c hfit hc hG hU htheta hd hM
  have ha : ActualStep T (firstYBlock r) P
      (principalYStep hr P G (principalYCompensation hr G c)) :=
    ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1⟩
  have hb : permuteBlock e.symm (firstYBlock r) =
      block r 1 (principalSlots r j.val 2 false 1) := recorded_y_schedule_block r hr j hj
  have hrestore : permuteFactors e.symm P = p := permuteFactors_inverse e p
  refine ⟨?_, ?_⟩
  · have ht := ha.permute e.symm T (firstYBlock r) P _
    simpa only [hb, hrestore] using ht
  · simpa only [fitted_permute] using he.2.2.2.2

end Proof
