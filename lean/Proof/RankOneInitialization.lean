/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RankOneTrajectory

/-!
# Rank-one signed initialization

The two sign bits produce unit first-coordinate vectors. Nonzero second coordinates of
the input factors certify the two nonparallel conditions independently of either sign.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def firstAxis {n : ℕ} (epsilon : ℝ) : Fin n → ℝ :=
  fun i => if i.val = 0 then epsilon else 0

def firstSign (s : Signs 1) : ℝ := if s 0 then 1 else -1

def thirdSign (s : Signs 1) : ℝ := if s 2 then 1 else -1

@[simp] theorem firstSign_sq (s : Signs 1) : firstSign s ^ 2 = 1 := by
  unfold firstSign
  split <;> norm_num

@[simp] theorem thirdSign_sq (s : Signs 1) : thirdSign s ^ 2 = 1 := by
  unfold thirdSign
  split <;> norm_num

theorem firstSign_ne_zero (s : Signs 1) : firstSign s ≠ 0 := by
  intro h
  have hs := firstSign_sq s
  rw [h] at hs
  norm_num at hs

theorem thirdSign_ne_zero (s : Signs 1) : thirdSign s ≠ 0 := by
  intro h
  have hs := thirdSign_sq s
  rw [h] at hs
  norm_num at hs

theorem vecSq_firstAxis {n : ℕ} (hn : 0 < n) (epsilon : ℝ) :
    vecSq (firstAxis (n := n) epsilon) = epsilon^2 := by
  have he : firstAxis (n := n) epsilon =
      (fun i : Fin n => if i = ⟨0, hn⟩ then epsilon else 0) := by
    funext i
    simp [firstAxis, Fin.ext_iff]
  rw [he]
  simp [vecSq]

theorem vecDot_firstAxis {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (epsilon : ℝ) :
    vecDot v (firstAxis epsilon) = v ⟨0, hn⟩ * epsilon := by
  have he : firstAxis (n := n) epsilon =
      (fun i : Fin n => if i = ⟨0, hn⟩ then epsilon else 0) := by
    funext i
    simp [firstAxis, Fin.ext_iff]
  rw [he]
  simp [vecDot, mul_ite]

theorem firstAxis_nonparallel {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (epsilon scale : ℝ)
    (hv : v ⟨1, by omega⟩ ≠ 0) : v ≠ (fun i => scale * firstAxis epsilon i) := by
  intro h
  have hi := congrFun h ⟨1, by omega⟩
  simp only [firstAxis, Nat.one_ne_zero, ite_false, mul_zero] at hi
  exact hv hi

/-- The frozen counted initializer specification is exactly the rank-one signed-axis start. -/
theorem initial_one (n : ℕ) (s : Signs 1) :
    (initial (n := n) 1 s) =
      rankOneState 0 (firstAxis (firstSign s)) (firstAxis (thirdSign s)) := by
  funext m i l
  fin_cases m <;>
    simp [initial, rankOneState, firstAxis, signedAxis, firstSign, thirdSign, Fin.ext_iff]

/-- The three frozen rank-one blocks select the entire single factor column. -/
theorem schedule_one : schedule 1 = [oneBlock 0, oneBlock 1, oneBlock 2] := by
  have hb : ∀ m, block 1 m [0] = oneBlock m := by
    intro m
    rfl
  simp only [schedule, ite_true, hb]
  rfl

end Proof
