/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessCycleFrames

/-!
# The exact scalar principal factors at every corrected-witness cycle boundary
-/

@[expose] public section

noncomputable section

namespace Proof

def witnessPrincipalXScale (star : Bool) (k : ℕ) (h w : ℝ) : ℝ :=
  if star then if 6 ≤ k ∧ k < 8 then w else 1
  else if 3 ≤ k ∧ k < 11 then h else 1

def witnessPrincipalYScale (star : Bool) (k : ℕ) (h w : ℝ) : ℝ :=
  if star then if 3 ≤ k ∧ k < 11 then h else 1
  else if 6 ≤ k ∧ k < 8 then w else 1

theorem WitnessSetup.principal_first {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : ℕ) (star : Bool) (k : Fin 12)
    (p : Factors n (width r)) (hp : CycleInvariant (v.context.cycle pair star) k p) :
    gFactor hr p 0 = scaleFactor
      (witnessPrincipalXScale star k.val (witnessH v.delta pair) (witnessW v.delta pair star))
      (fun i a => witnessA n r i a) := by
  have he : gFactor hr p 0 = fun i a => cyclePlannedX star k.val
      (v.context.cycle pair star).P (v.context.cycle pair star).frame.H
      (v.context.cycle pair star).frame.W i a := hp.first
  rw [v.cycle_H pair star, v.cycle_W pair star, v.cycle_P pair star] at he
  rw [he]
  funext i a
  simp only [cyclePlannedX, witnessPrincipalXScale]
  split_ifs <;> simp only [Matrix.mul_diagonal, scaleFactor, one_mul]
  all_goals ring

theorem WitnessSetup.principal_second {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : ℕ) (star : Bool) (k : Fin 12)
    (p : Factors n (width r)) (hp : CycleInvariant (v.context.cycle pair star) k p) :
    gFactor hr p 1 = scaleFactor
      (witnessPrincipalYScale star k.val (witnessH v.delta pair) (witnessW v.delta pair star))
      (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) := by
  have he : gFactor hr p 1 = fun i a => cyclePlannedY star k.val
      (v.context.cycle pair star).Q (v.context.cycle pair star).frame.H
      (v.context.cycle pair star).frame.W i a := hp.second
  rw [v.cycle_H pair star, v.cycle_W pair star, v.cycle_Q pair star] at he
  rw [he]
  funext i a
  simp only [cyclePlannedY, witnessPrincipalYScale, Matrix.diagonal_transpose]
  split_ifs <;> simp only [Matrix.mul_diagonal, Matrix.of_apply, scaleFactor, one_mul]
  all_goals ring

theorem witness_principal_scales_positive (star : Bool) (k : ℕ) (h w : ℝ)
    (hh : 0 < h) (hw : 0 < w) :
    0 < witnessPrincipalXScale star k h w ∧ 0 < witnessPrincipalYScale star k h w := by
  constructor <;> simp only [witnessPrincipalXScale, witnessPrincipalYScale]
  all_goals split_ifs <;> first | exact hh | exact hw | exact zero_lt_one

end Proof
