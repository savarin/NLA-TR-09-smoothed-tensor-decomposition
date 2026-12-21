/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessPrepared

/-!
# Every corrected witness cycle has scalar principal transition matrices
-/

@[expose] public section

noncomputable section

namespace Proof

def witnessH (delta : ℝ) (pair : ℕ) : ℝ :=
  1 + pairNode prepFinalTheta pair * delta

def witnessW (delta : ℝ) (pair : ℕ) (star : Bool) : ℝ :=
  (1 + cycleW (if star then bStar else 1) * pairNode prepFinalTheta pair * delta) /
    witnessH delta pair

theorem WitnessSetup.inverse {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) : v.spectral.V = 1 := by
  have he := v.spectral.inverse
  rw [witnessPoint_S hr hn s v.delta, Matrix.one_mul] at he
  exact he

theorem WitnessSetup.cycle_P {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : ℕ) (star : Bool) :
    (v.context.cycle pair star).P = witnessA n r := by
  change Matrix.of (openingP s (inputTensor (witnessPoint n r hr s v.delta))) = _
  exact congrArg Matrix.of (witnessPoint_P hr hn s v.delta)

theorem WitnessSetup.cycle_Q {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : ℕ) (star : Bool) :
    (v.context.cycle pair star).Q =
      Matrix.of (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) := by
  exact congrArg Matrix.of v.right

theorem WitnessSetup.cycle_H {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : ℕ) (star : Bool) :
    (v.context.cycle pair star).frame.H = Matrix.diagonal (fun _ => witnessH v.delta pair) := by
  change conjugate (openingS s (witnessPoint n r hr s v.delta)) v.spectral.V
    (cycleH (sliceLambda s (witnessPoint n r hr s v.delta))
      (pairNode prepFinalTheta pair)) = _
  rw [v.inverse, witnessPoint_S hr hn s v.delta, witnessPoint_lambda hr hn s v.delta]
  simp only [conjugate, Matrix.one_mul, Matrix.mul_one]
  rfl

theorem WitnessSetup.cycle_W {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : ℕ) (star : Bool) :
    (v.context.cycle pair star).frame.W =
      Matrix.diagonal (fun _ => witnessW v.delta pair star) := by
  change conjugate (openingS s (witnessPoint n r hr s v.delta)) v.spectral.V
    (cycleWMatrix (sliceLambda s (witnessPoint n r hr s v.delta))
      (pairNode prepFinalTheta pair) (cycleW (if star then bStar else 1))) = _
  rw [v.inverse, witnessPoint_S hr hn s v.delta, witnessPoint_lambda hr hn s v.delta]
  simp only [conjugate, Matrix.one_mul, Matrix.mul_one]
  rfl

theorem WitnessSetup.cycle_scalars {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) :
    0 < witnessH v.delta pair.val ∧ witnessH v.delta pair.val < 1 ∧
      0 < witnessW v.delta pair.val true ∧ witnessW v.delta pair.val true < 1 ∧
      0 < witnessW v.delta pair.val false ∧ witnessW v.delta pair.val false < 1 := by
  exact v.scalars pair

end Proof
