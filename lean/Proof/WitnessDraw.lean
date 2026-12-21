/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessFirstFits
public import Proof.OpeningSpectralFrame

/-!
# The corrected full matrix witness point for every initializer sign string
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def witnessA (n r : ℕ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of (initialFrame (n := n) (r := r) (fun _ => true))

def witnessPoint (n r : ℕ) (hr : 2 ≤ r) (s : Signs r) (delta : ℝ) : Draw n r := fun q =>
  if q.1 = 0 then witnessA n r q.2.1 q.2.2
  else if q.1 = 1 then witnessB (initialFrame s) (initialExtra s) (firstIndex r hr) q.2.1 q.2.2
  else witnessC (initialG s) (initialH s) (initialU s) (firstIndex r hr) delta q.2.1 q.2.2

theorem witnessPoint_A (n r : ℕ) (hr : 2 ≤ r) (s : Signs r) (delta : ℝ) :
    drawMatrix (witnessPoint n r hr s delta) 0 = witnessA n r := by
  ext i a
  simp only [drawMatrix, witnessPoint, Matrix.of_apply, ite_true]

theorem witnessPoint_B (n r : ℕ) (hr : 2 ≤ r) (s : Signs r) (delta : ℝ) :
    drawMatrix (witnessPoint n r hr s delta) 1 =
      Matrix.of (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) := by
  ext i a
  simp [drawMatrix, witnessPoint]

theorem witnessPoint_C (n r : ℕ) (hr : 2 ≤ r) (s : Signs r) (delta : ℝ) :
    drawMatrix (witnessPoint n r hr s delta) 2 =
      witnessC (initialG s) (initialH s) (initialU s) (firstIndex r hr) delta := by
  ext i a
  simp [drawMatrix, witnessPoint]

theorem witnessA_injective {n r : ℕ} (hn : r ≤ n) :
    Function.Injective (designImage (fun i a => witnessA n r i a)) := by
  exact frame_injective _ (initialFrame_gram hn (fun _ => true))

theorem witnessPoint_prescriptions {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) :
    contractionWeights (drawMatrix (witnessPoint n r hr s delta) 2) (initialG s) =
        (fun _ => 1) ∧
      contractionWeights (drawMatrix (witnessPoint n r hr s delta) 2) (initialH s) =
        (fun _ => delta) ∧
      contractionWeights (drawMatrix (witnessPoint n r hr s delta) 2) (initialU s) =
        (fun a => 1 + if a = firstIndex r hr then 1 else 0) := by
  rw [witnessPoint_C]
  exact witnessC_prescriptions _ _ _ _ delta (initialG_unit (by omega) s)
    (initialH_unit (by omega) s) (initialU_unit (by omega) s)
    (initialG_H_orthogonal (by omega) s) (initialG_U_orthogonal (by omega) s)
    (initialH_U_orthogonal (by omega) s)

theorem witnessPoint_S {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) : openingS s (witnessPoint n r hr s delta) = 1 := by
  unfold openingS
  rw [witnessPoint_B]
  let F : Fin n → Fin r → ℝ := initialFrame s
  let f : Fin n → ℝ := initialExtra s
  let e := firstIndex r hr
  have hF := initialFrame_gram hn.le s
  ext a b
  change (∑ i, witnessB F f e i a * F i b) = (1 : Matrix (Fin r) (Fin r) ℝ) a b
  have hbase : (∑ i, F i a * F i b) = (1 : Matrix (Fin r) (Fin r) ℝ) a b :=
    congrFun (congrFun hF a) b
  have horth : (∑ i, f i * F i b) = 0 := by
    simpa only [mul_comm] using initialFrame_extra_orthogonal hn s b
  simp only [witnessB, add_mul, Finset.sum_add_distrib]
  by_cases ha : a = e
  · simp only [ite_eq_left ha, horth, add_zero]
    exact hbase
  · simp only [ite_eq_right ha, zero_mul, Finset.sum_const_zero, add_zero]
    exact hbase

theorem witnessPoint_lambda {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) : sliceLambda s (witnessPoint n r hr s delta) = fun _ => delta := by
  have hp := witnessPoint_prescriptions hr hn s delta
  funext a
  simp only [sliceLambda, hp.1, hp.2.1, div_one]

end Proof
