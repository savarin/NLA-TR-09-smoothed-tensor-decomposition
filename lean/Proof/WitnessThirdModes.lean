/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessInput

/-!
# Corrected witness third factors

Section 6.1 prescribes C transpose g=1, C transpose h=delta*1, and C transpose u=1+e.
The repeated ratios belong only to the changing-basis witness, as in the reviewed source.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem vecDot_comm {n : ℕ} (v w : Fin n → ℝ) : vecDot v w = vecDot w v := by
  unfold vecDot
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

def witnessC {n r : ℕ} (g h u : Fin n → ℝ) (e : Fin r) (delta : ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun t l => g t+delta*h t+(1+(if l=e then 1 else 0))*u t

theorem witnessC_contraction {n r : ℕ} (g h u v : Fin n → ℝ) (e : Fin r)
    (delta : ℝ) (l : Fin r) :
    contractionWeights (witnessC g h u e delta) v l = vecDot g v+delta*vecDot h v+
      (1+(if l=e then 1 else 0))*vecDot u v := by
  simp only [contractionWeights, witnessC, Matrix.of_apply, vecDot, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- The explicit third factors satisfy all three corrected witness prescriptions. -/
theorem witnessC_prescriptions {n r : ℕ} (g h u : Fin n → ℝ) (e : Fin r) (delta : ℝ)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hu : vecSq u = 1)
    (hgh : vecDot g h = 0) (hgu : vecDot g u = 0) (hhu : vecDot h u = 0) :
    contractionWeights (witnessC g h u e delta) g = (fun _ => 1) ∧
      contractionWeights (witnessC g h u e delta) h = (fun _ => delta) ∧
      contractionWeights (witnessC g h u e delta) u = (fun l => 1+(if l=e then 1 else 0)) := by
  have hhg : vecDot h g = 0 := by rw [vecDot_comm]; exact hgh
  have hug : vecDot u g = 0 := by rw [vecDot_comm]; exact hgu
  have huh : vecDot u h = 0 := by rw [vecDot_comm]; exact hhu
  refine ⟨?_, ?_, ?_⟩
  · funext l
    rw [witnessC_contraction, vecDot_self, hg, hhg, hug]
    ring
  · funext l
    rw [witnessC_contraction, hgh, vecDot_self, hh, huh]
    ring
  · funext l
    rw [witnessC_contraction, hgu, hhu, vecDot_self, hu]
    ring

end Proof
