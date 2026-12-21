/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryPair

/-!
# The frozen remainder outside g,h,u

After the first Y fit the g and u residuals vanish. The remaining tensor splits into
its h contraction and a remainder orthogonal to all three directions.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem vecDot_sub_scale {n : ℕ} (v h z : Fin n → ℝ) (c : ℝ) :
    vecDot (fun t => v t - c * h t) z = vecDot v z - c * vecDot h z := by
  simp only [vecDot, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

theorem twoSliceRemainder_dot {n : ℕ} (T : Tensor n) (g u h : Fin n → ℝ) (i j : Fin n) :
    vecDot (twoSliceRemainder T g u i j) h = tensorContraction T h i j -
      tensorContraction T g i j * vecDot g h - tensorContraction T u i j * vecDot u h := by
  unfold twoSliceRemainder
  rw [vecDot_sub_scale, vecDot_sub_scale]
  rfl

def threeSliceRemainder {n : ℕ} (T : Tensor n) (g h u : Fin n → ℝ) : Tensor n :=
  fun i j t => twoSliceRemainder T g u i j t - tensorContraction T h i j * h t

theorem threeSliceRemainder_g {n : ℕ} (T : Tensor n) (g h u : Fin n → ℝ)
    (hg : vecSq g = 1) (hgu : vecDot g u = 0) (hgh : vecDot g h = 0) (i j : Fin n) :
    vecDot (threeSliceRemainder T g h u i j) g = 0 := by
  have hhg : vecDot h g = 0 := by simpa only [vecDot, mul_comm] using hgh
  change vecDot (fun t => twoSliceRemainder T g u i j t - tensorContraction T h i j * h t) g = 0
  rw [vecDot_sub_scale, twoSliceRemainder_g T g u hg hgu, hhg]
  ring

theorem threeSliceRemainder_h {n : ℕ} (T : Tensor n) (g h u : Fin n → ℝ)
    (hh : vecSq h = 1) (hgh : vecDot g h = 0) (hhu : vecDot h u = 0) (i j : Fin n) :
    vecDot (threeSliceRemainder T g h u i j) h = 0 := by
  have huh : vecDot u h = 0 := by simpa only [vecDot, mul_comm] using hhu
  change vecDot (fun t => twoSliceRemainder T g u i j t - tensorContraction T h i j * h t) h = 0
  rw [vecDot_sub_scale, twoSliceRemainder_dot, vecDot_self, hh, hgh, huh]
  ring

theorem threeSliceRemainder_u {n : ℕ} (T : Tensor n) (g h u : Fin n → ℝ)
    (hu : vecSq u = 1) (hgu : vecDot g u = 0) (hhu : vecDot h u = 0) (i j : Fin n) :
    vecDot (threeSliceRemainder T g h u i j) u = 0 := by
  change vecDot (fun t => twoSliceRemainder T g u i j t - tensorContraction T h i j * h t) u = 0
  rw [vecDot_sub_scale, twoSliceRemainder_h T g u hu hgu, hhu]
  ring

/-- The full residual of the second target has exactly the plane shape that starts preparation. -/
theorem firstY_plane_residual {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (P R Q : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (a : Fin r → ℝ)
    (hv : designImage R a = v)
    (hG : tensorContraction T (initialG s) = factorProduct P Q)
    (hU : tensorContraction T (initialU s) =
      (fun i j => P i (firstIndex r hr) * Q j (firstIndex r hr) + factorProduct R Q i j))
    (i j t : Fin n) :
    T i j t - fitted (firstYState hr s P R v Q (factorAdjust Q (initialExtra s) a)) i j t =
      threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
        tensorContraction T (initialH s) i j * initialH s t := by
  rw [fitted_firstYState, firstY_u_exact P R Q v (initialExtra s) (firstIndex r hr) a hv]
  rw [← hG, ← hU]
  unfold threeSliceRemainder twoSliceRemainder
  ring

end Proof
