/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalSupportSteps

/-!
# The full plane residual invariant, retaining the orthogonal input remainder
-/

@[expose] public section

noncomputable section

namespace Proof

def PlaneInvariant {n r : ℕ} (s : Signs r) (T : Tensor n)
    (p : Factors n (width r)) (theta d : ℝ) : Prop :=
  ∀ i j t, T i j t - fitted p i j t =
    threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
      theta * tensorContraction T (initialH s) i j * (initialH s t - d * initialG s t)

theorem planeRemainder_orthogonal {n r : ℕ} (hn : 2 < n) (s : Signs r) (T : Tensor n) :
    (∀ i j, vecDot (threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j)
      (initialG s) = 0) ∧
    (∀ i j, vecDot (threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j)
      (initialH s) = 0) ∧
    (∀ i j, vecDot (threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j)
      (initialU s) = 0) := by
  have hg := initialG_unit (r := r) (by omega : 0 < n) s
  have hh := initialH_unit (r := r) (by omega : 1 < n) s
  have hu := initialU_unit (r := r) hn s
  have hgh := initialG_H_orthogonal (r := r) (by omega : 1 < n) s
  have hgu := initialG_U_orthogonal (r := r) hn s
  have hhu := initialH_U_orthogonal (r := r) hn s
  exact ⟨threeSliceRemainder_g T _ _ _ hg hgu hgh,
    threeSliceRemainder_h T _ _ _ hh hgh hhu,
    threeSliceRemainder_u T _ _ _ hu hgu hhu⟩

theorem PlaneInvariant.permute {n r : ℕ} (s : Signs r) (T : Tensor n)
    (p : Factors n (width r)) (theta d : ℝ) (h : PlaneInvariant s T p theta d)
    (e : Equiv.Perm (Fin (width r))) : PlaneInvariant s T (permuteFactors e p) theta d := by
  intro i j t
  rw [fitted_permute]
  exact h i j t

theorem PlaneInvariant.zero_slope {n r : ℕ} (s : Signs r) (T : Tensor n)
    (p : Factors n (width r)) (theta : ℝ)
    (h : ∀ i j t, T i j t - fitted p i j t =
      threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
        theta * tensorContraction T (initialH s) i j * initialH s t) :
    PlaneInvariant s T p theta 0 := by
  simpa only [PlaneInvariant, zero_mul, sub_zero] using h

end Proof
