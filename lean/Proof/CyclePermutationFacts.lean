/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleBlockPlan
public import Proof.PrincipalSupport

/-!
# Replacement permutations preserve the spectral factors and all support hypotheses
-/

@[expose] public section

noncomputable section

namespace Proof

theorem gSlot_swap_fixed {r : ℕ} (hr : 2 ≤ r) (a b : Fin (width r))
    (ha : r ≤ a.val) (hb : r ≤ b.val) (j : Fin r) :
    Equiv.swap a b (slotGroupEquiv r hr (.inl j)) = slotGroupEquiv r hr (.inl j) := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro he
    have hv := congrArg Fin.val he
    change j.val = a.val at hv
    have hj := j.isLt
    omega
  · intro he
    have hv := congrArg Fin.val he
    change j.val = b.val at hv
    have hj := j.isLt
    omega

theorem cyclePermutation_symm (r : ℕ) (hr : 2 ≤ r) (pair : Fin (3 * r - 1))
    (star : Bool) (j : Fin 11) :
    (cyclePermutation r hr pair star j).symm = cyclePermutation r hr pair star j := by
  unfold cyclePermutation
  split_ifs <;> rfl

theorem cyclePermutation_fixed_g (r : ℕ) (hr : 2 ≤ r) (pair : Fin (3 * r - 1))
    (star : Bool) (j : Fin 11) :
    ∀ a, cyclePermutation r hr pair star j (slotGroupEquiv r hr (.inl a)) =
      slotGroupEquiv r hr (.inl a) := by
  intro a
  unfold cyclePermutation
  split_ifs
  · exact gSlot_swap_fixed hr _ _ (by change r ≤ 2 * r; omega)
      (by change r ≤ 8 * r + 1 + pair.val; omega) a
  · exact gSlot_swap_fixed hr _ _ (by rw [uFirstSlot_val])
      (by change r ≤ 8 * r + 1 + pair.val; omega) a
  · rfl
  · rfl

theorem cyclePermutation_gFactor {n r : ℕ} (hr : 2 ≤ r) (pair : Fin (3 * r - 1))
    (star : Bool) (j : Fin 11) (p : Factors n (width r)) (m : Fin 3) :
    gFactor hr (permuteFactors (cyclePermutation r hr pair star j) p) m = gFactor hr p m := by
  exact gFactor_permute_fixed hr _ p m (cyclePermutation_fixed_g r hr pair star j)

theorem cyclePermutation_third {n r : ℕ} (hr : 2 ≤ r) (pair : Fin (3 * r - 1))
    (star : Bool) (j : Fin 11) (s : Signs r) (p : Factors n (width r))
    (hp : p 2 = (initial r s) 2) :
    permuteFactors (cyclePermutation r hr pair star j) p 2 = (initial r s) 2 := by
  unfold cyclePermutation
  split_ifs
  · exact recorded_x_third hr s p hp pair
  · exact recorded_y_third hr s p hp pair
  · exact hp
  · exact hp

theorem cyclePermutation_twice {n r : ℕ} (hr : 2 ≤ r) (pair : Fin (3 * r - 1))
    (star : Bool) (j : Fin 11) (p : Factors n (width r)) :
    permuteFactors (cyclePermutation r hr pair star j)
      (permuteFactors (cyclePermutation r hr pair star j) p) = p := by
  simpa only [cyclePermutation_symm] using
    permuteFactors_inverse (cyclePermutation r hr pair star j) p

theorem PrincipalSupport.cyclePermutation {n r : ℕ} (hr : 2 ≤ r)
    (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (p : Factors n (width r))
    (hp : PrincipalSupport hr A B f p) (pair : Fin (3 * r - 1)) (star : Bool) (j : Fin 11) :
    PrincipalSupport hr A B f (permuteFactors (Proof.cyclePermutation r hr pair star j) p) := by
  unfold Proof.cyclePermutation
  split_ifs
  · exact hp.swap hr A B f p _ _ (vSlot_outside hr) (recordedSlot_outside hr pair)
      (by change r ≤ 2 * r; omega) (by change r ≤ 8 * r + 1 + pair.val; omega)
  · exact hp.swap hr A B f p _ _ (uSlot_outside hr (firstIndex r hr))
      (recordedSlot_outside hr pair) (by rw [uFirstSlot_val])
      (by change r ≤ 8 * r + 1 + pair.val; omega)
  · exact hp
  · exact hp

end Proof
