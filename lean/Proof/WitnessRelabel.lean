/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessPrincipalConstruct

/-!
# Exact changing bases under the two physical recording permutations
-/

@[expose] public section

noncomputable section

namespace Proof

theorem permuteFactors_refl {n k : ℕ} (p : Factors n k) :
    permuteFactors (Equiv.refl _) p = p := by
  rfl

theorem swap_v_recorded_uFactor {n r : ℕ} (hr : 2 ≤ r)
    (idx : Fin (3 * r - 1)) (p : Factors n (width r)) (m : Fin 3) :
    uFactor hr (permuteFactors (Equiv.swap (vSlot r hr) (recordedSlot r hr idx)) p) m =
      uFactor hr p m := by
  funext i a
  apply congrArg (p m i)
  apply Equiv.swap_apply_of_ne_of_ne
  · intro he
    have hs := (slotGroupEquiv r hr).injective he
    cases hs
  · intro he
    have hs := (slotGroupEquiv r hr).injective he
    cases hs

theorem swap_v_recorded_vFactor {n r : ℕ} (hr : 2 ≤ r)
    (idx : Fin (3 * r - 1)) (p : Factors n (width r)) (m : Fin 3) :
    vFactor hr (permuteFactors (Equiv.swap (vSlot r hr) (recordedSlot r hr idx)) p) m =
      (fun i => p m i (recordedSlot r hr idx)) := by
  funext i
  exact congrArg (p m i) (Equiv.swap_apply_left _ _)

theorem swap_u_recorded_uFactor {n r : ℕ} (hr : 2 ≤ r)
    (idx : Fin (3 * r - 1)) (p : Factors n (width r)) (m : Fin 3) :
    uFactor hr (permuteFactors (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)) p) m =
      (fun i a => if a = firstIndex r hr then p m i (recordedSlot r hr idx)
        else uFactor hr p m i a) := by
  funext i a
  by_cases ha : a = firstIndex r hr
  · subst a
    simpa only [uFactor, permuteFactors, uFirstSlot, ite_true] using
      congrArg (p m i) (Equiv.swap_apply_left (uFirstSlot r hr) (recordedSlot r hr idx))
  · have hne : slotGroupEquiv r hr (.inr (.inl a)) ≠ uFirstSlot r hr := by
      intro he
      apply ha
      have hh := congrArg Fin.val he
      change r + a.val = r at hh
      apply Fin.ext
      change a.val = 0
      omega
    have hnl : slotGroupEquiv r hr (.inr (.inl a)) ≠ recordedSlot r hr idx := by
      intro he
      have hh := congrArg Fin.val he
      change r + a.val = 8 * r + 1 + idx.val at hh
      have ha := a.isLt
      omega
    simp only [uFactor, permuteFactors, Equiv.swap_apply_of_ne_of_ne hne hnl,
      ite_eq_right ha]

theorem cyclePermutation_X_uFactor {n r : ℕ} (hr : 2 ≤ r)
    (idx : Fin (3 * r - 1)) (star : Bool) (j : Fin 11) (hm : cycleMode star j = 0)
    (p : Factors n (width r)) (m : Fin 3) :
    uFactor hr (permuteFactors (cyclePermutation r hr idx star j) p) m = uFactor hr p m := by
  cases star <;> fin_cases j <;> norm_num [cycleMode, cyclePermutation] at *
  all_goals first | rfl | exact swap_v_recorded_uFactor hr idx p m

theorem cyclePermutation_X_v_second {n r : ℕ} (hr : 2 ≤ r)
    (idx : Fin (3 * r - 1)) (star : Bool) (j : Fin 11) (hm : cycleMode star j = 0)
    (p : Factors n (width r)) (f : Fin n → ℝ) (hv : vFactor hr p 1 = f)
    (hl : star = true → j.val = 5 → (fun i => p 1 i (recordedSlot r hr idx)) = f) :
    vFactor hr (permuteFactors (cyclePermutation r hr idx star j) p) 1 = f := by
  cases star <;> fin_cases j <;> norm_num [cycleMode, cyclePermutation] at *
  all_goals first | exact hv | exact (swap_v_recorded_vFactor hr idx p 1).trans hl

theorem swap_u_recorded_basis {n r : ℕ} (hr : 2 ≤ r)
    (idx : Fin (3 * r - 1)) (p : Factors n (width r))
    (A : Fin n → Fin r → ℝ) (xi ell : ℝ)
    (hu : uFactor hr p 0 = scaleOneColumn A (firstIndex r hr) xi)
    (hl : (fun i => p 0 i (recordedSlot r hr idx)) = fun i => ell * A i (firstIndex r hr)) :
    uFactor hr (permuteFactors (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)) p) 0 =
      scaleOneColumn A (firstIndex r hr) ell := by
  rw [swap_u_recorded_uFactor hr idx p 0, hu]
  funext i a
  by_cases ha : a = firstIndex r hr
  · subst a
    simp only [ite_true, scaleOneColumn]
    exact congrFun hl i
  · simp only [ite_eq_right ha, scaleOneColumn]

theorem auxiliary_admissible_uFactor {n r : ℕ} (hr : 2 ≤ r)
    (p q : Factors n (width r)) (m mode : Fin 3) (a : Fin 6)
    (ha : admissible (auxiliaryBlock r m a) p q) : uFactor hr q mode = uFactor hr p mode := by
  funext i l
  apply ha
  right
  exact auxiliary_not_mem_outside m a _ (uSlot_outside hr l)

theorem auxiliary_admissible_vFactor {n r : ℕ} (hr : 2 ≤ r)
    (p q : Factors n (width r)) (m mode : Fin 3) (a : Fin 6)
    (ha : admissible (auxiliaryBlock r m a) p q) : vFactor hr q mode = vFactor hr p mode := by
  funext i
  apply ha
  right
  exact auxiliary_not_mem_outside m a _ (vSlot_outside hr)

theorem WitnessBasisForms.auxiliary {n r : ℕ} (hr : 2 ≤ r)
    (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (xi zeta : ℝ)
    (p q : Factors n (width r)) (hp : WitnessBasisForms hr A B f xi zeta p)
    (m : Fin 3) (a : Fin 6) (ha : admissible (auxiliaryBlock r m a) p q) :
    WitnessBasisForms hr A B f xi zeta q := by
  exact ⟨(auxiliary_admissible_uFactor hr p q m 0 a ha).trans hp.first,
    (auxiliary_admissible_uFactor hr p q m 1 a ha).trans hp.second,
    (auxiliary_admissible_vFactor hr p q m 1 a ha).trans hp.extra⟩

end Proof
