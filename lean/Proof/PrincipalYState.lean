/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationPreservation

/-!
# The actual default principal Y block
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def gFactor {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r)) (m : Fin 3) :
    Fin n → Fin r → ℝ := fun i a => p m i (slotGroupEquiv r hr (.inl a))

def uFactor {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r)) (m : Fin 3) :
    Fin n → Fin r → ℝ := fun i a => p m i (slotGroupEquiv r hr (.inr (.inl a)))

def principalYDelta {n r : ℕ} (hr : 2 ≤ r) (G U : Fin n → Fin r → ℝ) :
    Fin n → Fin (width r) → ℝ := fun i l =>
  firstXGroups G U 0 i ((slotGroupEquiv r hr).symm l)

def principalYStep {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) : Factors n (width r) :=
  incrementFactors (firstYBlock r) p (principalYDelta hr G U)

theorem tail_not_firstY (r : ℕ) (hr : 2 ≤ r)
    (a : Unit ⊕ (Fin (6 * r) ⊕ Fin (3 * r - 1))) :
    slotGroupEquiv r hr (.inr (.inr a)) ∉ (firstYBlock r).columns := by
  intro hc
  have hv := (firstYBlock_mem r _).mp hc
  rcases a with a | a
  · change 2 * r < 2 * r at hv
    omega
  · rcases a with a | a
    · change 2 * r + 1 + a.val < 2 * r at hv
      omega
    · change 8 * r + 1 + a.val < 2 * r at hv
      omega

theorem principalYStep_admissible {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) : admissible (firstYBlock r) p (principalYStep hr p G U) := by
  apply incrementFactors_admissible
  intro i l hl
  obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
  simp only [principalYDelta, Equiv.symm_apply_apply]
  rcases a with a | a
  · exfalso
    apply hl
    apply (firstYBlock_mem r _).mpr
    change a.val < 2 * r
    have ha := a.isLt
    omega
  · rcases a with a | a
    · exfalso
      apply hl
      apply (firstYBlock_mem r _).mpr
      change r + a.val < 2 * r
      have ha := a.isLt
      omega
    · rcases a with a | a <;> rfl

theorem principalYStep_reconstruct {n r : ℕ} (hr : 2 ≤ r) (p q : Factors n (width r))
    (hq : admissible (firstYBlock r) p q) :
    principalYStep hr p
      (fun i a => gFactor hr q 1 i a - gFactor hr p 1 i a)
      (fun i a => uFactor hr q 1 i a - uFactor hr p 1 i a) = q := by
  have hd : principalYDelta hr
      (fun i a => gFactor hr q 1 i a - gFactor hr p 1 i a)
      (fun i a => uFactor hr q 1 i a - uFactor hr p 1 i a) =
      (fun i l => q 1 i l - p 1 i l) := by
    funext i l
    obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
    simp only [principalYDelta, Equiv.symm_apply_apply]
    rcases a with a | a
    · rfl
    · rcases a with a | a
      · rfl
      · have he := hq 1 i _ (Or.inr (tail_not_firstY r hr a))
        rw [he, sub_self]
        rcases a with a | a <;> rfl
  unfold principalYStep
  rw [hd]
  exact incrementFactors_of_admissible (firstYBlock r) p q hq

theorem principalY_image {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (p : Factors n (width r))
    (hp : p 2 = (initial r s) 2) (G U : Fin n → Fin r → ℝ) (i j t : Fin n) :
    blockImage (firstYBlock r) p (principalYDelta hr G U) i j t =
      factorProduct (gFactor hr p 0) G i j * initialG s t+
        (gFactor hr p 0 i (firstIndex r hr) * G j (firstIndex r hr)+
          factorProduct (uFactor hr p 0) U i j) * initialU s t := by
  change (∑ l, p 0 i l * principalYDelta hr G U j l * p 2 t l) = _
  rw [sum_slot_groups r hr]
  simp only [principalYDelta, Equiv.symm_apply_apply, firstXGroups, Pi.zero_apply,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hp]
  simp only [initial_G_third hr s, initial_U_third hr s]
  have he : ∀ a : Fin r, a.val = 0 ↔ a = firstIndex r hr := by
    intro a
    change a.val = (firstIndex r hr).val ↔ a = firstIndex r hr
    exact Fin.ext_iff.symm
  simp_rw [he]
  simp only [gFactor, uFactor, factorProduct, initialG, initialU, mul_add, mul_ite,
    mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_mul]
  ring


def principalYUSlice {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) : PlaneMatrix n := fun i j =>
  gFactor hr p 0 i (firstIndex r hr) * G j (firstIndex r hr) + factorProduct (uFactor hr p 0) U i j

end Proof
