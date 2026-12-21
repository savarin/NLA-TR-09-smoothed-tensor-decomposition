/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalYActual

/-!
# All competitors in the default principal X block

G, U and V change in the same solve. All current H and L contributions remain frozen.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def vFactor {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r)) (m : Fin 3) : Fin n → ℝ :=
  fun i => p m i (slotGroupEquiv r hr (.inr (.inr (.inl ()))))

def principalXDelta {n r : ℕ} (hr : 2 ≤ r) (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    Fin n → Fin (width r) → ℝ := fun i l => firstXGroups G U v i ((slotGroupEquiv r hr).symm l)

def principalXStep {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) : Factors n (width r) :=
  incrementFactors (firstXBlock r) p (principalXDelta hr G U v)

theorem tail_not_firstX (r : ℕ) (hr : 2 ≤ r) (a : Fin (6 * r) ⊕ Fin (3 * r - 1)) :
    slotGroupEquiv r hr (.inr (.inr (.inr a))) ∉ (firstXBlock r).columns := by
  intro hc
  have hv := (firstXBlock_mem r _).mp hc
  rcases a with a | a
  · change 2 * r + 1 + a.val ≤ 2 * r at hv
    omega
  · change 8 * r + 1 + a.val ≤ 2 * r at hv
    omega

theorem principalXStep_admissible {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    admissible (firstXBlock r) p (principalXStep hr p G U v) := by
  apply incrementFactors_admissible
  intro i l hl
  obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
  simp only [principalXDelta, Equiv.symm_apply_apply]
  rcases a with a | a
  · exfalso
    apply hl
    apply (firstXBlock_mem r _).mpr
    change a.val ≤ 2 * r
    have ha := a.isLt
    omega
  · rcases a with a | a
    · exfalso
      apply hl
      apply (firstXBlock_mem r _).mpr
      change r + a.val ≤ 2 * r
      have ha := a.isLt
      omega
    · rcases a with a | a
      · exfalso
        apply hl
        apply (firstXBlock_mem r _).mpr
        change 2 * r ≤ 2 * r
        exact le_rfl
      · rfl

theorem principalXStep_reconstruct {n r : ℕ} (hr : 2 ≤ r) (p q : Factors n (width r))
    (hq : admissible (firstXBlock r) p q) :
    principalXStep hr p
      (fun i a => gFactor hr q 0 i a - gFactor hr p 0 i a)
      (fun i a => uFactor hr q 0 i a - uFactor hr p 0 i a)
      (fun i => vFactor hr q 0 i - vFactor hr p 0 i) = q := by
  have hd : principalXDelta hr
      (fun i a => gFactor hr q 0 i a - gFactor hr p 0 i a)
      (fun i a => uFactor hr q 0 i a - uFactor hr p 0 i a)
      (fun i => vFactor hr q 0 i - vFactor hr p 0 i) =
      (fun i l => q 0 i l - p 0 i l) := by
    funext i l
    obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
    simp only [principalXDelta, Equiv.symm_apply_apply]
    rcases a with a | a
    · rfl
    · rcases a with a | a
      · rfl
      · rcases a with a | a
        · rcases a
          rfl
        · have he := hq 0 i _ (Or.inr (tail_not_firstX r hr a))
          rw [he, sub_self]
          rfl
  unfold principalXStep
  rw [hd]
  exact incrementFactors_of_admissible (firstXBlock r) p q hq

def principalXUSlice {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) : PlaneMatrix n := fun i j =>
  G i (firstIndex r hr) * gFactor hr p 1 j (firstIndex r hr) +
    factorProduct U (uFactor hr p 1) i j + v i * vFactor hr p 1 j

theorem principalX_image {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (p : Factors n (width r))
    (hp : p 2 = (initial r s) 2) (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (i j t : Fin n) :
    blockImage (firstXBlock r) p (principalXDelta hr G U v) i j t =
      factorProduct G (gFactor hr p 1) i j * initialG s t +
        principalXUSlice hr p G U v i j * initialU s t := by
  change (∑ l, principalXDelta hr G U v i l * p 1 j l * p 2 t l) = _
  rw [sum_slot_groups r hr]
  simp only [principalXDelta, Equiv.symm_apply_apply, firstXGroups, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [hp]
  simp only [initial_G_third hr s, initial_U_third hr s, initial_V_third hr s]
  have he : ∀ a : Fin r, a.val = 0 ↔ a = firstIndex r hr := by
    intro a
    change a.val = (firstIndex r hr).val ↔ a = firstIndex r hr
    exact Fin.ext_iff.symm
  simp_rw [he]
  simp only [gFactor, uFactor, vFactor, factorProduct, principalXUSlice, initialG, initialU,
    mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.sum_mul]
  ring

end Proof
