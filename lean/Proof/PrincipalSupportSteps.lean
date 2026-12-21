/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalSupport

/-!
# Every joint compensation preserves the stored signal-space invariants
-/

@[expose] public section

noncomputable section

namespace Proof

theorem principalXDelta_columns_mem {n r : ℕ} (hr : 2 ≤ r)
    (S : Submodule ℝ (Fin n → ℝ)) (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (hG : ∀ a, (fun i => G i a) ∈ S) (hU : ∀ a, (fun i => U i a) ∈ S) (hv : v ∈ S) :
    ∀ l, (fun i => principalXDelta hr G U v i l) ∈ S := by
  intro l
  obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
  simp only [principalXDelta, Equiv.symm_apply_apply]
  rcases a with a | a
  · exact hG a
  · rcases a with a | a
    · exact hU a
    · rcases a with a | a
      · exact hv
      · exact S.zero_mem

theorem PrincipalSupport.principalX {n r : ℕ} (hr : 2 ≤ r) (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (p : Factors n (width r)) (h : PrincipalSupport hr A B f p)
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (hG : ∀ a, (fun i => G i a) ∈ LinearMap.range (designLinearMap A))
    (hU : ∀ a, (fun i => U i a) ∈ LinearMap.range (designLinearMap A))
    (hv : v ∈ LinearMap.range (designLinearMap A)) :
    PrincipalSupport hr A B f (principalXStep hr p G U v) := by
  constructor
  · intro l hl
    change (fun i => p 0 i l + principalXDelta hr G U v i l) ∈ _
    exact (LinearMap.range (designLinearMap A)).add_mem (h.x l hl)
      (principalXDelta_columns_mem hr _ G U v hG hU hv l)
  · intro l hl
    rw [show (principalXStep hr p G U v) 1 = p 1 from
      principalXStep_other hr p G U v 1 (by decide)]
    exact h.y l hl
  · intro a
    change (fun i => principalXStep hr p G U v 1 i (slotGroupEquiv r hr (.inl a))) ∈ _
    rw [principalXStep_other hr p G U v 1 (by decide)]
    exact h.g a

theorem PrincipalSupport.compensatedX {n r : ℕ} (hr : 2 ≤ r)
    (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (p : Factors n (width r))
    (h : PrincipalSupport hr A B f p) (G : Fin n → Fin r → ℝ) (c : Fin r → ℝ)
    (gamma : ℝ) (hG : ∀ a, (fun i => G i a) ∈ LinearMap.range (designLinearMap A)) :
    PrincipalSupport hr A B f (principalXStep hr p G
      (principalXCompensationU hr G c) (principalXCompensationV hr G gamma)) := by
  apply h.principalX hr A B f p G _ _ hG
  · intro a
    have he := (LinearMap.range (designLinearMap A)).smul_mem (-c a) (hG (firstIndex r hr))
    have heq : (fun i => principalXCompensationU hr G c i a) =
        (-c a) • (fun i => G i (firstIndex r hr)) := by
      funext i
      simp only [principalXCompensationU, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact he
  · exact (LinearMap.range (designLinearMap A)).smul_mem (-gamma) (hG (firstIndex r hr))

theorem principalYDelta_columns_mem {n r : ℕ} (hr : 2 ≤ r)
    (S : Submodule ℝ (Fin n → ℝ)) (G U : Fin n → Fin r → ℝ)
    (hG : ∀ a, (fun i => G i a) ∈ S) (hU : ∀ a, (fun i => U i a) ∈ S) :
    ∀ l, (fun i => principalYDelta hr G U i l) ∈ S := by
  intro l
  obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
  simp only [principalYDelta, Equiv.symm_apply_apply]
  rcases a with a | a
  · exact hG a
  · rcases a with a | a
    · exact hU a
    · rcases a with a | a <;> exact S.zero_mem

theorem PrincipalSupport.principalY {n r : ℕ} (hr : 2 ≤ r) (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (p : Factors n (width r)) (h : PrincipalSupport hr A B f p)
    (G U : Fin n → Fin r → ℝ)
    (hG : ∀ a, (fun i => G i a) ∈ LinearMap.range (designLinearMap B))
    (hU : ∀ a, (fun i => U i a) ∈ LinearMap.range (designLinearMap B)) :
    PrincipalSupport hr A B f (principalYStep hr p G U) := by
  constructor
  · intro l hl
    rw [show (principalYStep hr p G U) 0 = p 0 from
      principalYStep_other hr p G U 0 (by decide)]
    exact h.x l hl
  · intro l hl
    change (fun i => p 1 i l + principalYDelta hr G U i l) ∈ _
    exact (LinearMap.range (designLinearMap (augmentFrame B f))).add_mem (h.y l hl)
      (principalYDelta_columns_mem hr _ G U
        (fun a => signal_mem_augment B f _ (hG a))
        (fun a => signal_mem_augment B f _ (hU a)) l)
  · intro a
    rw [principalYStep_g]
    exact (LinearMap.range (designLinearMap B)).add_mem (h.g a) (hG a)

theorem PrincipalSupport.compensatedY {n r : ℕ} (hr : 2 ≤ r)
    (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (p : Factors n (width r))
    (h : PrincipalSupport hr A B f p) (G : Fin n → Fin r → ℝ) (c : Fin r → ℝ)
    (hG : ∀ a, (fun i => G i a) ∈ LinearMap.range (designLinearMap B)) :
    PrincipalSupport hr A B f (principalYStep hr p G (principalYCompensation hr G c)) := by
  apply h.principalY hr A B f p G _ hG
  intro a
  have he := (LinearMap.range (designLinearMap B)).smul_mem (-c a) (hG (firstIndex r hr))
  have heq : (fun i => principalYCompensation hr G c i a) =
      (-c a) • (fun i => G i (firstIndex r hr)) := by
    funext i
    simp only [principalYCompensation, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact he

end Proof
