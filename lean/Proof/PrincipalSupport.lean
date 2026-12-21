/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalXCoordinates
public import Proof.PrincipalYActual
public import Proof.PrincipalStoredFactors

/-!
# Signal-space invariants on every non-auxiliary stored column

The H groups have their separate full auxiliary profile. This predicate covers all G, U, V
and L columns, including inactive and previously captured columns.
-/

@[expose] public section

noncomputable section

namespace Proof

def OutsideH (r : ℕ) (l : Fin (width r)) : Prop := l.val < 2 * r + 1 ∨ 8 * r + 1 ≤ l.val

structure PrincipalSupport {n r : ℕ} (hr : 2 ≤ r) (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (p : Factors n (width r)) : Prop where
  x : ∀ l, OutsideH r l → (fun i => p 0 i l) ∈ LinearMap.range (designLinearMap A)
  y : ∀ l, OutsideH r l →
    (fun i => p 1 i l) ∈ LinearMap.range (designLinearMap (augmentFrame B f))
  g : ∀ a, (fun i => gFactor hr p 1 i a) ∈ LinearMap.range (designLinearMap B)

theorem gSlot_outside {r : ℕ} (hr : 2 ≤ r) (a : Fin r) :
    OutsideH r (slotGroupEquiv r hr (.inl a)) := by
  left
  change a.val < 2 * r + 1
  have ha := a.isLt
  omega

theorem uSlot_outside {r : ℕ} (hr : 2 ≤ r) (a : Fin r) :
    OutsideH r (slotGroupEquiv r hr (.inr (.inl a))) := by
  left
  change r + a.val < 2 * r + 1
  have ha := a.isLt
  omega

theorem vSlot_outside {r : ℕ} (hr : 2 ≤ r) : OutsideH r (vSlot r hr) := by
  left
  change 2 * r < 2 * r + 1
  omega

theorem recordedSlot_outside {r : ℕ} (hr : 2 ≤ r) (j : Fin (3 * r - 1)) :
    OutsideH r (recordedSlot r hr j) := by
  right
  change 8 * r + 1 ≤ 8 * r + 1 + j.val
  omega

theorem PrincipalSupport.gX {n r : ℕ} (hr : 2 ≤ r) (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (p : Factors n (width r)) (h : PrincipalSupport hr A B f p) :
    ∀ a, (fun i => gFactor hr p 0 i a) ∈ LinearMap.range (designLinearMap A) := by
  intro a
  exact h.x _ (gSlot_outside hr a)

theorem PrincipalSupport.uX {n r : ℕ} (hr : 2 ≤ r) (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (p : Factors n (width r)) (h : PrincipalSupport hr A B f p) :
    ∀ a, (fun i => uFactor hr p 0 i a) ∈ LinearMap.range (designLinearMap A) := by
  intro a
  exact h.x _ (uSlot_outside hr a)

theorem PrincipalSupport.uY {n r : ℕ} (hr : 2 ≤ r) (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (p : Factors n (width r)) (h : PrincipalSupport hr A B f p) :
    ∀ a, (fun i => uFactor hr p 1 i a) ∈
      LinearMap.range (designLinearMap (augmentFrame B f)) := by
  intro a
  exact h.y _ (uSlot_outside hr a)

theorem PrincipalSupport.vY {n r : ℕ} (hr : 2 ≤ r) (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (p : Factors n (width r)) (h : PrincipalSupport hr A B f p) :
    vFactor hr p 1 ∈ LinearMap.range (designLinearMap (augmentFrame B f)) := by
  exact h.y _ (vSlot_outside hr)

theorem auxiliary_admissible_gFactor {n r : ℕ} (hr : 2 ≤ r) (p q : Factors n (width r))
    (m mode : Fin 3) (a : Fin 6) (hq : admissible (auxiliaryBlock r m a) p q) :
    gFactor hr q mode = gFactor hr p mode := by
  funext i j
  exact hq mode i _ (Or.inr (auxiliary_not_mem_outside m a _ (gSlot_outside hr j)))

theorem PrincipalSupport.auxiliary {n r : ℕ} (hr : 2 ≤ r) (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (p q : Factors n (width r)) (h : PrincipalSupport hr A B f p)
    (m : Fin 3) (a : Fin 6) (hq : admissible (auxiliaryBlock r m a) p q) :
    PrincipalSupport hr A B f q := by
  constructor
  · intro l hl
    have he : (fun i => q 0 i l) = (fun i => p 0 i l) := by
      funext i
      exact hq 0 i l (Or.inr (auxiliary_not_mem_outside m a l hl))
    rw [he]
    exact h.x l hl
  · intro l hl
    have he : (fun i => q 1 i l) = (fun i => p 1 i l) := by
      funext i
      exact hq 1 i l (Or.inr (auxiliary_not_mem_outside m a l hl))
    rw [he]
    exact h.y l hl
  · rw [auxiliary_admissible_gFactor hr p q m 1 a hq]
    exact h.g

theorem PrincipalSupport.permute {n r : ℕ} (hr : 2 ≤ r) (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (p : Factors n (width r)) (h : PrincipalSupport hr A B f p)
    (e : Equiv.Perm (Fin (width r)))
    (hout : ∀ l, OutsideH r l → OutsideH r (e l))
    (hg : ∀ a, e (slotGroupEquiv r hr (.inl a)) = slotGroupEquiv r hr (.inl a)) :
    PrincipalSupport hr A B f (permuteFactors e p) := by
  constructor
  · intro l hl
    exact h.x (e l) (hout l hl)
  · intro l hl
    exact h.y (e l) (hout l hl)
  · intro a
    change (fun i => p 1 i (e (slotGroupEquiv r hr (.inl a)))) ∈ _
    rw [hg]
    exact h.g a

theorem PrincipalSupport.swap {n r : ℕ} (hr : 2 ≤ r) (A B : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (p : Factors n (width r)) (h : PrincipalSupport hr A B f p)
    (a b : Fin (width r)) (ha : OutsideH r a) (hb : OutsideH r b)
    (hra : r ≤ a.val) (hrb : r ≤ b.val) :
    PrincipalSupport hr A B f (permuteFactors (Equiv.swap a b) p) := by
  apply h.permute hr A B f p (Equiv.swap a b)
  · intro l hl
    by_cases hla : l = a
    · subst l
      simpa only [Equiv.swap_apply_left] using hb
    · by_cases hlb : l = b
      · subst l
        simpa only [Equiv.swap_apply_right] using ha
      · simpa only [Equiv.swap_apply_of_ne_of_ne hla hlb] using hl
  · intro j
    have hja : slotGroupEquiv r hr (.inl j) ≠ a := by
      intro he
      have hv := congrArg Fin.val he
      change j.val = a.val at hv
      have hj := j.isLt
      omega
    have hjb : slotGroupEquiv r hr (.inl j) ≠ b := by
      intro he
      have hv := congrArg Fin.val he
      change j.val = b.val at hv
      have hj := j.isLt
      omega
    exact Equiv.swap_apply_of_ne_of_ne hja hjb

end Proof
