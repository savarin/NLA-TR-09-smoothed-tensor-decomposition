/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PermutationInverses
public import Proof.CertifiedPrefix

/-!
# Splitting deterministic certified paths and constructing them from indexed invariants
-/

@[expose] public section

noncomputable section

namespace Proof

theorem CertifiedPrefix.split_append {n k : ℕ} {T : Tensor n}
    (bs cs : List (Block k)) {p q : Factors n k}
    (h : CertifiedPrefix T (bs ++ cs) p q) :
    ∃ z, CertifiedPrefix T bs p z ∧ CertifiedPrefix T cs z q := by
  induction bs generalizing p with
  | nil => exact ⟨p, .nil p, h⟩
  | cons b bs ih =>
      cases h with
      | step _ _ _ next _ actual tail =>
          obtain ⟨z, hfront, hback⟩ := ih tail
          exact ⟨z, .step b bs _ next z actual hfront, hback⟩

theorem CertifiedPrefix.target_unique {n k : ℕ} {T : Tensor n} {bs : List (Block k)}
    {p q z : Factors n k} (h : CertifiedPrefix T bs p q)
    (hz : CertifiedPrefix T bs p z) : q = z := by
  induction h generalizing z with
  | nil => cases hz; rfl
  | step b bs p next q actual tail ih =>
      cases hz with
      | step _ _ _ other _ otherActual otherTail =>
          have he := actual.target_unique otherActual
          subst other
          exact ih otherTail

theorem CertifiedPrefix.split_at {n k : ℕ} {T : Tensor n} {bs : List (Block k)}
    {p q : Factors n k} (h : CertifiedPrefix T bs p q) (j : ℕ) :
    ∃ z, CertifiedPrefix T (bs.take j) p z ∧ CertifiedPrefix T (bs.drop j) z q := by
  have he : CertifiedPrefix T (bs.take j ++ bs.drop j) p q := by
    rw [List.take_append_drop]
    exact h
  exact he.split_append _ _

theorem certified_prefix_of_indexed_steps {n k : ℕ} (T : Tensor n)
    (bs : List (Block k)) (I : ℕ → Factors n k → Prop) (p : Factors n k) (hp : I 0 p)
    (hstep : ∀ j : Fin bs.length, ∀ state, I j.val state →
      ∃ next, ActualStep T bs[j.val] state next ∧ I (j.val + 1) next) :
    ∃ q, I bs.length q ∧ CertifiedPrefix T bs p q := by
  induction bs generalizing I p with
  | nil => exact ⟨p, hp, .nil p⟩
  | cons b bs ih =>
      obtain ⟨next, hactual, hnext⟩ := hstep ⟨0, by simp only [List.length_cons]; omega⟩ p hp
      let J := fun j state => I (j + 1) state
      have htail : ∀ j : Fin bs.length, ∀ state, J j.val state →
          ∃ next, ActualStep T bs[j.val] state next ∧ J (j.val + 1) next := by
        intro j state hj
        exact hstep j.succ state hj
      obtain ⟨q, hq, hpath⟩ := ih J next hnext htail
      exact ⟨q, hq, .step b bs p next q hactual hpath⟩

end Proof
