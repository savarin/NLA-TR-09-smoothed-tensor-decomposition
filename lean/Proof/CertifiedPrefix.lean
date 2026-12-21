/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationExtras

/-!
# Certified initial segments of the actual counted run

Every edge includes its full design, unique minimizer, counted proposal and strict decrease.
A certified suffix can be appended without adding any new algorithmic assumption.
-/

@[expose] public section

noncomputable section

namespace Proof

inductive CertifiedPrefix {n k : ℕ} (T : Tensor n) :
    List (Block k) → Factors n k → Factors n k → Prop
  | nil (p : Factors n k) : CertifiedPrefix T [] p p
  | step (b : Block k) (bs : List (Block k)) (p q z : Factors n k)
      (actual : ActualStep T b p q) (tail : CertifiedPrefix T bs q z) :
      CertifiedPrefix T (b :: bs) p z

theorem CertifiedPrefix.single {n k : ℕ} {T : Tensor n} {b : Block k}
    {p q : Factors n k} (h : ActualStep T b p q) : CertifiedPrefix T [b] p q := by
  exact .step b [] p q q h (.nil q)

theorem CertifiedPrefix.append {n k : ℕ} {T : Tensor n} {bs cs : List (Block k)}
    {p q z : Factors n k} (hp : CertifiedPrefix T bs p q) (hq : CertifiedPrefix T cs q z) :
    CertifiedPrefix T (bs ++ cs) p z := by
  induction hp with
  | nil => exact hq
  | step b bs p q z actual tail ih => exact .step b _ p q _ actual (ih hq)

theorem CertifiedPrefix.close {n k : ℕ} {T : Tensor n} {bs cs : List (Block k)}
    {p q : Factors n k} {history : List (Factors n k)}
    (hp : CertifiedPrefix T bs p q) (hq : CertifiedTrajectory T cs q history) :
    ∃ front, CertifiedTrajectory T (bs ++ cs) p (front ++ history) := by
  induction hp with
  | nil => exact ⟨[], hq⟩
  | step b bs p q z actual tail ih =>
      obtain ⟨front, hfront⟩ := ih hq
      exact ⟨p :: front, .step b _ p q _ actual.computed actual.strict hfront⟩

theorem CertifiedPrefix.residual_le {n k : ℕ} {T : Tensor n} {bs : List (Block k)}
    {p q : Factors n k} (h : CertifiedPrefix T bs p q) : residual T q ≤ residual T p := by
  induction h with
  | nil => exact le_rfl
  | step b bs p q z actual tail ih => exact ih.trans actual.strict.le

theorem ActualStep.third {n k : ℕ} {T : Tensor n} {b : Block k}
    {p q : Factors n k} (h : ActualStep T b p q) (hm : b.mode ≠ 2) : q 2 = p 2 := by
  funext i l
  exact h.unique.1.1 2 i l (Or.inl (Ne.symm hm))

end Proof
