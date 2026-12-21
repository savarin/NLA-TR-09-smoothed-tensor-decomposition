/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CertifiedPrefix

/-!
# Extracting the complete indexed history without losing block certificates

Every edge retains its actual computed update, full design rank and unique minimizer.
When the endpoint has zero residual, the same indexed history is returned by the runner.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem CertifiedPrefix.indexed {n k : ℕ} {T : Tensor n} {bs : List (Block k)}
    {p q : Factors n k} (h : CertifiedPrefix T bs p q) :
    ∃ f : Fin (bs.length + 1) → Factors n k,
      f 0 = p ∧ f (Fin.last bs.length) = q ∧
      (∀ t : Fin bs.length, ∃ b, bs[t.val]? = some b ∧
        ActualStep T b (f t.castSucc) (f t.succ)) ∧
      (residual T q = 0 → CertifiedTrajectory T bs p (List.ofFn f)) := by
  induction h with
  | nil p =>
      refine ⟨fun _ => p, rfl, rfl, ?_, ?_⟩
      · intro t
        exact Fin.elim0 t
      · intro hz
        simpa only [List.ofFn_succ, List.ofFn_zero] using
          (CertifiedTrajectory.terminal p hz)
  | step b bs p q z actual tail ih =>
      obtain ⟨f, hf0, hflast, hfsteps, hfclose⟩ := ih
      let g : Fin ((b :: bs).length + 1) → Factors n k := Fin.cons p f
      refine ⟨g, rfl, ?_, ?_, ?_⟩
      · change f (Fin.last bs.length) = z
        exact hflast
      · intro t
        refine Fin.cases ?_ (fun j => ?_) t
        · refine ⟨b, rfl, ?_⟩
          change ActualStep T b p (f 0)
          rw [hf0]
          exact actual
        · obtain ⟨c, hc, hactual⟩ := hfsteps j
          refine ⟨c, ?_, ?_⟩
          · exact hc
          · change ActualStep T c (f j.castSucc) (f j.succ)
            exact hactual
      · intro hz
        have htail := hfclose hz
        have hfull := CertifiedTrajectory.step b bs p q (List.ofFn f)
          actual.computed actual.strict htail
        simpa only [g, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] using hfull

/-- The exact frozen per-step requirements are preserved when the schedule is indexed. -/
theorem CertifiedPrefix.indexed_run {n k : ℕ} {T : Tensor n} {bs : List (Block k)}
    {p q : Factors n k} (h : CertifiedPrefix T bs p q) (hz : residual T q = 0) :
    ∃ f : Fin (bs.length + 1) → Factors n k,
      f 0 = p ∧ residual T (f (Fin.last bs.length)) = 0 ∧
      (∀ t : Fin bs.length, ∃ b, bs[t.val]? = some b ∧
        designInjective b (f t.castSucc) ∧
        uniqueMinimizer T b (f t.castSucc) (f t.succ) ∧
        residual T (f t.succ) < residual T (f t.castSucc)) ∧
      ∀ cost, ((run T bs p).run cost).1 = some (List.ofFn f) := by
  obtain ⟨f, hf0, hflast, hsteps, hclose⟩ := h.indexed
  refine ⟨f, hf0, hflast ▸ hz, ?_, ?_⟩
  · intro t
    obtain ⟨b, hb, hactual⟩ := hsteps t
    exact ⟨b, hb, hactual.design, hactual.unique, hactual.strict⟩
  · exact run_of_certified_trajectory (hclose hz)

end Proof
