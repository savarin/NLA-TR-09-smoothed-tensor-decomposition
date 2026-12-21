/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CyclePrincipalStep
public import Proof.HistoryExtraction
public import Proof.SolveCount

/-!
# The complete actual eleven-visit cycle induction
-/

@[expose] public section

noncomputable section

namespace Proof

theorem cycle_geometry_on_indexed_path {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (p : Fin 12 → Factors n (width r))
    (h0 : CycleInvariant c 0 (p 0))
    (hstep : ∀ j : Fin 11, ActualStep c.T (cycleBlockAt r pair.val c.star j)
      (p j.castSucc) (p j.succ)) : ∀ j, CycleInvariant c j (p j) := by
  intro j
  refine Fin.induction h0 (fun k ih => ?_) j
  by_cases hk : (cycleEntry c.star k).1 = true
  · exact ih.principal_step c pair k _ _ hk (hstep k)
  · have ha : (cycleEntry c.star k).1 = false := Bool.eq_false_iff.mpr hk
    exact ih.auxiliary_step c pair k _ _ ha (hstep k)

theorem CycleInvariant.start {n r : ℕ} (c : CycleContext n r) (p : Factors n (width r))
    (hs : PrincipalSupport c.hr c.A c.B c.f p)
    (ha : AuxiliaryProfile c.hr c.s c.T c.opening p)
    (hp : PlaneInvariant c.s c.T p c.theta 0)
    (hx : gFactor c.hr p 0 = fun i a => c.P i a)
    (hy : gFactor c.hr p 1 = fun i a => c.Q i a) : CycleInvariant c 0 p := by
  refine ⟨hs, ha, ?_, ?_, ?_⟩
  · change PlaneInvariant c.s c.T p (c.theta * 1) 0
    rw [mul_one]
    exact hp
  · exact hx.trans (congrArg
      (fun M : Matrix (Fin n) (Fin r) ℝ => fun i a => M i a)
      (cyclePlanned_start c.star c.P c.Q c.frame.H c.frame.W).1).symm
  · exact hy.trans (congrArg
      (fun M : Matrix (Fin n) (Fin r) ℝ => fun i a => M i a)
      (cyclePlanned_start c.star c.P c.Q c.frame.H c.frame.W).2).symm

theorem cycle_geometry_of_prefix {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (p q : Factors n (width r))
    (hp : CycleInvariant c 0 p)
    (hpath : CertifiedPrefix c.T (cycleBlocks r pair.val c.star) p q) :
    ∃ f : Fin 12 → Factors n (width r),
      f 0 = p ∧ f (Fin.last 11) = q ∧
      (∀ j, CycleInvariant c j (f j)) ∧
      (∀ j : Fin 11, ActualStep c.T (cycleBlockAt r pair.val c.star j)
        (f j.castSucc) (f j.succ)) := by
  have hindexed := hpath.indexed
  rw [cycleBlocks_length] at hindexed
  obtain ⟨f, hf0, hflast, hfsteps, _⟩ := hindexed
  have hsteps : ∀ j : Fin 11, ActualStep c.T (cycleBlockAt r pair.val c.star j)
      (f j.castSucc) (f j.succ) := by
    intro j
    obtain ⟨b, hb, ha⟩ := hfsteps j
    have hg : (cycleBlocks r pair.val c.star)[j.val]? =
        some (cycleBlockAt r pair.val c.star j) := by
      rw [cycleBlocks_ofFn]
      simp only [List.getElem?_ofFn, j.isLt, dite_true]
    have he : b = cycleBlockAt r pair.val c.star j := Option.some.inj (hb.symm.trans hg)
    exact he ▸ ha
  have hstart : CycleInvariant c 0 (f 0) := hf0 ▸ hp
  exact ⟨f, hf0, hflast, cycle_geometry_on_indexed_path c pair f hstart hsteps, hsteps⟩

theorem CycleInvariant.finish {n r : ℕ} (c : CycleContext n r) (q : Factors n (width r))
    (h : CycleInvariant c (Fin.last 11) q) :
    PrincipalSupport c.hr c.A c.B c.f q ∧ AuxiliaryProfile c.hr c.s c.T c.opening q ∧
      PlaneInvariant c.s c.T q (c.theta * tau (if c.star then bStar else 1)) 0 ∧
      (gFactor c.hr q 0 = fun i a => c.P i a) ∧
      (gFactor c.hr q 1 = fun i a => c.Q i a) := by
  refine ⟨h.support, h.auxiliary, ?_, ?_, ?_⟩
  · have hp := h.plane
    change PlaneInvariant c.s c.T q (c.theta * cycleWeight c.star 11)
      (cycleBoundarySlope c.star 11) at hp
    simpa only [cycleWeight_end, cycleBoundary_end] using hp
  · exact h.first.trans (congrArg
      (fun M : Matrix (Fin n) (Fin r) ℝ => fun i a => M i a)
      (cyclePlanned_end c.star c.P c.Q c.frame.H c.frame.W).1)
  · exact h.second.trans (congrArg
      (fun M : Matrix (Fin n) (Fin r) ℝ => fun i a => M i a)
      (cyclePlanned_end c.star c.P c.Q c.frame.H c.frame.W).2)

theorem cycle_endpoint_of_prefix {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (p q : Factors n (width r))
    (hs : PrincipalSupport c.hr c.A c.B c.f p)
    (ha : AuxiliaryProfile c.hr c.s c.T c.opening p)
    (hp : PlaneInvariant c.s c.T p c.theta 0)
    (hx : gFactor c.hr p 0 = fun i a => c.P i a)
    (hy : gFactor c.hr p 1 = fun i a => c.Q i a)
    (hpath : CertifiedPrefix c.T (cycleBlocks r pair.val c.star) p q) :
    PrincipalSupport c.hr c.A c.B c.f q ∧ AuxiliaryProfile c.hr c.s c.T c.opening q ∧
      PlaneInvariant c.s c.T q (c.theta * tau (if c.star then bStar else 1)) 0 ∧
      (gFactor c.hr q 0 = fun i a => c.P i a) ∧
      (gFactor c.hr q 1 = fun i a => c.Q i a) := by
  obtain ⟨f, _, hfq, hi, _⟩ := cycle_geometry_of_prefix c pair p q
    (CycleInvariant.start c p hs ha hp hx hy) hpath
  have hfinal : CycleInvariant c (Fin.last 11) q := hfq ▸ hi (Fin.last 11)
  exact hfinal.finish c q

end Proof
