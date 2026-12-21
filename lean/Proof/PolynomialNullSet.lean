/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Tactic

/-!
# Polynomial null sets

Supporting Section 6: nonzero polynomials have null zero sets for finite products of
nonatomic real coordinate measures. This is proved directly, without assuming the claim
as an input hypothesis of the smoothed-recovery theorem.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace Proof

/-- A nonzero real multivariate polynomial cannot vanish at every assignment. -/
theorem exists_polynomial_eval_ne_zero {ι : Type} (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    ∃ x : ι → ℝ, MvPolynomial.eval x p ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ x : ι → ℝ, MvPolynomial.eval x p = 0 := by
    intro x
    exact not_not.mp (fun hx => h ⟨x, hx⟩)
  apply hp
  apply MvPolynomial.funext
  intro x
  simpa only [map_zero] using hz x

/-- Polynomial evaluation on the finite coordinate space is measurable. -/
theorem polynomial_eval_measurable {ι : Type} [Finite ι] (p : MvPolynomial ι ℝ) :
    Measurable (fun x : ι → ℝ => MvPolynomial.eval x p) :=
  (MvPolynomial.continuous_eval p).measurable

/-- Zero loci are measurable before using any null-set or genericity conclusion. -/
theorem polynomial_zero_set_measurable {ι : Type} [Finite ι] (p : MvPolynomial ι ℝ) :
    MeasurableSet {x : ι → ℝ | MvPolynomial.eval x p = 0} :=
  polynomial_eval_measurable p (measurableSet_singleton 0)

/-- Induction on the coordinate count: finite univariate roots and Fubini give null zero sets. -/
theorem polynomial_zero_set_null_fin : ∀ (n : ℕ) (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      Measure.pi μ {x | MvPolynomial.eval x p = 0} = 0 := by
  classical
  intro n
  induction n with
  | zero =>
      intro μ _ _ p hp
      obtain ⟨x, hx⟩ := exists_polynomial_eval_ne_zero p hp
      have hne : ∀ y : Fin 0 → ℝ, MvPolynomial.eval y p ≠ 0 := by
        intro y
        simpa only [Subsingleton.elim y x] using hx
      have hs : {y : Fin 0 → ℝ | MvPolynomial.eval y p = 0} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact hne y
      rw [hs, measure_empty]
  | succ n ih =>
      intro μ _ _ p hp
      let q := (MvPolynomial.finSuccEquiv ℝ n) p
      have hq : q ≠ 0 := by
        intro hz
        apply hp
        apply (MvPolynomial.finSuccEquiv ℝ n).injective
        simpa only [q, map_zero] using hz
      have hc : ∃ k, q.coeff k ≠ 0 := by
        by_contra h
        have hz : ∀ k, q.coeff k = 0 := by
          intro k
          exact not_not.mp (fun hk => h ⟨k, hk⟩)
        apply hq
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro k
        simpa only [Polynomial.coeff_zero] using hz k
      obtain ⟨k, hk⟩ := hc
      let tailμ := fun j : Fin n => μ j.succ
      let ν := Measure.pi tailμ
      have hbad : ν {y | MvPolynomial.eval y (q.coeff k) = 0} = 0 :=
        ih tailμ (q.coeff k) hk
      have hae : ∀ᵐ y ∂ν, MvPolynomial.eval y (q.coeff k) ≠ 0 := by
        apply ae_iff.mpr
        simpa only [not_not] using hbad
      let S : Set (ℝ × (Fin n → ℝ)) :=
        {z | MvPolynomial.eval (Fin.cons z.1 z.2) p = 0}
      have hcons : Measurable (fun z : ℝ × (Fin n → ℝ) =>
          (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ)) := by
        apply measurable_pi_iff.mpr
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact measurable_fst
        · exact (measurable_pi_apply j).comp measurable_snd
      have hS : MeasurableSet S :=
        (polynomial_eval_measurable p |>.comp hcons) (measurableSet_singleton 0)
      have hsections : ∀ᵐ y ∂ν, μ 0 ((fun x => (x, y)) ⁻¹' S) = 0 := by
        filter_upwards [hae] with y hy
        let py := Polynomial.map (MvPolynomial.eval y) q
        have hpy : py ≠ 0 := by
          intro hz
          apply hy
          have he := congrArg (fun f : Polynomial ℝ => f.coeff k) hz
          simpa only [py, Polynomial.coeff_map, Polynomial.coeff_zero] using he
        have hr := (Polynomial.finite_setOfPred_isRoot hpy).measure_zero (μ 0)
        have he : ((fun x => (x, y)) ⁻¹' S) = {x | py.IsRoot x} := by
          ext x
          change MvPolynomial.eval (Fin.cons x y) p = 0 ↔ py.IsRoot x
          rw [MvPolynomial.eval_eq_eval_mv_eval']
          rfl
        rw [he]
        exact hr
      have hprod : (μ 0).prod ν S = 0 := by
        rw [Measure.prod_apply_symm hS]
        simpa only [lintegral_zero] using lintegral_congr_ae hsections
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hpre := (measurePreserving_piFinSuccAbove μ 0).measure_preimage hS.nullMeasurableSet
      have he : e ⁻¹' S = {x | MvPolynomial.eval x p = 0} := by
        ext x
        change MvPolynomial.eval
          (Fin.cons (x 0) (fun j => x ((0 : Fin (n + 1)).succAbove j))) p = 0 ↔
            MvPolynomial.eval x p = 0
        have hc : Fin.cons (x 0) (fun j => x ((0 : Fin (n + 1)).succAbove j)) = x := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero]
          · simp only [Fin.cons_succ, Fin.succAbove_zero]
        rw [hc]
      rw [← he]
      calc
        Measure.pi μ (e ⁻¹' S) = (μ 0).prod ν S := by
          simpa only [e, ν, tailμ, Fin.succAbove_zero] using hpre
        _ = 0 := hprod

/-- The same null-set theorem on any finite coordinate index, not only a numbered tuple. -/
theorem polynomial_zero_set_null {ι : Type} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)]
    (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    Measure.pi μ {x | MvPolynomial.eval x p = 0} = 0 := by
  classical
  let f := Fintype.equivFin ι
  let p' := (MvPolynomial.renameEquiv ℝ f) p
  have hp' : p' ≠ 0 := by
    intro hz
    apply hp
    apply (MvPolynomial.renameEquiv ℝ f).injective
    simpa only [p', map_zero] using hz
  have hfin := polynomial_zero_set_null_fin (Fintype.card ι) (fun j => μ (f.symm j)) p' hp'
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) f.symm
  have hmp := measurePreserving_piCongrLeft (α := fun _ : ι => ℝ) μ f.symm
  have hpre := hmp.measure_preimage (polynomial_zero_set_measurable p).nullMeasurableSet
  have he : e ⁻¹' {x | MvPolynomial.eval x p = 0} = {x | MvPolynomial.eval x p' = 0} := by
    ext x
    change MvPolynomial.eval (e x) p = 0 ↔ MvPolynomial.eval x p' = 0
    have hx : e x = fun i => x (f i) := by
      funext i
      simpa only [e, Equiv.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) f.symm x (f i)
    rw [hx]
    simp only [p', MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename, Function.comp_def]
  calc
    Measure.pi μ {x | MvPolynomial.eval x p = 0} =
        (Measure.pi fun j => μ (f.symm j)) (e ⁻¹' {x | MvPolynomial.eval x p = 0}) :=
      hpre.symm
    _ = 0 := by rw [he]; exact hfin

/-- Every nonzero polynomial test is null under the frozen arbitrary-mean Gaussian input law. -/
theorem smoothed_polynomial_zero_set_null {n r : ℕ} (hn : 0 < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (p : MvPolynomial (Entry n r) ℝ) (hp : p ≠ 0) :
    smoothedLaw base rho {w | MvPolynomial.eval w p = 0} = 0 := by
  let v : ℝ≥0 := rho ^ 2 / (n : ℝ≥0)
  have hn' : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast hn
  have hv : v ≠ 0 := ne_of_gt (div_pos (pow_pos hrho 2) hn')
  let : ∀ a : Entry n r, NullSingletonClass
      (ProbabilityTheory.gaussianReal (base a.1 a.2.1 a.2.2) v) :=
    fun _ => ProbabilityTheory.nullSingletonClass_gaussianReal hv
  exact polynomial_zero_set_null
    (fun a : Entry n r => ProbabilityTheory.gaussianReal (base a.1 a.2.1 a.2.2) v) p hp

/-- A single measurable null set excludes every test in a countable nonzero polynomial family.
In the recovery argument the family includes all of the finitely many sign strings. -/
theorem smoothed_polynomial_family_event {n r : ℕ} {J : Type} [Countable J]
    (hn : 0 < n) (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (p : J → MvPolynomial (Entry n r) ℝ) (hp : ∀ j, p j ≠ 0) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ j, MvPolynomial.eval w (p j) ≠ 0 := by
  classical
  let N : Set (Draw n r) := ⋃ j, {w | MvPolynomial.eval w (p j) = 0}
  refine ⟨N, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion (fun j => polynomial_zero_set_measurable (p j))
  · exact measure_iUnion_null_iff.mpr
      (fun j => smoothed_polynomial_zero_set_null hn base rho hrho (p j) (hp j))
  · intro w hw j hj
    apply hw
    exact Set.mem_iUnion.mpr ⟨j, hj⟩

end Proof
