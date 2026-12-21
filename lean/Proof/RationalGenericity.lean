/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalValidity

/-!
# Gaussian genericity of countable rational test families

One valid nonzero witness for each straight-line expression certifies its polynomial
numerator and every nested division denominator. Their common zero-set complement is measurable.
Encoding the actual changing-basis trajectory is a separate source-specific obligation.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

/-- A common Gaussian event validates every division and every nonzero rational test. -/
theorem smoothed_rational_family_event {n r : ℕ} {J : Type} [Countable J]
    (hn : 0 < n) (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (e : J → RationalExpr (Entry n r))
    (hwitness : ∀ j, ∃ x : Draw n r, (e j).ValidAt x ∧ (e j).eval x ≠ 0) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ j,
        (e j).ValidAt w ∧ MvPolynomial.eval w (e j).denominator ≠ 0 ∧ (e j).eval w ≠ 0 := by
  have hpoly : ∀ j, (e j).numerator ≠ 0 ∧ (e j).denominator ≠ 0 := by
    intro j
    obtain ⟨x, hvalid, hnz⟩ := hwitness j
    exact (e j).nonzero_polynomials_of_witness x
      (((e j).valid_iff_denominator_ne_zero x).mp hvalid) hnz
  let p := fun q : J × Bool => if q.2 then (e q.1).numerator else (e q.1).denominator
  have hp : ∀ q, p q ≠ 0 := by
    rintro ⟨j, b⟩
    cases b
    · exact (hpoly j).2
    · exact (hpoly j).1
  obtain ⟨N, hm, hnull, hg⟩ := smoothed_polynomial_family_event hn base rho hrho p hp
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw j
  have hD := hg w hw (j, false)
  have hN := hg w hw (j, true)
  change MvPolynomial.eval w (e j).denominator ≠ 0 at hD
  change MvPolynomial.eval w (e j).numerator ≠ 0 at hN
  refine ⟨((e j).valid_iff_denominator_ne_zero w).mpr hD, hD, ?_⟩
  intro hz
  apply hN
  rw [(e j).compile_sound w hD, hz, zero_mul]

end Proof
