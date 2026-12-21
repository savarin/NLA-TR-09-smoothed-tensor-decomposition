/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FrameCoordinatePolynomials

/-!
# Generic nonzero endpoint coordinates for final interpolation
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

theorem adjugate_eq_det_smul_right_inverse {r : ℕ}
    (S V : Matrix (Fin r) (Fin r) ℝ) (hSV : S * V = 1) : S.adjugate = S.det • V := by
  calc
    _ = S.adjugate * 1 := (Matrix.mul_one _).symm
    _ = S.adjugate * (S * V) := by rw [hSV]
    _ = (S.adjugate * S) * V := (Matrix.mul_assoc _ _ _).symm
    _ = (S.det • (1 : Matrix (Fin r) (Fin r) ℝ)) * V := by rw [Matrix.adjugate_mul]
    _ = S.det • V := by rw [Matrix.smul_mul, Matrix.one_mul]

def frameEndpointTest {n r : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    (q : Signs r × Fin r × Bool) : MvPolynomial (Entry n r) ℝ :=
  if q.2.2 then (frameCoordinatePolynomial hn q.1).adjugate (firstIndex r hr) q.2.1
  else frameCoordinatePolynomial hn q.1 q.2.1 (firstIndex r hr)

/-- All first-column S coordinates and all inverse first-row coordinates are generically nonzero. -/
theorem frame_endpoints_generic {n r : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r, ∀ a : Fin r,
        let S := (drawMatrix w 1).transpose * Matrix.of (initialFrame (n := n) s)
        S a (firstIndex r hr) ≠ 0 ∧ S.adjugate (firstIndex r hr) a ≠ 0 ∧
        ∀ V : Matrix (Fin r) (Fin r) ℝ, S * V = 1 → V (firstIndex r hr) a ≠ 0 := by
  have hp : ∀ q, frameEndpointTest hr hn q ≠ 0 := by
    rintro ⟨s, a, b⟩
    cases b
    · exact frameCoordinatePolynomial_ne_zero hn s a (firstIndex r hr)
    · exact frameAdjugatePolynomial_ne_zero hn s (firstIndex r hr) a
  obtain ⟨N, hm, hnull, hg⟩ := smoothed_polynomial_family_event (by omega : 0 < n)
    base rho hrho (frameEndpointTest hr hn) hp
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw s a S
  have heval := frameCoordinatePolynomial_eval hn s w
  have hentry := congrFun (congrFun heval a) (firstIndex r hr)
  have h0 := hg w hw (s, a, false)
  change MvPolynomial.eval w (frameCoordinatePolynomial hn s a (firstIndex r hr)) ≠ 0 at h0
  have hS0 : S a (firstIndex r hr) ≠ 0 := by
    intro hz
    exact h0 (hentry.trans hz)
  have hadj := (MvPolynomial.eval w).map_adjugate (frameCoordinatePolynomial hn s)
  rw [heval] at hadj
  have hadjentry := congrFun (congrFun hadj (firstIndex r hr)) a
  have h1 := hg w hw (s, a, true)
  change MvPolynomial.eval w ((frameCoordinatePolynomial hn s).adjugate (firstIndex r hr) a) ≠ 0
    at h1
  have hAdj0 : S.adjugate (firstIndex r hr) a ≠ 0 := by
    intro hz
    exact h1 (hadjentry.trans hz)
  refine ⟨hS0, hAdj0, ?_⟩
  intro V hSV hv
  have he := congrFun (congrFun (adjugate_eq_det_smul_right_inverse S V hSV)
    (firstIndex r hr)) a
  apply hAdj0
  rw [he, Matrix.smul_apply, smul_eq_mul, hv, mul_zero]

end Proof
