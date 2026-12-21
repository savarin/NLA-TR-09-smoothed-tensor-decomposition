/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SlicePolynomials

/-!
# All countably many principal diagonal-pencil tests on one Gaussian event
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

def sliceTestPolynomial {n r : ℕ} {J : Type} (hn : 1 < n) (z : J → ℝ)
    (q : Signs r × Fin r × (Fin 2 ⊕ J)) : MvPolynomial (Entry n r) ℝ :=
  match q.2.2 with
  | .inl d => sliceWeightPolynomial q.1 ⟨r + 1 + d.val, by have hd := d.isLt; omega⟩
      ⟨d.val, by have hd := d.isLt; omega⟩ q.2.1
  | .inr j => slicePencilPolynomial hn q.1 q.2.1 (z j)

/-- Any fixed countable real parameter family has no zero C pencils, simultaneously for all
  signs. -/
theorem slice_pencils_generic {n r : ℕ} {J : Type} [Countable J] (hn : 1 < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) (z : J → ℝ) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r, ∀ a : Fin r,
        contractionWeights (drawMatrix w 2) (initialG s) a ≠ 0 ∧
        contractionWeights (drawMatrix w 2) (initialH s) a ≠ 0 ∧
        ∀ j : J, contractionWeights (drawMatrix w 2) (initialG s) a +
          z j * contractionWeights (drawMatrix w 2) (initialH s) a ≠ 0 := by
  have hp : ∀ q : Signs r × Fin r × (Fin 2 ⊕ J), sliceTestPolynomial hn z q ≠ 0 := by
    rintro ⟨s, a, d | j⟩
    · exact sliceWeightPolynomial_ne_zero s _ _ a
    · exact slicePencilPolynomial_ne_zero hn s a (z j)
  obtain ⟨N, hm, hnull, hg⟩ := smoothed_polynomial_family_event (by omega : 0 < n)
    base rho hrho (sliceTestPolynomial hn z) hp
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw s a
  refine ⟨?_, ?_, ?_⟩
  · have he := hg w hw (s, a, Sum.inl (0 : Fin 2))
    change MvPolynomial.eval w (sliceWeightPolynomial s ⟨r + 1, by omega⟩
      ⟨0, by omega⟩ a) ≠ 0 at he
    rw [sliceWeightPolynomial_eval] at he
    exact he
  · have he := hg w hw (s, a, Sum.inl (1 : Fin 2))
    change MvPolynomial.eval w (sliceWeightPolynomial s ⟨r + 2, by omega⟩ ⟨1, hn⟩ a) ≠ 0 at he
    rw [sliceWeightPolynomial_eval] at he
    exact he
  · intro j
    have he := hg w hw (s, a, Sum.inr j)
    change MvPolynomial.eval w (slicePencilPolynomial hn s a (z j)) ≠ 0 at he
    rw [slicePencilPolynomial_eval] at he
    exact he

end Proof
