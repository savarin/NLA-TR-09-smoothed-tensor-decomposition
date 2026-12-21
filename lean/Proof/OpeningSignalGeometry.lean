/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PencilFrameRanks

/-!
# The input signal spaces and the initializer's extra direction
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

/-- The source opening rank forces both hidden input factor ranks. -/
theorem opening_signal_ranks {n r : ℕ} (s : Signs r) (w : Draw n r)
    (hP : Function.Injective (designImage (openingP s (inputTensor w)))) :
    Function.Injective (designImage (fun i a => w (0, i, a))) ∧
      Function.Injective (designImage (fun i a => w (1, i, a))) := by
  obtain ⟨hA, hS⟩ := opening_input_ranks s w hP
  refine ⟨hA, ?_⟩
  let B := drawMatrix w 1
  let F := Matrix.of (initialFrame (n := n) s)
  let S := B.transpose * F
  have hST : IsUnit S.transpose := (Matrix.isUnit_transpose S).mpr hS
  intro x y hxy
  apply Matrix.mulVec_injective_iff_isUnit.mpr hST
  change (B.transpose * F).transpose.mulVec x = (B.transpose * F).transpose.mulVec y
  rw [Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact congrArg F.transpose.mulVec hxy

/-- Invertibility of F-transpose B prevents its column space from containing the orthogonal f. -/
theorem initialExtra_not_in_input_B {n r : ℕ} (hn : r < n) (s : Signs r) (w : Draw n r)
    (hP : Function.Injective (designImage (openingP s (inputTensor w)))) :
    initialExtra s ∉ Set.range (designImage (fun i a => w (1, i, a))) := by
  obtain ⟨_, hS⟩ := opening_input_ranks s w hP
  let B := drawMatrix w 1
  let F := Matrix.of (initialFrame (n := n) s)
  let S := B.transpose * F
  have hST : IsUnit S.transpose := (Matrix.isUnit_transpose S).mpr hS
  rintro ⟨c, hc⟩
  have horth : F.transpose.mulVec (initialExtra s) = 0 := by
    funext a
    exact initialFrame_extra_orthogonal hn s a
  have hz : S.transpose.mulVec c = 0 := by
    change (B.transpose * F).transpose.mulVec c = 0
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    change F.transpose.mulVec (designImage (fun i a => w (1, i, a)) c) = 0
    rw [hc, horth]
  have hc0 : c = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hST
    (hz.trans (Matrix.mulVec_zero S.transpose).symm)
  have hf0 : initialExtra (n := n) s = 0 := by
    rw [hc0, designImage_zero] at hc
    exact hc.symm
  have he := initialExtra_unit hn s
  rw [hf0] at he
  have hzero : vecSq (0 : Fin n → ℝ) = 0 := by simp [vecSq]
  linarith only [he, hzero]

end Proof
