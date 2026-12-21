/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryDisjoint

/-!
# Nondegenerate targets at every first auxiliary visit

The same Gaussian opening certificate works at all six groups. Only the fixed scalar
coefficient changes, and each coefficient is nonzero by the finite preparation scalar check.
-/

@[expose] public section

noncomputable section

namespace Proof

def prepXTarget {n r : ℕ} (s : Signs r) (T : Tensor n) (j : Fin 6) : Fin n → Fin r → ℝ :=
  frameFit (planeTarget (prepTheta j.val) (prepPrevious j.val) (prepSlope j.val)
    (tensorContraction T (initialH s))) (initialFrame s)

theorem prepXTarget_scale {n r : ℕ} (s : Signs r) (T : Tensor n) (j : Fin 6) :
    prepXTarget s T j = scaleFactor (prepCoefficient j.val)
      (frameFit (tensorContraction T (initialH s)) (initialFrame s)) := by
  unfold prepXTarget planeTarget prepCoefficient
  exact frameFit_scale _ _ _

theorem OpeningCertificate.preparation_targets {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) (j : Fin 6) :
    prepXTarget s T j ≠ 0 ∧ Function.Injective (designImage (prepXTarget s T j)) ∧
      factorProduct (prepXTarget s T j) h.Q =
        planeTarget (prepTheta j.val) (prepPrevious j.val) (prepSlope j.val)
          (tensorContraction T (initialH s)) ∧
      factorProduct (prepXTarget s T j) (initialFrame s) ≠
        planeTarget (prepTheta j.val) (prepPrevious j.val) (prepSlope j.val)
          (tensorContraction T (initialH s)) := by
  let M : PlaneMatrix n := fun i j => tensorContraction T (initialH s) i j
  let F := initialFrame (n := n) s
  let c := prepCoefficient j.val
  let X := prepXTarget (n := n) s T j
  have hc : c ≠ 0 := prepCoefficient_ne_zero j
  have hX : X = scaleFactor c (frameFit M F) := prepXTarget_scale s T j
  have hi : Function.Injective (designImage X) := by
    rw [hX]
    exact scaleFactor_injective c (frameFit M F) hc h.rankH
  have hfit : factorProduct X h.Q =
      planeTarget (prepTheta j.val) (prepPrevious j.val) (prepSlope j.val) M := by
    rw [hX, factorProduct_scale_left, h.rightFactors (initialH s)]
    rfl
  refine ⟨injective_design_ne_zero (by omega) X hi, hi, hfit, ?_⟩
  intro he
  let i0 : Fin n := ⟨0, by omega⟩
  let ir : Fin n := ⟨r, hn⟩
  have ht : M i0 ir ≠ 0 := by
    change tensorContraction T (initialH s) i0 ir ≠ 0
    rw [initialH_contraction_entry (by omega) s]
    exact mul_ne_zero hT (signScalar_ne_zero s _)
  have hh := congrFun (congrFun he i0) ir
  have hz := factorProduct_frame_extra_row hn s X i0
  apply mul_ne_zero hc ht
  have hp : planeTarget (prepTheta j.val) (prepPrevious j.val) (prepSlope j.val) M i0 ir =
      c * M i0 ir := rfl
  linarith only [hh, hz, hp]

end Proof
