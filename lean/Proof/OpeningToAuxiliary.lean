/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryOpening

/-!
# The first actual auxiliary pair starts from the second opening state

The g/u fits give the required full plane residual. Admissibility gives every untouched
H factor at its real stored initializer value. This discharges the pair theorem's state hypotheses.
-/

@[expose] public section

noncomputable section

namespace Proof

/-- The actual first H pair follows the opening state with exactly the required full residual. -/
theorem opening_to_first_auxiliary {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (P R Q : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (c : Fin r → ℝ)
    (hv : designImage R c = v)
    (hG : tensorContraction T (initialG s) = factorProduct P Q)
    (hU : tensorContraction T (initialU s) =
      (fun i j => P i (firstIndex r hr) * Q j (firstIndex r hr) + factorProduct R Q i j))
    (hfit : frameFit (planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s)))
      (initialFrame s) ≠ 0)
    (hXi : Function.Injective (designImage
      (frameFit (planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s))) (initialFrame
        s))))
    (hQ : factorProduct
      (frameFit (planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s))) (initialFrame
        s)) Q =
        planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s)))
    (hchange : factorProduct
      (frameFit (planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s))) (initialFrame s))
        (initialFrame s) ≠ planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s))) :
    let p := firstYState hr s P R v Q (factorAdjust Q (initialExtra s) c)
    let bx := auxiliaryBlock r 0 0
    let byBlock := auxiliaryBlock r 1 0
    let X := frameFit (planeTarget 1 0 (prepSlope 0) (tensorContraction T (initialH s)))
      (initialFrame s)
    let p1 := replaceSelected bx p (auxiliarySlotEquiv r hr 0 0) X
    let p2 := replaceSelected byBlock p1 (auxiliarySlotEquiv r hr 1 0) Q
    (designInjective bx p ∧ uniqueMinimizer T bx p p1 ∧ residual T p1 < residual T p) ∧
    (designInjective byBlock p1 ∧ uniqueMinimizer T byBlock p1 p2 ∧ residual T p2 < residual T p1) ∧
    (∀ cost, ((blockUpdate T bx p).run cost).1 = some p1) ∧
    (∀ cost, ((blockUpdate T byBlock p1).run cost).1 = some p2) ∧
    ∀ i j t, T i j t - fitted p2 i j t =
      threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
        projectionFactor 0 (prepSlope 0) * tensorContraction T (initialH s) i j *
          (initialH s t - prepSlope 0 * initialG s t) := by
  let p := firstYState hr s P R v Q (factorAdjust Q (initialExtra s) c)
  let Rem := threeSliceRemainder T (initialG s) (initialH s) (initialU s)
  have hRg : ∀ i j, vecDot (Rem i j) (initialG s) = 0 :=
    threeSliceRemainder_g T (initialG s) (initialH s) (initialU s)
      (initialG_unit (by omega) s) (initialG_U_orthogonal (by omega) s)
      (initialG_H_orthogonal (by omega) s)
  have hRh : ∀ i j, vecDot (Rem i j) (initialH s) = 0 :=
    threeSliceRemainder_h T (initialG s) (initialH s) (initialU s)
      (initialH_unit (by omega) s) (initialG_H_orthogonal (by omega) s)
      (initialH_U_orthogonal (by omega) s)
  have hZ : ∀ l t, p 2 t (auxiliarySlotEquiv r hr 0 0 l).val =
      initial r s 2 t (auxiliarySlotEquiv r hr 0 0 l).val := by
    intro l t
    exact firstY_auxiliary_untouched hr s P R Q (factorAdjust Q (initialExtra s) c) v 0 2 0 l t
  have hY := firstY_auxiliary_Y_frame hr s P R Q (factorAdjust Q (initialExtra s) c) v 0
  have hX := firstY_auxiliary_X_zero hr s P R Q (factorAdjust Q (initialExtra s) c) v 0
  have hb : ∀ i j t, T i j t - fitted p i j t = Rem i j t +
      1 * tensorContraction T (initialH s) i j * (initialH s t - 0 * initialG s t) := by
    intro i j t
    simpa only [one_mul, zero_mul, sub_zero] using firstY_plane_residual hr s T P R Q v c hv hG hU
      i j t
  have he := auxiliary_pair_actual hr hn s 0 T p Rem 1 0
    (tensorContraction T (initialH s)) hRg hRh hZ hY hX hb Q hfit hXi hQ hchange
  simpa only [Fin.val_zero, one_mul] using he

end Proof
