/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SelectedPlaneObjective

/-!
# The actual first X fit on an auxiliary group

The concrete H block starts with zero first factors and the signed frame as second factors.
Its full objective has the unique matrix projection target returned by the counted solver.
-/

@[expose] public section

noncomputable section

namespace Proof

/-- The first H_a X visit, with the exact selected slots and full stored objective. -/
theorem auxiliary_first_x_actual {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (a : Fin 6) (T : Tensor n) (p : Factors n (width r))
    (R : Tensor n) (theta slope : ℝ) (M : PlaneMatrix n)
    (hRg : ∀ i j, vecDot (R i j) (initialG s) = 0)
    (hRh : ∀ i j, vecDot (R i j) (initialH s) = 0)
    (hZ : ∀ l t, p 2 t (auxiliarySlotEquiv r hr 0 a l).val =
      initial r s 2 t (auxiliarySlotEquiv r hr 0 a l).val)
    (hY : selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 1 = initialFrame s)
    (hX : selectedFactor (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) = 0)
    (hbase : ∀ i j t, T i j t - fitted p i j t =
      R i j t + theta * M i j * (initialH s t - slope * initialG s t))
    (hfit : frameFit (planeTarget theta slope (prepSlope a.val) M) (initialFrame s) ≠ 0) :
    let b := auxiliaryBlock r 0 a
    let E := auxiliarySlotEquiv r hr 0 a
    let X := frameFit (planeTarget theta slope (prepSlope a.val) M) (initialFrame s)
    let q := replaceSelected b p E X
    designInjective b p ∧ uniqueMinimizer T b p q ∧
      (∀ cost, ((blockUpdate T b p).run cost).1 = some q) ∧ residual T q < residual T p := by
  let b := auxiliaryBlock r 0 a
  let E := auxiliarySlotEquiv r hr 0 a
  let F := initialFrame (n := n) s
  let alpha := prepSlope a.val
  let X := frameFit (planeTarget theta slope alpha M) F
  have hg := initialG_unit (by omega : 0 < n) s
  have hh := initialH_unit (by omega : 1 < n) s
  have hgh := initialG_H_orthogonal (by omega : 1 < n) s
  have hF := initialFrame_gram hn.le s
  have hz : ∀ l t, p 2 t (E l).val = initialG s t + alpha * initialH s t := by
    intro l t
    rw [hZ, auxiliary_initial_third]
    rfl
  have hb : ∀ i j t, T i j t - fitted p i j t +
      factorProduct (selectedFactor b p E) (selectedMode b p E 1) i j *
        (initialG s t + alpha * initialH s t) =
      R i j t + theta * M i j * (initialH s t - slope * initialG s t) := by
    intro i j t
    change T i j t - fitted p i j t +
      factorProduct (selectedFactor (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a))
        (selectedMode b p E 1) i j * (initialG s t + alpha * initialH s t) = _
    rw [hX]
    simpa only [factorProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_mul,
      add_zero] using hbase i j t
  have hobj : ∀ A, residual T (replaceSelected b p E A) =
      tensorSq R +planeFactorLoss theta slope alpha M A F := by
    intro A
    have he := selected_plane_objective_x T b p E rfl R (initialG s) (initialH s)
      theta slope alpha M hg hh hgh hRg hRh hz hb A
    change selectedMode b p E 1 = F at hY
    rwa [hY] at he
  have hd : designInjective b p := by
    apply selected_plane_design_x b p E rfl (fun t => initialG s t + alpha * initialH s t) hz
      (planeDirection_nonzero (initialG s) (initialH s) alpha hg hgh)
    rw [show selectedMode b p E 1 = F from hY]
    exact frame_injective F hF
  have hu : uniqueMinimizer T b p (replaceSelected b p E X) := by
    apply replaceSelected_unique_of_loss T b p E X
      (fun A => planeFactorLoss theta slope alpha M A F) (tensorSq R) hobj
    · intro A
      exact auxiliary_first_x_minimizes theta slope alpha M F A hF
    · intro A he
      exact (auxiliary_first_x_unique theta slope alpha M F A hF).mp he
  refine ⟨hd, hu, ?_, ?_⟩
  · intro cost
    exact blockUpdate_of_uniqueMinimizer T b p _ hd hu cost
  · apply replaceSelected_strict_of_loss T b p E X
      (fun A => planeFactorLoss theta slope alpha M A F) (tensorSq R) hobj
    change selectedFactor b p E = 0 at hX
    rw [hX]
    exact auxiliary_first_x_strict theta slope alpha M F hF hfit

end Proof
