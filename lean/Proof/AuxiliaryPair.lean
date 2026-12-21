/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SelectedPreservation

/-!
# A complete first auxiliary X/Y pair in actual stored slots

The first solve installs the frame projection. The next solve reaches the plane target,
and the full residual is exactly the source's next plane residual, including the frozen remainder.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem plane_tensor_after_target (R theta slope a m g h : ℝ) :
    R + theta * m * (h - slope * g) - (theta * (a - slope) / (1 + a^2) * m) * (g + a * h) =
      R + (theta * projectionFactor slope a) * m * (h - a * g) := by
  unfold projectionFactor
  have hd : (1 + a^2 : ℝ) ≠ 0 := by positivity
  field_simp [hd]
  ring

/-- A first visit to an actual H group consists of two certified strict unique updates. -/
theorem auxiliary_pair_actual {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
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
    (Q : Fin n → Fin r → ℝ)
    (hfit : frameFit (planeTarget theta slope (prepSlope a.val) M) (initialFrame s) ≠ 0)
    (hXi : Function.Injective (designImage
      (frameFit (planeTarget theta slope (prepSlope a.val) M) (initialFrame s))))
    (hQ : factorProduct (frameFit (planeTarget theta slope (prepSlope a.val) M) (initialFrame s))
      Q =
      planeTarget theta slope (prepSlope a.val) M)
    (hchange : factorProduct (frameFit (planeTarget theta slope (prepSlope a.val) M) (initialFrame
      s))
      (initialFrame s) ≠ planeTarget theta slope (prepSlope a.val) M) :
    let bx := auxiliaryBlock r 0 a
    let byBlock := auxiliaryBlock r 1 a
    let X := frameFit (planeTarget theta slope (prepSlope a.val) M) (initialFrame s)
    let p1 := replaceSelected bx p (auxiliarySlotEquiv r hr 0 a) X
    let p2 := replaceSelected byBlock p1 (auxiliarySlotEquiv r hr 1 a) Q
    (designInjective bx p ∧ uniqueMinimizer T bx p p1 ∧ residual T p1 < residual T p) ∧
    (designInjective byBlock p1 ∧ uniqueMinimizer T byBlock p1 p2 ∧ residual T p2 < residual T p1) ∧
    (∀ cost, ((blockUpdate T bx p).run cost).1 = some p1) ∧
    (∀ cost, ((blockUpdate T byBlock p1).run cost).1 = some p2) ∧
    ∀ i j t, T i j t - fitted p2 i j t = R i j t +
      (theta * projectionFactor slope (prepSlope a.val)) * M i j *
        (initialH s t - prepSlope a.val * initialG s t) := by
  let bx := auxiliaryBlock r 0 a
  let byBlock := auxiliaryBlock r 1 a
  let Ex := auxiliarySlotEquiv r hr 0 a
  let Ey := auxiliarySlotEquiv r hr 1 a
  let F := initialFrame (n := n) s
  let alpha := prepSlope a.val
  let X := frameFit (planeTarget theta slope alpha M) F
  let p1 := replaceSelected bx p Ex X
  let p2 := replaceSelected byBlock p1 Ey Q
  have hx := auxiliary_first_x_actual hr hn s a T p R theta slope M
    hRg hRh hZ hY hX hbase hfit
  have hz : ∀ l t, p 2 t (Ex l).val = initialG s t + alpha * initialH s t := by
    intro l t
    rw [hZ, auxiliary_initial_third]
    rfl
  have hz1 : ∀ l t, p1 2 t (Ey l).val = initialG s t + alpha * initialH s t := by
    intro l t
    have he := replaceSelected_preserves_third bx p Ex X (by change (0 : Fin 3) ≠ 2; decide)
    rw [show p1 2 = p 2 from he]
    exact hz l t
  have hX1 : selectedMode byBlock p1 Ey 0 = X := auxiliary_after_x_selected hr a p X
  have hY1 : selectedFactor byBlock p1 Ey = F := by
    change selectedMode byBlock p1 Ey 1 = F
    rw [auxiliary_selectedMode_eq hr a 1 0 1 p1,
      selectedMode_replace_other bx p Ex X 1 (by change (1 : Fin 3) ≠ 0; decide)]
    exact hY
  have hp1 : ∀ i j t, fitted p1 i j t =
      fitted p i j t + factorProduct X F i j * (initialG s t + alpha * initialH s t) := by
    intro i j t
    rw [fitted_replaceSelected_x bx p Ex X rfl _ hz, factorProduct_sub_left]
    change selectedMode bx p Ex 1 = F at hY
    rw [hY, show selectedFactor bx p Ex = 0 from hX]
    simp only [factorProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  have hb1 : ∀ i j t, T i j t - fitted p1 i j t +
      factorProduct (selectedMode byBlock p1 Ey 0) (selectedFactor byBlock p1 Ey) i j *
        (initialG s t + alpha * initialH s t) =
      R i j t + theta * M i j * (initialH s t - slope * initialG s t) := by
    intro i j t
    rw [hX1, hY1, hp1]
    have he := hbase i j t
    linarith only [he]
  have hy := selected_plane_y_actual T byBlock p1 Ey rfl R (initialG s) (initialH s)
    theta slope alpha M (initialG_unit (by omega) s) (initialH_unit (by omega) s)
    (initialG_H_orthogonal (by omega) s) hRg hRh hz1 hb1 Q
    (by rwa [hX1]) (by rwa [hX1]) (by rwa [hX1, hY1])
  refine ⟨⟨hx.1, hx.2.1, hx.2.2.2⟩, ⟨hy.1, hy.2.1, hy.2.2.2⟩,
    hx.2.2.1, hy.2.2.1, ?_⟩
  intro i j t
  have hp2 := fitted_replaceSelected_y byBlock p1 Ey Q rfl
    (fun t => initialG s t + alpha * initialH s t) hz1 i j t
  change fitted p2 i j t = _ at hp2
  rw [factorProduct_sub_right, hX1, hY1, hQ, hp1] at hp2
  rw [hp2]
  have he := hbase i j t
  have hid := plane_tensor_after_target (R i j t) theta slope alpha (M i j)
    (initialG s t) (initialH s t)
  unfold planeTarget
  linarith only [he, hid]

end Proof
