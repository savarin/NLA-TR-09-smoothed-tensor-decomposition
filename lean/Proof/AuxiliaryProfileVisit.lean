/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryInitialProfile
public import Proof.CycleTransitions
public import Proof.FirstCyclePrelude

/-!
# Every later auxiliary visit preserves rank and advances the full residual
-/

@[expose] public section

noncomputable section

namespace Proof

theorem same_sign_of_common_product (c d a : ℝ) (hc : 0 < c * a) (hd : 0 < d * a) :
    (0 < c ∧ 0 < d) ∨ (c < 0 ∧ d < 0) := by
  rcases mul_pos_iff.mp hc with hc | hc <;> rcases mul_pos_iff.mp hd with hd | hd
  · exact Or.inl ⟨hc.1, hd.1⟩
  · linarith only [hc.2, hd.2]
  · linarith only [hc.2, hd.2]
  · exact Or.inr ⟨hc.1, hd.1⟩

/-- No new exceptional rank condition is needed for an H visit after the profile is known. -/
theorem auxiliary_profile_visit {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T) (p : Factors n (width r))
    (hp : AuxiliaryProfile hr s T h p) (a : Fin 6) (ha : a.val < 5)
    (m : Fin 3) (hm : m = 0 ∨ m = 1) (theta d : ℝ)
    (herror : ∀ i j t, T i j t - fitted p i j t =
      threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
        theta * tensorContraction T (initialH s) i j * (initialH s t - d * initialG s t))
    (htheta : 0 < theta) (hdiff : 0 < (prepSlope a.val - d) * prepSlope a.val)
    (hL : 0 < projectionFactor d (prepSlope a.val)) :
    ∃ q : Factors n (width r), ActualStep T (auxiliaryBlock r m a) p q ∧
      AuxiliaryProfile hr s T h q ∧ 0 < theta * projectionFactor d (prepSlope a.val) ∧
      ∀ i j t, T i j t - fitted q i j t =
        threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
          (theta * projectionFactor d (prepSlope a.val)) *
            tensorContraction T (initialH s) i j * (initialH s t - prepSlope a.val * initialG s
              t) := by
  let M := tensorContraction T (initialH s)
  let R := threeSliceRemainder T (initialG s) (initialH s) (initialU s)
  let MF := frameFit M (initialFrame s)
  obtain ⟨x, y, hx0, hy0, hsign, hx, hy⟩ := hp.2 a
  let c := x * y
  have hc : c ≠ 0 := mul_ne_zero hx0 (ne_of_gt hy0)
  have hcs : 0 < c * prepSlope a.val := by
    have he := mul_pos (hsign ha) hy0
    change 0 < (x * y) * prepSlope a.val
    nlinarith only [he]
  have hds : 0 < projectionCoefficient theta d (prepSlope a.val) * prepSlope a.val := by
    have he := div_pos (mul_pos htheta hdiff)
      (by positivity : 0 < 1 + (prepSlope a.val) ^ 2)
    simpa only [projectionCoefficient, div_mul_eq_mul_div, mul_assoc] using he
  have hk : 0 < rescaleMultiplier theta d (prepSlope a.val) c :=
    rescaleMultiplier_pos theta d (prepSlope a.val) c
      (same_sign_of_common_product c (projectionCoefficient theta d (prepSlope a.val))
        (prepSlope a.val) hcs hds)
  have hprod : factorProduct
      (selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 0)
      (selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 1) =
        fun i j => c * M i j := by
    rw [hx, hy]
    simp only [factorProduct_scale_left, factorProduct_scale_right, h.rightFactors (initialH s)]
    funext i j
    ring
  have hne : prepSlope a.val ≠ d := by
    intro he
    rw [he, sub_self, zero_mul] at hdiff
    exact (lt_irrefl 0 hdiff)
  have hg := initialG_unit (by omega : 0 < n) s
  have hh := initialH_unit (by omega : 1 < n) s
  have hgh := initialG_H_orthogonal (by omega : 1 < n) s
  have hRg := threeSliceRemainder_g T (initialG s) (initialH s) (initialU s) hg
    (initialG_U_orthogonal (by omega) s) hgh
  have hRh := threeSliceRemainder_h T (initialG s) (initialH s) (initialU s) hh hgh
    (initialH_U_orthogonal (by omega) s)
  rcases hm with rfl | rfl
  · have he := auxiliary_rescale_x_actual hr s T p hp.1 a R theta d c M
      hg hh hgh hRg hRh herror hc hprod (hp.ranks hr s T h p a).2
      htheta hne (h.h_matrix_ne_zero hr s T)
    refine ⟨_, he.1, hp.rescale_x hr s T h p a _ hk, mul_pos htheta hL, he.2⟩
  · have he := auxiliary_rescale_y_actual hr s T p hp.1 a R theta d c M
      hg hh hgh hRg hRh herror hc hprod (hp.ranks hr s T h p a).1
      htheta hne (h.h_matrix_ne_zero hr s T)
    refine ⟨_, he.1, hp.rescale_y hr s T h p a _ hk, mul_pos htheta hL, he.2⟩

end Proof
