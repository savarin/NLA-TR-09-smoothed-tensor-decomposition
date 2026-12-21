/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationExtraScalars

/-!
# The actual three final preparation visits

The current products at H(1/2), H(-1), H(0) receive increments with the same sign.
The full stored tensor ends preparation at a positive multiple of T(h) tensor h.
-/

@[expose] public section

noncomputable section

namespace Proof

structure ActualStep {n k : ℕ} (T : Tensor n) (b : Block k) (p q : Factors n k) : Prop where
  design : designInjective b p
  unique : uniqueMinimizer T b p q
  computed : ∀ cost, ((blockUpdate T b p).run cost).1 = some q
  strict : residual T q < residual T p

theorem selectedMode_auxiliary_other {n r : ℕ} (hr : 2 ≤ r) (a b : Fin 6) (hab : a ≠ b)
    (m m' mode : Fin 3) (p : Factors n (width r)) (X : Fin n → Fin r → ℝ) :
    selectedMode (auxiliaryBlock r m' b)
      (replaceSelected (auxiliaryBlock r m a) p (auxiliarySlotEquiv r hr m a) X)
      (auxiliarySlotEquiv r hr m' b) mode =
      selectedMode (auxiliaryBlock r m' b) p (auxiliarySlotEquiv r hr m' b) mode := by
  funext i j
  exact replaceSelected_auxiliary_other hr a b hab m m' mode p X i j

theorem auxiliary_third_of_frozen {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2) (m : Fin 3) (a : Fin 6) :
    ∀ l t, p 2 t (auxiliarySlotEquiv r hr m a l).val = initialG s t + prepSlope a.val * initialH s
      t := by
  intro l t
  rw [hp, auxiliary_initial_third]
  rfl

def preparedExtraOne {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : Factors n (width r) :=
  replaceSelected (auxiliaryBlock r 0 2) (preparedPairs hr s T h 6) (auxiliarySlotEquiv r hr 0 2)
    (scaleFactor prepExtraTwo (frameFit (tensorContraction T (initialH s)) (initialFrame s)))

def preparedExtraTwo {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : Factors n (width r) :=
  replaceSelected (auxiliaryBlock r 1 4) (preparedExtraOne hr s T h) (auxiliarySlotEquiv r hr 1 4)
    (scaleFactor prepExtraYScale h.Q)

def preparedAll {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : Factors n (width r) :=
  replaceSelected (auxiliaryBlock r 0 5) (preparedExtraTwo hr s T h) (auxiliarySlotEquiv r hr 0 5)
    (scaleFactor prepExtraFive (frameFit (tensorContraction T (initialH s)) (initialFrame s)))

def PreparationExtrasSuccess {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : Prop :=
  ActualStep T (auxiliaryBlock r 0 2) (preparedPairs hr s T h 6) (preparedExtraOne hr s T h) ∧
  ActualStep T (auxiliaryBlock r 1 4) (preparedExtraOne hr s T h) (preparedExtraTwo hr s T h) ∧
  ActualStep T (auxiliaryBlock r 0 5) (preparedExtraTwo hr s T h) (preparedAll hr s T h) ∧
  (preparedAll hr s T h) 2 = (initial r s) 2 ∧
  ∀ i j t, T i j t - fitted (preparedAll hr s T h) i j t =
    threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
      prepFinalTheta * tensorContraction T (initialH s) i j * initialH s t

/-- All three actual final preparation updates are uniquely minimizing, strict, and counted. -/
theorem preparation_extras_actual {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) :
    PreparationExtrasSuccess hr s T h := by
  let Rem := threeSliceRemainder T (initialG s) (initialH s) (initialU s)
  let M : PlaneMatrix n := fun i j => tensorContraction T (initialH s) i j
  let F := initialFrame (n := n) s
  let MF := frameFit M F
  let p6 := preparedPairs hr s T h 6
  let p7 := preparedExtraOne hr s T h
  let p8 := preparedExtraTwo hr s T h
  let p9 := preparedAll hr s T h
  have hi := preparedPairs_invariant hr hn s T h hT 6 le_rfl
  have hvals : ∀ a : Fin 6,
      selectedMode (auxiliaryBlock r 0 a) p6 (auxiliarySlotEquiv r hr 0 a) 0 =
        scaleFactor (prepCoefficient a.val) MF ∧
      selectedMode (auxiliaryBlock r 0 a) p6 (auxiliarySlotEquiv r hr 0 a) 1 = h.Q := by
    intro a
    have he := hi.visited a a.isLt
    exact ⟨he.1.trans (prepXTarget_scale s T a), he.2⟩
  have hg := initialG_unit (by omega : 0 < n) s
  have hh := initialH_unit (by omega : 1 < n) s
  have hgh := initialG_H_orthogonal (by omega : 1 < n) s
  have hRg := threeSliceRemainder_g T (initialG s) (initialH s) (initialU s) hg
    (initialG_U_orthogonal (by omega) s) hgh
  have hRh := threeSliceRemainder_h T (initialG s) (initialH s) (initialU s) hh hgh
    (initialH_U_orthogonal (by omega) s)
  have hM : M ≠ 0 := by
    intro hz
    have he := congrFun (congrFun hz ⟨0, by omega⟩) ⟨r, hn⟩
    have ht := initialH_contraction_entry (by omega : 1 < n) s T ⟨0, by omega⟩ ⟨r, hn⟩
    apply mul_ne_zero hT (signScalar_ne_zero s ⟨r + 2, by omega⟩)
    change M ⟨0, by omega⟩ ⟨r, hn⟩ = 0 at he
    linarith only [he, ht]
  have hProd : factorProduct MF h.Q = M := h.rightFactors (initialH s)
  have herr6 : ∀ i j t, T i j t - fitted p6 i j t = Rem i j t +
      prepTheta 6 * M i j * (initialH s t - 0 * initialG s t) := by
    intro i j t
    simpa only [zero_mul, sub_zero] using prepared_six_residual hr hn s T h hT i j t
  have hY2 := (hvals 2).2
  have hX2 : selectedFactor (auxiliaryBlock r 0 2) p6 (auxiliarySlotEquiv r hr 0 2) =
      scaleFactor (prepCoefficient 2) MF := (hvals 2).1
  have hfit2 : factorProduct (scaleFactor prepExtraTwo MF)
      (selectedMode (auxiliaryBlock r 0 2) p6 (auxiliarySlotEquiv r hr 0 2) 1) =
      (fun i j => factorProduct
        (selectedFactor (auxiliaryBlock r 0 2) p6 (auxiliarySlotEquiv r hr 0 2))
        (selectedMode (auxiliaryBlock r 0 2) p6 (auxiliarySlotEquiv r hr 0 2) 1) i j +
          planeTarget (prepTheta 6) 0 (prepSlope 2) M i j) := by
    rw [hY2, hX2]
    simp only [factorProduct_scale_left, hProd]
    funext i j
    norm_num [planeTarget, prepSlope, prepExtraTwo]
    ring
  have hx2 := selected_increment_x_actual T (auxiliaryBlock r 0 2) p6
    (auxiliarySlotEquiv r hr 0 2) rfl Rem (initialG s) (initialH s) (prepTheta 6) 0
    (prepSlope 2) M hg hh hgh hRg hRh (auxiliary_third_of_frozen hr s p6 hi.third 0 2)
    herr6 (scaleFactor prepExtraTwo MF) (by rw [hY2]; exact h.rankQ hr s T) hfit2
    (prepTheta_pos 6 le_rfl) (by norm_num [prepSlope]) hM
  have hthird7 : p7 2 = (initial r s) 2 :=
    (replaceSelected_preserves_third (auxiliaryBlock r 0 2) p6 (auxiliarySlotEquiv r hr 0 2)
      (scaleFactor prepExtraTwo MF) (by change (0 : Fin 3) ≠ 2; decide)).trans hi.third
  have ht7 : prepTheta 6 * projectionFactor 0 (prepSlope 2) = 4 * prepTheta 6 / 5 := by
    norm_num [prepSlope, projectionFactor]
    ring
  have herr7 : ∀ i j t, T i j t - fitted p7 i j t = Rem i j t +
      (4 * prepTheta 6 / 5) * M i j * (initialH s t - prepSlope 2 * initialG s t) := by
    intro i j t
    simpa only [ht7, p7, preparedExtraOne, p6, MF, M, F, Rem] using hx2.2.2.2.2 i j t
  have hX4 : selectedMode (auxiliaryBlock r 1 4) p7 (auxiliarySlotEquiv r hr 1 4) 0 =
      scaleFactor (prepCoefficient 4) MF := by
    dsimp only [p7, preparedExtraOne]
    rw [selectedMode_auxiliary_other hr 2 4 (by decide) 0 1 0,
      auxiliary_selectedMode_eq hr 4 1 0 0 p6]
    exact (hvals 4).1
  have hY4 : selectedFactor (auxiliaryBlock r 1 4) p7 (auxiliarySlotEquiv r hr 1 4) = h.Q := by
    change selectedMode (auxiliaryBlock r 1 4) p7 (auxiliarySlotEquiv r hr 1 4) 1 = h.Q
    dsimp only [p7, preparedExtraOne]
    rw [selectedMode_auxiliary_other hr 2 4 (by decide) 0 1 1,
      auxiliary_selectedMode_eq hr 4 1 0 1 p6]
    exact (hvals 4).2
  have hfit4 : factorProduct (selectedMode (auxiliaryBlock r 1 4) p7
      (auxiliarySlotEquiv r hr 1 4) 0) (scaleFactor prepExtraYScale h.Q) =
      (fun i j => factorProduct (selectedMode (auxiliaryBlock r 1 4) p7
        (auxiliarySlotEquiv r hr 1 4) 0)
        (selectedFactor (auxiliaryBlock r 1 4) p7 (auxiliarySlotEquiv r hr 1 4)) i j +
          planeTarget (4 * prepTheta 6 / 5) (prepSlope 2) (prepSlope 4) M i j) := by
    rw [hX4, hY4]
    simp only [factorProduct_scale_left, factorProduct_scale_right, hProd]
    funext i j
    norm_num [planeTarget, prepSlope]
    unfold prepExtraYScale prepExtraFour
    field_simp [ne_of_lt prepCoefficient_four_neg]
    ring
  have hy4 := selected_increment_y_actual T (auxiliaryBlock r 1 4) p7
    (auxiliarySlotEquiv r hr 1 4) rfl Rem (initialG s) (initialH s) (4 * prepTheta 6 / 5)
    (prepSlope 2) (prepSlope 4) M hg hh hgh hRg hRh
    (auxiliary_third_of_frozen hr s p7 hthird7 1 4) herr7 (scaleFactor prepExtraYScale h.Q)
    (by rw [hX4]; exact scaleFactor_injective _ _ (ne_of_lt prepCoefficient_four_neg) h.rankH)
    hfit4 (by have he := prepTheta_pos 6 le_rfl; positivity) (by norm_num [prepSlope]) hM
  have hthird8 : p8 2 = (initial r s) 2 :=
    (replaceSelected_preserves_third (auxiliaryBlock r 1 4) p7 (auxiliarySlotEquiv r hr 1 4)
      (scaleFactor prepExtraYScale h.Q) (by change (1 : Fin 3) ≠ 2; decide)).trans hthird7
  have ht8 : (4 * prepTheta 6 / 5) * projectionFactor (prepSlope 2) (prepSlope 4) = prepFinalTheta
    := by
    norm_num [prepSlope, projectionFactor, prepFinalTheta]
    ring
  have herr8 : ∀ i j t, T i j t - fitted p8 i j t = Rem i j t +
      prepFinalTheta * M i j * (initialH s t - prepSlope 4 * initialG s t) := by
    intro i j t
    simpa only [ht8, p8, preparedExtraTwo, p7, preparedExtraOne, p6, MF, M, F, Rem] using
      hy4.2.2.2.2 i j t
  have hX5 : selectedFactor (auxiliaryBlock r 0 5) p8 (auxiliarySlotEquiv r hr 0 5) =
      scaleFactor (prepCoefficient 5) MF := by
    change selectedMode (auxiliaryBlock r 0 5) p8 (auxiliarySlotEquiv r hr 0 5) 0 = _
    dsimp only [p8, preparedExtraTwo, p7, preparedExtraOne]
    rw [selectedMode_auxiliary_other hr 4 5 (by decide) 1 0 0,
      selectedMode_auxiliary_other hr 2 5 (by decide) 0 0 0]
    exact (hvals 5).1
  have hY5 : selectedMode (auxiliaryBlock r 0 5) p8 (auxiliarySlotEquiv r hr 0 5) 1 = h.Q := by
    dsimp only [p8, preparedExtraTwo, p7, preparedExtraOne]
    rw [selectedMode_auxiliary_other hr 4 5 (by decide) 1 0 1,
      selectedMode_auxiliary_other hr 2 5 (by decide) 0 0 1]
    exact (hvals 5).2
  have hfit5 : factorProduct (scaleFactor prepExtraFive MF)
      (selectedMode (auxiliaryBlock r 0 5) p8 (auxiliarySlotEquiv r hr 0 5) 1) =
      (fun i j => factorProduct
        (selectedFactor (auxiliaryBlock r 0 5) p8 (auxiliarySlotEquiv r hr 0 5))
        (selectedMode (auxiliaryBlock r 0 5) p8 (auxiliarySlotEquiv r hr 0 5) 1) i j +
          planeTarget prepFinalTheta (prepSlope 4) (prepSlope 5) M i j) := by
    rw [hY5, hX5]
    simp only [factorProduct_scale_left, hProd]
    funext i j
    norm_num [planeTarget, prepSlope, prepExtraFive, prepFinalTheta]
    ring
  have hx5 := selected_increment_x_actual T (auxiliaryBlock r 0 5) p8
    (auxiliarySlotEquiv r hr 0 5) rfl Rem (initialG s) (initialH s) prepFinalTheta
    (prepSlope 4) (prepSlope 5) M hg hh hgh hRg hRh
    (auxiliary_third_of_frozen hr s p8 hthird8 0 5) herr8 (scaleFactor prepExtraFive MF)
    (by rw [hY5]; exact h.rankQ hr s T) hfit5 prepFinalTheta_pos (by norm_num [prepSlope]) hM
  refine ⟨⟨hx2.1, hx2.2.1, hx2.2.2.1, hx2.2.2.2.1⟩,
    ⟨hy4.1, hy4.2.1, hy4.2.2.1, hy4.2.2.2.1⟩,
    ⟨hx5.1, hx5.2.1, hx5.2.2.1, hx5.2.2.2.1⟩, ?_, ?_⟩
  · exact (replaceSelected_preserves_third (auxiliaryBlock r 0 5) p8 (auxiliarySlotEquiv r hr 0 5)
      (scaleFactor prepExtraFive MF) (by change (0 : Fin 3) ≠ 2; decide)).trans hthird8
  · intro i j t
    have he := hx5.2.2.2.2 i j t
    simpa only [p9, preparedAll, p8, preparedExtraTwo, p7, preparedExtraOne, p6, MF, M, F, Rem,
      prepSlope, projectionFactor, zero_mul, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, div_one, mul_one, one_mul] using he

end Proof
