/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryRescaleActual

/-!
# The full-rank auxiliary profile throughout later visits

Each H group has nonzero scalar first factors in the original h signal basis and positive
scalar second factors in Q. Positive rescaling preserves this profile and every other group.
-/

@[expose] public section

noncomputable section

namespace Proof

def AuxiliaryShape {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (a : Fin 6) (p : Factors n (width r)) : Prop :=
  ∃ x y : ℝ, x ≠ 0 ∧ 0 < y ∧ (a.val < 5 → 0 < x * prepSlope a.val) ∧
    selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 0 =
      scaleFactor x (frameFit (tensorContraction T (initialH s)) (initialFrame s)) ∧
    selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 1 = scaleFactor y h.Q

def AuxiliaryProfile {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (p : Factors n (width r)) : Prop :=
  p 2 = (initial r s) 2 ∧ ∀ a : Fin 6, AuxiliaryShape hr s T h a p

theorem scaleFactor_one {n r : ℕ} (X : Fin n → Fin r → ℝ) : scaleFactor 1 X = X := by
  funext i a
  simp only [scaleFactor, one_mul]

theorem scaleFactor_compose {n r : ℕ} (a b : ℝ) (X : Fin n → Fin r → ℝ) :
    scaleFactor a (scaleFactor b X) = scaleFactor (a * b) X := by
  funext i j
  simp only [scaleFactor, mul_assoc]

theorem AuxiliaryProfile.rescale_x {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (p : Factors n (width r))
    (hp : AuxiliaryProfile hr s T h p) (a : Fin 6) (kappa : ℝ) (hk : 0 < kappa) :
    AuxiliaryProfile hr s T h
      (replaceSelected (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a)
        (scaleFactor kappa
          (selectedFactor (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a)))) := by
  constructor
  · exact (replaceSelected_preserves_third (auxiliaryBlock r 0 a) p
      (auxiliarySlotEquiv r hr 0 a) _ (by change (0 : Fin 3) ≠ 2; decide)).trans hp.1
  · intro b
    obtain ⟨x, y, hx0, hy0, hsign, hx, hy⟩ := hp.2 b
    by_cases hab : a = b
    · subst b
      refine ⟨kappa * x, y, mul_ne_zero (ne_of_gt hk) hx0, hy0, ?_, ?_, ?_⟩
      · intro ha
        have he := mul_pos hk (hsign ha)
        simpa only [mul_assoc] using he
      · change selectedFactor (auxiliaryBlock r 0 a) _ _ = _
        rw [selectedFactor_replace]
        change scaleFactor kappa
          (selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 0) = _
        rw [hx, scaleFactor_compose]
      · rw [selectedMode_replace_other _ _ _ _ 1 (by change (1 : Fin 3) ≠ 0; decide)]
        exact hy
    · refine ⟨x, y, hx0, hy0, hsign, ?_, ?_⟩
      · rw [selectedMode_auxiliary_other hr a b hab 0 0 0]
        exact hx
      · rw [selectedMode_auxiliary_other hr a b hab 0 0 1]
        exact hy

theorem AuxiliaryProfile.rescale_y {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (p : Factors n (width r))
    (hp : AuxiliaryProfile hr s T h p) (a : Fin 6) (kappa : ℝ) (hk : 0 < kappa) :
    AuxiliaryProfile hr s T h
      (replaceSelected (auxiliaryBlock r 1 a) p (auxiliarySlotEquiv r hr 1 a)
        (scaleFactor kappa
          (selectedFactor (auxiliaryBlock r 1 a) p (auxiliarySlotEquiv r hr 1 a)))) := by
  constructor
  · exact (replaceSelected_preserves_third (auxiliaryBlock r 1 a) p
      (auxiliarySlotEquiv r hr 1 a) _ (by change (1 : Fin 3) ≠ 2; decide)).trans hp.1
  · intro b
    obtain ⟨x, y, hx0, hy0, hsign, hx, hy⟩ := hp.2 b
    by_cases hab : a = b
    · subst b
      refine ⟨x, kappa * y, hx0, mul_pos hk hy0, hsign, ?_, ?_⟩
      · rw [auxiliary_selectedMode_eq hr a 0 1 0,
          selectedMode_replace_other _ _ _ _ 0 (by change (0 : Fin 3) ≠ 1; decide)]
        exact hx
      · rw [auxiliary_selectedMode_eq hr a 0 1 1]
        change selectedFactor (auxiliaryBlock r 1 a) _ _ = _
        rw [selectedFactor_replace]
        change scaleFactor kappa
          (selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 1) = _
        rw [hy, scaleFactor_compose]
    · refine ⟨x, y, hx0, hy0, hsign, ?_, ?_⟩
      · rw [selectedMode_auxiliary_other hr a b hab 1 0 0]
        exact hx
      · rw [selectedMode_auxiliary_other hr a b hab 1 0 1]
        exact hy

/-- The profile entails both frozen factor-rank conditions for every H group. -/
theorem AuxiliaryProfile.ranks {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (p : Factors n (width r))
    (hp : AuxiliaryProfile hr s T h p) (a : Fin 6) :
    Function.Injective (designImage
      (selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 0)) ∧
    Function.Injective (designImage
      (selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 1)) := by
  obtain ⟨x, y, hx0, hy0, _, hx, hy⟩ := hp.2 a
  rw [hx, hy]
  exact ⟨scaleFactor_injective x _ hx0 h.rankH,
    scaleFactor_injective y _ (ne_of_gt hy0) (h.rankQ hr s T)⟩

theorem AuxiliaryProfile.install_x {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (p : Factors n (width r))
    (hp : AuxiliaryProfile hr s T h p) (a : Fin 6) (x xnew : ℝ) (hx : x ≠ 0)
    (hold : selectedFactor (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) =
      scaleFactor x (frameFit (tensorContraction T (initialH s)) (initialFrame s)))
    (hpos : 0 < xnew / x) :
    AuxiliaryProfile hr s T h
      (replaceSelected (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a)
        (scaleFactor xnew (frameFit (tensorContraction T (initialH s)) (initialFrame s)))) := by
  have he := hp.rescale_x hr s T h p a (xnew / x) hpos
  rw [hold, scaleFactor_compose, div_mul_cancel₀ xnew hx] at he
  exact he

theorem AuxiliaryProfile.install_y {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (p : Factors n (width r))
    (hp : AuxiliaryProfile hr s T h p) (a : Fin 6) (y ynew : ℝ) (hy : y ≠ 0)
    (hold : selectedFactor (auxiliaryBlock r 1 a) p (auxiliarySlotEquiv r hr 1 a) =
      scaleFactor y h.Q) (hpos : 0 < ynew / y) :
    AuxiliaryProfile hr s T h
      (replaceSelected (auxiliaryBlock r 1 a) p (auxiliarySlotEquiv r hr 1 a)
        (scaleFactor ynew h.Q)) := by
  have he := hp.rescale_y hr s T h p a (ynew / y) hpos
  rw [hold, scaleFactor_compose, div_mul_cancel₀ ynew hy] at he
  exact he

end Proof
