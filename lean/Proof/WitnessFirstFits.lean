/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessThirdModes

/-!
# The corrected witness starts with xi=zeta=1

Section 6.1's corrected u prescription produces R0=A and v0=2 A e in the first X fit.
The first Y target is B-2 f e transpose, exactly the initial scalar witness form.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

/-- The witness signal rows reconstruct their coefficients by projection onto F. -/
theorem witness_signal_frame_fit {n r : ℕ} (A F : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (e : Fin r) (hF : gramMatrix F = 1)
    (horth : ∀ l, (∑ i, F i l * f i) = 0) :
    frameFit (factorProduct A (witnessB F f e)) F = A := by
  funext i
  have he : factorProduct A (witnessB F f e) i = designImage (witnessB F f e) (A i) := by
    funext j
    exact factorProduct_left_value A (witnessB F f e) i j
  change normalRhs F (factorProduct A (witnessB F f e) i) = A i
  rw [he, witnessB_frame_coordinates F f e hF horth]

/-- The corrected first-X U target is exactly A. -/
theorem witness_firstX_U {n r : ℕ} (A F : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (e : Fin r) (hF : gramMatrix F = 1)
    (horth : ∀ l, (∑ i, F i l * f i) = 0) :
    firstXTargetU (factorProduct A (witnessB F f e))
      (factorProduct (scaleOneColumn A e 2) (witnessB F f e)) F e = A := by
  unfold firstXTargetU
  rw [witness_signal_frame_fit A F f e hF horth,
    witness_signal_frame_fit (scaleOneColumn A e 2) F f e hF horth]
  funext i l
  by_cases hl : l = e
  · subst l
    simp only [scaleOneColumn, firstCoupling, ite_true]
    ring
  · simp only [scaleOneColumn, firstCoupling, ite_eq_right hl, sub_zero]

/-- Only the first witness B column has a nonzero contraction with the extra unit f. -/
theorem witnessB_extra_contraction {n r : ℕ} (F : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (e : Fin r) (hf : vecSq f = 1)
    (horth : ∀ l, (∑ i, F i l * f i) = 0) (l : Fin r) :
    (∑ i, witnessB F f e i l * f i) = if l = e then 1 else 0 := by
  have hff : (∑ i, f i * f i) = 1 := by simpa only [vecSq, pow_two] using hf
  by_cases hl : l = e
  · simp only [witnessB, ite_eq_left hl, add_mul, Finset.sum_add_distrib, horth, hff,
      zero_add]
  · simpa only [witnessB, ite_eq_right hl, add_zero] using horth l

/-- The corrected first-X extra vector is exactly 2 A e. -/
theorem witness_firstX_V {n r : ℕ} (A F : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (e : Fin r) (hf : vecSq f = 1)
    (horth : ∀ l, (∑ i, F i l * f i) = 0) :
    firstXTargetV (factorProduct (scaleOneColumn A e 2) (witnessB F f e)) f =
      (fun i => 2 * A i e) := by
  funext i
  unfold firstXTargetV factorProduct
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have he : ∀ l, (∑ j, scaleOneColumn A e 2 i l * witnessB F f e j l * f j) =
      scaleOneColumn A e 2 i l * (∑ j, witnessB F f e j l * f j) := by
    intro l
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ l, ∑ j, scaleOneColumn A e 2 i l * witnessB F f e j l * f j) = _
  calc
    _ = ∑ l, scaleOneColumn A e 2 i l * (∑ j, witnessB F f e j l * f j) := by
      apply Finset.sum_congr rfl
      intro l _
      exact he l
    _ = 2 * A i e := by
      simp only [witnessB_extra_contraction F f e hf horth, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, scaleOneColumn]

/-- The source coordinate equation R0 a=v0 has solution a=2e. -/
theorem witness_coordinate_two_e {n r : ℕ} (A : Fin n → Fin r → ℝ) (e : Fin r) :
    designImage A (fun l => if l = e then 2 else 0) = (fun i => 2 * A i e) := by
  funext i
  simp only [designImage, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The first Y target is exactly the corrected initial witness Y_U form. -/
theorem witness_firstY_U {n r : ℕ} (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (e : Fin r) :
    factorAdjust B f (fun l => if l = e then 2 else 0) = witnessYFactor B f e 1 := by
  funext j l
  by_cases hl : l = e
  · simp only [factorAdjust, witnessYFactor, ite_eq_left hl]
    ring
  · simp only [factorAdjust, witnessYFactor, ite_eq_right hl, mul_zero, sub_zero]

end Proof
