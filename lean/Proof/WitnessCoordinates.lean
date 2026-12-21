/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessFirstFits

/-!
# Coordinate solves at the changing-basis witness

Section 6.1's displayed coordinate vectors preserve the scalar first-column forms.
A fresh recorded column is a nonzero multiple of A e, hence gives the replacement basis.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def oneCoordinate {r : ℕ} (e : Fin r) (a : ℝ) : Fin r → ℝ :=
  fun l => if l = e then a else 0

theorem designImage_oneCoordinate {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (e : Fin r) (a : ℝ) : designImage A (oneCoordinate e a) = (fun i => A i e * a) := by
  funext i
  simp only [designImage, oneCoordinate, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The X-side coordinate solve has c=(t/zeta)e and gamma=2t/zeta. -/
theorem witness_x_coordinates {n r : ℕ} (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (e : Fin r) (zeta t : ℝ) (hzeta : zeta ≠ 0) :
    (fun j => designImage (witnessYFactor B f e zeta) (oneCoordinate e (t/zeta)) j +
      (2*t/zeta)*f j) = (fun j => t*B j e) := by
  rw [designImage_oneCoordinate]
  funext j
  simp only [witnessYFactor, ite_true]
  field_simp [hzeta]
  ring

/-- Default and replacement Y solves use c=(s/xi)e in their scaled signal basis. -/
theorem witness_y_coordinates {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (e : Fin r) (xi s : ℝ) (hxi : xi ≠ 0) :
    designImage (scaleOneColumn A e xi) (oneCoordinate e (s/xi)) =
      (fun i => s*A i e) := by
  rw [designImage_oneCoordinate]
  funext i
  simp only [scaleOneColumn, ite_true]
  field_simp [hxi]

/-- The X correction changes only xi, by the exact scalar update in the source. -/
theorem witness_x_factorAdjust {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (e : Fin r) (xi zeta t ds : ℝ) :
    factorAdjust (scaleOneColumn A e xi) (fun i => ds*A i e)
      (oneCoordinate e (t/zeta)) = scaleOneColumn A e (xi-ds*t/zeta) := by
  funext i l
  by_cases hl : l = e
  · subst l
    simp only [factorAdjust, scaleOneColumn, oneCoordinate, ite_true]
    ring
  · simp only [factorAdjust, scaleOneColumn, oneCoordinate, ite_eq_right hl,
      mul_zero, sub_zero]

/-- The default Y correction preserves the -2f shear and changes only zeta. -/
theorem witness_y_factorAdjust {n r : ℕ} (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (e : Fin r) (xi zeta s dt : ℝ) :
    factorAdjust (witnessYFactor B f e zeta) (fun j => dt*B j e)
      (oneCoordinate e (s/xi)) = witnessYFactor B f e (zeta-s*dt/xi) := by
  funext j l
  by_cases hl : l = e
  · subst l
    simp only [factorAdjust, witnessYFactor, oneCoordinate, ite_true]
    ring
  · simp only [factorAdjust, witnessYFactor, oneCoordinate, ite_eq_right hl,
      mul_zero, sub_zero]

/-- Every fresh recorded X column is nonzero, so it replaces A e without losing rank. -/
theorem witness_fresh_column_nonzero (zeta t ds : ℝ) (hzeta : zeta ≠ 0)
    (ht : t ≠ 0) (hds : ds ≠ 0) : -(2*t/zeta)*ds ≠ 0 := by
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) ht) hzeta)) hds

/-- The exceptional replacement basis is exactly a nonzero scaling of one A column. -/
theorem witness_replacement_injective {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (hA : Function.Injective (designImage A)) (e : Fin r) (zeta t ds : ℝ)
    (hzeta : zeta ≠ 0) (ht : t ≠ 0) (hds : ds ≠ 0) :
    Function.Injective (designImage (scaleOneColumn A e (-(2*t/zeta)*ds))) := by
  exact scaleOneColumn_injective A hA e _ (witness_fresh_column_nonzero zeta t ds hzeta ht hds)

end Proof
