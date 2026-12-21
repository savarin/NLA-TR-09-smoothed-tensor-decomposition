/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Contractions
public import Proof.AuxiliaryGroups

/-!
# Joint u-slice compensation

Section 4: each displayed rank-one correction cancels the simultaneous change in the G slot.
Injectivity of the extra-slot factor matrix makes the compensation unique.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

/-- X-visit compensation on U and the extra f slot restores the u slice exactly. -/
theorem joint_x_compensation {n r : ℕ} (x dx y v f : Fin n → ℝ)
    (U Y : Fin n → Fin r → ℝ) (c : Fin r → ℝ) (gamma : ℝ)
    (hy : y = fun j => designImage Y c j + gamma * f j) :
    (fun i j => (x i + dx i)*y j + factorProduct (factorAdjust U dx c) Y i j +
      (v i-gamma * dx i)*f j) =
    (fun i j => x i * y j + factorProduct U Y i j + v i * f j) := by
  rw [factorProduct_adjust_left]
  funext i j
  rw [hy]
  unfold outerMatrix
  ring

/-- Default Y-visit compensation on U restores the u slice exactly. -/
theorem joint_y_compensation {n r : ℕ} (x y dy : Fin n → ℝ)
    (X U : Fin n → Fin r → ℝ) (c : Fin r → ℝ) (hx : designImage X c = x) :
    (fun i j => x i*(y j + dy j)+factorProduct X (factorAdjust U dy c) i j) =
    (fun i j => x i * y j + factorProduct X U i j) := by
  rw [factorProduct_adjust, hx]
  funext i j
  unfold outerMatrix
  ring

/-- The exceptional Y visit uses the same identity on U without its first column and the L slot. -/
theorem joint_exceptional_y_compensation {n r : ℕ} (x y dy l v : Fin n → ℝ)
    (X U : Fin n → Fin r → ℝ) (c : Fin r → ℝ) (nu : ℝ)
    (hx : x = fun i => designImage X c i + nu * l i) :
    (fun i j => x i*(y j + dy j)+factorProduct X (factorAdjust U dy c) i j+
      l i*(v j-nu * dy j)) =
    (fun i j => x i * y j + factorProduct X U i j + l i * v j) := by
  rw [factorProduct_adjust]
  funext i j
  rw [hx]
  unfold outerMatrix
  ring

/-- A basis representation makes X-side compensation unique, including the recorded extra column. -/
theorem joint_x_correction_unique {n r : ℕ} (Y : Fin n → Fin r → ℝ)
    (f dx y : Fin n → ℝ) (c : Fin r → ℝ) (gamma : ℝ)
    (hy : y = fun j => designImage Y c j + gamma * f j)
    (hE : Function.Injective (designImage (augmentFrame Y f)))
    (D : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    (fun i j => factorProduct D Y i j + v i * f j) = (fun i j => -dx i * y j) ↔
      D = (fun i l => -dx i * c l) ∧ v = (fun i => -gamma * dx i) := by
  have htarget : (fun i j => factorProduct (fun i l => -dx i * c l) Y i j+
      (-gamma * dx i)*f j) = (fun i j => -dx i * y j) := by
    funext i j
    rw [hy]
    have he : (∑ l, (-dx i * c l)*Y j l) = -dx i*(∑ l, Y j l * c l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    unfold factorProduct designImage
    rw [he]
    ring
  constructor
  · intro h
    have he : factorProduct (fun i => Fin.snoc (D i) (v i)) (augmentFrame Y f) =
        factorProduct (fun i => Fin.snoc (fun l => -dx i * c l) (-gamma * dx i))
          (augmentFrame Y f) := by
      funext i j
      have hh := congrFun (congrFun (h.trans htarget.symm) i) j
      simpa only [factorProduct, augmentFrame, Fin.sum_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last] using hh
    have hc := factorProduct_left_injective (augmentFrame Y f) hE he
    refine ⟨?_, ?_⟩
    · funext i l
      simpa only [Fin.snoc_castSucc] using congrFun (congrFun hc i) l.castSucc
    · funext i
      simpa only [Fin.snoc_last] using congrFun (congrFun hc i) (Fin.last r)
  · rintro ⟨hD, hv⟩
    rw [hD, hv]
    exact htarget

/-- The default Y compensation is the unique extra-factor correction in a full-rank basis. -/
theorem joint_y_correction_unique {n r : ℕ} (X : Fin n → Fin r → ℝ)
    (x dy : Fin n → ℝ) (c : Fin r → ℝ) (hx : designImage X c = x)
    (hX : Function.Injective (designImage X)) (D : Fin n → Fin r → ℝ) :
    factorProduct X D = (fun i j => -x i*dy j) ↔ D = (fun j l => -dy j*c l) := by
  have htarget : factorProduct X (fun j l => -dy j*c l) = (fun i j => -x i*dy j) := by
    funext i j
    calc
      (∑ l, X i l*(-dy j*c l)) = -dy j*(∑ l, X i l*c l) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by
        change -dy j*designImage X c i = -x i*dy j
        rw [hx]
        ring
  constructor
  · intro h
    exact factorProduct_right_injective X hX (h.trans htarget.symm)
  · intro h
    rw [h]
    exact htarget

end Proof
