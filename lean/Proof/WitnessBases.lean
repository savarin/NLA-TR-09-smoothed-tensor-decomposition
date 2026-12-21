/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessContinuation
public import Proof.SignalSpaces

/-!
# Nondegenerate bases at the corrected witness

Section 6.1: adjoining f outside the column space gives a full-rank extra-slot design.
Scaling one signal column by nonzero xi preserves rank; the Y-side rank-one shear is handled
in the same augmented basis.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem designImage_injective_of_kernel {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (hker : ∀ c, designImage A c = 0 → c = 0) : Function.Injective (designImage A) := by
  intro c d h
  have hz : designImage A (fun l => c l-d l) = 0 := by
    funext i
    rw [designImage_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  have he := hker _ hz
  funext l
  exact sub_eq_zero.mp (congrFun he l)

/-- The appended column contributes exactly its own scalar coefficient. -/
theorem augmentFrame_design {n r : ℕ} (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (c : Fin (r + 1) → ℝ) :
    designImage (augmentFrame B f) c =
      (fun i => designImage B (fun l => c l.castSucc) i+c (Fin.last r)*f i) := by
  funext i
  unfold designImage
  rw [Fin.sum_univ_castSucc]
  simp only [augmentFrame, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- A column outside the signal column space extends every full-rank signal basis. -/
theorem augmentFrame_injective_of_not_mem {n r : ℕ} (B : Fin n → Fin r → ℝ)
    (hB : Function.Injective (designImage B)) (f : Fin n → ℝ)
    (hf : f ∉ Set.range (designImage B)) : Function.Injective (designImage (augmentFrame B f)) := by
  apply designImage_injective_of_kernel
  intro c hc
  have he := hc
  rw [augmentFrame_design] at he
  have hlast : c (Fin.last r) = 0 := by
    by_contra hn
    apply hf
    refine ⟨fun l => -(c (Fin.last r))⁻¹*c l.castSucc, ?_⟩
    rw [designImage_scale_input]
    funext i
    have hi := congrFun he i
    simp only [Pi.zero_apply] at hi
    have hh : designImage B (fun l => c l.castSucc) i = -c (Fin.last r)*f i := by linarith
    rw [hh]
    field_simp [hn]
  have hinit : (fun l : Fin r => c l.castSucc) = 0 := by
    apply hB
    rw [designImage_zero]
    funext i
    have hi := congrFun he i
    simpa only [hlast, zero_mul, add_zero] using hi
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · exact hlast
  · exact congrFun hinit l

def scaleOneCoefficients {r : ℕ} (e : Fin r) (xi : ℝ) (c : Fin r → ℝ) : Fin r → ℝ :=
  fun l => if l = e then xi*c l else c l

def scaleOneColumn {n r : ℕ} (A : Fin n → Fin r → ℝ) (e : Fin r) (xi : ℝ) :
    Fin n → Fin r → ℝ := fun i l => if l = e then xi*A i l else A i l

theorem scaleOneColumn_image {n r : ℕ} (A : Fin n → Fin r → ℝ) (e : Fin r) (xi : ℝ)
    (c : Fin r → ℝ) :
    designImage (scaleOneColumn A e xi) c = designImage A (scaleOneCoefficients e xi c) := by
  funext i
  unfold designImage scaleOneColumn scaleOneCoefficients
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l = e
  · simp only [ite_eq_left hl]
    ring
  · simp only [ite_eq_right hl]

/-- The witness X_U basis has full rank whenever xi is nonzero. -/
theorem scaleOneColumn_injective {n r : ℕ} (A : Fin n → Fin r → ℝ)
    (hA : Function.Injective (designImage A)) (e : Fin r) (xi : ℝ) (hxi : xi ≠ 0) :
    Function.Injective (designImage (scaleOneColumn A e xi)) := by
  intro c d he
  rw [scaleOneColumn_image, scaleOneColumn_image] at he
  have hc := hA he
  funext l
  have hl := congrFun hc l
  by_cases hle : l = e
  · simp only [scaleOneCoefficients, ite_eq_left hle] at hl
    exact mul_left_cancel₀ hxi hl
  · simpa only [scaleOneCoefficients, ite_eq_right hle] using hl

def witnessYFactor {n r : ℕ} (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (e : Fin r) (zeta : ℝ) : Fin n → Fin r → ℝ :=
  fun j l => if l = e then zeta*B j l-2*f j else B j l

/-- The witness shear has the precise signal and extra-f coefficients stated in Section 6.1. -/
theorem witnessYFactor_image {n r : ℕ} (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (e : Fin r) (zeta : ℝ) (c : Fin r → ℝ) :
    designImage (witnessYFactor B f e zeta) c =
      (fun j => designImage B (scaleOneCoefficients e zeta c) j-2*f j*c e) := by
  funext j
  have ht : ∀ l, witnessYFactor B f e zeta j l*c l =
      B j l*scaleOneCoefficients e zeta c l-(if l=e then 2*f j*c e else 0) := by
    intro l
    by_cases hl : l = e
    · subst l
      simp only [witnessYFactor, scaleOneCoefficients, ite_true]
      ring
    · simp only [witnessYFactor, scaleOneCoefficients, ite_eq_right hl, sub_zero]
  simp only [designImage, ht, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Appending f turns the witness Y shear into an explicit triangular coordinate change. -/
theorem witnessYFactor_augment_image {n r : ℕ} (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (e : Fin r) (zeta : ℝ) (c : Fin (r + 1) → ℝ) :
    designImage (augmentFrame (witnessYFactor B f e zeta) f) c =
      designImage (augmentFrame B f) (Fin.snoc
        (scaleOneCoefficients e zeta (fun l => c l.castSucc))
        (c (Fin.last r)-2*c e.castSucc)) := by
  rw [augmentFrame_design, witnessYFactor_image, augmentFrame_design]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  funext i
  ring

/-- The witness [Y_U,f] basis has full rank whenever zeta is nonzero. -/
theorem witnessYFactor_augment_injective {n r : ℕ} (B : Fin n → Fin r → ℝ)
    (hB : Function.Injective (designImage B)) (f : Fin n → ℝ)
    (hf : f ∉ Set.range (designImage B)) (e : Fin r) (zeta : ℝ) (hzeta : zeta ≠ 0) :
    Function.Injective (designImage (augmentFrame (witnessYFactor B f e zeta) f)) := by
  have hE := augmentFrame_injective_of_not_mem B hB f hf
  apply designImage_injective_of_kernel
  intro c hc
  let v : Fin (r + 1) → ℝ := Fin.snoc (scaleOneCoefficients e zeta (fun l => c l.castSucc))
    (c (Fin.last r)-2*c e.castSucc)
  have hi : designImage (augmentFrame B f) v = 0 := by
    rw [← witnessYFactor_augment_image]
    exact hc
  have hv : v = 0 := hE (hi.trans (designImage_zero _).symm)
  have he : c e.castSucc = 0 := by
    have hh := congrFun hv e.castSucc
    simp only [v, Fin.snoc_castSucc, scaleOneCoefficients, ite_true, Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left hzeta
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · have hh := congrFun hv (Fin.last r)
    simpa only [v, Fin.snoc_last, he, mul_zero, sub_zero, Pi.zero_apply] using hh
  · by_cases hl : l = e
    · subst l
      exact he
    · have hh := congrFun hv l.castSucc
      simpa only [v, Fin.snoc_castSucc, scaleOneCoefficients, ite_eq_right hl,
        Pi.zero_apply] using hh

end Proof
