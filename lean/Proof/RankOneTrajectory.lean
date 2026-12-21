/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RankOneMinimizers

/-!
# The rank-one three-step trajectory

Section 2, before the genericity argument: signed-unit starts are treated as arbitrary unit
vectors. Nonzero contractions and two nonparallel conditions certify all three strict solves.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem vec_scale_ne_zero {n : ℕ} (s : ℝ) (v : Fin n → ℝ) (hs : s ≠ 0) (hv : v ≠ 0) :
    (fun i => s*v i) ≠ 0 := by
  intro h
  apply hv
  funext i
  have hi := congrFun h i
  exact (mul_eq_zero.mp hi).resolve_left hs

def rankOnePath {n : ℕ} (a b c y0 z0 : Fin n → ℝ) : Fin 4 → Factors n 1 :=
  let s := vecDot b y0
  let t := vecDot c z0
  let x1 := fun i => (s*t)*a i
  let y1 := fun i => s⁻¹*b i
  let z1 := fun i => t⁻¹*c i
  ![rankOneState 0 y0 z0, rankOneState x1 y0 z0,
    rankOneState x1 y1 z0, rankOneState x1 y1 z1]

/-- An explicit three-solve rank-one trajectory, with all mathematical block certificates. -/
theorem rankOne_path_certificate {n : ℕ} (a b c y0 z0 : Fin n → ℝ)
    (ha : a ≠ 0) (hyunit : vecSq y0 = 1) (hzunit : vecSq z0 = 1)
    (hs : vecDot b y0 ≠ 0) (ht : vecDot c z0 ≠ 0)
    (hb : b ≠ fun i => vecDot b y0 * y0 i)
    (hc : c ≠ fun i => vecDot c z0 * z0 i) :
    let T := rankOneTensor a b c
    let p := rankOnePath a b c y0 z0
    residual T (p 3) = 0 ∧
      ∀ j : Fin 3, designInjective (oneBlock j) (p j.castSucc) ∧
        uniqueMinimizer T (oneBlock j) (p j.castSucc) (p j.succ) ∧
        residual T (p j.succ) < residual T (p j.castSucc) := by
  let s := vecDot b y0
  let t := vecDot c z0
  let x1 := fun i => (s*t)*a i
  let y1 := fun i => s⁻¹*b i
  let z1 := fun i => t⁻¹*c i
  have hs' : s ≠ 0 := hs
  have ht' : t ≠ 0 := ht
  have hy0 : y0 ≠ 0 := by
    intro h
    have he := (vecSq_eq_zero y0).mpr h
    linarith
  have hz0 : z0 ≠ 0 := by
    intro h
    have he := (vecSq_eq_zero z0).mpr h
    linarith
  have hx1 : x1 ≠ 0 := vec_scale_ne_zero (s*t) a (mul_ne_zero hs ht) ha
  have hb0 : b ≠ 0 := by
    intro h
    apply hs
    simp [h, vecDot]
  have hy1 : y1 ≠ 0 := vec_scale_ne_zero s⁻¹ b (inv_ne_zero hs) hb0
  have hu0 : uniqueMinimizer (rankOneTensor a b c) (oneBlock 0)
      (rankOneState 0 y0 z0) (rankOneState x1 y0 z0) := by
    apply rankOne_unique_x a b c 0 y0 z0 (s*t) hy0 hz0
    rw [hyunit, hzunit]
    simp only [mul_one]
    rfl
  have hu1 : uniqueMinimizer (rankOneTensor a b c) (oneBlock 1)
      (rankOneState x1 y0 z0) (rankOneState x1 y1 z0) := by
    apply rankOne_unique_y a b c x1 y0 z0 s⁻¹ hx1 hz0
    rw [vecSq_scale, vecDot_scale_right, vecDot_self, hzunit]
    change s⁻¹ * ((s*t)^2 * vecSq a * 1) = ((s*t)*vecSq a)*t
    field_simp [hs']
  have hu2 : uniqueMinimizer (rankOneTensor a b c) (oneBlock 2)
      (rankOneState x1 y1 z0) (rankOneState x1 y1 z1) := by
    apply rankOne_unique_z a b c x1 y1 z0 t⁻¹ hx1 hy1
    rw [vecSq_scale, vecSq_scale, vecDot_scale_right, vecDot_scale_right,
      vecDot_self, vecDot_self]
    field_simp [hs', ht']
  have hn0 : rankOneState x1 y0 z0 ≠ rankOneState 0 y0 z0 := by
    intro h
    apply hx1
    funext i
    exact congrArg (fun p : Factors n 1 => p 0 i 0) h
  have hn1 : rankOneState x1 y1 z0 ≠ rankOneState x1 y0 z0 := by
    intro h
    apply hb
    funext i
    have hi := congrArg (fun p : Factors n 1 => p 1 i 0) h
    change s⁻¹*b i = y0 i at hi
    have he := congrArg (fun v => s*v) hi
    simpa only [← mul_assoc, mul_inv_cancel₀ hs', one_mul] using he
  have hn2 : rankOneState x1 y1 z1 ≠ rankOneState x1 y1 z0 := by
    intro h
    apply hc
    funext i
    have hi := congrArg (fun p : Factors n 1 => p 2 i 0) h
    change t⁻¹*c i = z0 i at hi
    have he := congrArg (fun v => t*v) hi
    simpa only [← mul_assoc, mul_inv_cancel₀ ht', one_mul] using he
  have hf : fitted (rankOneState x1 y1 z1) = rankOneTensor a b c := by
    rw [fitted_rankOneState]
    funext i j k
    change ((s*t)*a i)*(s⁻¹*b j)*(t⁻¹*c k) = a i*b j*c k
    field_simp [hs', ht']
  have hz : residual (rankOneTensor a b c) (rankOneState x1 y1 z1) = 0 := by
    unfold residual
    rw [hf]
    simp
  refine ⟨hz, ?_⟩
  intro j
  fin_cases j
  · exact ⟨rankOne_design_x 0 y0 z0 hy0 hz0, hu0,
      strict_of_uniqueMinimizer_of_ne _ _ _ _ hu0 hn0⟩
  · exact ⟨rankOne_design_y x1 y0 z0 hx1 hz0, hu1,
      strict_of_uniqueMinimizer_of_ne _ _ _ _ hu1 hn1⟩
  · exact ⟨rankOne_design_z x1 y1 z0 hx1 hy1, hu2,
      strict_of_uniqueMinimizer_of_ne _ _ _ _ hu2 hn2⟩

end Proof
