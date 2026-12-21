/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RankOneBlocks

/-!
# The three rank-one minimizers

Completion of the full objective gives global uniqueness over every admissible free vector.
The scalar coefficient equations avoid prescribing any extra operations to the algorithm.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem rankOne_unique_x {n : ℕ} (a b c x y z : Fin n → ℝ) (s : ℝ)
    (hy : y ≠ 0) (hz : z ≠ 0)
    (hs : s * (vecSq y * vecSq z) = vecDot b y * vecDot c z) :
    uniqueMinimizer (rankOneTensor a b c) (oneBlock 0)
      (rankOneState x y z) (rankOneState (fun i => s * a i) y z) := by
  have hypos := vecSq_pos y hy
  have hzpos := vecSq_pos z hz
  have hp := mul_pos hypos hzpos
  have he : vecDot b y * vecDot c z / (vecSq y * vecSq z) = s :=
    (div_eq_iff (ne_of_gt hp)).mpr hs.symm
  have hc : ∀ v : Fin n → ℝ,
      residual (rankOneTensor a b c) (rankOneState v y z) =
        residual (rankOneTensor a b c) (rankOneState (fun i => s*a i) y z) +
          (vecSq y*vecSq z)*vecSq (fun i => v i-s*a i) := by
    intro v
    simpa only [he] using rankOne_complete_x a b c v y z (ne_of_gt hypos) (ne_of_gt hzpos)
  have had := rankOne_admissible_x x (fun i => s*a i) y z
  refine ⟨⟨had, ?_⟩, ?_⟩
  · intro q hq
    have hr := rankOne_competitor_x x y z q hq
    have hh := hc (fun i => q 0 i 0)
    rw [hr] at hh
    have hn := mul_nonneg hp.le (vecSq_nonneg (fun i => q 0 i 0-s*a i))
    linarith
  · intro q hq
    have hr := rankOne_competitor_x x y z q hq.1
    have hh := hc (fun i => q 0 i 0)
    rw [hr] at hh
    have hle := hq.2 (rankOneState (fun i => s*a i) y z) had
    have hzero : (vecSq y*vecSq z)*vecSq (fun i => q 0 i 0-s*a i) = 0 := by
      have hn := mul_nonneg hp.le (vecSq_nonneg (fun i => q 0 i 0-s*a i))
      linarith
    have hv := (weighted_vecSq_sub_eq_zero _ hp (fun i => q 0 i 0) (fun i => s*a i)).mp hzero
    rw [hv] at hr
    exact hr.symm

theorem rankOne_unique_y {n : ℕ} (a b c x y z : Fin n → ℝ) (s : ℝ)
    (hx : x ≠ 0) (hz : z ≠ 0)
    (hs : s * (vecSq x * vecSq z) = vecDot a x * vecDot c z) :
    uniqueMinimizer (rankOneTensor a b c) (oneBlock 1)
      (rankOneState x y z) (rankOneState x (fun i => s*b i) z) := by
  have hp1 := vecSq_pos x hx
  have hp2 := vecSq_pos z hz
  have hp := mul_pos hp1 hp2
  have he : vecDot a x * vecDot c z / (vecSq x * vecSq z) = s :=
    (div_eq_iff (ne_of_gt hp)).mpr hs.symm
  have hc : ∀ v : Fin n → ℝ,
      residual (rankOneTensor a b c) (rankOneState x v z) =
        residual (rankOneTensor a b c) (rankOneState x (fun i => s*b i) z) +
          (vecSq x*vecSq z)*vecSq (fun i => v i-s*b i) := by
    intro v
    simpa only [he] using rankOne_complete_y a b c x v z (ne_of_gt hp1) (ne_of_gt hp2)
  have had := rankOne_admissible_y x y (fun i => s*b i) z
  refine ⟨⟨had, ?_⟩, ?_⟩
  · intro q hq
    have hr := rankOne_competitor_y x y z q hq
    have hh := hc (fun i => q 1 i 0)
    rw [hr] at hh
    have hn := mul_nonneg hp.le (vecSq_nonneg (fun i => q 1 i 0-s*b i))
    linarith
  · intro q hq
    have hr := rankOne_competitor_y x y z q hq.1
    have hh := hc (fun i => q 1 i 0)
    rw [hr] at hh
    have hle := hq.2 (rankOneState x (fun i => s*b i) z) had
    have hzero : (vecSq x*vecSq z)*vecSq (fun i => q 1 i 0-s*b i) = 0 := by
      have hn := mul_nonneg hp.le (vecSq_nonneg (fun i => q 1 i 0-s*b i))
      linarith
    have hv := (weighted_vecSq_sub_eq_zero _ hp (fun i => q 1 i 0)
      (fun i => s*b i)).mp hzero
    rw [hv] at hr
    exact hr.symm

theorem rankOne_unique_z {n : ℕ} (a b c x y z : Fin n → ℝ) (s : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : s * (vecSq x * vecSq y) = vecDot a x * vecDot b y) :
    uniqueMinimizer (rankOneTensor a b c) (oneBlock 2)
      (rankOneState x y z) (rankOneState x y (fun i => s*c i)) := by
  have hp1 := vecSq_pos x hx
  have hp2 := vecSq_pos y hy
  have hp := mul_pos hp1 hp2
  have he : vecDot a x * vecDot b y / (vecSq x * vecSq y) = s :=
    (div_eq_iff (ne_of_gt hp)).mpr hs.symm
  have hc : ∀ v : Fin n → ℝ,
      residual (rankOneTensor a b c) (rankOneState x y v) =
        residual (rankOneTensor a b c) (rankOneState x y (fun i => s*c i)) +
          (vecSq x*vecSq y)*vecSq (fun i => v i-s*c i) := by
    intro v
    simpa only [he] using rankOne_complete_z a b c x y v (ne_of_gt hp1) (ne_of_gt hp2)
  have had := rankOne_admissible_z x y z (fun i => s*c i)
  refine ⟨⟨had, ?_⟩, ?_⟩
  · intro q hq
    have hr := rankOne_competitor_z x y z q hq
    have hh := hc (fun i => q 2 i 0)
    rw [hr] at hh
    have hn := mul_nonneg hp.le (vecSq_nonneg (fun i => q 2 i 0-s*c i))
    linarith
  · intro q hq
    have hr := rankOne_competitor_z x y z q hq.1
    have hh := hc (fun i => q 2 i 0)
    rw [hr] at hh
    have hle := hq.2 (rankOneState x y (fun i => s*c i)) had
    have hzero : (vecSq x*vecSq y)*vecSq (fun i => q 2 i 0-s*c i) = 0 := by
      have hn := mul_nonneg hp.le (vecSq_nonneg (fun i => q 2 i 0-s*c i))
      linarith
    have hv := (weighted_vecSq_sub_eq_zero _ hp (fun i => q 2 i 0)
      (fun i => s*c i)).mp hzero
    rw [hv] at hr
    exact hr.symm

end Proof
