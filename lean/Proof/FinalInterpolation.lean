/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SpectralMatrices

/-!
# Exactness of the computed final block

If the selected fixed first/second products span every current residual slice, a third-mode
increment fits the entire residual. The verified computed minimizer therefore returns zero loss.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def selectedZColumn {n k : ℕ} (columns : Finset (Fin k)) (p : Factors n k) (l : Fin k) :
    PlaneMatrix n := fun i j => if l ∈ columns then p 0 i l*p 1 j l else 0

/-- Spanning the actual full residual slices makes zero loss attainable in the final Z block. -/
theorem zBlock_zero_attainable {n k : ℕ} (T : Tensor n) (p : Factors n k)
    (columns : Finset (Fin k))
    (hspan : ∀ t, (fun i j => T i j t - fitted p i j t) ∈
      Submodule.span ℝ (Set.range (selectedZColumn columns p))) :
    ∃ q, admissible (⟨2, columns⟩ : Block k) p q ∧ residual T q = 0 := by
  classical
  have hc : ∀ t, ∃ c : Fin k → ℝ,
      (∑ l, c l • selectedZColumn columns p l) = (fun i j => T i j t - fitted p i j t) := by
    intro t
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan t)
  choose c hc using hc
  let delta := fun t l => if l ∈ columns then c t l else 0
  let b : Block k := ⟨2, columns⟩
  let q := incrementFactors b p delta
  have had : admissible b p q := incrementFactors_admissible b p delta (by
    intro t l hl
    change l ∉ columns at hl
    simp only [delta, ite_eq_right hl])
  have hfit : fitted q = T := by
    funext i j t
    rw [fitted_incrementFactors]
    have hh := congrFun (congrFun (hc t) i) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, selectedZColumn] at hh
    have himage : blockImage b p delta i j t = T i j t - fitted p i j t := by
      change (∑ l, p 0 i l*p 1 j l*delta t l) = _
      rw [← hh]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l ∈ columns
      · simp only [delta, ite_eq_left hl]
        ring
      · simp only [delta, ite_eq_right hl, mul_zero]
    rw [himage]
    ring
  refine ⟨q, had, ?_⟩
  unfold residual
  rw [hfit]
  simp

/-- The actual counted final update is exact and uniquely minimizing under design injectivity. -/
theorem final_z_computed_exact {n k : ℕ} (T : Tensor n) (p : Factors n k)
    (columns : Finset (Fin k)) (hd : designInjective (⟨2, columns⟩ : Block k) p)
    (hspan : ∀ t, (fun i j => T i j t - fitted p i j t) ∈
      Submodule.span ℝ (Set.range (selectedZColumn columns p))) :
    ∃ q, (∀ cost, ((blockUpdate T (⟨2, columns⟩ : Block k) p).run cost).1 = some q) ∧
      uniqueMinimizer T (⟨2, columns⟩ : Block k) p q ∧ residual T q = 0 := by
  obtain ⟨v, hv, hz⟩ := zBlock_zero_attainable T p columns hspan
  obtain ⟨q, hq, hmin⟩ := blockUpdate_unique T (⟨2, columns⟩ : Block k) p hd
  have hle := hmin.1.2 v hv
  rw [hz] at hle
  exact ⟨q, hq, hmin, le_antisymm hle (residual_nonneg T q)⟩

/-- Independence of the selected fixed products is exactly the final block's design injectivity. -/
theorem zBlock_designInjective {n k : ℕ} (p : Factors n k) (columns : Finset (Fin k))
    (hker : ∀ c : Fin k → ℝ, (∀ l, l ∉ columns → c l = 0) →
      (∑ l, c l • selectedZColumn columns p l) = 0 → c = 0) :
    designInjective (⟨2, columns⟩ : Block k) p := by
  classical
  let b : Block k := ⟨2, columns⟩
  intro q hq hf
  let delta := fun t l => q 2 t l-p 2 t l
  have hd : ∀ t l, l ∉ columns → delta t l = 0 := by
    intro t l hl
    exact admissible_increment_zero b p q hq t l hl
  have hqrep : incrementFactors b p delta = q := incrementFactors_of_admissible b p q hq
  have hz : ∀ t, (∑ l, delta t l • selectedZColumn columns p l) = 0 := by
    intro t
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, selectedZColumn, Pi.zero_apply]
    have hu := fitted_incrementFactors b p delta i j t
    rw [hqrep] at hu
    have he := congrFun (congrFun (congrFun hf i) j) t
    have him : blockImage b p delta i j t = 0 := by linarith
    have him' : (∑ l, p 0 i l*p 1 j l*delta t l) = 0 := by
      simpa [blockImage, b] using him
    rw [← him']
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l ∈ columns
    · simp only [ite_eq_left hl]
      ring
    · rw [ite_eq_right hl, hd t l hl]
      ring
  have hdelta : ∀ t, delta t = 0 := fun t => hker (delta t) (hd t) (hz t)
  funext m i l
  by_cases hm : m = 2
  · subst m
    exact sub_eq_zero.mp (congrFun (hdelta i) l)
  · exact hq m i l (Or.inl hm)

/-- Positive pre-final loss gives a strict, exact computed final step. -/
theorem final_z_strict_exact {n k : ℕ} (T : Tensor n) (p : Factors n k)
    (columns : Finset (Fin k)) (hd : designInjective (⟨2, columns⟩ : Block k) p)
    (hspan : ∀ t, (fun i j => T i j t - fitted p i j t) ∈
      Submodule.span ℝ (Set.range (selectedZColumn columns p))) (hp : 0 < residual T p) :
    ∃ q, (∀ cost, ((blockUpdate T (⟨2, columns⟩ : Block k) p).run cost).1 = some q) ∧
      uniqueMinimizer T (⟨2, columns⟩ : Block k) p q ∧ residual T q = 0 ∧
      residual T q < residual T p := by
  obtain ⟨q, hq, hmin, hz⟩ := final_z_computed_exact T p columns hd hspan
  refine ⟨q, hq, hmin, hz, ?_⟩
  rw [hz]
  exact hp

/-- Usual linear independence of selected products implies the frozen final-design predicate. -/
theorem zBlock_design_of_linearIndependent {n k : ℕ} (p : Factors n k)
    (columns : Finset (Fin k))
    (hLI : LinearIndependent ℝ (fun l : {l : Fin k // l ∈ columns} =>
      selectedZColumn columns p l.val)) : designInjective (⟨2, columns⟩ : Block k) p := by
  classical
  apply zBlock_designInjective p columns
  intro c hc hz
  have hsum : (∑ l : {l : Fin k // l ∈ columns},
      c l.val • selectedZColumn columns p l.val) = 0 := by
    rw [← Finset.sum_subtype columns (fun _ => Iff.rfl)
      (fun l : Fin k => c l • selectedZColumn columns p l)]
    have he : (∑ l ∈ columns, c l • selectedZColumn columns p l) =
        ∑ l : Fin k, c l • selectedZColumn columns p l := by
      apply Finset.sum_subset (Finset.subset_univ columns)
      intro l _ hl
      rw [hc l hl, zero_smul]
    exact he.trans hz
  have hcoeff := Fintype.linearIndependent_iff.mp hLI
    (fun l : {l : Fin k // l ∈ columns} => c l.val) hsum
  funext l
  by_cases hl : l ∈ columns
  · exact hcoeff ⟨l, hl⟩
  · exact hc l hl

end Proof
