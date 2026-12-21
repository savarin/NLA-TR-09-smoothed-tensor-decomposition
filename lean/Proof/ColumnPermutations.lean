/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationExtras

/-!
# Relabeling selected columns without changing the full tensor

A column permutation transports admissible sets, design injectivity and unique minimizers.
The counted updater is then certified from its unique-minimizer specification.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def permuteFactors {n k : ℕ} (e : Equiv.Perm (Fin k)) (p : Factors n k) : Factors n k :=
  fun m i l => p m i (e l)

def permuteBlock {k : ℕ} (e : Equiv.Perm (Fin k)) (b : Block k) : Block k :=
  ⟨b.mode, b.columns.preimage e e.injective.injOn⟩

theorem permuteFactors_inverse {n k : ℕ} (e : Equiv.Perm (Fin k)) (p : Factors n k) :
    permuteFactors e.symm (permuteFactors e p) = p := by
  funext m i l
  simp only [permuteFactors, Equiv.apply_symm_apply]

theorem permuteFactors_apply_inverse {n k : ℕ} (e : Equiv.Perm (Fin k)) (p : Factors n k) :
    permuteFactors e (permuteFactors e.symm p) = p := by
  funext m i l
  simp only [permuteFactors, Equiv.symm_apply_apply]

theorem fitted_permute {n k : ℕ} (e : Equiv.Perm (Fin k)) (p : Factors n k) :
    fitted (permuteFactors e p) = fitted p := by
  funext i j t
  exact Equiv.sum_comp e (fun l => p 0 i l * p 1 j l * p 2 t l)

theorem residual_permute {n k : ℕ} (e : Equiv.Perm (Fin k)) (T : Tensor n)
    (p : Factors n k) : residual T (permuteFactors e p) = residual T p := by
  unfold residual
  rw [fitted_permute]

theorem admissible_permute {n k : ℕ} (e : Equiv.Perm (Fin k)) (b : Block k)
    (p q : Factors n k) (hq : admissible b p q) :
    admissible (permuteBlock e b) (permuteFactors e p) (permuteFactors e q) := by
  intro m i l hl
  apply hq
  rcases hl with hm | hc
  · exact Or.inl hm
  · exact Or.inr (by simpa only [permuteBlock, Finset.mem_preimage] using hc)

theorem admissible_unpermute {n k : ℕ} (e : Equiv.Perm (Fin k)) (b : Block k)
    (p q : Factors n k) (hq : admissible (permuteBlock e b) (permuteFactors e p) q) :
    admissible b p (permuteFactors e.symm q) := by
  intro m i l hl
  have hh := hq m i (e.symm l) (by
    rcases hl with hm | hc
    · exact Or.inl hm
    · exact Or.inr (by simpa only [permuteBlock, Finset.mem_preimage,
        Equiv.apply_symm_apply] using hc))
  simpa only [permuteFactors, Equiv.apply_symm_apply] using hh

theorem designInjective_permute {n k : ℕ} (e : Equiv.Perm (Fin k)) (b : Block k)
    (p : Factors n k) (hd : designInjective b p) :
    designInjective (permuteBlock e b) (permuteFactors e p) := by
  intro q hq hf
  have ha := admissible_unpermute e b p q hq
  have hfit : fitted (permuteFactors e.symm q) = fitted p := by
    rw [fitted_permute, ← fitted_permute e p]
    exact hf
  have he := hd _ ha hfit
  have hh := congrArg (permuteFactors e) he
  simpa only [permuteFactors_apply_inverse] using hh

theorem uniqueMinimizer_permute {n k : ℕ} (e : Equiv.Perm (Fin k)) (T : Tensor n)
    (b : Block k) (p q : Factors n k) (hu : uniqueMinimizer T b p q) :
    uniqueMinimizer T (permuteBlock e b) (permuteFactors e p) (permuteFactors e q) := by
  have hadm := admissible_permute e b p q hu.1.1
  have hmin : ∀ v, admissible (permuteBlock e b) (permuteFactors e p) v →
      residual T (permuteFactors e q) ≤ residual T v := by
    intro v hv
    have hh := hu.1.2 (permuteFactors e.symm v) (admissible_unpermute e b p v hv)
    simpa only [residual_permute] using hh
  refine ⟨⟨hadm, hmin⟩, ?_⟩
  intro v hv
  have hm : minimizes T b p (permuteFactors e.symm v) := by
    refine ⟨admissible_unpermute e b p v hv.1, ?_⟩
    intro z hz
    have hh := hv.2 (permuteFactors e z) (admissible_permute e b p z hz)
    simpa only [residual_permute] using hh
  have he := hu.2 _ hm
  have hh := congrArg (permuteFactors e) he
  simpa only [permuteFactors_apply_inverse] using hh

theorem ActualStep.permute {n k : ℕ} (e : Equiv.Perm (Fin k)) (T : Tensor n)
    (b : Block k) (p q : Factors n k) (h : ActualStep T b p q) :
    ActualStep T (permuteBlock e b) (permuteFactors e p) (permuteFactors e q) := by
  have hd := designInjective_permute e b p h.design
  have hu := uniqueMinimizer_permute e T b p q h.unique
  refine ⟨hd, hu, ?_, ?_⟩
  · intro cost
    exact blockUpdate_of_uniqueMinimizer T _ _ _ hd hu cost
  · simpa only [residual_permute] using h.strict

end Proof
