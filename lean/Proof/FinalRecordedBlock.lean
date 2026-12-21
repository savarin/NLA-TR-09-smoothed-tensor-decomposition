/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RecordedColumns

/-!
# The actual final block from the recorded products

Section 5's independence and spanning statements imply exactness, uniqueness and strict
improvement of the actual counted final block, with every frozen factor slot retained.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

/-- Relabeling the recorded matrix family as selected columns preserves its independence. -/
theorem selected_columns_of_recorded {n k : ℕ} {I : Type} (p : Factors n k)
    (columns : Finset (Fin k)) (sigma : I ≃ {l : Fin k // l ∈ columns})
    (family : I → PlaneMatrix n) (hfamily : ∀ i, selectedZColumn columns p (sigma i).val = family i)
    (hLI : LinearIndependent ℝ family) :
    LinearIndependent ℝ
      (fun l : {l : Fin k // l ∈ columns} => selectedZColumn columns p l.val) := by
  have he : (fun l : {l : Fin k // l ∈ columns} => selectedZColumn columns p l.val) =
      family ∘ sigma.symm := by
    funext l
    rw [Function.comp_apply, ← hfamily (sigma.symm l), sigma.apply_symm_apply]
  rw [he]
  exact hLI.comp sigma.symm sigma.symm.injective

/-- Every recorded-product span is contained in the actual selected-column span. -/
theorem recorded_span_le_selected {n k : ℕ} {I : Type} (p : Factors n k)
    (columns : Finset (Fin k)) (sigma : I → {l : Fin k // l ∈ columns})
    (family : I → PlaneMatrix n)
    (hfamily : ∀ i, selectedZColumn columns p (sigma i).val = family i) :
    Submodule.span ℝ (Set.range family) ≤
      Submodule.span ℝ (Set.range (selectedZColumn columns p)) := by
  apply Submodule.span_le.mpr
  rintro M ⟨i, rfl⟩
  rw [← hfamily i]
  exact Submodule.subset_span ⟨(sigma i).val, rfl⟩

/-- The full source conditions for the recorded products certify the actual exact final update. -/
theorem final_recorded_block_exact {n r k : ℕ} (hr : 1 ≤ r) (T : Tensor n) (state : Factors n k)
    (columns : Finset (Fin k))
    (A B : Matrix (Fin n) (Fin r) ℝ)
    (hA : Function.Injective (designImage A)) (hB : Function.Injective (designImage B))
    (p q lambda : Fin r → ℝ) (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (f : Fin n → ℝ) (hf : f ∉ Set.range (designImage B))
    (first : Fin r → ℝ) (hfirst : Function.Injective first)
    (later : Fin (2 * r - 1) → ℝ) (hlater : Function.Injective later)
    (c : Fin r → ℝ) (mu eta : Fin (2 * r - 1) → ℝ)
    (hc : ∀ i, c i ≠ 0) (heta : ∀ i, eta i ≠ 0)
    (sigma : (Fin r ⊕ Fin (2 * r - 1)) ≃ {l : Fin k // l ∈ columns})
    (hproducts : ∀ i, selectedZColumn columns state (sigma i).val =
      recordedProducts A B p q lambda f first later c mu eta i)
    (hresidual : ∀ t, ∃ d : Fin r → ℝ,
      (fun i j => T i j t - fitted state i j t) = signalSlice A B d)
    (hpositive : 0 < residual T state) :
    ∃ next, (∀ cost, ((blockUpdate T (⟨2, columns⟩ : Block k) state).run cost).1 = some next) ∧
      uniqueMinimizer T (⟨2, columns⟩ : Block k) state next ∧ residual T next = 0 ∧
      residual T next < residual T state := by
  have hLI := recordedProducts_independent hr A B hA hB p q lambda hp hq hinj hnz
    f hf first hfirst later hlater c mu eta hc heta
  have hselected := selected_columns_of_recorded state columns sigma _ hproducts hLI
  have hd := zBlock_design_of_linearIndependent state columns hselected
  have hle := recorded_span_le_selected state columns sigma _ hproducts
  have hspan : ∀ t, (fun i j => T i j t - fitted state i j t) ∈
      Submodule.span ℝ (Set.range (selectedZColumn columns state)) := by
    intro t
    obtain ⟨d, hd⟩ := hresidual t
    rw [hd]
    exact hle (recordedProducts_span_signal hr A B p q lambda hp hq hinj hnz
      f first hfirst later hlater c mu eta hc heta d)
  exact final_z_strict_exact T state columns hd hspan hpositive

end Proof
