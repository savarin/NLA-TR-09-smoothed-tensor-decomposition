/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SignalSpaces

/-!
# Mixed final columns

Section 5's L products combine an f outer product with a nonzero signal-matrix component.
Disjointness gives independence. Subtracting the spanned f part preserves the signal span.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

section Mixed

variable {I J M : Type} [Finite I] [Finite J] [AddCommGroup M] [Module ℝ M]

/-- Triangular mixing of two disjoint independent families preserves independence. -/
theorem mixed_columns_independent (S T : Submodule ℝ M) (hST : Disjoint S T)
    (F : I → M) (G U : J → M) (k : I → ℝ) (eta : J → ℝ)
    (hF : LinearIndependent ℝ F) (hG : LinearIndependent ℝ G)
    (hFS : ∀ i, F i ∈ S) (hUS : ∀ j, U j ∈ S) (hGT : ∀ j, G j ∈ T)
    (hk : ∀ i, k i ≠ 0) (heta : ∀ j, eta j ≠ 0) :
    LinearIndependent ℝ (Sum.elim (fun i => k i • F i) (fun j => U j+eta j • G j)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let : Fintype J := Fintype.ofFinite J
  rw [Fintype.linearIndependent_iff]
  intro w hw idx
  let a := (∑ i, (w (Sum.inl i)*k i) • F i)+(∑ j, w (Sum.inr j) • U j)
  let b := ∑ j, (w (Sum.inr j)*eta j) • G j
  have ha : a ∈ S := S.add_mem
    (S.sum_mem (fun i _ => S.smul_mem _ (hFS i)))
    (S.sum_mem (fun j _ => S.smul_mem _ (hUS j)))
  have hb : b ∈ T := T.sum_mem (fun j _ => T.smul_mem _ (hGT j))
  have hab : a+b = 0 := by
    simpa only [a, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_add,
      smul_smul, Finset.sum_add_distrib, add_assoc] using hw
  have hat : a ∈ T := by
    rw [eq_neg_of_add_eq_zero_left hab]
    exact T.neg_mem hb
  have ha0 : a = 0 := Submodule.disjoint_def.mp hST a ha hat
  have hb0 : b = 0 := by rw [ha0, zero_add] at hab; exact hab
  have hright : ∀ j, w (Sum.inr j) = 0 := by
    intro j
    have hh := (Fintype.linearIndependent_iff.mp hG)
      (fun j => w (Sum.inr j)*eta j) hb0 j
    exact (mul_eq_zero.mp hh).resolve_right (heta j)
  have hleftsum : (∑ i, (w (Sum.inl i)*k i) • F i) = 0 := by
    simpa only [a, hright, zero_smul, Finset.sum_const_zero, add_zero] using ha0
  have hleft : ∀ i, w (Sum.inl i) = 0 := by
    intro i
    have hh := (Fintype.linearIndependent_iff.mp hF)
      (fun i => w (Sum.inl i)*k i) hleftsum i
    exact (mul_eq_zero.mp hh).resolve_right (hk i)
  cases idx with
  | inl i => exact hleft i
  | inr j => exact hright j

omit [Finite I] [Finite J] in
/-- Mixing by vectors in the first span does not change the combined span. -/
theorem mixed_columns_span (F : I → M) (G U : J → M) (k : I → ℝ) (eta : J → ℝ)
    (hU : ∀ j, U j ∈ Submodule.span ℝ (Set.range F))
    (hk : ∀ i, k i ≠ 0) (heta : ∀ j, eta j ≠ 0) :
    Submodule.span ℝ
      (Set.range (Sum.elim (fun i => k i • F i) (fun j => U j+eta j • G j))) =
      Submodule.span ℝ (Set.range F) ⊔ Submodule.span ℝ (Set.range G) := by
  classical
  let W := Sum.elim (fun i => k i • F i) (fun j => U j+eta j • G j)
  let P := Submodule.span ℝ (Set.range W)
  have hleft : Submodule.span ℝ (Set.range F) ≤ P := by
    apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    have he : F i = (k i)⁻¹ • W (Sum.inl i) := by
      simp only [W, Sum.elim_inl, smul_smul, inv_mul_cancel₀ (hk i), one_smul]
    rw [he]
    exact P.smul_mem _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
  have hright : Submodule.span ℝ (Set.range G) ≤ P := by
    apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    have he : G j = (eta j)⁻¹ • (W (Sum.inr j)-U j) := by
      simp only [W, Sum.elim_inr, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ (heta j), one_smul]
    rw [he]
    exact P.smul_mem _ (P.sub_mem (Submodule.subset_span ⟨Sum.inr j, rfl⟩) (hleft (hU j)))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨idx, rfl⟩
    cases idx with
    | inl i =>
        exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
    | inr j =>
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hU j))
          (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)))
  · exact sup_le hleft hright

end Mixed

/-- The sampled spectral vectors are linearly independent in the usual module sense. -/
theorem spectralVectors_linearIndependent {n r : ℕ} (hr : 1 ≤ r) (A : Fin n → Fin r → ℝ)
    (hA : Function.Injective (designImage A)) (p lambda : Fin r → ℝ)
    (hp : ∀ i, p i ≠ 0) (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (nodes : Fin r → ℝ) (hnodes : Function.Injective nodes) :
    LinearIndependent ℝ (fun j => spectralVector A p lambda (nodes j)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw j
  have hz : (fun i => ∑ k, w k*spectralVector A p lambda (nodes k) i) = 0 := by
    funext i
    have hi := congrFun hw i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hi
  exact congrFun (spectralVector_relation_zero hr A hA p lambda hp hinj hnz nodes hnodes w hz) j

/-- The sampled spectral matrices are linearly independent in the usual module sense. -/
theorem spectralMatrices_linearIndependent {n r : ℕ} (hr : 1 ≤ r) (A B : Fin n → Fin r → ℝ)
    (hA : Function.Injective (designImage A)) (hB : Function.Injective (designImage B))
    (p q lambda : Fin r → ℝ) (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hinj : Function.Injective lambda) (hnz : ∀ i, lambda i ≠ 0)
    (nodes : Fin (2 * r - 1) → ℝ) (hnodes : Function.Injective nodes) :
    LinearIndependent ℝ (fun j => spectralMatrix A B p q lambda (nodes j)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw j
  have hz : (fun i k => ∑ l, w l*spectralMatrix A B p q lambda (nodes l) i k) = 0 := by
    funext i k
    have hi := congrFun (congrFun hw i) k
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hi
  exact congrFun (spectralMatrix_relation_zero hr A B hA hB p q lambda hp hq hinj hnz
    nodes hnodes w hz) j

end Proof
