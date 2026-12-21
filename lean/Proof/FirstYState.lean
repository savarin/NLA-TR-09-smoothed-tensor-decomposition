/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstXRecovery
public import Proof.FirstYSolve

/-!
# All competitors in the first actual Y block

Section 2's second solve freezes the entire first-X state except the selected G/U second factors.
Every admissible competitor is represented, and its full fitted tensor has the stated two slices.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def firstYGroups {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (Y U : Fin n → Fin r → ℝ) (i : Fin n) : SlotGroup r → ℝ
  | .inl a => Y i a
  | .inr (.inl a) => U i a
  | a => initial r s 1 i (slotGroupEquiv r hr a)

def firstYState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (P R : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (Y U : Fin n → Fin r → ℝ) : Factors n (width r) :=
  fun m i l => if m = 1 then firstYGroups hr s Y U i ((slotGroupEquiv r hr).symm l)
    else firstXState hr s P R v m i l

/-- Only G/U second factors vary in the second actual block. -/
theorem firstYState_admissible {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (P R Y U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    admissible (firstYBlock r) (firstXState hr s P R v) (firstYState hr s P R v Y U) := by
  intro m i l ho
  change m ≠ 1 ∨ l ∉ (firstYBlock r).columns at ho
  by_cases hm : m = 1
  · subst m
    have hnot := ho.resolve_left (by simp)
    obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
    rcases a with a | a
    · exfalso
      apply hnot
      apply (firstYBlock_mem r _).mpr
      change a.val < 2 * r
      have ha := a.isLt
      omega
    · rcases a with a | a
      · exfalso
        apply hnot
        apply (firstYBlock_mem r _).mpr
        change r + a.val < 2 * r
        have ha := a.isLt
        omega
      · simp only [firstYState, ite_true, Equiv.symm_apply_apply, firstYGroups,
          firstXState, show (1 : Fin 3) ≠ 0 by decide, ite_false]
  · simp only [firstYState, ite_eq_right hm]

/-- The two selected Y matrices reconstruct every admissible full-width competitor. -/
theorem firstYState_reconstruct {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (P R : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (q : Factors n (width r))
    (hq : admissible (firstYBlock r) (firstXState hr s P R v) q) :
    q = firstYState hr s P R v
      (fun i a => q 1 i (slotGroupEquiv r hr (.inl a)))
      (fun i a => q 1 i (slotGroupEquiv r hr (.inr (.inl a)))) := by
  funext m i l
  by_cases hm : m = 1
  · subst m
    obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
    simp only [firstYState, ite_true, Equiv.symm_apply_apply]
    rcases a with a | a
    · rfl
    · rcases a with a | a
      · rfl
      · have hnot : slotGroupEquiv r hr (.inr (.inr a)) ∉ (firstYBlock r).columns := by
          intro hc
          have hv := (firstYBlock_mem r _).mp hc
          rcases a with a | a
          · change 2 * r < 2 * r at hv
            omega
          · rcases a with a | a
            · change 2 * r + 1 + a.val < 2 * r at hv
              omega
            · change 8 * r + 1 + a.val < 2 * r at hv
              omega
        have he := hq 1 i _ (Or.inr hnot)
        simp only [firstXState, show (1 : Fin 3) ≠ 0 by decide, ite_false] at he
        rcases a with a | a <;> exact he
  · simpa only [firstYState, ite_eq_right hm] using hq m i l (Or.inl hm)

/-- Keeping the original frame gives exactly the preceding first-X state. -/
theorem firstYState_initial {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (P R : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    firstYState hr s P R v (initialFrame s) (initialFrame s) = firstXState hr s P R v := by
  funext m i l
  by_cases hm : m = 1
  · subst m
    obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
    simp only [firstYState, ite_true, Equiv.symm_apply_apply, firstXState,
      show (1 : Fin 3) ≠ 0 by decide, ite_false]
    rcases a with a | a
    · exact (initial_G_second hr s i a).symm
    · rcases a with a | a
      · exact (initial_U_second hr s i a).symm
      · rcases a with a | a <;> rfl
  · simp only [firstYState, ite_eq_right hm]

/-- Every slot contributes to the two-slice formula for the second actual update. -/
theorem fitted_firstYState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (P R Y U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    fitted (firstYState hr s P R v Y U) =
      (fun i j t => factorProduct P Y i j * initialG s t +
        firstYUSlice P R Y U v (initialExtra s) (firstIndex r hr) i j * initialU s t) := by
  funext i j t
  unfold fitted
  rw [sum_slot_groups r hr]
  simp only [firstYState, firstXState, show (0 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ite_true, ite_false, Equiv.symm_apply_apply,
    firstXGroups, firstYGroups, initial_G_third hr s, initial_U_third hr s,
    initial_V_third hr s, initial_V_second hr s, zero_mul, Finset.sum_const_zero, add_zero]
  have he : ∀ a : Fin r, a.val = 0 ↔ a = firstIndex r hr := by
    intro a
    change a.val = (firstIndex r hr).val ↔ a = firstIndex r hr
    exact (Fin.ext_iff).symm
  simp_rw [he]
  simp only [initialG, initialU, initialExtra, firstYUSlice, factorProduct, mul_add,
    mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.sum_mul]
  ring

/-- The full second-block objective differs from its matrix objective by a fixed remainder. -/
theorem residual_firstYState {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (P R Y U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    residual T (firstYState hr s P R v Y U) =
      tensorSq (twoSliceRemainder T (initialG s) (initialU s)) +
        firstYLoss (tensorContraction T (initialG s)) (tensorContraction T (initialU s))
          P R Y U v (initialExtra s) (firstIndex r hr) := by
  change tensorSq (fun i j t => T i j t - fitted (firstYState hr s P R v Y U) i j t) = _
  rw [fitted_firstYState]
  have he : (fun i j t => T i j t -
      (factorProduct P Y i j * initialG s t +
        firstYUSlice P R Y U v (initialExtra s) (firstIndex r hr) i j * initialU s t)) =
      (fun i j t => T i j t - factorProduct P Y i j * initialG s t -
        firstYUSlice P R Y U v (initialExtra s) (firstIndex r hr) i j * initialU s t) := by
    funext i j t
    ring
  rw [he, tensor_two_slice_loss _ _ _ _ _ (initialG_unit (by omega) s)
    (initialU_unit (by omega) s) (initialG_U_orthogonal (by omega) s)]
  unfold firstYLoss matrixSq vecSq frobSq
  ring

end Proof
