/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.InputSignalSpaces
public import Proof.PreparationPreservation

/-!
# The full preparation establishes the non-H stored signal-space invariant
-/

@[expose] public section

noncomputable section

namespace Proof

theorem principalSupport_firstYState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (A B P R Q : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (c : Fin r → ℝ)
    (hP : ∀ a, (fun i => P i a) ∈ LinearMap.range (designLinearMap A))
    (hR : ∀ a, (fun i => R i a) ∈ LinearMap.range (designLinearMap A))
    (hv : v ∈ LinearMap.range (designLinearMap A))
    (hQ : ∀ a, (fun i => Q i a) ∈ LinearMap.range (designLinearMap B)) :
    PrincipalSupport hr A B (initialExtra s)
      (firstYState hr s P R v Q (factorAdjust Q (initialExtra s) c)) := by
  let S := LinearMap.range (designLinearMap A)
  let E := LinearMap.range (designLinearMap (augmentFrame B (initialExtra s)))
  have hf : initialExtra s ∈ E := extra_mem_augment B (initialExtra s)
  constructor
  · intro l _
    obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
    simp only [firstYState, show (0 : Fin 3) ≠ 1 by decide, ite_false, firstXState,
      ite_true, Equiv.symm_apply_apply]
    rcases a with a | a
    · exact hP a
    · rcases a with a | a
      · exact hR a
      · rcases a with a | a
        · exact hv
        · exact S.zero_mem
  · intro l hl
    obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
    simp only [firstYState, ite_true, Equiv.symm_apply_apply]
    rcases a with a | a
    · exact signal_mem_augment B (initialExtra s) _ (hQ a)
    · rcases a with a | a
      · have he : (fun i => factorAdjust Q (initialExtra s) c i a) =
            (fun i => Q i a) - c a • initialExtra s := by
          funext i
          simp only [factorAdjust, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        change (fun i => factorAdjust Q (initialExtra s) c i a) ∈ E
        rw [he]
        exact E.sub_mem (signal_mem_augment B (initialExtra s) _ (hQ a)) (E.smul_mem _ hf)
      · rcases a with a | a
        · have he : (fun i : Fin n => initial r s 1 i
              (slotGroupEquiv r hr (.inr (.inr (.inl a))))) = initialExtra s := by
            funext i
            exact initial_V_second hr s i
          change (fun i => initial r s 1 i _) ∈ E
          rw [he]
          exact hf
        · rcases a with a | a
          · exfalso
            change 2 * r + 1 + a.val < 2 * r + 1 ∨
              8 * r + 1 ≤ 2 * r + 1 + a.val at hl
            have ha := a.isLt
            omega
          · have he : (fun i : Fin n => initial r s 1 i
                (slotGroupEquiv r hr (.inr (.inr (.inr (.inr a)))))) = initialExtra s := by
              funext i
              exact initial_L_second hr s i a
            change (fun i => initial r s 1 i _) ∈ E
            rw [he]
            exact hf
  · intro a
    simpa only [gFactor, firstYState, ite_true, Equiv.symm_apply_apply, firstYGroups] using hQ a

theorem preparedAll_principalSupport {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (w : Draw n r) (h : OpeningCertificate hr s (inputTensor w)) :
    PrincipalSupport hr (fun i a => w (0, i, a)) (fun j a => w (1, j, a)) (initialExtra s)
      (preparedAll hr s (inputTensor w) h) := by
  let A := fun i a => w (0, i, a)
  let B := fun j a => w (1, j, a)
  have hP : ∀ a, (fun i => openingP s (inputTensor w) i a) ∈
      LinearMap.range (designLinearMap A) :=
    frameFit_columns_mem _ _ _ (input_contraction_column_mem w (initialG s))
  have hR := openingR_columns_mem hr s w
  have hv : openingV s (inputTensor w) ∈ LinearMap.range (designLinearMap A) :=
    firstXTargetV_mem _ _ _ (input_contraction_column_mem w (initialU s))
  have hQ := h.Q_columns_mem hr s w
  have ho : PrincipalSupport hr A B (initialExtra s) (openingSecondState hr s (inputTensor w) h)
      := principalSupport_firstYState hr s A B _ _ h.Q _ h.c hP hR hv hQ
  constructor
  · intro l hl
    have he : (fun i => preparedAll hr s (inputTensor w) h 0 i l) =
        (fun i => openingSecondState hr s (inputTensor w) h 0 i l) := by
      funext i
      exact preparedAll_outside hr s (inputTensor w) h 0 i l hl
    rw [he]
    exact ho.x l hl
  · intro l hl
    have he : (fun i => preparedAll hr s (inputTensor w) h 1 i l) =
        (fun i => openingSecondState hr s (inputTensor w) h 1 i l) := by
      funext i
      exact preparedAll_outside hr s (inputTensor w) h 1 i l hl
    rw [he]
    exact ho.y l hl
  · intro a
    have he : (fun i => gFactor hr (preparedAll hr s (inputTensor w) h) 1 i a) =
        (fun i => h.Q i a) := by
      funext i
      exact (preparedAll_principal hr s (inputTensor w) h i a).2
    rw [he]
    exact hQ a

end Proof
