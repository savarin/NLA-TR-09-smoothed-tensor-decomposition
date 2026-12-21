/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ProductFactorSpaces
public import Proof.PrincipalSupport

/-!
# Both contracted-input spaces and the opening Q columns
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem input_contraction_row_mem {n r : ℕ} (w : Draw n r) (v : Fin n → ℝ) (i : Fin n) :
    (fun j => tensorContraction (inputTensor w) v i j) ∈
      LinearMap.range (designLinearMap (fun j a => w (1, j, a))) := by
  refine ⟨fun a => w (0, i, a) * contractionWeights (drawMatrix w 2) v a, ?_⟩
  funext j
  change (∑ a, w (1, j, a) * (w (0, i, a) * contractionWeights (drawMatrix w 2) v a)) = _
  have he := congrFun (congrFun (inputTensor_contraction w v) i) j
  rw [signalSlice_apply] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro a _
  simp only [drawMatrix, Matrix.of_apply]
  ring

theorem OpeningCertificate.Q_columns_mem {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (w : Draw n r) (h : OpeningCertificate hr s (inputTensor w)) :
    ∀ a, (fun j => h.Q j a) ∈
      LinearMap.range (designLinearMap (fun j a => w (1, j, a))) := by
  apply factorProduct_rows_mem _ (openingP s (inputTensor w)) h.Q h.rankP
  intro i
  rw [← h.gFit]
  exact input_contraction_row_mem w (initialG s) i

end Proof
