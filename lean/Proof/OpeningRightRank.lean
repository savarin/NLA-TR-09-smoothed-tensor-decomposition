/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SelectedIncrementActual

/-!
# The common right factor is a full-rank auxiliary basis

P=GF and G=PQ transpose force Q transpose F=I by injectivity of P. Transposing gives
a left inverse for Q, so every later X visit has an injective frozen Q design.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem OpeningCertificate.right_frame_identity {n r : ℕ} (hr : 2 ≤ r)
    (s : Signs r) (T : Tensor n) (h : OpeningCertificate hr s T) :
    (Matrix.of h.Q).transpose * Matrix.of (initialFrame (n := n) s) = (1 : Matrix (Fin r) (Fin r)
      ℝ) := by
  let P := Matrix.of (openingP s T)
  let Q := Matrix.of h.Q
  let F := Matrix.of (initialFrame (n := n) s)
  let S := Q.transpose * F
  have hg : P * Q.transpose = tensorContraction T (initialG s) := h.gFit.symm
  have hf : tensorContraction T (initialG s) * F = P :=
    (frameFit_eq_mul (fun i j => tensorContraction T (initialG s) i j) (initialFrame s)).symm
  have hPS : P * S = P := by
    calc
      _ = (P * Q.transpose) * F := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hg]; exact hf
  have hPS1 : P * S = P * (1 : Matrix (Fin r) (Fin r) ℝ) := by simpa only [Matrix.mul_one] using hPS
  change S = (1 : Matrix (Fin r) (Fin r) ℝ)
  ext i j
  have hc : (fun a => S a j) = (fun a => (1 : Matrix (Fin r) (Fin r) ℝ) a j) := by
    apply h.rankP
    funext k
    exact congrFun (congrFun hPS1 k) j
  exact congrFun hc i

theorem OpeningCertificate.rankQ {n r : ℕ} (hr : 2 ≤ r)
    (s : Signs r) (T : Tensor n) (h : OpeningCertificate hr s T) :
    Function.Injective (designImage h.Q) := by
  have hs := congrArg Matrix.transpose (h.right_frame_identity hr s T)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at hs
  intro x y hxy
  have he := congrArg ((Matrix.of (initialFrame (n := n) s)).transpose.mulVec) hxy
  change (Matrix.of (initialFrame (n := n) s)).transpose.mulVec ((Matrix.of h.Q).mulVec x) =
    (Matrix.of (initialFrame (n := n) s)).transpose.mulVec ((Matrix.of h.Q).mulVec y) at he
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hs, Matrix.one_mulVec, Matrix.one_mulVec] at he
  exact he

end Proof
