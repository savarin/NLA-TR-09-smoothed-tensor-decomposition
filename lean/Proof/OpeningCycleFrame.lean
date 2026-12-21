/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleFrame

/-!
# The generic spectral conditions instantiate a full cycle matrix frame
-/

@[expose] public section

noncomputable section

namespace Proof

def openingCycleFrame {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (w : Draw n r)
    (h : OpeningCertificate hr s (inputTensor w)) (pair : ℕ) (star : Bool)
    (V : Matrix (Fin r) (Fin r) ℝ) (hSV : openingS s w * V = 1)
    (hCg : ∀ a, contractionWeights (drawMatrix w 2) (initialG s) a ≠ 0)
    (hH : IsUnit (cycleH (sliceLambda s w) (pairNode prepFinalTheta pair)))
    (hHe : ∀ a, 1 + pairNode prepFinalTheta pair * sliceLambda s w a ≠ 0)
    (hW : IsUnit (cycleWMatrix (sliceLambda s w) (pairNode prepFinalTheta pair)
      (cycleW (if star then bStar else 1)))) :
    CycleFrame s (inputTensor w) star (cycleStartTheta pair star)
      (Matrix.of (openingP s (inputTensor w))) (Matrix.of h.Q) := by
  let S := openingS s w
  let lambda := sliceLambda s w
  let t := pairNode prepFinalTheta pair
  let v := cycleW (if star then bStar else 1)
  have hVS : V * S = 1 := mul_eq_one_comm.mp hSV
  refine { H := conjugate S V (cycleH lambda t)
           J := conjugate S V (cycleJ lambda t v)
           W := conjugate S V (cycleWMatrix lambda t v)
           rankP := h.rankP
           rankQ := h.rankQ hr s (inputTensor w)
           unitH := conjugate_isUnit S V _ hSV hVS hH
           unitW := conjugate_isUnit S V _ hSV hVS hW
           WH := conjugate_cycleWH S V lambda t v hSV hHe
           HW := conjugate_cycleHW S V lambda t v hSV hHe
           baseProduct := h.gFit.symm
           firstProduct := ?_
           secondProduct := ?_ }
  · rw [cycleStartTheta_node]
    exact h.conjugate_pencil hr s w V hSV hCg t
  · rw [← cycleStartTheta_Jnode]
    exact h.conjugate_pencil hr s w V hSV hCg (v * t)

end Proof
