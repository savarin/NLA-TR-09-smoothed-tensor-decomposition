/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleInvariant
public import Proof.OpeningCycleFrame
public import Proof.InputSignalSpaces

/-!
# Instantiating the cycle context with the hidden input factors and frozen scalar nodes
-/

@[expose] public section

noncomputable section

namespace Proof

def sourceCycleContext {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r) (w : Draw n r)
    (h : OpeningCertificate hr s (inputTensor w)) (pair : ℕ) (star : Bool)
    (V : Matrix (Fin r) (Fin r) ℝ) (hSV : openingS s w * V = 1)
    (hCg : ∀ a, contractionWeights (drawMatrix w 2) (initialG s) a ≠ 0)
    (hH : IsUnit (cycleH (sliceLambda s w) (pairNode prepFinalTheta pair)))
    (hHe : ∀ a, 1 + pairNode prepFinalTheta pair * sliceLambda s w a ≠ 0)
    (hW : IsUnit (cycleWMatrix (sliceLambda s w) (pairNode prepFinalTheta pair)
      (cycleW (if star then bStar else 1)))) : CycleContext n r where
  hr := hr
  hn := hn
  s := s
  T := inputTensor w
  opening := h
  A := fun i a => w (0, i, a)
  B := fun j a => w (1, j, a)
  f := initialExtra s
  star := star
  theta := cycleStartTheta pair star
  positive := cycleStartTheta_pos pair star
  P := Matrix.of (openingP s (inputTensor w))
  Q := Matrix.of h.Q
  frame := openingCycleFrame hr s w h pair star V hSV hCg hH hHe hW
  columns := input_contraction_column_mem w (initialH s)
  rows := input_contraction_row_mem w (initialH s)

end Proof
