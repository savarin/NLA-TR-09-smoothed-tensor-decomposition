/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SourceSpectralData
public import Proof.PrincipalRationalChanges

/-!
# The source rational vectors for the actual opening and cycle matrix frames
-/

@[expose] public section

noncomputable section

namespace Proof

def sourceLeftEndpoint {n r : ℕ} (c : SourceContext n r) : Fin r → ℝ := fun a =>
  contractionWeights (drawMatrix c.w 2) (initialG c.s) a * openingS c.s c.w a (firstIndex r c.hr)

def sourceRightEndpoint {n r : ℕ} (c : SourceContext n r) : Fin r → ℝ := fun a =>
  c.spectral.V.transpose a (firstIndex r c.hr)

theorem source_middle_x_change {n r : ℕ} (c : SourceContext n r) (pair : ℕ) :
    (fun i => (Matrix.of (openingP c.s (inputTensor c.w)) * (c.cycle pair true).frame.W -
      Matrix.of (openingP c.s (inputTensor c.w))) i (firstIndex r c.hr)) =
      fun i => (cycleW bStar - 1) * pairNode prepFinalTheta pair *
        rationalSpectralVector (fun i a => c.w (0, i, a)) (sourceLeftEndpoint c)
          (sliceLambda c.s c.w) (pairNode prepFinalTheta pair) i := by
  change (fun i => (Matrix.of (openingP c.s (inputTensor c.w)) *
    conjugate (openingS c.s c.w) c.spectral.V
      (cycleWMatrix (sliceLambda c.s c.w) (pairNode prepFinalTheta pair) (cycleW bStar)) -
    Matrix.of (openingP c.s (inputTensor c.w))) i (firstIndex r c.hr)) = _
  rw [openingP_factorization]
  exact principal_x_rational_change (drawMatrix c.w 0)
    (contractionWeights (drawMatrix c.w 2) (initialG c.s)) (sliceLambda c.s c.w)
    (openingS c.s c.w) c.spectral.V c.spectral.inverse (pairNode prepFinalTheta pair)
    (cycleW bStar) (c.spectral.He pair) (firstIndex r c.hr)

theorem source_middle_y_change {n r : ℕ} (c : SourceContext n r) (pair : ℕ) :
    (fun i => (Matrix.of c.opening.Q * (c.cycle pair false).frame.W.transpose -
      Matrix.of c.opening.Q) i (firstIndex r c.hr)) =
      fun i => (cycleW 1 - 1) * pairNode prepFinalTheta pair *
        rationalSpectralVector (fun i a => c.w (1, i, a)) (sourceRightEndpoint c)
          (sliceLambda c.s c.w) (pairNode prepFinalTheta pair) i := by
  change (fun i => (Matrix.of c.opening.Q *
    (conjugate (openingS c.s c.w) c.spectral.V
      (cycleWMatrix (sliceLambda c.s c.w) (pairNode prepFinalTheta pair) (cycleW 1))).transpose -
    Matrix.of c.opening.Q) i (firstIndex r c.hr)) = _
  rw [c.opening.Q_factorization c.hr c.s c.w c.spectral.V c.spectral.inverse]
  exact principal_y_rational_change (drawMatrix c.w 1) (sliceLambda c.s c.w)
    (openingS c.s c.w) c.spectral.V c.spectral.inverse (pairNode prepFinalTheta pair)
    (cycleW 1) (c.spectral.He pair) (firstIndex r c.hr)

end Proof
