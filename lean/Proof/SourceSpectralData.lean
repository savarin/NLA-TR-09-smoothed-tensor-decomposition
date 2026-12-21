/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SourceCycleContext

/-!
# The common static spectral data for all repeated cycles
-/

@[expose] public section

noncomputable section

namespace Proof

structure SourceSpectralData {n r : ℕ} (s : Signs r) (w : Draw n r) where
  V : Matrix (Fin r) (Fin r) ℝ
  inverse : openingS s w * V = 1
  cg : ∀ a, contractionWeights (drawMatrix w 2) (initialG s) a ≠ 0
  H : ∀ pair : ℕ, IsUnit (cycleH (sliceLambda s w) (pairNode prepFinalTheta pair))
  He : ∀ pair : ℕ, ∀ a, 1 + pairNode prepFinalTheta pair * sliceLambda s w a ≠ 0
  W : ∀ pair : ℕ, ∀ star : Bool,
    IsUnit (cycleWMatrix (sliceLambda s w) (pairNode prepFinalTheta pair)
      (cycleW (if star then bStar else 1)))

structure SourceContext (n r : ℕ) where
  hr : 2 ≤ r
  hn : r < n
  s : Signs r
  w : Draw n r
  opening : OpeningCertificate hr s (inputTensor w)
  spectral : SourceSpectralData s w

def SourceContext.cycle {n r : ℕ} (c : SourceContext n r) (pair : ℕ) (star : Bool) :
    CycleContext n r :=
  sourceCycleContext c.hr c.hn c.s c.w c.opening pair star c.spectral.V c.spectral.inverse
    c.spectral.cg (c.spectral.H pair) (c.spectral.He pair) (c.spectral.W pair star)

def PairInvariant {n r : ℕ} (c : SourceContext n r) (pair : ℕ)
    (p : Factors n (width r)) : Prop :=
  PrincipalSupport c.hr (fun i a => c.w (0, i, a)) (fun j a => c.w (1, j, a))
    (initialExtra c.s) p ∧
  AuxiliaryProfile c.hr c.s (inputTensor c.w) c.opening p ∧
  PlaneInvariant c.s (inputTensor c.w) p (cycleStartTheta pair true) 0 ∧
  (gFactor c.hr p 0 = openingP c.s (inputTensor c.w)) ∧
  (gFactor c.hr p 1 = c.opening.Q)

end Proof
