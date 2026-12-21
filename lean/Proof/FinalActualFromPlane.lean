/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FinalPlaneResidual
public import Proof.OpeningSignalGeometry
public import Proof.LastSlots
public import Proof.CertifiedPrefix

/-!
# The exact frozen final solve from the plane and recorded-product invariants

The input rank, extra-direction separation, residual-slice membership and positive residual
are derived here. The remaining premises describe the actual stored recorded products.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem final_actual_from_plane {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (w : Draw n r) (h : OpeningCertificate hr s (inputTensor w))
    (state : Factors n (width r)) (theta : ℝ) (htheta : 0 < theta)
    (herror : ∀ i j t, inputTensor w i j t - fitted state i j t =
      threeSliceRemainder (inputTensor w) (initialG s) (initialH s) (initialU s) i j t +
        theta * tensorContraction (inputTensor w) (initialH s) i j * initialH s t)
    (p q lambda : Fin r → ℝ) (hp : ∀ a, p a ≠ 0) (hq : ∀ a, q a ≠ 0)
    (hinj : Function.Injective lambda) (hnz : ∀ a, lambda a ≠ 0)
    (first : Fin r → ℝ) (hfirst : Function.Injective first)
    (later : Fin (2 * r - 1) → ℝ) (hlater : Function.Injective later)
    (c : Fin r → ℝ) (mu eta : Fin (2 * r - 1) → ℝ)
    (hc : ∀ a, c a ≠ 0) (heta : ∀ a, eta a ≠ 0)
    (hproducts : ∀ a, selectedZColumn (finalBlock r).columns state
        (finalRecordedEquiv r hr a).val =
      recordedProducts (drawMatrix w 0) (drawMatrix w 1) p q lambda (initialExtra s)
        first later c mu eta a) :
    ∃ next, ActualStep (inputTensor w) (finalBlock r) state next ∧
      residual (inputTensor w) next = 0 := by
  have hr1 : 1 ≤ r := by omega
  have hAB := opening_signal_ranks s w h.rankP
  have hf := initialExtra_not_in_input_B hn s w h.rankP
  have hresidual : ∀ t, ∃ d : Fin r → ℝ,
      (fun i j => inputTensor w i j t - fitted state i j t) =
        signalSlice (drawMatrix w 0) (drawMatrix w 1) d := by
    intro t
    obtain ⟨d, hd⟩ := plane_remainder_signal_slices s w theta t
    refine ⟨d, ?_⟩
    funext i j
    rw [herror]
    exact congrFun (congrFun hd i) j
  have hpositive := plane_remainder_residual_positive hr hn s (inputTensor w) h
    state theta htheta herror
  have hLI := recordedProducts_independent hr1 (drawMatrix w 0) (drawMatrix w 1)
    hAB.1 hAB.2 p q lambda hp hq hinj hnz (initialExtra s) hf
    first hfirst later hlater c mu eta hc heta
  have hselected := selected_columns_of_recorded state (finalBlock r).columns
    (finalRecordedEquiv r hr) _ hproducts hLI
  have hdesign := zBlock_design_of_linearIndependent state (finalBlock r).columns hselected
  obtain ⟨next, hcomputed, hunique, hzero, hstrict⟩ := final_recorded_block_exact hr1
    (inputTensor w) state (finalBlock r).columns (drawMatrix w 0) (drawMatrix w 1)
    hAB.1 hAB.2 p q lambda hp hq hinj hnz (initialExtra s) hf first hfirst later hlater
    c mu eta hc heta (finalRecordedEquiv r hr) hproducts hresidual hpositive
  exact ⟨next, ⟨hdesign, hunique, hcomputed, hstrict⟩, hzero⟩

/-- A certified last update with zero residual closes an entire certified prefix. -/
theorem CertifiedPrefix.finish {n k : ℕ} {T : Tensor n} {bs : List (Block k)}
    {p state next : Factors n k} {b : Block k}
    (hprefix : CertifiedPrefix T bs p state) (hstep : ActualStep T b state next)
    (hzero : residual T next = 0) :
    ∃ history, CertifiedTrajectory T (bs ++ [b]) p history := by
  have hlast : CertifiedTrajectory T [b] state [state, next] :=
    .step b [] state next [next] hstep.computed hstep.strict (.terminal next hzero)
  obtain ⟨front, hf⟩ := hprefix.close hlast
  exact ⟨front ++ [state, next], hf⟩

end Proof
