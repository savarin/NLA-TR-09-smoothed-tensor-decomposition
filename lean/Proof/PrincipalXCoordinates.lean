/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalXActual
public import Proof.AugmentedSpaces
public import Proof.ProductFactorSpaces

/-!
# Existence and signal-space containment of the joint X coordinates
-/

@[expose] public section

noncomputable section

namespace Proof

theorem principalX_coordinates {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (theta d : ℝ) (M : PlaneMatrix n)
    (hG : Function.Injective (designImage (gFactor hr p 1)))
    (hE : Function.Injective (designImage (augmentFrame (uFactor hr p 1) (vFactor hr p 1))))
    (hGc : ∀ a, (fun j => gFactor hr p 1 j a) ∈ LinearMap.range (designLinearMap B))
    (hUc : ∀ a, (fun j => uFactor hr p 1 j a) ∈
      LinearMap.range (designLinearMap (augmentFrame B f)))
    (hvc : vFactor hr p 1 ∈ LinearMap.range (designLinearMap (augmentFrame B f)))
    (hMc : ∀ i, (fun j => M i j) ∈ LinearMap.range (designLinearMap B)) :
    ∃ G c gamma, factorProduct G (gFactor hr p 1) = planeTarget theta d 0 M ∧
      (fun j => gFactor hr p 1 j (firstIndex r hr)) =
        fun j => designImage (uFactor hr p 1) c j + gamma * vFactor hr p 1 j := by
  let S := LinearMap.range (designLinearMap B)
  let E := LinearMap.range (designLinearMap (augmentFrame B f))
  have hsubG : Set.range (designImage (gFactor hr p 1)) ⊆ Set.range (designImage B) := by
    rintro x ⟨c, rfl⟩
    exact designImage_mem_of_columns S _ hGc c
  have hsubE : Set.range (designImage (augmentFrame (uFactor hr p 1) (vFactor hr p 1))) ⊆
      Set.range (designImage (augmentFrame B f)) := by
    rintro x ⟨c, rfl⟩
    exact designImage_mem_of_columns E _ (augmentFrame_columns_mem E _ _ hUc hvc) c
  have hrows : ∀ i, ∃ c, designImage (gFactor hr p 1) c =
      fun j => planeTarget theta d 0 M i j := by
    intro i
    apply signal_coordinate_exists _ B hG hsubG
    exact S.smul_mem (theta * (0 - d) / (1 + (0 : ℝ) ^ 2)) (hMc i)
  choose G hGfit using hrows
  have hy : (fun j => gFactor hr p 1 j (firstIndex r hr)) ∈ E :=
    signal_mem_augment B f _ (hGc (firstIndex r hr))
  obtain ⟨a, ha⟩ := signal_coordinate_exists _ (augmentFrame B f) hE hsubE _ hy
  refine ⟨G, (fun l => a l.castSucc), a (Fin.last r), ?_, ?_⟩
  · funext i j
    have he := congrFun (hGfit i) j
    simpa only [factorProduct, designImage, mul_comm] using he
  · rw [augmentFrame_design] at ha
    exact ha.symm

theorem principalX_increment_mem {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (S : Submodule ℝ (Fin n → ℝ)) (theta d : ℝ) (M : PlaneMatrix n)
    (G : Fin n → Fin r → ℝ)
    (hG : Function.Injective (designImage (gFactor hr p 1)))
    (hfit : factorProduct G (gFactor hr p 1) = planeTarget theta d 0 M)
    (hMc : ∀ j, (fun i => M i j) ∈ S) : ∀ a, (fun i => G i a) ∈ S := by
  apply factorProduct_columns_mem S G _ hG
  intro j
  rw [hfit]
  exact S.smul_mem (theta * (0 - d) / (1 + (0 : ℝ) ^ 2)) (hMc j)

theorem principalY_increment_mem {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (S : Submodule ℝ (Fin n → ℝ)) (theta d : ℝ) (M : PlaneMatrix n)
    (G : Fin n → Fin r → ℝ)
    (hG : Function.Injective (designImage (gFactor hr p 0)))
    (hfit : factorProduct (gFactor hr p 0) G = planeTarget theta d 0 M)
    (hMc : ∀ i, (fun j => M i j) ∈ S) : ∀ a, (fun j => G j a) ∈ S := by
  apply factorProduct_rows_mem S _ G hG
  intro i
  rw [hfit]
  exact S.smul_mem (theta * (0 - d) / (1 + (0 : ℝ) ^ 2)) (hMc i)

end Proof
