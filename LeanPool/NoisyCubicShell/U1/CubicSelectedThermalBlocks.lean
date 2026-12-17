/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalBounds
public import LeanPool.NoisyCubicShell.U1.ThermalClusterBlocks

/-! # Cubic Selected Thermal Blocks -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The native finite-volume joint expectation is close to the product of
the two panel laws, each with its original internal correlations. -/
theorem native_thermal_blocks_compare {A B : Type*} [Fintype A] (N : ℕ) [NeZero N] (ell : ℕ)
    (hEll : 2 * ell + 1 ≤ N) (left : A → TorusSite N) (right : B → TorusSite N) (M : ℕ)
    (hFar : ∀ i j, ¬torusPhysicalNear N (3 * M) (left i) (right j)) (u : ℝ) (hu : 0 ≤ u)
    (hu₁ : u ≤ 1) (hs : 629856 * u < 1) (f : (A → Bit) → (B → Bit) → ℝ)
    (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ 1) :
    let μ := torusNativeGasMass N ell u
    let X := fun G i => torusGasFill N ell hEll G (left i)
    let Y := fun G j => torusGasFill N ell hEll G (right j)
    |(∑ G, μ G * f (X G) (Y G)) - (∑ G, ∑ H, μ G * μ H * f (X G) (Y H))| ≤
      (Fintype.card A : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
  by
  let C (U V : TorusSmallSpec N ell) := torusContourConflict N U.val V.val
  let μ := torusNativeGasMass N ell u
  let bridge (i : A) := clusterBridge C (torusSmallFill N ell hEll) (left i) right
  have hc :=
    gas_cluster_blocks_compare C (torusSpeciesConflict_symm N ell) (fun U => u ^ U.val.card)
      (fun _ => pow_nonneg hu _) (torusSmallFill N ell hEll) left right f hf
  dsimp only at hc ⊢
  have hMass : gasMass (pairAllowed C) (fun U => u ^ U.val.card) = μ := rfl
  have hFill (G : Finset (TorusSmallSpec N ell)) (p : TorusSite N) :
    fillParity (torusSmallFill N ell hEll) G p = torusGasFill N ell hEll G p := by
    simp only [fillParity, torusGasFill, Finset.sum_apply]
  rw [hMass] at hc
  simp_rw [hFill] at hc
  calc
    _ ≤ ∑ i, finiteEventMass (doubleMass μ) (bridge i) := hc
    _ ≤ ∑ _i : A, (629856 * u) ^ M / (1 - 629856 * u) :=
      by
      apply sum_le_sum
      intro i _
      exact native_thermal_bridge_mass N ell hEll (left i) right M (hFar i) u hu hu₁ hs
    _ = _ := by simp [nsmul_eq_mul]

private theorem selectedThermalProductExpect_expand {A B : Type*} [Fintype A] [Fintype B]
    (u : ℝ) (left : A → Site) (right : B → Site) (f : (A → Bit) → (B → Bit) → ℝ) (j : ℕ) :
    selectedThermalExpect u left (fun a => selectedThermalExpect u right (f a) j) j =
      ∑ a,
        ∑ b,
          selectedThermalExpect u left (fun y => if y = a then 1 else 0) j *
              selectedThermalExpect u right (fun y => if y = b then 1 else 0) j *
            f a b :=
  by
  rw [selectedThermalExpect_atom_expand u left]
  apply sum_congr rfl
  intro a _
  rw [selectedThermalExpect_atom_expand u right, mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_assoc]

private theorem selectedThermal_blocks_finite {A B : Type*} [Fintype A] (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (left : A → Site) (right : B → Site) (M : ℕ)
    (f : (A → Bit) → (B → Bit) → ℝ) (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ 1) (j : ℕ)
    (hFar :
      ∀ i l,
        ¬torusPhysicalNear (cubicSelectedPeriod j) (3 * M)
            (torusProject (cubicSelectedPeriod j) (left i))
            (torusProject (cubicSelectedPeriod j) (right l))) :
    |selectedThermalExpect u (Sum.elim left right) (fun h => f (h ∘ Sum.inl) (h ∘ Sum.inr))
            j -
          selectedThermalExpect u left (fun a => selectedThermalExpect u right (f a) j) j| ≤
      (Fintype.card A : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
  by
  let N := cubicSelectedPeriod j
  let ell := cubicWrapCutoff N
  let hEll : 2 * ell + 1 ≤ N := cubicWrapCutoff_legal (cubicSelectedPeriod_large j)
  let μ := torusNativeGasMass N ell u
  let X (G : Finset (TorusSmallSpec N ell)) (i : A) :=
    torusGasFill N ell hEll G (torusProject N (left i))
  let Y (G : Finset (TorusSmallSpec N ell)) (l : B) :=
    torusGasFill N ell hEll G (torusProject N (right l))
  have hU : u ≤ 1 := by linarith only [hu, hs]
  have hBound :=
    native_thermal_blocks_compare N ell hEll (torusProject N ∘ left) (torusProject N ∘ right)
      M hFar u hu hU hs f hf
  have hIndep :
    selectedThermalExpect u left (fun a => selectedThermalExpect u right (f a) j) j =
      ∑ G, ∑ H, μ G * μ H * f (X G) (Y H) :=
    by
    change (∑ G, μ G * (∑ H, μ H * f (X G) (Y H))) = _
    simp_rw [mul_sum, ← mul_assoc]
  rw [hIndep]
  exact hBound

/-- On separated finite panels in the selected thermal law, every observable
in [0,1] differs from its independent-panel expectation by at most the
number of left roots times the native thermal bridge tail. -/
theorem selectedThermal_blocks_compare {A B : Type*} [Fintype A] [Fintype B] (u : ℝ)
    (hu : 0 ≤ u) (hs : 629856 * u < 1) (left : A → Site) (right : B → Site) (M : ℕ)
    (hfar : ∀ i j, ¬cubicShort (3 * M) (left i - right j)) (f : (A → Bit) → (B → Bit) → ℝ)
    (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ 1) :
    |(∑ h,
            selectedThermalAtom u hu hs (Sum.elim left right) h *
              f (h ∘ Sum.inl) (h ∘ Sum.inr)) -
          (∑ a,
            ∑ b,
              selectedThermalAtom u hu hs left a * selectedThermalAtom u hu hs right b *
                f a b)| ≤
      (Fintype.card A : ℝ) * ((629856 * u) ^ M / (1 - 629856 * u)) :=
  by
  classical
  have hJoint :
    Tendsto
      (selectedThermalExpect u (Sum.elim left right) (fun h => f (h ∘ Sum.inl) (h ∘ Sum.inr)))
      atTop
      (𝓝
        (∑ h,
          selectedThermalAtom u hu hs (Sum.elim left right) h *
            f (h ∘ Sum.inl) (h ∘ Sum.inr))) :=
    by
    convert
      selectedThermalExpect_tendsto u hu hs (Sum.elim left right)
        (fun h => f (h ∘ Sum.inl) (h ∘ Sum.inr)) using
      2
    exact sum_congr (by ext h; simp only [mem_univ]) (fun _ _ => rfl)
  have hProd :
    Tendsto
      (fun j =>
        ∑ a,
          ∑ b,
            selectedThermalExpect u left (fun y => if y = a then 1 else 0) j *
                selectedThermalExpect u right (fun y => if y = b then 1 else 0) j *
              f a b)
      atTop
      (𝓝
        (∑ a,
          ∑ b,
            selectedThermalAtom u hu hs left a * selectedThermalAtom u hu hs right b *
              f a b)) :=
    by
    refine tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun b _ => ?_
    exact
      ((selectedThermalAtom_tendsto u hu hs left a).mul
            (selectedThermalAtom_tendsto u hu hs right b)).mul_const
        (f a b)
  apply le_of_tendsto (hJoint.sub hProd).abs
  obtain ⟨r, hr⟩ := finite_observations_bounded (Sum.elim left right)
  filter_upwards [cubicSelectedPeriod_tendsto.eventually
      (eventually_ge_atTop (3 * M + 2 * r + 1))] with
    j hj
  have hN : 3 * M + 2 * r < cubicSelectedPeriod j := by omega
  have hFar (i : A) (l : B) :=
    cubicProjection_not_near (cubicSelectedPeriod j) M r hN (left i) (right l)
      (hr (Sum.inl i)) (hr (Sum.inr l)) (hfar i l)
  change
    |selectedThermalExpect u (Sum.elim left right) (fun h => f (h ∘ Sum.inl) (h ∘ Sum.inr))
            j -
          (∑ a,
            ∑ b,
              selectedThermalExpect u left (fun y => if y = a then 1 else 0) j *
                  selectedThermalExpect u right (fun y => if y = b then 1 else 0) j *
                f a b)| ≤
      _
  rw [← selectedThermalProductExpect_expand]
  exact selectedThermal_blocks_finite u hu hs left right M f hf j hFar

end
end U1.Chi
