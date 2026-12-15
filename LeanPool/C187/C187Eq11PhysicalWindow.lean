/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11WeakWindowIntegral
public import LeanPool.C187.C187Eq11WindowFactor
public import LeanPool.C187.C187Eq11WindowSpatialReadback
public import LeanPool.C187.C187NativeProjectedHeatGap

/-! A finite native heat window represents the exact reduced weak-state
difference, with the same pointwise values on the physical configuration. -/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
theorem physical_eq11_finite_window
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hrel : PhysicalRelativePairBound N M w) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (z : G) (E : ℝ) (hE : 0 < E + s) (hEigR : R (J z) = (E + s)⁻¹ • J z)
    (read : @ZeroHeatPathReadback N M ωx ωy w (compactResolventHeat R hCompact hPos.isSymmetric s))
    (L : ℝ≥0 → State →L[ℝ] G) (D : ℝ≥0 → StrongDual ℝ G →L[ℝ] State)
    (hL : ∀ t : ℝ≥0, 0 < (t : ℝ) →
      (J).comp (L t) = compactResolventHeat R hCompact hPos.isSymmetric s t)
    (hD : ∀ (t : ℝ≥0), 0 < (t : ℝ) → ∀ (f : StrongDual ℝ G) (v : State),
      ⟪D t f, v⟫_ℝ = f (L t v))
    (f : StrongDual ℝ G) (p : ℝ → X → ℝ)
    (hp : ∀ t : ℝ, 0 < t → Continuous (p t) ∧ p t =ᵐ[volume]
      ((Real.exp (t * E) • D t.toNNReal f - f z • J z : State) : X → ℝ))
    (u : State) (hWeak : ∀ v : State, f (T v) - f z * ⟪J z, R v⟫_ℝ =
      ⟪u, v⟫_ℝ - (E + s) * ⟪u, R v⟫_ℝ)
    (l b : ℝ) (hl : 0 < l) (hlb : l ≤ b) :
    (fun x => ∫ t in Ioc l b, p t x) =ᵐ[volume]
      ((Real.exp (l * E) • compactResolventHeat R hCompact hPos.isSymmetric s l.toNNReal u -
        Real.exp (b * E) • compactResolventHeat R hCompact hPos.isSymmetric s b.toNNReal u :
            State) : X → ℝ) := by
  let S := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s
  let a : ℝ≥0 := (l / 3).toNNReal
  have haC : (a : ℝ) = l / 3 := Real.coe_toNNReal _ (by positivity)
  have ha : 0 < (a : ℝ) := by rw [haC]; positivity
  have hJ := @native_zero_trapped_graph_state_injective N M ωx ωy s w hs A hA
  obtain ⟨V, hV, hFactor, hVexpr⟩ := exists_graph_dual_shifted_window_factor
    (H := State) (F := G) J hJ R hCompact hPos.isSymmetric s E hE z hEigR L D hL hD f a ha
  let U (t : ℝ) : State := Real.exp (t * E) • D t.toNNReal f - f z • J z
  have hCut (t : ℝ) (ht : t ∈ Ioc l b) : 2 * (a : ℝ) < t := by rw [haC]; linarith [ht.1]
  have hUV (t : ℝ) (ht : t ∈ Ioc l b) : U t = S a (V t) := hFactor t (hCut t ht)
  have hVs (t : ℝ) (ht : t ∈ Ioc l b) : V t ∈ antisymmetricConfigurationSubmodule N M := by
    rw [hVexpr]
    apply (antisymmetricConfigurationSubmodule N M).smul_mem
    apply @native_positive_heat_mem_sector N M ωx ωy s w hrel T R hR hPos hCompact
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hCut t ht).le)]
    exact sub_pos.mpr (hCut t ht)
  have hVInt : IntegrableOn V (Ioc l b) :=
    (hV.integrableOn_Icc (a := l) (b := b)).mono_set Ioc_subset_Icc_self
  have hUInt : IntegrableOn U (Ioc l b) := ((S a).integrable_comp hVInt).congr
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => (hUV t ht).symm))
  have hWin := @physical_heat_window_spatial_readback N M ωx ωy w hw hKato S read
    a ha l b V U p hVInt hVs hUV (fun t ht => hp t (hl.trans ht.1))
  have hModes (t : ℝ) (ht : t ∈ Ioc l b) (r : ℝ) (v : State) (hv : R v = r • v) :
      ⟪U t, v⟫_ℝ = if 0 < r then
      (r⁻¹ - s - E) * Real.exp (-(t * (r⁻¹ - s - E))) * ⟪u, v⟫_ℝ else 0 := by
    have ht₀ := hl.trans ht.1
    have ht₁ : 0 < (t.toNNReal : ℝ) := by rwa [Real.coe_toNNReal _ ht₀.le]
    have h := graph_dual_projected_heat_mode_of_weak (H := State) (F := G) J hJ T R hCompact
      hPos.isSymmetric hR s E hE (J z) u hEigR f (f z) hWeak t.toNNReal
      (L t.toNNReal) (D t.toNNReal) (hL _ ht₁) (hD _ ht₁) r v hv
    simpa only [U, Real.coe_toNNReal _ ht₀.le] using h
  have hIntegral := integral_heat_window_of_modes (H := State) R hCompact hPos.isSymmetric
    s E u U l b hl.le hlb hUInt hModes
  rw [← hIntegral]
  exact hWin.2.2

end C187.PassB
