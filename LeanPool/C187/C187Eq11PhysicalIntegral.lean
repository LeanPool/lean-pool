/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11ImproperReadback
public import LeanPool.C187.C187Eq11PhysicalWindow
public import LeanPool.C187.C187Eq11PhysicalCompactTail
public import LeanPool.C187.C187Eq11WeakWindowLimit
public import LeanPool.C187.C187Eq11LocallyUniform

/-! Identify the physical improper integral with the unique continuous
representative of the negative weak derivative. -/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

private theorem translate_integrableOn_right {F : Type*} [NormedAddCommGroup F]
    {B : ℝ → F} (hB : IntegrableOn B (Ioi (0 : ℝ))) (d : ℝ) :
    IntegrableOn (fun t => B (t-d)) (Ioi d) := by
  have hEmb : MeasurableEmbedding (fun t : ℝ => t + -d) :=
    (Homeomorph.addRight (-d)).isClosedEmbedding.measurableEmbedding
  have hMeas := measurePreserving_add_right (volume : Measure ℝ) (-d)
  have hh := (hMeas.integrableOn_comp_preimage hEmb).mpr hB
  have hSet : ((fun t : ℝ => t + -d) ⁻¹' Ioi (0 : ℝ)) = Ioi d := by
    ext t
    change (0 < t + -d) ↔ d < t
    constructor <;> intro h <;> linarith
  rw [hSet] at hh
  simpa only [Function.comp_def, sub_eq_add_neg] using hh

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
theorem physical_eq11_improper_integral
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hrel : PhysicalRelativePairBound N M w) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ u y, A (T u) y = ⟪u, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (z : G) (E : ℝ) (hE : 0 < E + s) (hEigR : R (J z) = (E + s)⁻¹ • J z)
    (hGround : IsGappedPhysicalGroundState ωx ωy 0 w E (J z))
    (read : @ZeroHeatPathReadback N M ωx ωy w (compactResolventHeat R hCompact hPos.isSymmetric s))
    (L : ℝ≥0 → State →L[ℝ] G) (D : ℝ≥0 → StrongDual ℝ G →L[ℝ] State)
    (hL : ∀ t : ℝ≥0, 0 < (t : ℝ) →
      (J).comp (L t) = compactResolventHeat R hCompact hPos.isSymmetric s t)
    (hD : ∀ (t : ℝ≥0), 0 < (t : ℝ) → ∀ (f : StrongDual ℝ G) (v : State),
      ⟪D t f, v⟫_ℝ = f (L t v))
    (f : StrongDual ℝ G) (p : ℝ → X → ℝ)
    (hp : ∀ t : ℝ, 0 < t → Continuous (p t) ∧ p t =ᵐ[volume]
      ((Real.exp (t * E) • D t.toNNReal f - f z • J z : State) : X → ℝ))
    (hm : ∀ x, Measurable (fun t => p t x))
    (hShort : Tendsto (fun δ => ⨆ x : X, ∫⁻ t in Ioc 0 δ, ENNReal.ofReal |p t x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (u : State) (hWeak : ∀ v : State, f (T v) - f z * ⟪J z, R v⟫_ℝ =
      ⟪u, v⟫_ℝ - (E + s) * ⟪u, R v⟫_ℝ)
    (hU : ⟪u, J z⟫_ℝ = 0) (hKer : ∀ v : State, R v = 0 → ⟪u, v⟫_ℝ = 0)
    (q : X → ℝ) (hq : Continuous q) (hqAE : q =ᵐ[volume] (u : X → ℝ)) :
    (∀ x : X, IntegrableOn (fun t => p t x) (Ioi (0 : ℝ))) ∧
    (fun x => ∫ t in Ioi (0 : ℝ), p t x) = q ∧
    (∀ (K : Set X), IsCompact K →
      TendstoUniformlyOn (fun ab : ℝ × ℝ => fun x => ∫ t in Ioc ab.1 ab.2, p t x)
        q ((𝓝[>] (0 : ℝ)) ×ˢ atTop) K) := by
  let S := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s
  have hTail (K : Set X) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ B : ℝ → C(K, ℝ), IntegrableOn B (Ioi δ) ∧ ∀ t > δ, ∀ k : K, B t k = p t k.val := by
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let a : ℝ≥0 := (δ / 2).toNNReal
    have ha : (a : ℝ) = δ / 2 := Real.coe_toNNReal _ (by positivity)
    have ha₀ : 0 < (a : ℝ) := by rw [ha]; positivity
    have hNN (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
        Continuous (p t) ∧ p t =ᵐ[volume]
          ((Real.exp ((t : ℝ) * E) • D t f - f z • J z : State) : X → ℝ) := by
      simpa only [Real.toNNReal_coe] using hp t ht
    obtain ⟨B, C, Δ, _, _, _, hInt, hVals, _⟩ :=
      @exists_physical_projected_heat_compact_tail N M ωx ωy s w hw hKato hrel hs
        A T R hR hA hT hPos hCompact z E hE hGround hGround.2.1 hEigR read L D hL hD
        f (fun t => p t) hNN a ha₀ K hK
    refine ⟨fun t => B (t - δ), translate_integrableOn_right hInt δ, ?_⟩
    intro t ht k
    have hC : ((a + (a + (t - δ).toNNReal) : ℝ≥0) : ℝ) = t := by
      rw [NNReal.coe_add, NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr ht.le), ha]
      ring
    exact (hVals (t - δ) (sub_pos.mpr ht) k).trans (congrArg (fun t => p t k.val) hC)
  obtain ⟨hInt, hCont⟩ := continuous_spatial_improper_integral p hm hShort hTail
  let H (t : ℝ) : State := Real.exp (t * E) • S t.toNNReal u
  let U (n : ℕ) : State := H (windowLower n) - H (windowUpper n)
  have hFin (n : ℕ) : (fun x => ∫ t in Ioc (windowLower n) (windowUpper n), p t x) =ᵐ[volume]
      (U n : X → ℝ) :=
    @physical_eq11_finite_window N M ωx ωy s w hw hKato hrel hs A T R hR hA hPos hCompact
      z E hE hEigR read L D hL hD f p hp u hWeak (windowLower n) (windowUpper n)
      (windowLower_pos n) (windowLower_le_upper n)
  obtain ⟨Δ, hΔ, hGap⟩ := @native_zero_heat_groundComplement_gap N M ωx ωy s
    w hrel A T R hR hA hT hPos hCompact E (E + s)⁻¹ (J z) hGround hEigR
  obtain ⟨hAt0, hAtInf⟩ := tendsto_shifted_heat_left_right (H := State) R hCompact
    hPos s E Δ hΔ u hKer (fun t => by simpa only [neg_mul] using hGap t u hU)
  have hL2 : Tendsto U atTop (𝓝 u) := by
    have h := (hAt0.comp windowLower_zero).sub (hAtInf.comp windowUpper_atTop)
    simpa only [sub_zero, Function.comp_def, U, H, S] using h
  have hId := time_integral_eq_continuous_lp_limit p q U u hInt hCont hq hqAE hFin hL2
  refine ⟨hInt, hId, fun K hK => ?_⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B, hB, hBval⟩ := hTail K hK 1 zero_lt_one
  exact hId ▸ tendstoUniformlyOn_spatial_improper_windows p K hInt hShort B hB hBval

end C187.PassB
