/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11RowCutoffLimit
public import LeanPool.C187.C187NativeMehlerDualLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The continuous uncut harmonic row integral represents the actual native
form-dual evolution at every fixed positive time. -/

@[expose] public section

open Filter MeasureTheory InnerProductSpace
open scoped Topology NNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

private theorem ae_eq_of_row_limit {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (v : ℕ → Lp ℝ 2 μ) (z : Lp ℝ 2 μ) (P : ℕ → Y → ℝ) (q : Y → ℝ)
    (hL2 : Tendsto v atTop (𝓝 z)) (hP : ∀ n, P n =ᵐ[μ] (v n : Y → ℝ))
    (hPoint : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (q x))) :
    q =ᵐ[μ] (z : Y → ℝ) := by
  obtain ⟨ns, hns, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have hAll : ∀ᵐ x ∂μ, ∀ n, P n x = v n x := ae_all_iff.2 hP
  filter_upwards [hAE, hAll] with x hx hEq
  have hSub : Tendsto (fun n => v (ns n) x) atTop (𝓝 (q x)) :=
    ((hPoint x).comp hns.tendsto_atTop).congr' (Eventually.of_forall fun n => hEq (ns n))
  exact tendsto_nhds_unique hSub hx

-- Eliminate and rebuild the dependent witnesses before specializing the graph.
-- The sector conclusion is retained in the input so the native limit theorem
-- can be passed directly, without unpacking it in the concrete graph context.
private theorem exists_graphDual_row_of_Lp_limit {Y W : Type*}
    [MeasurableSpace Y] [TopologicalSpace Y] {μ : Measure Y}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (j : W →L[ℝ] Lp ℝ 2 μ) (heat : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (F : ℕ → Lp ℝ 2 μ) (f : StrongDual ℝ W)
    (P : ℕ → Y → ℝ) (q : Y → ℝ) {S : Set (Lp ℝ 2 μ)} {I : Prop}
    (hLimit : ∃ (lift : Lp ℝ 2 μ →L[ℝ] W) (D : StrongDual ℝ W →L[ℝ] Lp ℝ 2 μ),
      j.comp lift = heat ∧
      (∀ (g : StrongDual ℝ W) (v : Lp ℝ 2 μ), ⟪D g, v⟫_ℝ = g (lift v)) ∧
      Tendsto (fun n => heat (F n)) atTop (𝓝 (D f)) ∧ D f ∈ S)
    (hP : ∀ n, P n =ᵐ[μ] (heat (F n) : Y → ℝ))
    (hRows : (∀ x : Y, Tendsto (fun n => P n x) atTop (𝓝 (q x))) ∧
      Continuous q ∧ I) :
    ∃ (lift : Lp ℝ 2 μ →L[ℝ] W) (D : StrongDual ℝ W →L[ℝ] Lp ℝ 2 μ),
      j.comp lift = heat ∧
      (∀ (g : StrongDual ℝ W) (v : Lp ℝ 2 μ), ⟪D g, v⟫_ℝ = g (lift v)) ∧
      q =ᵐ[μ] (D f : Y → ℝ) ∧ Continuous q ∧ I := by
  obtain ⟨lift, D, hLift, hD, hL2, _⟩ := hLimit
  have hEq : q =ᵐ[μ] (D f : Y → ℝ) :=
    ae_eq_of_row_limit (μ := μ) (fun n => heat (F n)) (D f) P q hL2 hP hRows.1
  exact ⟨lift, D, hLift, hD, hEq, hRows.2.1, hRows.2.2⟩

-- Package the analytic row facts without any graph, resolvent or dual witnesses.
private theorem harmonicRow_limit_regular {t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (F : ℕ → X → ℝ) (U : X → ℝ)
    (hFm : ∀ n, AEStronglyMeasurable (F n) volume)
    {B : ℝ} (hB : 0 ≤ B) (hUm : AEStronglyMeasurable U volume)
    (hU : ∀ᵐ y ∂volume, |U y| ≤ B * |@configurationPairWeight N M w y|)
    (hF : ∀ n, ∀ᵐ y ∂volume, |F n y| ≤ B * |@configurationPairWeight N M w y|)
    (hLim : ∀ᵐ y ∂volume, Tendsto (fun n => F n y) atTop (𝓝 (U y))) :
    let P : ℕ → X → ℝ := fun n x =>
      ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * F n y
    let q : X → ℝ := fun x => ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * U y
    (∀ x : X, Tendsto (fun n => P n x) atTop (𝓝 (q x))) ∧ Continuous q ∧
      (∀ x : X, Integrable (fun y => @configurationHarmonicMehler N M ωx ωy t x y * U y)) := by
  intro P q
  have hRegular :
      (∀ x : X, Integrable (fun y => @configurationHarmonicMehler N M ωx ωy t x y * U y)) ∧
      Continuous q ∧ MemLp q 2 volume :=
    @configurationHarmonicMehler_action_regular N M ωx ωy t hx hy ht w hw hKato U hUm B hB hU
  have hPoint : ∀ x : X, Tendsto (fun n => P n x) atTop (𝓝 (q x)) :=
    fun x => @tendsto_configurationHarmonicMehler_row_cutoff N M ωx ωy t hx hy ht w hw hKato
      F U hFm B hF hLim x
  exact ⟨hPoint, hRegular.2.1, hRegular.1⟩

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The native bounded-sector heat applied to a square-integrable forcing
has the literal continuous oscillator Mehler row as its representative. -/
theorem native_harmonicHeat_ae_eq_row_of_pair_bound
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hrel : PhysicalRelativePairBound N M w) (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (F : State)
    (hSector : F ∈ antisymmetricConfigurationSubmodule N M)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ᵐ y ∂volume, |F y| ≤ B * |@configurationPairWeight N M w y|) :
    (fun x : X => ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * F y) =ᵐ[volume]
      (@compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t F : X → ℝ) := by
  have hRegular := @configurationHarmonicMehler_action_regular N M ωx ωy t hx hy ht w hw hKato
    (F : X → ℝ) (Lp.aestronglyMeasurable F) B hB hF
  let P : X → ℝ := fun x => ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * F y
  have hP : MemLp P 2 volume := hRegular.2.2
  let h := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t F
  have heq : h = hP.toLp P := by
    apply ext_inner_right ℝ
    intro g
    have hPair := @native_zero_coupling_heat_eq_harmonicMehler N M ωx ωy s w hrel hx hy hs
      A T R hR hA hT hPos hCompact t ht F hSector g
    change ⟪h, g⟫_ℝ = ∫ x : X, P x * g x at hPair
    rw [hPair, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp] with x hPx
    simp only [hPx, RCLike.inner_apply, conj_trivial]
    ring
  change P =ᵐ[volume] (h : X → ℝ)
  rw [heq]
  exact hP.coeFn_toLp.symm

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- The literal harmonic kernel integral of the uncut forcing equals the
native form-dual heat, as its continuous spatial representative. -/
theorem exists_native_formDual_heat_ae_eq_uncut_harmonicRow
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hrel : PhysicalRelativePairBound N M w) (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (F : ℕ → State) (U : X → ℝ)
    (hSector : ∀ n, F n ∈ antisymmetricConfigurationSubmodule N M)
    {B : ℝ} (hB : 0 ≤ B) (hUm : AEStronglyMeasurable U volume)
    (hU : ∀ᵐ y ∂volume, |U y| ≤ B * |@configurationPairWeight N M w y|)
    (hF : ∀ n, ∀ᵐ y ∂volume, |F n y| ≤ B * |@configurationPairWeight N M w y|)
    (hLim : ∀ᵐ y ∂volume, Tendsto (fun n => F n y) atTop (𝓝 (U y)))
    {f : StrongDual ℝ G}
    (hCut : Tendsto (fun n => (toDual ℝ State (F n)).comp J) atTop (𝓝 f)) :
    let q : X → ℝ := fun x => ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * U y
    ∃ (lift : State →L[ℝ] G) (D : StrongDual ℝ G →L[ℝ] State),
      (J).comp lift = @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t ∧
      (∀ (g : StrongDual ℝ G) (v : State), ⟪D g, v⟫_ℝ = g (lift v)) ∧
      q =ᵐ[volume] (D f : X → ℝ) ∧ Continuous q ∧
      (∀ x, Integrable (fun y => @configurationHarmonicMehler N M ωx ωy t x y * U y)) := by
  intro q
  let heat : Op := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t
  let P : ℕ → X → ℝ := fun n x =>
    ∫ y, @configurationHarmonicMehler N M ωx ωy t x y * F n y
  have hP (n : ℕ) : P n =ᵐ[volume] (heat (F n) : X → ℝ) :=
    @native_harmonicHeat_ae_eq_row_of_pair_bound N M ωx ωy s w hw hKato hrel hx hy hs
      A T R hR hA hT hPos hCompact t ht (F n) (hSector n) B hB (hF n)
  have hRows :
      (∀ x : X, Tendsto (fun n => P n x) atTop (𝓝 (q x))) ∧ Continuous q ∧
      (∀ x : X, Integrable (fun y => @configurationHarmonicMehler N M ωx ωy t x y * U y)) :=
    harmonicRow_limit_regular (N := N) (M := M) (ωx := ωx) (ωy := ωy) (t := (t : ℝ))
      hx hy ht hw hKato (fun n => (F n : X → ℝ)) U
      (fun n => Lp.aestronglyMeasurable (F n)) hB hUm hU hF hLim
  exact exists_graphDual_row_of_Lp_limit (μ := (volume : Measure X)) (W := G)
    (S := (antisymmetricConfigurationSubmodule N M : Set State)) J heat F f P q
    (@exists_native_heat_limit_of_form_cutoffs N M ωx ωy s w hrel T R hR hPos hCompact
      t ht F f hCut)
    hP hRows

end C187.PassB
