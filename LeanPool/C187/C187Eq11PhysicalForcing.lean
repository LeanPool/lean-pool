/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11NativeRowReadback
public import LeanPool.C187.C187PhysicalKatoAdapter

/-! Positive-time Mehler readback of the actual all-pair forcing, at the
scope of a bounded representative of the native physical graph state. -/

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

private theorem dominated_cutoff_row {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (F : ℕ → Y → ℝ) (W φ : Y → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hφ : ∀ y, |φ y| ≤ B)
    (hExact : ∀ n, F n =ᵐ[μ] fun y => if |W y| ≤ (n : ℝ) then W y * φ y else 0) :
    (∀ᵐ y ∂μ, |W y * φ y| ≤ B * |W y|) ∧
      (∀ n, ∀ᵐ y ∂μ, |F n y| ≤ B * |W y|) ∧
      (∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (W y * φ y))) := by
  have hDom (y : Y) : |W y * φ y| ≤ B * |W y| := by
    rw [abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hφ y) (abs_nonneg _)
  refine ⟨ae_of_all _ hDom, ?_, ?_⟩
  · intro n
    filter_upwards [hExact n] with y hy
    rw [hy]
    split_ifs
    · exact hDom y
    · simpa only [abs_zero] using mul_nonneg hB (abs_nonneg (W y))
  · filter_upwards [ae_all_iff.2 hExact] with y hy
    obtain ⟨n, hn⟩ := exists_nat_ge |W y|
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m hm => ?_)
    have hle : |W y| ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr hm)
    simpa only [hle, ite_true] using (hy m).symm

private theorem apply_dominated_cutoff {Y E : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (view : E → Y → ℝ) (W φ₀ φ : Y → ℝ) (hRep : φ₀ =ᵐ[μ] φ) {B : ℝ}
    (hB : 0 ≤ B) (hφ : ∀ y, |φ y| ≤ B)
    {Q : (ℕ → E) → Prop} {P : Prop}
    (hCut : ∃ F : ℕ → E,
      (∀ n, view (F n) =ᵐ[μ] fun y => if |W y| ≤ (n : ℝ) then W y * φ₀ y else 0) ∧ Q F)
    (finish : ∀ F : ℕ → E,
      (∀ n, view (F n) =ᵐ[μ] fun y => if |W y| ≤ (n : ℝ) then W y * φ₀ y else 0) →
      Q F → (∀ᵐ y ∂μ, |W y * φ y| ≤ B * |W y|) →
      (∀ n, ∀ᵐ y ∂μ, |view (F n) y| ≤ B * |W y|) →
      (∀ᵐ y ∂μ, Tendsto (fun n => view (F n) y) atTop (𝓝 (W y * φ y))) → P) : P := by
  obtain ⟨F, hF, hQ⟩ := hCut
  have hExact (n : ℕ) : view (F n) =ᵐ[μ] fun y =>
      if |W y| ≤ (n : ℝ) then W y * φ y else 0 := by
    filter_upwards [hF n, hRep] with y hy hr
    rw [hy, hr]
  obtain ⟨hDom, hBound, hLim⟩ := dominated_cutoff_row (fun n => view (F n)) W φ hB hφ hExact
  exact finish F hF hQ hDom hBound hLim

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
/-- For the native physical all-pair form applied to a bounded physical state,
the literal uncut Mehler integral is the continuous representative at each
positive time, even when the uncut forcing is outside L². -/
theorem exists_native_harmonicMehler_of_physical_pair_forcing
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (x₀ : G) {φ : X → ℝ} (hφm : Measurable φ)
    (hRep : (J x₀ : X → ℝ) =ᵐ[volume] φ)
    {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ y, |φ y| ≤ B)
    (f : StrongDual ℝ G)
    (hf : ∀ y : G, f y = physicalPairFormValue w (J x₀) (J y))
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    let q : X → ℝ := fun x => ∫ y,
      @configurationHarmonicMehler N M ωx ωy t x y * (@configurationPairWeight N M w y * φ y)
    ∃ (lift : State →L[ℝ] G) (D : StrongDual ℝ G →L[ℝ] State),
      (J).comp lift = @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t ∧
      (∀ (g : StrongDual ℝ G) (v : State), ⟪D g, v⟫_ℝ = g (lift v)) ∧
      q =ᵐ[volume] (D f : X → ℝ) ∧ Continuous q ∧
      (∀ x, Integrable (fun y =>
        @configurationHarmonicMehler N M ωx ωy t x y * (@configurationPairWeight N M w y * φ
            y))) := by
  intro q
  let W : X → ℝ := @configurationPairWeight N M w
  let U (y : X) : ℝ := W y * φ y
  have hrel : PhysicalRelativePairBound N M w := physicalRelativePairBound_of_kato hw hKato
  have hUm : AEStronglyMeasurable U volume :=
    ((measurable_configurationPairWeight hw).mul hφm).aestronglyMeasurable
  refine apply_dominated_cutoff (fun v : State => (v : X → ℝ)) W (J x₀ : X → ℝ) φ hRep hB hφ
    (@exists_physical_forcing_cutoff N M ωx ωy w hw hrel x₀ f hf) ?_
  intro F hF hCut hDom hBound hLim
  have hSector (n : ℕ) : F n ∈ antisymmetricConfigurationSubmodule N M :=
    @physical_forcing_cutoff_mem_sector N M ωx ωy w hw heven hrel x₀ n (F n) (hF n)
  exact @exists_native_formDual_heat_ae_eq_uncut_harmonicRow N M ωx ωy s w hw hKato
    hrel hx hy hs A T R hR hA hT hPos hCompact t ht F U hSector B hB hUm
    hDom hBound hLim f hCut

end C187.PassB
