/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11PhysicalForcing
public import LeanPool.C187.C187Eq11ShortTimeTransfer
public import LeanPool.C187.C187PhysicalCutoffPathSign

/-! The same literal uncut Mehler rows have the manuscript's integrated
short-time Kato control. -/

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ENNReal NNReal InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

/-- The exact zero-coupling Eq. (9) readback on square-integrable terminals. -/
def ZeroHeatPathReadback (w : KatoPlane → ℝ) (heat : ℝ≥0 → Op) : Prop :=
  ∀ (v : State), v ∈ antisymmetricConfigurationSubmodule N M →
    ∀ F : Z → ℝ, ((v : X → ℝ) =ᵐ[volume] fun x => F (labeledPositions x)) →
    ∀ (t : ℝ≥0), 0 < (t : ℝ) →
      let P : X → ℝ := fun x => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t
        (fun q : Z => boundedCutoffPathTrap (N + M) ωx ωy q + (0 : ℝ) * pairPotential w q) F
      Continuous P ∧ P =ᵐ[volume] (heat t v : X → ℝ)

attribute [local irreducible] oscillatorHilbertState compactResolventHeat
  continuousConfigBrownianFeynmanKacValue in
/-- The positive-time uncut harmonic rows have uniform control of the
integrated absolute value near time zero. The exact Eq. (9) path readback
identifies both continuous cutoff representatives before removing the cutoff. -/
theorem physical_pair_harmonicRow_short_bound
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (hPath : @ZeroHeatPathReadback N M ωx ωy w
      (@compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s))
    (x₀ : G) {φ : X → ℝ} (hφm : Measurable φ)
    (hRep : (J x₀ : X → ℝ) =ᵐ[volume] φ)
    {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ y, |φ y| ≤ B)
    (f : StrongDual ℝ G)
    (hf : ∀ y : G, f y = physicalPairFormValue w (J x₀) (J y)) :
    ∀ (x : X) (δ : ℝ),
      (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |∫ y, @configurationHarmonicMehler N M ωx ωy t x y *
        (@configurationPairWeight N M w y * φ y)|) ≤
        ENNReal.ofReal B * configurationKato (N + M) w δ := by
  let e : X ≃ᵐ Z := labeledPositionEquiv N M
  let V (a : Z) := boundedCutoffPathTrap (N + M) ωx ωy a + (0 : ℝ) * pairPotential w a
  let W : X → ℝ := @configurationPairWeight N M w
  let u (y : X) := W y * φ y
  let Fpath (n : ℕ) (a : Z) : ℝ :=
    if |pairPotential w a| ≤ (n : ℝ) then pairPotential w a * φ (e.symm a) else 0
  have hrel : PhysicalRelativePairBound N M w := physicalRelativePairBound_of_kato hw hKato
  obtain ⟨F, hF, _⟩ := @exists_physical_forcing_cutoff N M ωx ωy w hw hrel x₀ f hf
  have hSector (n : ℕ) : F n ∈ antisymmetricConfigurationSubmodule N M :=
    @physical_forcing_cutoff_mem_sector N M ωx ωy w hw heven hrel x₀ n (F n) (hF n)
  have hExact (n : ℕ) : (F n : X → ℝ) =ᵐ[volume] fun y =>
      if |W y| ≤ (n : ℝ) then u y else 0 := by
    filter_upwards [hF n, hRep] with y hy hφy
    change F n y = if |W y| ≤ (n : ℝ) then W y * J x₀ y else 0 at hy
    rw [hy, hφy]
  have hCoord (x : X) : e x = labeledPositions x := labeledPositionEquiv_apply x
  have hInput (n : ℕ) : (F n : X → ℝ) =ᵐ[volume] fun y => Fpath n (labeledPositions y) := by
    filter_upwards [hExact n] with y hy
    rw [hy, ← hCoord y]
    have hWeight : pairPotential w (e y) = W y := by rw [hCoord]; rfl
    simp only [Fpath, hWeight, e.symm_apply_apply, u]
  have hDom (y : X) : |u y| ≤ B * |W y| := by
    dsimp [u]
    rw [abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hφ y) (abs_nonneg _)
  have hBound (n : ℕ) : ∀ᵐ y ∂volume, |F n y| ≤ B * |W y| := by
    filter_upwards [hExact n] with y hy
    rw [hy]
    split_ifs
    · exact hDom y
    · simpa only [abs_zero] using mul_nonneg hB (abs_nonneg (W y))
  have hLim : ∀ᵐ y ∂volume, Tendsto (fun n => F n y) atTop (𝓝 (u y)) := by
    filter_upwards [ae_all_iff.2 hExact] with y hy
    obtain ⟨n, hn⟩ := exists_nat_ge |W y|
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m hm => ?_)
    have hle : |W y| ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr hm)
    simpa only [hle, ite_true] using (hy m).symm
  have hFm (n : ℕ) : Measurable (Fpath n) := by
    have hmeas : Measurable (pairPotential (L := N + M) w) := measurable_pairPotential hw
    unfold Fpath
    exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hmeas) measurable_const)
      (hmeas.mul (hφm.comp e.symm.measurable)) measurable_const
  have hFpBound (n : ℕ) (a : Z) : |Fpath n a| ≤ B * |pairPotential w a| := by
    unfold Fpath
    split_ifs
    · rw [abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hφ (e.symm a)) (abs_nonneg _)
    · simpa only [abs_zero] using mul_nonneg hB (abs_nonneg (pairPotential w a))
  have hVm : Measurable V := by
    simpa [V] using (continuous_boundedCutoffPathTrap (N + M) ωx ωy).measurable
  have hV (a : Z) : 0 ≤ V a := by simpa [V] using boundedCutoffPathTrap_nonneg (N + M) ωx ωy a
  refine @harmonicRow_short_bound_of_cutoff_path_match N M ωx ωy hx hy w hw hKato
    V hVm hV (fun n => (F n : X → ℝ)) Fpath u B hB
    (fun n => Lp.aestronglyMeasurable (F n)) hFm hBound hFpBound hLim ?_
  intro t ht n a
  let t₀ := t.toNNReal
  have htEq : (t₀ : ℝ) = t := Real.coe_toNNReal _ ht.le
  have ht₀ : 0 < (t₀ : ℝ) := htEq ▸ ht
  let heat := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t₀
  let P (x : X) := ∫ y, @configurationHarmonicMehler N M ωx ωy t₀ x y * F n y
  have hLeft : P =ᵐ[volume] (heat (F n) : X → ℝ) :=
    @native_harmonicHeat_ae_eq_row_of_pair_bound N M ωx ωy s w hw hKato hrel hx hy hs
      A T R hR hA hT hPos hCompact t₀ ht₀ (F n) (hSector n) B hB (hBound n)
  have hLc : Continuous P :=
    (@configurationHarmonicMehler_action_regular N M ωx ωy t₀ hx hy ht₀ w hw hKato
      (F n : X → ℝ) (Lp.aestronglyMeasurable (F n)) B hB (hBound n)).2.1
  have hRight := hPath (F n) (hSector n) (Fpath n) (hInput n) t₀ ht₀
  have hRows : P = fun x => continuousConfigBrownianFeynmanKacValue (labeledPositions x) t₀ V
      (Fpath n) :=
    Measure.eq_of_ae_eq (hLeft.trans hRight.2.symm) hLc hRight.1
  have hEqA : labeledPositions (e.symm a) = a := (hCoord (e.symm a)).symm.trans
      (e.apply_symm_apply a)
  have h := (congrFun hRows (e.symm a)).symm
  simpa only [P, hEqA, htEq] using h

end C187.PassB
