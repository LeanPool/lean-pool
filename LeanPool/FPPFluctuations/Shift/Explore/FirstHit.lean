/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.PassageBounds
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Curves.Subcurve
import Mathlib.Topology.Order.Compact

/-! First contact with a closed set preserves its arrival time under upper modification. -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory Filter
open IsotropicVariance.Infra
open scoped ENNReal NNReal

namespace FPPFluctuations.Shift

open Strip

private theorem exploration_passage_bound_of_firstHit
    {ρ σ : Pt 1 → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ)
    {K : Set (Pt 1)} (hK : IsClosed K) (heq : Set.EqOn ρ σ Kᶜ)
    {z y : Pt 1} (hy : y ∈ K) {d : ℝ≥0∞}
    (hd : ∀ x ∈ K, d ≤ Measurability.passageTime σ z x) :
    d ≤ Measurability.passageTime ρ z y := by
  refine le_iInf fun γ => le_iInf fun h0 => le_iInf fun h1 => ?_
  let hit := Icc (0 : ℝ) 1 ∩ γ.clamped ⁻¹' K
  have hc : IsCompact hit :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hK.preimage γ.continuous_clamped))
      inter_subset_left
  have h1' : (1 : ℝ) ∈ hit := by
    refine ⟨by simp, ?_⟩
    change γ.clamped 1 ∈ K
    rw [γ.clamped_eq (by simp), h1]
    exact hy
  obtain ⟨t, ht, hleast⟩ := hc.exists_isLeast ⟨1, h1'⟩
  have hx : γ.toFun t ∈ K := by
    have := ht.2
    rwa [mem_preimage, γ.clamped_eq ht.1] at this
  let δ := γ.subcurve 0 t le_rfl ht.1.1 ht.1.2
  have hcost : δ.cost σ = δ.cost ρ := by
    dsimp [δ]
    rw [γ.cost_subcurve hσ (a := 0) le_rfl ht.1.1 ht.1.2,
      γ.cost_subcurve hρ (a := 0) le_rfl ht.1.1 ht.1.2]
    apply setLIntegral_congr_fun_ae measurableSet_Icc
    have htne : ∀ᵐ s ∂γ.arcLengthMeasure, s ≠ t :=
      γ.arcLengthMeasure.ae_ne t
    filter_upwards [htne] with s hst hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.1.2⟩
    apply (heq ?_).symm
    intro hsK
    have hm : s ∈ hit := ⟨hs', by simpa only [mem_preimage, γ.clamped_eq hs'] using hsK⟩
    exact hst (hs.2.antisymm (hleast hm))
  refine (hd _ hx).trans ((Measurability.passageTime_le_cost σ δ
    ((γ.subcurve_start (a := 0) le_rfl ht.1.1 ht.1.2).trans h0)
    (γ.subcurve_end (a := 0) le_rfl ht.1.1 ht.1.2)).trans ?_)
  rw [hcost]
  dsimp [δ]
  rw [γ.cost_subcurve hρ (a := 0) le_rfl ht.1.1 ht.1.2]
  calc
    _ = ∫⁻ s in Icc (0 : ℝ) t, ρ (γ.clamped s) ∂γ.arcLengthMeasure := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro s hs
      exact congrArg ρ (γ.clamped_eq (Icc_subset_Icc le_rfl ht.1.2 hs)).symm
    _ ≤ _ := γ.cost_eq_lintegral_clamped ρ ▸ setLIntegral_le_lintegral _ _

private theorem exploration_ext_le {M n : ℝ} {ρ σ : Pt 1 → ℝ}
    (h : ∀ x ∈ strip n, ρ x ≤ σ x) (x : Pt 1) :
    Slab.extDensity (e1Slab 0 n) M ρ x ≤ Slab.extDensity (e1Slab 0 n) M σ x := by
  unfold Slab.extDensity Paper.Slab.density
  split_ifs with hx hy
  all_goals first | exact le_rfl | exact h x ((strip_eq_set n).symm ▸ hx)

theorem exploration_stripDist_mono {m M n : ℝ} {ρ σ : Pt 1 → ℝ}
    (hσ : DensityBounds m M σ) (h : ∀ x ∈ strip n, ρ x ≤ σ x)
    {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n) :
    stripDist M ρ n x y ≤ stripDist M σ n x y := by
  rw [strip_eq_set] at hx hy
  rw [stripDist, stripDist, Slab.passTime_eq_passageTime_extDensity _ _ _ hx hy,
    Slab.passTime_eq_passageTime_extDensity _ _ _ hx hy]
  let B : ℝ≥0 := ⟨M, hσ.upper_pos.le⟩
  have hb (z : Pt 1) :
      ENNReal.ofReal (Slab.extDensity (e1Slab 0 n) M σ z) ≤ (B : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (Slab.extDensity_le _ hσ.upper z)
  apply ENNReal.toReal_mono (Measurability.passageTime_ne_top hb x y)
  exact iInf_mono fun γ => iInf_mono fun _ => iInf_mono fun _ =>
    γ.cost_mono fun z => ENNReal.ofReal_le_ofReal (exploration_ext_le h z)

/-- A lower bound for all modified arrival times on a closed set is also a lower bound
for all original arrival times there, if the two densities coincide before first contact. -/
theorem exploration_stripDist_bound_of_firstHit {m M n : ℝ} {ρ σ : Pt 1 → ℝ}
    (hρ : DensityBounds m M ρ) (hσ : DensityBounds m M σ)
    {K : Set (Pt 1)} (hK : IsClosed K) (hKS : K ⊆ strip n) (heq : ∀ x ∈ strip n, x ∉ K → ρ x = σ x)
    {z : Pt 1} (hz : z ∈ strip n) (d : ℝ)
    (hd : ∀ x ∈ K, d ≤ stripDist M σ n z x) (y : Pt 1) (hy : y ∈ K) :
    d ≤ stripDist M ρ n z y := by
  let sl := e1Slab (m := 1) 0 n
  let α := fun x => ENNReal.ofReal (Slab.extDensity sl M ρ x)
  let β := fun x => ENNReal.ofReal (Slab.extDensity sl M σ x)
  have he (f : Pt 1 → ℝ) {x : Pt 1} (hx : x ∈ strip n) :
      stripDist M f n z x =
        (Measurability.passageTime (fun w => ENNReal.ofReal (Slab.extDensity sl M f w)) z x).toReal
        := by
    rw [strip_eq_set] at hz hx
    exact Slab.passTime_eq_passageTime_extDensity sl M f hz hx
  rw [he ρ (hKS hy)]
  by_cases hd0 : 0 ≤ d
  · have hα : Measurable α := (Slab.measurable_extDensity _ _ hρ.measurable).ennreal_ofReal
    have hβ : Measurable β := (Slab.measurable_extDensity _ _ hσ.measurable).ennreal_ofReal
    have heq' : Set.EqOn α β Kᶜ := by
      intro x hx
      by_cases hs : x ∈ sl.set
      · simp only [α, β, Slab.extDensity_of_mem _ _ _ hs, Paper.Slab.density,
          heq x ((strip_eq_set n).symm ▸ hs) hx]
      · simp only [α, β, Slab.extDensity_of_notMem _ _ _ hs]
    have hβd (x : Pt 1) (hx : x ∈ K) :
        ENNReal.ofReal d ≤ Measurability.passageTime β z x := by
      have hdx := hd x hx
      rw [he σ (hKS hx)] at hdx
      exact (ENNReal.ofReal_le_ofReal hdx).trans ENNReal.ofReal_toReal_le
    let B : ℝ≥0 := ⟨M, hρ.upper_pos.le⟩
    have hb (w : Pt 1) : α w ≤ (B : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (Slab.extDensity_le _ hρ.upper w)
    have h := ENNReal.toReal_mono (Measurability.passageTime_ne_top hb z y)
      (exploration_passage_bound_of_firstHit hα hβ hK heq' hy hβd)
    simpa only [ENNReal.toReal_ofReal hd0] using h
  · exact (le_of_not_ge hd0).trans ENNReal.toReal_nonneg

end FPPFluctuations.Shift
