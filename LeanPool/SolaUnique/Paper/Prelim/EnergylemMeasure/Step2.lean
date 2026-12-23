/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyPairing
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn

import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure.BoundedSmoothTests
import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure.Step1
import LeanPool.SolaUnique.Paper.Prelim.Qc.WholePrecise
import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension

/-! # Energylem Measure: Step2 -/

public section

open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ContDiff

namespace PLaplace.Paper.energylem_measure

private theorem bounded_approximation {n : ℕ} (P : Problem) (Ω : Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} (hp : 2 < p) (hpn : p < n) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∀ w : P.testSubmodule Ω p,
      MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∃ (φ : ℕ → (Fin n → ℝ) → ℝ) (t : ℕ → P.testSubmodule Ω p)
        (s : ℕ → SobolevSpace (⊤ : Opens (Fin n → ℝ)) p)
        (W : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p),
        (∀ i, P.IsSmoothTest Ω (φ i) ∧
          (∀ x, |φ i x| ≤ (eLpNorm (w : SobolevSpace Ω p).value ⊤
            (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal) ∧
          (t i : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ i ∧
          (s i).value =ᵐ[volume] φ i) ∧
        W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value ∧
        Tendsto t atTop (𝓝 w) ∧ Tendsto s atTop (𝓝 W) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  intro w hw
  obtain ⟨hNeu, hDir⟩ := bounded_smooth_tests Ω hΩb hΩc hΩL p hp hpn
  cases P with
  | dirichlet =>
    obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
    obtain ⟨ψ, _, level, t, _, _, _, ht, hlim, hZlim⟩ := hDir Z (fun v => (hZ v).1) w hw
    let M := (eLpNorm (w : SobolevSpace Ω p).value ⊤
      (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal
    let φ (i : ℕ) := mollifyAtLevel (level i) (fun x => max (-M) (min (ψ i x) M))
    refine ⟨φ, t, fun i => Z (t i), Z w, fun i => ?_, ?_, hlim, hZlim⟩
    · obtain ⟨hs, hc, hsub, hb, hv, hvs⟩ := ht i
      exact ⟨⟨hs, hc, hsub⟩, hb, hv, hvs⟩
    · filter_upwards [ae_restrict_of_ae (hZ w).1, ae_restrict_mem Ω.isOpen.measurableSet]
        with x hx hxΩ
      rwa [indicator_of_mem hxΩ] at hx
  | neumann =>
    obtain ⟨E, _, _, hE⟩ := exists_reflection_extension Ω hΩb hΩL p
    obtain ⟨s, t, ht, hslim, htlim⟩ := hNeu E (fun v => (hE v).1)
      (fun v => (hE v).2.2.2.1) w.val hw _ EventuallyEq.rfl
    refine ⟨fun i => mollifyAtLevel i (E w.val).value, fun i => ⟨t i, Submodule.mem_top⟩, s, E
        w.val, fun i => ?_,
      (hE w.val).1, ?_, hslim⟩
    · exact ⟨(ht i).1, (ht i).2.1, (ht i).2.2.2, (ht i).2.2.1⟩
    · exact tendsto_subtype_rng.2 htlim

/-- `energylem-measure#step2`. On a bounded test in the energy space,
the energy pairing is the signed integral of every quasi continuous representative. -/
theorem step2 {n : ℕ} (P : Problem) (Ω : Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (μ : SignedMeasure ↥(P.carrier Ω)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    IsEnergyMeasure P Ω hΩb p μ →
    ∀ L : P.testSubmodule Ω p →L[ℝ] ℝ, IsEnergyPairing P Ω hΩb hΩL p μ L →
    ∀ w : P.testSubmodule Ω p,
      MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
    ∀ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hΩb hΩL (w : SobolevSpace Ω p) f →
      μ.Integrable (fun x => f (x : Fin n → ℝ)) ∧ L w = ∫ᵛ x, f (x : Fin n → ℝ) ∂<•μ := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  intro hμ L hL w hw f hf
  have hp₁ := one_lt_two.trans hp
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  obtain ⟨φ, t, s, W, hφ, hW, ht, hs⟩ := bounded_approximation P Ω hΩb hΩc hΩL hp hpn w hw
  have hsc (i : ℕ) : Continuous (φ i) := by
    cases P
    · exact (hφ i).1.1.continuous
    · exact (show ContDiff ℝ ∞ (φ i) from (hφ i).1).continuous
  obtain ⟨⟨F, hF, _⟩, _⟩ := lem_qc.whole_precise hp hpn W
  obtain ⟨k, hk, hqe⟩ := Capacity.exists_subseq_qe_tendsto hn hp₁ hs hF
    (fun j => ⟨isQuasiContinuousOn_of_continuous hp₁ _ (hsc j), (hφ j).2.2.2.symm⟩)
  have heq := hf.2.2 W F hW hF
  have hpolar : IsPolar p (Subtype.val '' {x : ↥(P.carrier Ω) |
      ¬ Tendsto (fun j => φ (k j) x.val) atTop (𝓝 (f x.val))}) := by
    refine isPolar_mono ?_ (isPolar_union hp₁ heq hqe)
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : f x.val = F x.val
    · exact Or.inr ⟨mem_univ _, fun hl => hx (h ▸ hl)⟩
    · exact Or.inl ⟨x.property, h⟩
  have hS : MeasurableSet (P.carrier Ω) := by
    cases P
    · exact Ω.isOpen.measurableSet
    · exact isClosed_closure.measurableSet
  have hdiff (A : Set ↥(P.carrier Ω)) (hA : MeasurableSet A)
      (hAp : IsPolar p (Subtype.val '' A)) : μ.variation A = 0 := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact (step1 P Ω hΩb hΩc hΩL p hp hpn μ hμ A hA hAp).2.2
  have hlim := Capacity.ae_of_qe_of_diffuse hp₁ (P.carrier Ω) hS hdiff hpolar
  have : IsFiniteMeasure μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  let M := (eLpNorm (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal
  have hmeas (j : ℕ) : AEStronglyMeasurable (fun x : ↥(P.carrier Ω) => φ (k j) x.val) μ.variation :=
    ((hsc (k j)).comp continuous_subtype_val).aestronglyMeasurable
  have hbound (j : ℕ) : ∀ᵐ x : ↥(P.carrier Ω) ∂μ.variation, ‖φ (k j) x.val‖ ≤ M :=
    Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le ((hφ (k j)).2.1 x)
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim) M ?_, ?_⟩
  · filter_upwards [hlim] with x hx
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' hx.abs (fun j => (hφ (k j)).2.1 x)
  · have hI : Tendsto (fun j => ∫ᵛ x, φ (k j) x.val ∂<•μ) atTop
        (𝓝 (∫ᵛ x, f x.val ∂<•μ)) :=
      VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => M)
      hmeas (integrable_const M) hbound hlim
    have hLt : Tendsto (fun j => L (t (k j))) atTop (𝓝 (L w)) :=
      (L.continuous.tendsto w).comp (ht.comp hk.tendsto_atTop)
    have htest (j : ℕ) : L (t (k j)) = ∫ᵛ x, φ (k j) x.val ∂<•μ := by
      obtain ⟨v, hv, _, hval⟩ := hL _ (hφ (k j)).1
      have hv' := hv.trans (hφ (k j)).2.2.1.symm
      have he : v = t (k j) := by
        apply Subtype.ext
        exact X4_sobolev_ext (Lp.ext hv') (Lp.ext (sobolev_grad_ae_eq hv'))
      simpa only [he] using hval
    exact tendsto_nhds_unique (hLt.congr htest) hI

end PLaplace.Paper.energylem_measure

end
