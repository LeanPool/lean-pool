/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Slicing
public import LeanPool.SolaUnique.Paper.Existence.Tail

import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Limit
import LeanPool.SolaUnique.Paper.Prelim.Qc.BorelVersion

/-! # Sharp: Step2 -/

public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

namespace PLaplace.Paper.lem_sharp

private theorem diffuse_rep_measurable {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ)) (μd : SignedMeasure ↥(P.carrier Ω))
    (hd : ∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
      μd.totalVariation E = 0)
    {u ut : (Fin n → ℝ) → ℝ}
    (hu : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x))
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) :
    AEMeasurable (fun x : ↥(P.carrier Ω) => ut x) μd.totalVariation := by
  have hm (k : ℝ) (hk : 0 < k) :
      AEMeasurable (fun x : ↥(P.carrier Ω) => trunc k hk (ut x)) μd.totalVariation := by
    obtain ⟨w, hw⟩ := htr k hk
    have hbdd : MemLp (fun x => trunc k hk (u x)) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      memLp_top_of_bound ((continuous_trunc k hk).comp_aestronglyMeasurable hu.aestronglyMeasurable)
        k (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_trunc_le_height k hk (u x))
    obtain ⟨f, hf, _, _, huniq⟩ :=
      lem_qc.borel_version p hp hpn P Ω hΩb hΩc hΩL w (hbdd.ae_eq hw.symm)
    have hq := huniq _ (hut k hk w hw)
    have ha : ∀ᵐ x : ↥(P.carrier Ω) ∂μd.totalVariation, f x = trunc k hk (ut x) := by
      apply ae_of_isPolar_exception hd
      have heq : Subtype.val '' {x : ↥(P.carrier Ω) | ¬ f x = trunc k hk (ut x)} =
          {x | x ∈ P.carrier Ω ∧ ¬ f x = trunc k hk (ut x)} := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.property, hy⟩
        · rintro ⟨hx, h⟩
          exact ⟨⟨x, hx⟩, h, rfl⟩
      rw [heq]
      exact hq
    exact (hf.comp measurable_subtype_coe).aemeasurable.congr ha
  refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter ℕ)
    (fun m => hm ((m : ℝ) + 1) (Nat.cast_add_one_pos m)) (ae_of_all _ fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop.2 fun b => ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop b)).mono
      fun _ h => h.trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [hlim.eventually (eventually_ge_atTop |ut (x : Fin n → ℝ)|)] with m h
  exact (T6_trunc_eq_self _ (Nat.cast_add_one_pos m) h).symm

private theorem memLp_restrict_of_energy_bound {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {A : Set (Fin n → ℝ)} {p : ℝ} (hp : 0 < p) {Du : (Fin n → ℝ) → (Fin n → ℝ)}
    (hDu : AEStronglyMeasurable Du μ)
    (hfin : (∫⁻ x in A, ENNReal.ofReal (len (Du x) ^ p) ∂μ) < ⊤) :
    MemLp (fun x => (WithLp.toLp 2 (Du x) : EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p)
      (μ.restrict A) := by
  have hm := (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_aestronglyMeasurable
    (hDu.mono_measure (Measure.restrict_le_self (s := A)))
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hm).2
  rw [ENNReal.toReal_ofReal hp.le]
  simpa only [← ofReal_norm, norm_ofLp_eq_len, WithLp.ofLp_toLp,
    ENNReal.ofReal_rpow_of_nonneg (len_nonneg _) hp.le] using hfin

/-- `lem:sharp#step2`. The energy and load-gradient densities vanish where
the weak gradient is zero and are integrable below every positive height. There is one null set
for both signs and densities, and a countable exceptional set of atom heights. In the slice
families, `i = true` denotes the energy, and `s = true` denotes the positive sign. -/
theorem step2 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hB : IsCaratheodory Ω B)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (μ : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (hsol : match P, μ, L with
      | .dirichlet, μ, L => ∃ g : TraceSpace Ω hΩb hΩL p,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn B μ L g u
      | .neumann, μ, L => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn B μ L u)
    (_hMean : P = .neumann → ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0)
    (Du : (Fin n → ℝ) → (Fin n → ℝ)) (hDu : MemSobolev Ω 1 le_rfl u Du)
    (ut : (Fin n → ℝ) → ℝ)
    (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω))
    (hdec : IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm)
    (Gℒ : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    let m := volume.restrict (Ω : Set (Fin n → ℝ))
    let ρ (i : Bool) (x : Fin n → ℝ) :=
      dot (if i then B x (Du x) else WithLp.ofLp (Gℒ x)) (Du x)
    let Z' := {k : ℝ | 0 < k ∧
      (0 < μd.totalVariation {x | |ut (x : Fin n → ℝ)| = k} ∨ 0 < m {x | |u x| = k})}
    (∀ i, AEMeasurable (ρ i) m ∧
      (∀ k > 0, IntegrableOn (ρ i) {x | |u x| < k} m) ∧
      ∀ x, Du x = 0 → ρ i x = 0) ∧
    ∃ (Z : Set ℝ) (Θ : Bool → Bool → ℝ → ℝ) (S : Bool → Bool → ℝ → SignedMeasure Ω),
      Z ⊆ Ioi 0 ∧ volume Z = 0 ∧ Z'.Countable ∧
      (∀ i s, LocallyIntegrableOn (Θ i s) (Ioi 0) volume ∧ (∀ k > 0, 0 ≤ Θ i s k) ∧
        (∀ k ∈ Ioi (0 : ℝ) \ Z,
          (∀ φ : Ω →ᵇ ℝ,
            Tendsto (lem_slicing.stripAverage (lem_slicing.domainVolume Ω)
                (fun x : Ω => (if s then 1 else -1) * u x) (fun x => φ x * ρ i x) k)
              (𝓝[>] 0) (𝓝 (∫ᵛ x, φ x ∂<•(S i s k)))) ∧
          (S i s k).totalVariation univ ≤ ENNReal.ofReal (Θ i s k)) ∧
        ∀ k₁ k₂ : ℝ, 0 < k₁ → k₁ < k₂ →
          (∫ k in k₁..k₂, Θ i s k) =
            ∫ x in (fun x : Ω => (if s then 1 else -1) * u x) ⁻¹' Ioo k₁ k₂, |ρ i x|
              ∂lem_slicing.domainVolume Ω) ∧
      AEMeasurable (fun x : ↥(P.carrier Ω) => ut x) μd.totalVariation := by
  classical
  intro m ρ Z'
  have hp1 : 1 < p := one_lt_two.trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hU : SatisfiesAbsoluteRenormalizedConditions P Ω hΩb hΩL p hp hpn B μ L u := by
    cases P with
    | dirichlet => exact hsol.choose_spec.1
    | neumann => exact hsol
  have ht := lem_tail P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth μ L u hsol
  obtain ⟨Cu, hCu⟩ := ht.1
  have hmfin : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hH : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hUmeas : AEStronglyMeasurable Du m := hDu.2.1.aestronglyMeasurable
  have hBmeas := aestronglyMeasurable_caratheodory_comp hB hUmeas
  have hGℒmeas := (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable Gℒ)
  have hmeas (i : Bool) : AEMeasurable (ρ i) m := by
    cases i
    · exact (continuous_dot.comp_aestronglyMeasurable (hGℒmeas.prodMk hUmeas)).aemeasurable
    · exact (continuous_dot.comp_aestronglyMeasurable (hBmeas.prodMk hUmeas)).aemeasurable
  have hzero (i : Bool) : ∀ x, Du x = 0 → ρ i x = 0 := by
    intro x hx
    dsimp [ρ]
    rw [hx, dot_zero]
  have hi (i : Bool) (k : ℝ) (hk : 0 < k) : IntegrableOn (ρ i) {x | |u x| < k} m := by
    let A : Set (Fin n → ℝ) := {x | |u x| < k}
    have hfin := ((hCu Du hDu).2 k hk).trans_lt ENNReal.ofReal_lt_top
    have hg := memLp_restrict_of_energy_bound hp0 hUmeas hfin
    have hmf : IsFiniteMeasure (m.restrict A) := inferInstance
    have hf : MemLp (fun x => (WithLp.toLp 2 (B x (Du x)) : EuclideanSpace ℝ (Fin n)))
        (ENNReal.ofReal (p / (p - 1))) (m.restrict A) := by
      have hh := memLp_flux hp1 (fun z => (hB.1 z).mono_measure Measure.restrict_le_self)
        (ae_restrict_of_ae hB.2) (memLp_const (1 : ℝ))
        (ae_restrict_of_ae (hgrowth.mono fun x hx z => (hx z z z).1)) hg
      exact hh
    let E := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
    have hg' := E.comp_memLp' hg
    cases i
    · exact integrable_dot ((E.comp_memLp' (Lp.memLp Gℒ)).mono_measure
        Measure.restrict_le_self) hg'
    · exact integrable_dot (E.comp_memLp' hf) hg'
  refine ⟨fun i => ⟨hmeas i, hi i, hzero i⟩, ?_⟩
  have hemb := MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  have hpres : MeasurePreserving (Subtype.val : Ω → Fin n → ℝ) (lem_slicing.domainVolume Ω) m :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe Ω.isOpen.measurableSet volume⟩
  have hslices (i s : Bool) := lem_slicing Ω u Du hDu (if s then 1 else -1)
    (by cases s <;> simp) (fun x => ρ i x)
    ((aemeasurable_restrict_iff_comap_subtype Ω.isOpen.measurableSet).1 (hmeas i))
    (fun k hk => (hpres.integrableOn_comp_preimage hemb).2 (hi i k hk))
    (ae_of_all _ fun x => hzero i x)
  choose Z Θ hZ hZn hΘ hΘ₀ hExists hmass using hslices
  let S (i s : Bool) (k : ℝ) : SignedMeasure Ω :=
    if h : k ∈ Ioi (0 : ℝ) \ Z i s then (hExists i s k h).choose else 0
  have htr : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[m] (fun x => trunc k hk (u x)) := by
    obtain ⟨_, _, _, _, _, _, _, htr, _⟩ := hU.2
    exact htr
  have hUt := diffuse_rep_measurable P Ω hΩb hΩc hΩL p hp hpn μd hdec.2.1 hU.1 htr hut
  have hcount : Z'.Countable := by
    have ht := Measure.countable_meas_level_set_pos₀
      (continuous_abs.measurable.comp_aemeasurable hUt).nullMeasurable
    have hu := Measure.countable_meas_level_set_pos₀
      (continuous_abs.measurable.comp_aemeasurable hU.1).nullMeasurable
    exact (ht.union hu).mono fun _ hk => hk.2
  refine ⟨⋃ i, ⋃ s, Z i s, Θ, S, ?_, ?_, hcount, fun i s => ⟨hΘ i s, hΘ₀ i s, ?_, hmass i s⟩, hUt⟩
  · exact iUnion_subset fun i => iUnion_subset (hZ i)
  · exact measure_iUnion_null fun i => measure_iUnion_null (hZn i)
  · intro k hk
    have hgood : k ∈ Ioi (0 : ℝ) \ Z i s :=
      ⟨hk.1, fun h => hk.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨s, h⟩⟩)⟩
    simpa only [S, dite_eq_left hgood] using (hExists i s k hgood).choose_spec

end PLaplace.Paper.lem_sharp

end
