/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsStrictlyConvergent
public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
import LeanPool.SolaUnique.Paper.Prelim.CapDec.Carriers
import LeanPool.SolaUnique.Paper.Prelim.Strict.LowerSemicontinuity
import LeanPool.SolaUnique.Paper.Prelim.Strict.PositiveTightness
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.DMOP.Predicates.Energy
import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! # Shifted: Strict -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported BoundedContinuousFunction

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}

private theorem shifted_narrow_tests {βs : ℕ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)} {β
    : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hβ : Tendsto βs atTop (𝓝 β)) (φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ)) :
    Tendsto (fun j => ∫ x, φ x ∂(βs j : Measure ↥(Problem.dirichlet.carrier Ω))) atTop
      (𝓝 (∫ x, φ x ∂(β : Measure ↥(Problem.dirichlet.carrier Ω)))) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hβ φ.toBoundedContinuousFunction

private theorem shifted_narrow_mass {βs : ℕ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)} {β :
    FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hβ : Tendsto βs atTop (𝓝 β)) :
    Tendsto (fun j => (βs j : Measure ↥(Problem.dirichlet.carrier Ω)) Set.univ) atTop (𝓝 ((β :
        Measure ↥(Problem.dirichlet.carrier Ω)) Set.univ)) := by
  simpa only [Function.comp_def, FiniteMeasure.ennreal_mass] using
    (ENNReal.continuous_coe.tendsto β.mass).comp hβ.mass

private theorem shifted_signed_integral (d : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (P M
    : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ)) :
    ∫ᵛ x, φ x ∂<•(d + (P : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure - (M :
        Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure) =
      (∫ᵛ x, φ x ∂<•d) + (∫ x, φ x ∂(P : Measure ↥(Problem.dirichlet.carrier Ω))) - ∫ x, φ x ∂(M
          : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  have hd : d.Integrable φ := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact φ.toBoundedContinuousFunction.integrable d.totalVariation
  have hP : (P : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure.Integrable φ := by
    simpa [VectorMeasure.Integrable] using (φ.continuous.integrable_of_hasCompactSupport
        φ.hasCompactSupport : Integrable φ (P : Measure ↥(Problem.dirichlet.carrier Ω)))
  have hM : (M : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure.Integrable φ := by
    simpa [VectorMeasure.Integrable] using (φ.continuous.integrable_of_hasCompactSupport
        φ.hasCompactSupport : Integrable φ (M : Measure ↥(Problem.dirichlet.carrier Ω)))
  rw [VectorMeasure.integral_sub_vectorMeasure (hd.add_vectorMeasure hP) hM,
    VectorMeasure.integral_add_vectorMeasure hd hP, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]

private theorem shifted_qe_finite (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (v : (Fin n → ℝ) → ℝ)
    (hv : IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) (vt : (Fin n → ℝ) → EReal)
    (hrep : DMOP.TruncationRep (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
      Ω hΩb p (by linarith) v G vt) :
    QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => vt x ≠ ⊤ ∧ vt x ≠ ⊥) := by
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hp₁ : 1 < p := by linarith
  let ρ := volume.restrict (Ω : Set (Fin n → ℝ))
  obtain ⟨ha, ⟨ν, Λ, κ, hν, hνΛ, hκ, hfield⟩, hvm, G₀, μd, μp, μm, hd, htr₀, hmom, hid⟩ := hv
  have hlevel (j : ℕ) : {x | |v x| < (j : ℝ) + 1}.indicator G =ᵐ[ρ]
      {x | |v x| < (j : ℝ) + 1}.indicator G₀ := by
    have hk : 0 < (j : ℝ) + 1 := Nat.cast_add_one_pos j
    obtain ⟨T, -, hTv, hTg, -⟩ := hrep.2.2.2.2 _ hk
    obtain ⟨W, -, hWv, hWg⟩ := htr₀ _ hk
    exact hTg.symm.trans ((sobolev_ofLp_grad_ae_eq (hTv.trans hWv.symm)).trans hWg)
  have hGG₀ : G =ᵐ[ρ] G₀ := by
    filter_upwards [ae_all_iff.2 hlevel] with x hx
    obtain ⟨j, hj⟩ := exists_nat_gt |v x|
    have hm : x ∈ {y | |v y| < (j : ℝ) + 1} := by change |v x| < (j : ℝ) + 1; linarith
    simpa only [Set.indicator_of_mem hm] using hx j
  have hrep₀ : DMOP.TruncationRep hn Ω hΩb p hp₁ v G₀ vt := by
    refine ⟨hvm, hrep.2.1.congr hGG₀, hrep.2.2.1, hrep.2.2.2.1, fun k hk => ?_⟩
    obtain ⟨T, -, hTv, -, hTqe⟩ := hrep.2.2.2.2 k hk
    obtain ⟨W, hW, hWv, hWg⟩ := htr₀ k hk
    exact ⟨W, hW, hWv, hWg, fun wt hwt hwtW => hTqe wt hwt (hwtW.trans (hWv.trans hTv.symm))⟩
  have htail : DMOP.IsTail hn Ω hΩb p hp₁ a₀ μd μp μm v G₀ vt := by
    refine ⟨hrep₀, hmom, ?_⟩
    intro w hw hwb k r wp wm hk hnr hwp hwm hwpb hwmb hwpc hwmc hpos hneg wt hwt hwtae
    refine hid w hw hwb k r wp wm hk hnr hwp hwm hwpb hwmb hwpc hwmc hpos hneg wt ⟨hwt, hwtae, ?_⟩
    intro W F hW hF
    exact Capacity.qe_eq_of_ae_eq hp₁ Ω hwt (DMOP.DP1_qc_mono hF.1 (Set.subset_univ _))
      (hwtae.trans (hW.symm.trans (hF.2.symm.filter_mono ae_restrict_le)))
  have hfinite := (DMOP.energy_and_qe_finite_of_isTail hn Ω hΩb p hp₁ hpn.le a₀ ν Λ κ
    ha hν (hν.trans_le hνΛ) hκ hfield μ μd μp μm hd htail).2
  change IsPolar p {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ ¬ (vt x ≠ ⊤ ∧ vt x ≠ ⊥)}
  refine isPolar_mono ?_ (show IsPolar p
    {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ ¬ (vt x ≠ ⊥ ∧ vt x ≠ ⊤)} from hfinite)
  rintro x ⟨hxΩ, hx⟩
  exact ⟨hxΩ, fun h => hx h.symm⟩

/-- `lem:shifted#strict`. The full sequence of lifted
level data converges strictly on the interior carrier. For each positive tolerance a single
compact set controls the variation of every member of the sequence. -/
theorem lem_shifted.strict {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (v : (Fin n → ℝ) → ℝ)
    (hv : IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) (vt : (Fin n → ℝ) → EReal)
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (μp μm : FiniteMeasure
        ↥(Problem.dirichlet.carrier Ω))
    (hdec : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩb μ μd μp μm)
    (hrep : DMOP.TruncationRep (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
      Ω hΩb p (by linarith) v G vt)
    (βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hlaws : DMOP.LevelLaws (by exact_mod_cast (show (2 : ℝ) ≤ n by linarith))
      Ω hΩb p (by linarith) a₀ μd μp μm v G vt βp βm)
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hα : ∀ m : ℕ, α m =
      μd.restrict {x | ((-(m : ℝ) : ℝ) : EReal) < vt (x : Fin n → ℝ) ∧
        vt (x : Fin n → ℝ) < ((m : ℝ) : EReal)} +
      (βp (m : ℝ) : Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure - (βm (m : ℝ) :
          Measure ↥(Problem.dirichlet.carrier Ω)).toSignedMeasure) :
    IsStrictlyConvergent Problem.dirichlet Ω hΩb α μ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : Set ↥(Problem.dirichlet.carrier Ω), IsCompact K ∧
        ∀ m : ℕ, (α m).totalVariation Kᶜ ≤ ENNReal.ofReal ε := by
  let E (m : ℕ) : Set ↥(Problem.dirichlet.carrier Ω) := {x | ((-(m : ℝ) : ℝ) : EReal) < vt (x :
      Fin n → ℝ) ∧
    vt (x : Fin n → ℝ) < ((m : ℝ) : EReal)}
  have hE (m : ℕ) : MeasurableSet (E m) :=
    (measurableSet_lt measurable_const hlaws.1).inter (measurableSet_lt hlaws.1 measurable_const)
  have hq := shifted_qe_finite Ω hΩb hΩL p hp hpn a₀ μ v hv G vt hrep
  have hpolar : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) | ¬ (vt x ≠ ⊤ ∧ vt
      x ≠ ⊥)}) :=
    isPolar_mono (by rintro x ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩) hq
  have hfiniteAE : ∀ᵐ x : ↥(Problem.dirichlet.carrier Ω) ∂μd.totalVariation, vt x ≠ ⊤ ∧ vt x ≠ ⊥ :=
    ae_of_isPolar_exception hdec.2.1 hpolar
  have hevent : ∀ᵐ x : ↥(Problem.dirichlet.carrier Ω) ∂μd.variation, ∀ᶠ m : ℕ in atTop, x ∈ E m
      := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    filter_upwards [hfiniteAE] with x hx
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop |(vt x).toReal|)] with m hm
    change |(vt x).toReal| < (m : ℝ) at hm
    rw [abs_lt] at hm
    change ((-(m : ℝ) : ℝ) : EReal) < vt x ∧ vt x < ((m : ℝ) : EReal)
    rw [← EReal.coe_toReal hx.1 hx.2]
    exact ⟨EReal.coe_lt_coe_iff.mpr hm.1, EReal.coe_lt_coe_iff.mpr hm.2⟩
  have hdconv (φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ)) :
      Tendsto (fun m => ∫ᵛ x, φ x ∂<•(μd.restrict (E m))) atTop (𝓝 (∫ᵛ x, φ x ∂<•μd)) := by
    simp_rw [← VectorMeasure.integral_indicator (hE _)]
    let : IsFiniteMeasure μd.variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      infer_instance
    refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun m => (φ.continuous.measurable.indicator (hE
          m)).aestronglyMeasurable)
      ⟨‖φ.toBoundedContinuousFunction‖, Eventually.of_forall fun m => Eventually.of_forall fun x
          => ?_⟩ ?_
    · by_cases hx : x ∈ E m
      · rw [Set.indicator_of_mem hx]
        exact BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction x
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact norm_nonneg _
    · filter_upwards [hevent] with x hx
      exact tendsto_const_nhds.congr' (hx.mono fun m hm => (Set.indicator_of_mem hm φ).symm)
  have hβp : Tendsto (fun m : ℕ => βp (m : ℝ)) atTop (𝓝 μp) :=
    hlaws.2.2.1.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hβm : Tendsto (fun m : ℕ => βm (m : ℝ)) atTop (𝓝 μm) :=
    hlaws.2.2.2.1.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hvague (φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ)) :
      Tendsto (fun m => ∫ᵛ x, φ x ∂<•(α m)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)) := by
    have hlim := ((hdconv φ).add (shifted_narrow_tests hβp φ)).sub (shifted_narrow_tests hβm φ)
    rw [hdec.1, shifted_signed_integral _ μp μm φ]
    exact hlim.congr fun m => by rw [hα m, shifted_signed_integral]
  have hTV (m : ℕ) (S : Set ↥(Problem.dirichlet.carrier Ω)) :
      (α m).totalVariation S ≤ μd.totalVariation S +
        (βp (m : ℝ) : Measure ↥(Problem.dirichlet.carrier Ω)) S + (βm (m : ℝ) : Measure
            ↥(Problem.dirichlet.carrier Ω)) S := by
    rw [hα m]
    refine (DMOP.DE1_totalVariation_approx_le _ _ _ _).trans ?_
    have hrestrict : SignedMeasure.totalVariation (μd.restrict (E m)) S ≤ μd.totalVariation S := by
      rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
        VectorMeasure.variation_restrict (hE m)]
      exact Measure.restrict_le_self S
    exact add_le_add (add_le_add hrestrict le_rfl) le_rfl
  have hmass : Tendsto (fun m => (α m).totalVariation Set.univ) atTop
      (𝓝 (μ.totalVariation Set.univ)) := by
    obtain ⟨hpos, hneg, -⟩ := cap_dec.carriers Problem.dirichlet Ω hΩb hΩc hΩL p hp hpn
      μ μd μp μm hdec
    have hsplit : μ.totalVariation Set.univ =
        μd.totalVariation Set.univ + (μp : Measure ↥(Problem.dirichlet.carrier Ω)) Set.univ +
            (μm : Measure ↥(Problem.dirichlet.carrier Ω)) Set.univ := by
      simp only [SignedMeasure.totalVariation, hpos, hneg, add_apply]
      ac_rfl
    have hupper := ((tendsto_const_nhds (x := μd.totalVariation Set.univ)).add
      (shifted_narrow_mass hβp)).add (shifted_narrow_mass hβm)
    apply tendsto_of_le_liminf_of_limsup_le
      (lem_strict.lower_semicontinuity Problem.dirichlet Ω hΩb α μ hvague)
    rw [hsplit, ← hupper.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun m => hTV m Set.univ)
  refine ⟨⟨hvague, hmass⟩, fun ε hε => ?_⟩
  have htight {βs : ℕ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)} {β : FiniteMeasure
      ↥(Problem.dirichlet.carrier Ω)} (hβ : Tendsto βs atTop (𝓝 β)) :=
    (lem_strict.positive_tightness Ω βs β (shifted_narrow_tests hβ) (shifted_narrow_mass hβ)).2
  have hε₃ : 0 < ε / 3 := by positivity
  let d : FiniteMeasure ↥(Problem.dirichlet.carrier Ω) := ⟨μd.totalVariation, inferInstance⟩
  obtain ⟨Kd, hKd, hd⟩ := htight (tendsto_const_nhds (x := d)) (ε / 3) hε₃
  obtain ⟨Kp, hKp, hpK⟩ := htight hβp (ε / 3) hε₃
  obtain ⟨Km, hKm, hmK⟩ := htight hβm (ε / 3) hε₃
  let K := Kd ∪ Kp ∪ Km
  refine ⟨K, (hKd.union hKp).union hKm, fun m => (hTV m Kᶜ).trans ?_⟩
  have hKdK : Kd ⊆ K := Set.subset_union_left.trans Set.subset_union_left
  have hKpK : Kp ⊆ K := Set.subset_union_right.trans Set.subset_union_left
  have hKmK : Km ⊆ K := Set.subset_union_right
  calc
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
      add_le_add (add_le_add ((measure_mono (Set.compl_subset_compl.mpr hKdK)).trans (hd m))
        ((measure_mono (Set.compl_subset_compl.mpr hKpK)).trans (hpK m)))
        ((measure_mono (Set.compl_subset_compl.mpr hKmK)).trans (hmK m))
    _ = _ := by
      rw [← ENNReal.ofReal_add hε₃.le hε₃.le,
        ← ENNReal.ofReal_add (add_nonneg hε₃.le hε₃.le) hε₃.le]
      congr 1
      ring

end PLaplace.Paper
