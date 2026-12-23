/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Level.Step1
public import LeanPool.SolaUnique.Paper.Excess.Poincare

import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampTests
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! # Level: Step3 -/

public section

open MeasureTheory Filter Topology Set PLaplace.DMOP
open scoped ContDiff

namespace PLaplace.Paper

/-- `lem:level#step3`: the cutoff supported in the boundary strip. -/
noncomputable def levelBoundaryCutoff {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (s : ℝ) (x : Fin n → ℝ) : ℝ :=
  max (1 - (boundaryDist Ω x).toReal / s) 0

private theorem boundary_geometry {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hn : 0 < n) :
    (∃ K : NNReal, LipschitzWith K (fun x => (boundaryDist Ω x).toReal)) ∧
    (∀ x, boundaryDist Ω x ≠ ⊤) ∧
    (∀ x ∈ (Ω : Set (Fin n → ℝ)), 0 < (boundaryDist Ω x).toReal) ∧
    ∀ x ∈ frontier (Ω : Set (Fin n → ℝ)), (boundaryDist Ω x).toReal = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let F : Set E := e '' frontier (Ω : Set (Fin n → ℝ))
  have hΩne : (Ω : Set (Fin n → ℝ)) ≠ univ := by
    intro he
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact NormedSpace.unbounded_univ ℝ (Fin n → ℝ) (he ▸ hb)
  have hF : F.Nonempty := (nonempty_frontier_iff.2 ⟨hc.nonempty, hΩne⟩).image e
  have hFcl : IsClosed F := e.toHomeomorph.isClosedMap _ isClosed_frontier
  have hed (x y : Fin n → ℝ) : edist (e x) (e y) = ENNReal.ofReal (len (x - y)) := by
    rw [edist_dist, dist_eq_norm, ← map_sub, norm_symm_eq_len]
  have hDist (x : Fin n → ℝ) : boundaryDist Ω x = Metric.infEDist (e x) F := by
    unfold boundaryDist
    apply le_antisymm
    · refine Metric.le_infEDist.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [hed]
      exact iInf_le_of_le y (iInf_le _ hy)
    · refine le_iInf fun y => le_iInf fun hy => ?_
      rw [← hed]
      exact Metric.infEDist_le_edist_of_mem ⟨y, hy, rfl⟩
  have hDistR (x : Fin n → ℝ) : (boundaryDist Ω x).toReal = Metric.infDist (e x) F :=
    congrArg ENNReal.toReal (hDist x)
  have hLip := PiLp.lipschitzWith_toLp 2 (fun _ : Fin n => ℝ)
  refine ⟨⟨1 * (Fintype.card (Fin n) : NNReal) ^ (1 / (2 : ENNReal)).toReal, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [show (fun x => (boundaryDist Ω x).toReal) = (fun z => Metric.infDist z F) ∘ e
      from funext hDistR]
    exact (Metric.lipschitz_infDist_pt F).comp hLip
  · intro x
    rw [hDist]
    exact Metric.infEDist_ne_top hF
  · intro x hx
    rw [hDistR]
    refine (hFcl.notMem_iff_infDist_pos hF).1 ?_
    rintro ⟨y, hy, hyx⟩
    have hxy := e.injective hyx
    exact hy.2 (Ω.isOpen.interior_eq.symm ▸ (hxy ▸ hx))
  · intro x hx
    rw [hDistR]
    exact Metric.infDist_zero_of_mem ⟨x, hx, rfl⟩

private theorem cutoff_bound {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} (hs : 0 < s) {K : NNReal}
    (hK : LipschitzWith K (fun x : Fin n → ℝ => (boundaryDist Ω x).toReal)) :
    let η := levelBoundaryCutoff Ω s
    (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
    LipschitzWith ((Real.toNNReal s⁻¹) * K) η ∧
    (∀ x, s ≤ (boundaryDist Ω x).toReal → η x = 0) := by
  have hEq : levelBoundaryCutoff Ω s =
      (DL1_cut (-s) 0) ∘ (fun x => -(boundaryDist Ω x).toReal) := by
    funext x
    unfold levelBoundaryCutoff DL1_cut
    dsimp only [Function.comp_apply]
    have hx : 0 ≤ (boundaryDist Ω x).toReal := ENNReal.toReal_nonneg
    rw [zero_sub, neg_neg]
    have harg : (-(boundaryDist Ω x).toReal - -s) / s = 1 - (boundaryDist Ω x).toReal / s := by
      field_simp
      ring
    rw [harg, min_eq_right (by have := div_nonneg hx hs.le; linarith), max_comm]
  refine ⟨fun x => ⟨le_max_right _ _, max_le ?_ zero_le_one⟩, ?_, ?_⟩
  · have := div_nonneg (ENNReal.toReal_nonneg (a := boundaryDist Ω x)) hs.le
    linarith
  · rw [hEq]
    have hn : LipschitzWith K (fun x : Fin n → ℝ => -(boundaryDist Ω x).toReal) := hK.neg
    simpa only [zero_sub, neg_neg] using (DL1_lipschitz_cut (a := -s) (b := 0) (by
        linarith)).comp hn
  · intro x hx
    exact max_eq_right (sub_nonpos.2 ((le_div_iff₀ hs).2 (by simpa using hx)))

private theorem strip_integral_vanishes {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d f : X → ℝ} (hd : Measurable d) (hf : Integrable f μ)
    (Q : Set X) (hQ : MeasurableSet Q) (hpos : ∀ x ∈ Q, 0 < d x)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ => ∫ x in {x | x ∈ Q ∧ d x < c * s}, f x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  let J (s : ℝ) := {x | x ∈ Q ∧ d x < c * s}
  have hJ (s : ℝ) : MeasurableSet (J s) := hQ.inter (measurableSet_lt hd measurable_const)
  have hLim : Tendsto (fun s : ℝ => ∫ x, (J s).indicator f x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |f x|)
      (Eventually.of_forall fun s => (hf.indicator (hJ s)).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun x => ?_) hf.abs
      (ae_of_all _ fun x => ?_)
    · by_cases hx : x ∈ J s <;> simp [hx]
    · apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ Q
      · have hv : 0 < d x / c := div_pos (hpos x hx) hc
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv)] with s hs
        have hne : x ∉ J s := fun hs' =>
          (show d x < c * s from hs'.2).not_gt (by
            have := (lt_div_iff₀ hc).1 (show s < d x / c from hs)
            linarith)
        rw [indicator_of_notMem hne]
      · exact Eventually.of_forall fun s => (indicator_of_notMem (fun H : x ∈ J s => hx H.1) _).symm
  simpa only [integral_indicator (hJ _), integral_zero] using hLim

private theorem split_upper_restriction {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) {l k : ℝ} (hl : 0 ≤ l) (hk : l < k)
    (m mstar : SignedMeasure X)
    (hm : m.restrict {x | |f x| < k} = mstar.restrict {x | |f x| < k}) :
    m.restrict {x | l < f x} =
      mstar.restrict {x | l < f x ∧ f x < k} + m.restrict {x | k ≤ f x} := by
  let A := {x | l < f x}
  let B := {x | l < f x ∧ f x < k}
  let C := {x | k ≤ f x}
  let D := {x | |f x| < k}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  have hB : MeasurableSet B := hA.inter (measurableSet_lt hf measurable_const)
  have hC : MeasurableSet C := measurableSet_le measurable_const hf
  have hD : MeasurableSet D := measurableSet_lt (continuous_abs.measurable.comp hf) measurable_const
  have hBD : B ⊆ D := fun x hx => abs_lt.2 ⟨by linarith [hx.1], hx.2⟩
  have hAB : A = B ∪ C := by
    ext x
    change l < f x ↔ (l < f x ∧ f x < k) ∨ k ≤ f x
    constructor
    · intro hx
      rcases lt_or_ge (f x) k with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact h.1
      · exact hk.trans_le h
  have hDisj : Disjoint B C := Set.disjoint_left.2 fun _ hx hxc => hx.2.not_ge hxc
  have hBrest : m.restrict B = mstar.restrict B := by
    have h := congrArg (fun s : SignedMeasure X => s.restrict B) hm
    change (m.restrict D).restrict B = (mstar.restrict D).restrict B at h
    simpa [VectorMeasure.restrict_restrict, hD, hB, Set.inter_eq_left.2 hBD,
      Set.inter_eq_right.2 hBD] using h
  change m.restrict A = mstar.restrict B + m.restrict C
  rw [hAB, VectorMeasure.restrict_union hDisj hB hC, hBrest]

private theorem supported_signed_integral_le {X : Type*} [MeasurableSpace X]
    (m : SignedMeasure X) {S : Set X} (hS : MeasurableSet S) {f : X → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hzero : ∀ x ∉ S, f x = 0) :
    (∫ᵛ x, f x ∂<•m) ≤ m.totalVariation.real S := by
  have heq : (∫ᵛ x, f x ∂<•m) = ∫ᵛ x, f x ∂<•m.restrict S := by
    rw [← VectorMeasure.integral_indicator hS]
    apply VectorMeasure.integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hzero x hx]
  refine (le_abs_self _).trans ?_
  rw [heq]
  have h := Radon.R2_abs_integral_le (m.restrict S) (C := 1) zero_le_one hf
  rwa [one_mul, SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict hS,
    measureReal_restrict_apply MeasurableSet.univ, univ_inter,
    ← SignedMeasure.totalVariation_eq_variation] at h

private theorem level_boundary_mass_limit {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (u : (Fin n → ℝ) → ℝ) (ut : (Fin n → ℝ) → ℝ) (_hutm : Measurable ut)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (m : ℝ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (M₀ : ℝ)
    (V : zeroTraceSubspace Ω p)
    (hV : (V : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc ℓ (by exact_mod_cast (zero_lt_one.trans_le hℓ)) (u x))
    (W : SobolevSpace Ω p)
    (_hW : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc ((ℓ : ℝ) + 1) (by positivity) (u x))
    (hRamp : ∀ ε : ℝ, 0 < ε →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 ≤ levelEnergyDensity a u G ℓ ε x) ∧
      Integrable (levelEnergyDensity a u G ℓ ε) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), levelEnergyDensity a u G ℓ ε x) ≤ M₀)
    -- (eq:level-id) at the height k = ℓ + 1, with W representing T_k ū.
    (hId : ∀ (ε : ℝ) (hε : 0 < ε), ε < 1 →
      ∀ (φ : (Fin n → ℝ) → ℝ) (K : NNReal), LipschitzWith K φ →
        (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        Integrable (fun x => ramp ℓ ε hε (trunc ((ℓ : ℝ) + 1) (by positivity) (u x)) *
          dot (a x (WithLp.ofLp (W.grad x))) (fun i => lineDeriv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G ℓ ε x) =
          (∫ᵛ x, φ (x : Fin n → ℝ) * ramp ℓ ε hε (ut x) ∂<•(m ((ℓ : ℝ) + 1))) -
          ∫ x in (Ω : Set (Fin n → ℝ)),
            ramp ℓ ε hε (trunc ((ℓ : ℝ) + 1) (by positivity) (u x)) *
              dot (a x (WithLp.ofLp (W.grad x))) (fun i => lineDeriv ℝ φ x (Pi.single i 1)))
    :
    let τ (s : ℝ) := sSup {t : ℝ | ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      t = ∫ x in (Ω : Set (Fin n → ℝ)), levelBoundaryCutoff Ω s x * levelEnergyDensity a u G ℓ ε x}
    Tendsto τ (𝓝[>] 0) (𝓝 0) ∧
      (∀ (s ε : ℝ), 0 < s → 0 < ε → Integrable
        (fun x => levelBoundaryCutoff Ω s x * levelEnergyDensity a u G ℓ ε x)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      (∀ (s ε : ℝ), 0 < s → 0 < ε → ε < 1 →
        (∫ x in (Ω : Set (Fin n → ℝ)), levelBoundaryCutoff Ω s x * levelEnergyDensity a u G ℓ ε x)
          ≤ τ s) := by
  intro τ
  classical
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let X := ↥(Problem.dirichlet.carrier Ω)
  let d (x : Fin n → ℝ) := (boundaryDist Ω x).toReal
  let J (s : ℝ) := {x : Fin n → ℝ | x ∈ (Ω : Set (Fin n → ℝ)) ∧ d x < s}
  let S (s : ℝ) := {x : X | d x < s}
  let η := levelBoundaryCutoff Ω
  let e := levelEnergyDensity a u G (ℓ : ℝ)
  let k₀ := (ℓ : ℝ) + 1
  let m₀ := m k₀
  let v : SobolevSpace Ω p := V
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hn : 0 < n := Nat.cast_pos.mp (lt_trans (by linarith) hpn)
  have hℓ₁ : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hk₀ : 0 < k₀ := by dsimp [k₀]; positivity
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨⟨K, hK⟩, hdfin, hdpos, hdfront⟩ := boundary_geometry Ω hΩb hΩc hn
  have hη (s : ℝ) (hs : 0 < s) := cutoff_bound (Ω := Ω) hs hK
  have hηzero (s : ℝ) (hs : 0 < s) (x : Fin n → ℝ) (hx : s ≤ d x) : η s x = 0 :=
    (hη s hs).2.2 x hx
  have hJ (s : ℝ) : MeasurableSet (J s) := Ω.isOpen.measurableSet.inter
    (measurableSet_lt hK.continuous.measurable measurable_const)
  have hS (s : ℝ) : MeasurableSet (S s) :=
    measurableSet_lt (hK.continuous.measurable.comp measurable_subtype_coe) measurable_const
  have hJS (s : ℝ) (hs : 0 < s) : J s = boundaryStrip Ω s hs := by
    ext x
    change x ∈ (Ω : Set (Fin n → ℝ)) ∧ d x < s ↔
      x ∈ (Ω : Set (Fin n → ℝ)) ∧ boundaryDist Ω x < ENNReal.ofReal s
    rw [ENNReal.lt_ofReal_iff_toReal_lt (hdfin x)]
  have hJμ (s : ℝ) : μ.restrict (J s) = volume.restrict (J s) := by
    have hsub : J s ⊆ (Ω : Set (Fin n → ℝ)) := fun _ hx => hx.1
    rw [Measure.restrict_restrict (hJ s), Set.inter_eq_left.2 hsub]
  have hJlim {f : (Fin n → ℝ) → ℝ} (hf : Integrable f μ) {c : ℝ} (hc : 0 < c) :
      Tendsto (fun s : ℝ => ∫ x in J (c * s), f x ∂μ) (𝓝[>] 0) (𝓝 0) :=
    strip_integral_vanishes hK.continuous.measurable hf Ω Ω.isOpen.measurableSet hdpos hc
  have hSlim (σ : Measure X) [IsFiniteMeasure σ] {c : ℝ} (hc : 0 < c) :
      Tendsto (fun s : ℝ => σ.real (S (c * s))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [integral_const, smul_eq_mul, mul_one, Set.mem_univ, true_and,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, S, d, Function.comp_apply] using
      (strip_integral_vanishes (hK.continuous.measurable.comp measurable_subtype_coe)
        (integrable_const (μ := σ) (1 : ℝ)) univ MeasurableSet.univ
        (fun x _ => hdpos x x.property) hc)
  let A (x : Fin n → ℝ) := a x (WithLp.ofLp (W.grad x))
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp₁
  have hA := memLp_flux (μ := μ) hp₁ ha.1 ha.2 (memLp_const (1 : ℝ))
    (hgrowth.mono fun _ hx z => (hx z z z).1) (Lp.memLp W.grad)
  have hAi : Integrable (fun x => len (A x) ^ q) μ := by
    have hq : 0 ≤ p / (p - 1) := hpq.symm.nonneg
    simpa only [A, q, ENNReal.toReal_ofReal hq, norm_toLp_eq_len] using
      (hA.integrable_norm_rpow ((ENNReal.ofReal_pos.mpr hpq.symm.pos).ne') ENNReal.ofReal_ne_top)
  have hvI : Integrable (fun x => |v.value x| ^ p) μ := by
    simpa only [Real.norm_eq_abs] using integrable_norm_rpow v.value
  have hgI : Integrable (fun x => ‖v.grad x‖ ^ p) μ := integrable_norm_rpow v.grad
  obtain ⟨_, _, _, hP⟩ := lem_poincare p hp hpn
  obtain ⟨CΓ, sΓ, hCΓ, hsΓ, _, hPoinc⟩ := hP Ω hΩb hΩc hΩL
  let B (s : ℝ) := m₀.totalVariation.real (S s) +
    ((n : ℝ) * (K : ℝ)) * (CΓ * (2 : ℝ) ^ p * (∫ x in J (6 * s), ‖v.grad x‖ ^ p ∂μ) +
      (∫ x in J (2 * s), len (A x) ^ q ∂μ))
  have hBlim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h := (hSlim m₀.totalVariation (c := 1) zero_lt_one).add
      (((hJlim hgI (by norm_num : (0 : ℝ) < 6)).const_mul (CΓ * (2 : ℝ)^p)).add
        (hJlim hAi (by norm_num : (0 : ℝ) < 2)) |>.const_mul ((n : ℝ) * (K : ℝ)))
    simpa only [B, one_mul, mul_zero, add_zero] using h
  have hηInt (s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) : Integrable (fun x => η s x * e ε x) μ :=
    (hRamp ε hε).2.1.bdd_mul ((hη s hs).2.1.continuous.aestronglyMeasurable)
      (c := 1) (ae_of_all _ fun x => by rw [Real.norm_of_nonneg ((hη s hs).1 x).1]; exact ((hη s
          hs).1 x).2)
  have hτBdd (s : ℝ) (hs : 0 < s) :
      BddAbove {t : ℝ | ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ t = ∫ x, η s x * e ε x ∂μ} := by
    refine ⟨M₀, ?_⟩
    rintro _ ⟨ε, hε, _, rfl⟩
    refine (integral_mono_ae (hηInt s ε hs hε) (hRamp ε hε).2.1 ?_).trans (hRamp ε hε).2.2
    filter_upwards [(hRamp ε hε).1] with x hx
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ((hη s hs).1 x).2 hx
  have hτle (s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) (he : ε < 1) :
      (∫ x, η s x * e ε x ∂μ) ≤ τ s :=
    le_csSup (hτBdd s hs) ⟨ε, hε, he, rfl⟩
  have hτ0 (s : ℝ) (hs : 0 < s) : 0 ≤ τ s :=
    (integral_nonneg_of_ae ((hRamp (1 / 2) (by norm_num)).1.mono fun x hx =>
      mul_nonneg ((hη s hs).1 x).1 hx)).trans (hτle s (1 / 2) hs (by norm_num) (by norm_num))
  have hηStrip (s : ℝ) (hs : 0 < s) :
      ∀ ε : ℝ, 0 < ε → ε < 1 → 2 * s ≤ sΓ → (∫ x, η s x * e ε x ∂μ) ≤ B s := by
    intro ε hε he hs'
    let r := ramp (ℓ : ℝ) ε hε
    let Dη (x : Fin n → ℝ) (i : Fin n) := lineDeriv ℝ (η s) x (Pi.single i 1)
    let L (x : Fin n → ℝ) := r (trunc k₀ hk₀ (u x)) * dot (A x) (Dη x)
    have hEq := hId ε hε he (η s) _ (hη s hs).2.1
      ⟨1, fun x => by rw [abs_of_nonneg ((hη s hs).1 x).1]; exact ((hη s hs).1 x).2⟩
    have hm_le : (∫ᵛ x : X, η s x * r (ut x) ∂<•m₀) ≤ m₀.totalVariation.real (S s) :=
      supported_signed_integral_le m₀ (hS s)
        (fun x => by
          rw [abs_mul, abs_of_nonneg ((hη s hs).1 x).1]
          exact (mul_le_mul_of_nonneg_right ((hη s hs).1 x).2 (abs_nonneg _)).trans
            (by simpa only [one_mul] using ramp_abs_le_one _ _ hε (ut x)))
        (fun x hx => by rw [hηzero s hs x (le_of_not_gt hx), zero_mul])
    have hDηb (x : Fin n → ℝ) : ‖Dη x‖ ≤ (K : ℝ) / s := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      have hline := norm_lineDeriv_le_of_lipschitz ℝ (x₀ := x) (v := Pi.single i (1 : ℝ)) (hη s
          hs).2.1
      simpa only [Dη, NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.2 hs.le),
        Pi.norm_single, norm_one, mul_one, div_eq_inv_mul] using hline
    have hDηzero {x : Fin n → ℝ} (hx : s < d x) : Dη x = 0 := by
      funext i
      have hline : ‖lineDeriv ℝ (η s) x (Pi.single i (1 : ℝ))‖ ≤ 0 := by
        have h := norm_lineDeriv_le_of_lip' ℝ (C := 0) (v := Pi.single i (1 : ℝ))
          (x₀ := x) (f := η s) le_rfl (by
            filter_upwards [(hK.continuous.tendsto x).eventually (Ioi_mem_nhds hx)] with y hy
            rw [hηzero s hs y hy.le, hηzero s hs x hx.le, sub_self, norm_zero, zero_mul])
        simpa only [zero_mul] using h
      exact norm_eq_zero.mp (le_antisymm hline (norm_nonneg _))
    let Pval (x : Fin n → ℝ) := |v.value x| ^ p / s ^ p
    have hPval : Integrable Pval μ := hvI.div_const _
    let F (x : Fin n → ℝ) := (J (2*s)).indicator
      (fun x => ((n : ℝ) * (K : ℝ)) * (Pval x + len (A x) ^ q)) x
    have hFi : Integrable F μ := ((hPval.add hAi).const_mul _).indicator (hJ _)
    have hdom : ∀ᵐ x ∂μ, ‖L x‖ ≤ F x := by
      filter_upwards [hV, ae_restrict_mem Ω.isOpen.measurableSet (μ := volume)] with x hv hx
      by_cases h : x ∈ J (2*s)
      · rw [show F x = _ from indicator_of_mem h _, Real.norm_eq_abs]
        by_cases hu : (ℓ : ℝ) < u x
        · have hv' : |v.value x| = ℓ := by
            rw [hv, trunc, min_eq_right hu.le, max_eq_right (by linarith), abs_of_nonneg (by
                positivity)]
          have hr : |r (trunc k₀ hk₀ (u x))| ≤ 1 := by
            unfold r ramp
            rw [abs_of_nonneg (le_min zero_le_one (by positivity))]
            exact min_le_left _ _
          have hy := Real.young_inequality_of_nonneg (div_nonneg (abs_nonneg (v.value x)) hs.le)
            (len_nonneg (A x)) hpq
          have hy' : (|v.value x| / s) * len (A x) ≤ Pval x + len (A x) ^ q := by
            rw [Real.div_rpow (abs_nonneg _) hs.le] at hy
            have hPval0 : 0 ≤ Pval x := by dsimp [Pval]; positivity
            exact hy.trans (add_le_add (div_le_self hPval0 hp₁.le)
              (div_le_self (Real.rpow_nonneg (len_nonneg _) _) hpq.symm.lt.le))
          calc |L x| ≤ |dot (A x) (Dη x)| := by
                 unfold L
                 rw [abs_mul]
                 simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (abs_nonneg _)
            _ ≤ (n : ℝ) * (len (A x) * ((K : ℝ) / s)) :=
              (abs_dot_le_mul_norm _ _).trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hDηb x) (len_nonneg _)) (by positivity))
            _ ≤ ((n : ℝ) * (K : ℝ)) * ((|v.value x| / s) * len (A x)) := by
              rw [hv']
              calc _ = ((n : ℝ) * (K : ℝ)) * ((1 / s) * len (A x)) := by ring
                _ ≤ _ := by
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hℓ₁ hs.le)
                      (len_nonneg _)) (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left hy' (by positivity)
        · have hr0 : r (trunc k₀ hk₀ (u x)) = 0 := by
            apply (ramp_spec _ _ hε).1
            exact max_le (by dsimp [k₀]; linarith) ((min_le_left _ _).trans (le_of_not_gt hu))
          rw [show L x = 0 by simp [L, hr0], abs_zero]
          exact mul_nonneg (by positivity) (add_nonneg (by dsimp [Pval]; positivity)
            (Real.rpow_nonneg (len_nonneg _) _))
      · have hd : s < d x := by
          have : 2 * s ≤ d x := le_of_not_gt (fun hl => h ⟨hx, hl⟩)
          linarith
        simp [L, hDηzero hd, dot_zero, F, h]
    have hP : (∫ x in J (2*s), Pval x ∂μ) ≤
        CΓ * (2 : ℝ)^p * (∫ x in J (6*s), ‖v.grad x‖ ^ p ∂μ) := by
      have h := (hPoinc (2*s) (by positivity) hs').2 v V.property
      rw [← hJS _ (by positivity), ← hJS _ (by positivity)] at h
      have hx : 3 * (2 * s) = 6 * s := by ring
      rw [hx, Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ)) hs.le] at h
      rw [hJμ, hJμ]
      dsimp only [Pval]
      rw [integral_div]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hs p)).2 (h.trans_eq (by ring))
    have hB : ‖∫ x, L x ∂μ‖ ≤
        ((n : ℝ) * (K : ℝ)) * (CΓ * (2 : ℝ)^p * (∫ x in J (6*s), ‖v.grad x‖ ^ p ∂μ) +
          (∫ x in J (2*s), len (A x) ^ q ∂μ)) := by
      refine (norm_integral_le_of_norm_le hFi hdom).trans ?_
      rw [show ∫ x, F x ∂μ = ∫ x in J (2*s),
        ((n : ℝ) * (K : ℝ)) * (Pval x + len (A x) ^ q) ∂μ from integral_indicator (hJ _),
        integral_const_mul, integral_add hPval.integrableOn hAi.integrableOn]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hP _) (by positivity)
    rw [hEq.2]
    have hLb := (neg_le_abs (∫ x, L x ∂μ)).trans (by rw [← Real.norm_eq_abs])
    dsimp only [B]
    linarith
  have hτlim : Tendsto τ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with s hs using hτ0 s hs
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hsΓ))] with s hs hs'
      refine csSup_le ⟨_, 1 / 2, by norm_num, by norm_num, rfl⟩ ?_
      rintro _ ⟨ε, hε, he, rfl⟩
      exact hηStrip s hs ε hε he (by linarith [show s < sΓ / 2 from hs'])
  exact ⟨hτlim, hηInt, hτle⟩

/-- `lem:level#step3`: the boundary strip bound for all ramp widths
in `(0, 1)` and the extension of (eq:Y-eq) to ambient tests in the Dirichlet problem. -/
theorem lem_level.step3 {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (u : (Fin n → ℝ) → ℝ) (ut : (Fin n → ℝ) → ℝ) (hutm : Measurable ut)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (m : ℝ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (mstar : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k})
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (M₀ : ℝ)
    (V : zeroTraceSubspace Ω p)
    (hV : (V : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc ℓ (by exact_mod_cast (zero_lt_one.trans_le hℓ)) (u x))
    (W : SobolevSpace Ω p)
    (_hW : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc ((ℓ : ℝ) + 1) (by positivity) (u x))
    (hRamp : ∀ ε : ℝ, 0 < ε →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), 0 ≤ levelEnergyDensity a u G ℓ ε x) ∧
      Integrable (levelEnergyDensity a u G ℓ ε) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), levelEnergyDensity a u G ℓ ε x) ≤ M₀)
    -- (eq:level-id) at the height k = ℓ + 1, with W representing T_k ū.
    (hId : ∀ (ε : ℝ) (hε : 0 < ε), ε < 1 →
      ∀ (φ : (Fin n → ℝ) → ℝ) (K : NNReal), LipschitzWith K φ →
        (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        Integrable (fun x => ramp ℓ ε hε (trunc ((ℓ : ℝ) + 1) (by positivity) (u x)) *
          dot (a x (WithLp.ofLp (W.grad x))) (fun i => lineDeriv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G ℓ ε x) =
          (∫ᵛ x, φ (x : Fin n → ℝ) * ramp ℓ ε hε (ut x) ∂<•(m ((ℓ : ℝ) + 1))) -
          ∫ x in (Ω : Set (Fin n → ℝ)),
            ramp ℓ ε hε (trunc ((ℓ : ℝ) + 1) (by positivity) (u x)) *
              dot (a x (WithLp.ofLp (W.grad x))) (fun i => lineDeriv ℝ φ x (Pi.single i 1)))
    (hUpper : ∃ Y : SobolevSpace Ω p,
      Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => max (min (u x) ((ℓ : ℝ) + 1) - ℓ) 0)
    (ς : Measure ↥(Problem.dirichlet.carrier Ω)) [IsFiniteMeasure ς]
    -- Step 1 restricted to admissible tests.
    (hInterior : ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ →
      Tendsto (fun ε : ℝ => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G ℓ ε x)
        (𝓝[>] 0) (𝓝 (∫ x, φ (x : Fin n → ℝ) ∂ς)))
    -- (eq:level-lim) at every height.
    (hLim : ∀ k : ℝ, (ℓ : ℝ) < k → ∀ Y : SobolevSpace Ω p,
      Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => max (min (u x) k - ℓ) 0) →
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Tendsto (fun ε : ℝ => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G ℓ ε x)
          (𝓝[>] 0) (𝓝 ((∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((m k).restrict
            {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)})) -
            ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1))))) :
    let τ (s : ℝ) := sSup {t : ℝ | ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      t = ∫ x in (Ω : Set (Fin n → ℝ)), levelBoundaryCutoff Ω s x * levelEnergyDensity a u G ℓ ε x}
    Tendsto τ (𝓝[>] 0) (𝓝 0) ∧
    (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun ε : ℝ => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * levelEnergyDensity a u G ℓ ε x)
        (𝓝[>] 0) (𝓝 (∫ x, φ (x : Fin n → ℝ) ∂ς))) ∧
    ∀ k : ℝ, (ℓ : ℝ) < k → ∀ Y : SobolevSpace Ω p,
      Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => max (min (u x) k - ℓ) 0) →
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x => dot (a x (WithLp.ofLp (Y.grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Y.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(mstar.restrict
              {x | (ℓ : ℝ) < ut (x : Fin n → ℝ) ∧ ut (x : Fin n → ℝ) < k})) +
            (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)})) -
            ∫ x, φ (x : Fin n → ℝ) ∂ς := by
  intro τ
  classical
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let X := ↥(Problem.dirichlet.carrier Ω)
  let d (x : Fin n → ℝ) := (boundaryDist Ω x).toReal
  let S (s : ℝ) := {x : X | d x < s}
  let η := levelBoundaryCutoff Ω
  let e := levelEnergyDensity a u G (ℓ : ℝ)
  let k₀ := (ℓ : ℝ) + 1
  have hn : 0 < n := Nat.cast_pos.mp (lt_trans (by linarith) hpn)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨⟨K, hK⟩, hdfin, hdpos, hdfront⟩ := boundary_geometry Ω hΩb hΩc hn
  have hη (s : ℝ) (hs : 0 < s) := cutoff_bound (Ω := Ω) hs hK
  have hS (s : ℝ) : MeasurableSet (S s) :=
    measurableSet_lt (hK.continuous.measurable.comp measurable_subtype_coe) measurable_const
  have hSlim (σ : Measure X) [IsFiniteMeasure σ] {c : ℝ} (hc : 0 < c) :
      Tendsto (fun s : ℝ => σ.real (S (c * s))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [integral_const, smul_eq_mul, mul_one, Set.mem_univ, true_and,
      measureReal_restrict_apply MeasurableSet.univ, univ_inter, S, d, Function.comp_apply] using
      (strip_integral_vanishes (hK.continuous.measurable.comp measurable_subtype_coe)
        (integrable_const (μ := σ) (1 : ℝ)) univ MeasurableSet.univ
        (fun x _ => hdpos x x.property) hc)
  obtain ⟨hτlim, hηInt, hτle⟩ := level_boundary_mass_limit Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a
    ha hgrowth u ut hutm G m ℓ hℓ M₀ V hV W _hW hRamp hId
  have extend_limit (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) {Lφ : ℝ}
      (hL : Tendsto (fun ε : ℝ => ∫ x, φ x * e ε x ∂μ) (𝓝[>] 0) (𝓝 Lφ)) :
      Lφ = ∫ x : X, φ x ∂ς := by
    obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hC0 : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0)
    have hφi : Integrable (fun x : X => φ x) ς :=
      Integrable.mono' (integrable_const C)
        (hφ.continuous.measurable.comp measurable_subtype_coe).aestronglyMeasurable (ae_of_all _
            fun x => hC x)
    have hErr (s : ℝ) (hs : 0 < s) :
        |Lφ - ∫ x : X, φ x ∂ς| ≤ (2 * C) * τ s + C * ς.real (S ((1 / 2) * s)) := by
      let Kₛ := closure (Ω : Set (Fin n → ℝ)) ∩ {x | s / 2 ≤ d x}
      have hKₛ : IsCompact Kₛ := hΩb.isCompact_closure.inter_right
        (isClosed_le continuous_const hK.continuous)
      have hKΩ : Kₛ ⊆ (Ω : Set (Fin n → ℝ)) := by
        rintro x ⟨hx, hx'⟩
        by_contra hn
        have hb : x ∈ frontier (Ω : Set (Fin n → ℝ)) := ⟨hx, fun hi => hn (interior_subset hi)⟩
        have hzero := hdfront x hb
        change s / 2 ≤ d x at hx'
        change d x = 0 at hzero
        linarith
      obtain ⟨χ, hχ, hχc, hχs, hχr, U, _, hKU, _, hχone⟩ :=
        exists_smooth_cutoff_eq_one Ω.isOpen hKₛ hKΩ
      let ψ (x : Fin n → ℝ) := φ x * χ x
      have hψ : ContDiff ℝ ∞ ψ := hφ.mul hχ
      have hψc : HasCompactSupport ψ := HasCompactSupport.mul_left (f := φ) hχc
      have hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) := tsupport_mul_subset_right.trans hχs
      have hψC (x : Fin n → ℝ) : ‖ψ x‖ ≤ C := by
        rw [show ψ x = φ x * χ x from rfl, norm_mul, Real.norm_of_nonneg (hχr x).1]
        exact (mul_le_mul_of_nonneg_left (hχr x).2 (norm_nonneg _)).trans (by simpa using hC x)
      have hψi : Integrable (fun x : X => ψ x) ς :=
        Integrable.mono' (integrable_const C)
          (hψ.continuous.measurable.comp measurable_subtype_coe).aestronglyMeasurable
          (ae_of_all _ fun x => hψC x)
      have hχ1 {x : Fin n → ℝ} (hx : x ∈ (Ω : Set (Fin n → ℝ))) (hdx : s / 2 ≤ d x) :
          χ x = 1 := hχone x (hKU ⟨subset_closure hx, hdx⟩)
      have hχB (x : Fin n → ℝ) : ‖1 - χ x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (sub_nonneg.2 (hχr x).2)]
        linarith [(hχr x).1]
      have hErr₁ (ε : ℝ) (hε : 0 < ε) (he : ε < 1) :
          |(∫ x, φ x * e ε x ∂μ) - ∫ x, ψ x * e ε x ∂μ| ≤ (2 * C) * τ s := by
        have hEi := (hRamp ε hε).2.1
        have hφe : Integrable (fun x => φ x * e ε x) μ :=
          hEi.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hC)
        have hψe : Integrable (fun x => ψ x * e ε x) μ :=
          hEi.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hψC)
        rw [← integral_sub hφe hψe, ← Real.norm_eq_abs]
        calc _ ≤ ∫ x, (2 * C) * (η s x * e ε x) ∂μ := by
               refine norm_integral_le_of_norm_le ((hηInt s ε hs hε).const_mul _) ?_
               filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet (μ := volume), (hRamp ε hε).1]
                 with x hx he'
               have hf : φ x * e ε x - ψ x * e ε x = (φ x * (1 - χ x)) * e ε x := by
                 simp only [ψ]
                 ring
               rw [hf, norm_mul, norm_mul, Real.norm_of_nonneg he']
               by_cases hdx : s / 2 ≤ d x
               · rw [hχ1 hx hdx, sub_self, norm_zero, mul_zero, zero_mul]
                 exact mul_nonneg (by positivity) (mul_nonneg ((hη s hs).1 x).1 he')
               · have hsmall : d x / s ≤ 1 / 2 :=
                   (div_le_iff₀ hs).2 (by linarith [le_of_not_ge hdx])
                 have hB : 1 ≤ 2 * η s x := by
                   have hq : 1 - d x / s ≤ η s x := le_max_left _ _
                   linarith
                 calc ‖φ x‖ * ‖1 - χ x‖ * e ε x ≤ C * 1 * e ε x :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul (hC x) (hχB x) (norm_nonneg _) hC0) he'
                   _ ≤ (2 * C) * (η s x * e ε x) := by
                     nlinarith [mul_le_mul_of_nonneg_right hB (mul_nonneg hC0 he')]
          _ ≤ _ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hτle s ε hs hε he) (by positivity)
      have hErr₂ : |(∫ x : X, ψ x ∂ς) - ∫ x : X, φ x ∂ς| ≤ C * ς.real (S ((1 / 2) * s)) := by
        rw [abs_sub_comm, ← integral_sub hφi hψi, ← Real.norm_eq_abs]
        have hBound : Integrable ((S ((1 / 2) * s)).indicator (fun _ => C)) ς :=
          (integrable_const C).indicator (hS _)
        calc _ ≤ ∫ x, (S ((1 / 2) * s)).indicator (fun _ => C) x ∂ς := by
               refine norm_integral_le_of_norm_le hBound (ae_of_all _ fun x => ?_)
               have ha : φ (x : Fin n → ℝ) - ψ x = φ x * (1 - χ x) := by simp [ψ]; ring
               rw [ha, norm_mul]
               by_cases hx : x ∈ S ((1 / 2) * s)
               · rw [indicator_of_mem hx]
                 exact (mul_le_mul (hC x) (hχB x) (norm_nonneg _) hC0).trans_eq (mul_one _)
               · have hdx : s / 2 ≤ d x := by
                   have h' : (1 / 2) * s ≤ d x := le_of_not_gt hx
                   linarith
                 rw [hχ1 x.property hdx, sub_self, norm_zero, mul_zero, indicator_of_notMem hx]
          _ = _ := by
            rw [integral_indicator (hS _), integral_const, smul_eq_mul, measureReal_restrict_apply
              MeasurableSet.univ, univ_inter, mul_comm]
      have hχlim := hInterior ψ ⟨hψ, hψc, hψs⟩
      have hDiff := (hL.sub hχlim).abs
      have hVolErr : |Lφ - ∫ x : X, ψ x ∂ς| ≤ (2 * C) * τ s := by
        apply le_of_tendsto hDiff
        filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε he
        exact hErr₁ ε hε he
      exact (abs_sub_le Lφ _ (∫ x : X, φ x ∂ς)).trans (add_le_add hVolErr hErr₂)
    have hErrlim :
        Tendsto (fun s : ℝ => (2 * C) * τ s + C * ς.real (S ((1 / 2) * s))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (hτlim.const_mul (2 * C)).add ((hSlim ς (c := 1 / 2) (by norm_num)).const_mul C)
    have hz := ge_of_tendsto hErrlim (by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with s hs
      exact hErr s hs)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
  refine ⟨hτlim, ?_, ?_⟩
  · intro φ hφ hφc
    obtain ⟨Y, hY⟩ := hUpper
    have hk : (ℓ : ℝ) < k₀ := lt_add_of_pos_right _ zero_lt_one
    have hL := (hLim k₀ hk Y hY φ hφ hφc).2
    exact extend_limit φ hφ hφc hL ▸ hL
  intro k hk Y hY φ hφ hφc
  have h := hLim k hk Y hY φ hφ hφc
  refine ⟨h.1, ?_⟩
  have hEq := extend_limit φ hφ hφc h.2
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hsplit : (m k).restrict {x : X | (ℓ : ℝ) < ut x} =
      mstar.restrict {x : X | (ℓ : ℝ) < ut x ∧ ut x < k} + (m k).restrict {x : X | k ≤ ut x} :=
    split_upper_restriction (hutm.comp measurable_subtype_coe) (by positivity) hk (m k) mstar
      (hmstar k (lt_of_le_of_lt (by positivity) hk))
  have hi (σ : SignedMeasure X) : σ.Integrable (fun x : X => φ x) := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact Integrable.mono' (integrable_const C)
      (hφ.continuous.measurable.comp measurable_subtype_coe).aestronglyMeasurable (ae_of_all _
          fun x => hC x)
  rw [hsplit, VectorMeasure.integral_add_vectorMeasure (hi _) (hi _)] at hEq
  linarith

end PLaplace.Paper

end
