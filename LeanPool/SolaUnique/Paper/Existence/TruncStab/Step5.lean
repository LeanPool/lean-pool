/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.TruncStab.Step5Limits
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import all LeanPool.SolaUnique.Paper.Existence.TruncStab.Step5Limits
import all LeanPool.SolaUnique.Paper.Existence.TruncStab.Step2Estimates

/-!
# Passage to the limit

`lem:trunc-stab#step5`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper.lem_trunc_stab

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "E₂" => (EuclideanSpace ℝ (Fin n))
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "MΩ" => (Subtype (· ∈ Problem.neumann.carrier Ω))
local notation "VΩ" => (Subtype (· ∈ Problem.neumann.testSubmodule Ω p))

open scoped BoundedContinuousFunction ContDiff

private theorem approximate (hΩb : Bornology.IsBounded (Ω : Set X))
    (φ : MΩ →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ ∀ x : MΩ, |g x - φ x| ≤ δ := by
  obtain ⟨f, -, hf⟩ := φ.exists_extension_norm_eq_of_isClosedEmbedding
    (e := Subtype.val) (show IsClosed (Problem.neumann.carrier Ω) from
        isClosed_closure).isClosedEmbedding_subtypeVal
  have hc : IsCompact (Problem.neumann.carrier Ω) := hΩb.isCompact_closure
  have hu : UniformContinuousOn f (Metric.cthickening 1 (Problem.neumann.carrier Ω)) :=
    hc.cthickening.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨r, hr, hur⟩ := Metric.uniformContinuousOn_iff.mp hu δ hδ
  obtain ⟨g, hg, he⟩ := f.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min
      one_pos hr)
  refine ⟨g, hg, fun x => ?_⟩
  rw [← Real.dist_eq, ← show f x = φ x from congrFun hf x]
  refine he _ _ fun y hy => ?_
  rw [Metric.mem_ball, lt_min_iff] at hy
  exact (hur _ (Metric.mem_cthickening_of_dist_le y (x : X) 1 (Problem.neumann.carrier Ω)
      x.property hy.1.le) _
    (Metric.self_subset_cthickening _ x.property) hy.2).le

private theorem squeeze_positive {f : ℝ → ℝ} {a M : ℝ} (hM : 0 ≤ M)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (l r : ℝ → ℝ) (L R : ℝ),
      Tendsto l atTop (𝓝 L) ∧ Tendsto r atTop (𝓝 R) ∧
      (∀ᶠ N in atTop, l N ≤ f N ∧ f N ≤ r N) ∧
      a - 2 * δ * M ≤ L ∧ R ≤ a + 2 * δ * M) :
    Tendsto f atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2 * M + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hh : 2 * δ * M < ε := by
    have := div_mul_cancel₀ ε (by positivity : 2 * M + 1 ≠ 0)
    unfold δ at *
    linarith only [this, hd]
  obtain ⟨l, r, L, R, hl, hr, hmid, hL, hR⟩ := h δ hd
  filter_upwards [hmid, hl.eventually (lt_mem_nhds (show a - ε < L by linarith)),
    hr.eventually (gt_mem_nhds (show R < a + ε by linarith))] with N hN h₁ h₂
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hN.1, hN.2, h₁, h₂]

open Classical in
private theorem continuous_band (hΩb : Bornology.IsBounded (Ω : Set X))
    {m : Measure MΩ} [IsFiniteMeasure m] {Y : ℝ → X → ℝ}
    (hi : ∀ N : ℝ, 0 < N → Integrable (Y N) mΩ)
    (hpos : ∀ N : ℝ, 0 < N → ∀ᵐ x ∂mΩ, 0 ≤ Y N x)
    (ht : ∀ g : X → ℝ, ContDiff ℝ ∞ g →
      Tendsto (fun N => N⁻¹ * ∫ x, Y N x * g x ∂mΩ) atTop (𝓝 (∫ x : MΩ, g x ∂m)))
    (φ : MΩ →ᵇ ℝ) :
    let F := fun x => if hx : x ∈ Problem.neumann.carrier Ω then φ ⟨x, hx⟩ else 0
    (∀ N : ℝ, 0 < N → Integrable (fun x => Y N x * F x) mΩ) ∧
    Tendsto (fun N => N⁻¹ * ∫ x, Y N x * F x ∂mΩ) atTop (𝓝 (∫ x, φ x ∂m)) := by
  intro F
  obtain ⟨f, -, hf⟩ := φ.exists_extension_norm_eq_of_isClosedEmbedding
    (e := Subtype.val) (show IsClosed (Problem.neumann.carrier Ω) from
        isClosed_closure).isClosedEmbedding_subtypeVal
  have hF : F =ᵐ[mΩ] f := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have he : x ∈ Problem.neumann.carrier Ω := subset_closure hx
    rw [show F x = _ from dite_eq_left he]
    exact (congrFun hf ⟨x, he⟩).symm
  have hIF (N : ℝ) (hN : 0 < N) : Integrable (fun x => Y N x * F x) mΩ := by
    refine (hi N hN).mul_bdd (f.continuous.aestronglyMeasurable.congr hF.symm) (c := ‖f‖) ?_
    exact hF.mono fun x hx => by rw [hx]; exact f.norm_coe_le_norm _
  refine ⟨hIF, squeeze_positive (M := m.real Set.univ) measureReal_nonneg ?_⟩
  intro δ hδ
  obtain ⟨g, hg, happrox⟩ := approximate hΩb φ hδ
  have hlo : ContDiff ℝ ∞ (fun x => g x - δ) := hg.sub contDiff_const
  have hhi : ContDiff ℝ ∞ (fun x => g x + δ) := hg.add contDiff_const
  have hI {h : X → ℝ} (hc : Continuous h) (N : ℝ) (hN : 0 < N) :
      Integrable (fun x => Y N x * h x) mΩ := by
    obtain ⟨B, hB⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact (hi N hN).mul_bdd hc.aestronglyMeasurable (c := B)
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hB x (subset_closure hx))
  have hI' {h : X → ℝ} (hc : Continuous h) : Integrable (fun x : MΩ => h x) m := by
    obtain ⟨B, hB⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact Integrable.of_bound (hc.comp continuous_subtype_val).aestronglyMeasurable B
      (Eventually.of_forall fun x => hB x x.property)
  have hφ : Integrable φ m := Integrable.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
    (Eventually.of_forall fun x => φ.norm_coe_le_norm x)
  refine ⟨_, _, _, _, ht _ hlo, ht _ hhi, ?_, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hh : ∀ᵐ x ∂mΩ, g x - δ ≤ F x ∧ F x ≤ g x + δ := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have he : x ∈ Problem.neumann.carrier Ω := subset_closure hx
      rw [show F x = _ from dite_eq_left he]
      have h := abs_le.mp (happrox ⟨x, he⟩)
      change -δ ≤ g x - φ ⟨x, he⟩ ∧ g x - φ ⟨x, he⟩ ≤ δ at h
      constructor <;> linarith
    constructor
    · refine mul_le_mul_of_nonneg_left (integral_mono_ae (hI hlo.continuous N hN) (hIF N hN) ?_)
        (inv_nonneg.mpr hN.le)
      filter_upwards [hpos N hN, hh] with x hx hy
      exact mul_le_mul_of_nonneg_left hy.1 hx
    · refine mul_le_mul_of_nonneg_left (integral_mono_ae (hIF N hN) (hI hhi.continuous N hN) ?_)
        (inv_nonneg.mpr hN.le)
      filter_upwards [hpos N hN, hh] with x hx hy
      exact mul_le_mul_of_nonneg_left hy.2 hx
  · rw [mul_comm (2 * δ), ← smul_eq_mul, ← integral_const, ← integral_sub hφ (integrable_const _)]
    refine integral_mono (hφ.sub (integrable_const _)) (hI' hlo.continuous) ?_
    intro x
    linarith only [(abs_le.mp (happrox x)).1]
  · rw [mul_comm (2 * δ), ← smul_eq_mul, ← integral_const, ← integral_add hφ (integrable_const _)]
    refine integral_mono (hI' hhi.continuous) (hφ.add (integrable_const _)) ?_
    intro x
    linarith only [(abs_le.mp (happrox x)).2]


open Classical in
private theorem pass_bands
    (hΩb : Bornology.IsBounded (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) {b : X → X → X}
    {d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ} {L₀ : VΩ →L[ℝ] ℝ}
    {u ut : X → ℝ} {G : X → X}
    (hu : MemSobolev Ω 1 le_rfl u G)
    (hg : MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ)
    {C : ℝ} (he : ∀ (k : ℝ) (hk : 0 < k), ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) ∧ (∫ x, ‖U.grad x‖ ^ p ∂mΩ) ≤ C * (1 + k))
    (hid : ∀ φ : X → ℝ, IsC1OnClosure Ω φ → ∀ (κ R : ℝ) (hR : 0 < R), 0 ≤ κ →
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        Integrable ({y | κ < s * u y ∧ s * u y < κ + R}.indicator
          (fun y => φ y * dot (b y (G y)) (G y))) mΩ ∧
        Integrable (fun x => ramp κ R hR (s * u x) *
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) mΩ ∧
        d.Integrable (fun x : MΩ => ramp κ R hR (s * ut x) * φ x) ∧
        (∃ w : VΩ, (w : SobolevSpace Ω p).value =ᵐ[mΩ]
          (fun x => ramp κ R hR (s * u x) * φ x)) ∧
        ∀ w : VΩ, (w : SobolevSpace Ω p).value =ᵐ[mΩ]
          (fun x => ramp κ R hR (s * u x) * φ x) →
          R⁻¹ * (∫ x, {y | κ < s * u y ∧ s * u y < κ + R}.indicator
            (fun y => φ y * dot (b y (G y)) (G y)) x ∂mΩ) =
          (∫ x : MΩ, φ x ∂(if s = 1 then (a : Measure MΩ) else (c : Measure MΩ))) +
            s * (∫ᵛ x : MΩ, ramp κ R hR (s * ut x) * φ x ∂<•d) + s * L₀ w -
            s * (∫ x, ramp κ R hR (s * u x) *
              dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂mΩ))
    (hb : IsCenteredField Ω p hp hpn b) :
    ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ φ : MΩ →ᵇ ℝ,
      (∀ N : ℝ, 0 < N → Integrable (fun x =>
        {y | N < s * u y ∧ s * u y < 2 * N}.indicator (fun y => dot (b y (G y)) (G y)) x *
          (if hx : x ∈ Problem.neumann.carrier Ω then φ ⟨x, hx⟩ else 0)) mΩ) ∧
      Tendsto (fun N : ℝ => N⁻¹ * ∫ x,
        {y | N < s * u y ∧ s * u y < 2 * N}.indicator (fun y => dot (b y (G y)) (G y)) x *
          (if hx : x ∈ Problem.neumann.carrier Ω then φ ⟨x, hx⟩ else 0) ∂mΩ) atTop
        (𝓝 (∫ x, φ x ∂(if s = 1 then (a : Measure MΩ) else (c : Measure MΩ)))) := by
  obtain ⟨ν, Λ, hstruct⟩ := hb
  intro s hs φ
  let m := if s = 1 then (a : Measure MΩ) else (c : Measure MΩ)
  let : IsFiniteMeasure m := by unfold m; split <;> infer_instance
  let Y := fun (N : ℝ) => {y | N < s * u y ∧ s * u y < 2 * N}.indicator
    (fun y => dot (b y (G y)) (G y))
  refine continuous_band hΩb (m := m) (Y := Y) ?_ ?_ ?_ φ
  · intro N hN
    have h := (hid (fun _ => 1) ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩
      N N hN hN.le s hs).1
    simpa only [Y, one_mul, two_mul] using h
  · intro N _
    filter_upwards [energy_nonneg hstruct G] with x hx
    simp only [Y, Set.indicator]
    split <;> [exact hx; exact le_rfl]
  · intro g hgc
    have hgc' : IsC1OnClosure Ω g :=
      ⟨Set.univ, isOpen_univ, Set.subset_univ _, (hgc.of_le (by simp)).contDiffOn⟩
    refine (smooth_band hΩb hp hpn hu hg he hid hgc' hs).congr fun N => ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [band, Y, two_mul, Set.indicator]
    split <;> [exact mul_comm _ _; exact (zero_mul _).symm]


open Classical in
/-- `lem:trunc-stab#step5`. The limit has (R1) and (R2).
One diagonal subsequence works at all positive integer heights and for all quasi-continuous
representatives. The compact-value identity, the fixed-strip identity and the two real band
limits hold for every admissible choice of the limit gradient and representative. -/
theorem step5
    (hΩc : IsConnected (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {b : X → X → X}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {μ d : SignedMeasure MΩ} {a c : FiniteMeasure MΩ}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ d a c)
    {L : ℕ → VΩ →L[ℝ] ℝ} {v : ℕ → X → ℝ}
    (hs : ∀ i, IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (L i) (v i))
    {L₀ : VΩ →L[ℝ] ℝ} (hL : Tendsto L atTop (𝓝 L₀))
    {u : X → ℝ}
    (hreg : ∃ G : X → X, ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G)
    (hdata : ∀ (D : ℕ → X → X) (G : X → X),
      (∀ i, MemSobolev Ω 1 le_rfl (v i) (D i)) → MemSobolev Ω 1 le_rfl u G →
      (∀ᵐ x ∂mΩ, Tendsto (fun i => v i x) atTop (𝓝 (u x)) ∧
        Tendsto (fun i => D i x) atTop (𝓝 (G x))) ∧
      (∀ i, MemLp (fun x => WithLp.toLp 2 (b x (D i x))) 1 mΩ) ∧
      MemLp (fun x => WithLp.toLp 2 (b x (G x))) 1 mΩ ∧
      Tendsto (fun i => eLpNorm ((fun x => WithLp.toLp 2 (b x (D i x))) -
        (fun x => WithLp.toLp 2 (b x (G x)))) 1 mΩ) atTop (𝓝 0))
    {C : ℝ} (hconv : ∀ (k : ℝ) (hk : 0 < k), ∃ U : SobolevSpace Ω p,
      U.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) ∧
      (∀ T : ℕ → SobolevSpace Ω p, (∀ i, (T i).value =ᵐ[mΩ] fun x => trunc k hk (v i x)) →
        Tendsto T atTop (𝓝 U)) ∧
      (∫ x, ‖U.grad x‖ ^ p ∂mΩ) ≤ C * (1 + k)) :
    ((∃ G : X → X, ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G) ∧
      ∀ (k : ℝ) (hk : 0 < k), ∃ U : SobolevSpace Ω p, U.value =ᵐ[mΩ] fun x => trunc k hk (u x)) ∧
    (∃ ut : X → ℝ, (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x)))) ∧
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ (ut : X → ℝ) (vt : ℕ → X → ℝ),
    (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
    (∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (vt i x))) →
    QuasiEverywhereOn p (closure (Ω : Set X)) (fun x =>
      (∀ m : ℕ, Tendsto (fun j => trunc (m + 1) (by positivity) (vt (σ j) x)) atTop
        (𝓝 (trunc (m + 1) (by positivity) (ut x)))) ∧
      Tendsto (fun j => vt (σ j) x) atTop (𝓝 (ut x)))) ∧
    (∀ G : X → X, (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G) →
      ∀ ut : X → ℝ, (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x))) →
      (∀ f : ℝ → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      ∀ η : SobolevSpace Ω p, MemLp η.value ⊤ mΩ →
      ∀ z : VΩ, (z : SobolevSpace Ω p).value =ᵐ[mΩ] (fun x => f (u x) * η.value x) →
      ∀ r : X → ℝ, IsQuasiRepOn p .neumann Ω hΩb hΩL η r →
        Integrable (fun x => dot (b x (G x)) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x))) mΩ ∧
        d.Integrable (fun x : MΩ => f (ut x) * r x) ∧
        (∫ x, dot (b x (G x)) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) ∂mΩ) =
          (∫ᵛ x : MΩ, f (ut x) * r x ∂<•d) + L₀ z) ∧
      (∀ φ : X → ℝ, IsC1OnClosure Ω φ → ∀ (κ R : ℝ) (hR : 0 < R), 0 ≤ κ →
      ∀ s : ℝ, s = 1 ∨ s = -1 →
        Integrable ({y | κ < s * u y ∧ s * u y < κ + R}.indicator
          (fun y => φ y * dot (b y (G y)) (G y))) mΩ ∧
        Integrable (fun x => ramp κ R hR (s * u x) *
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) mΩ ∧
        d.Integrable (fun x : MΩ => ramp κ R hR (s * ut x) * φ x) ∧
        (∃ w : VΩ, (w : SobolevSpace Ω p).value =ᵐ[mΩ]
          (fun x => ramp κ R hR (s * u x) * φ x)) ∧
        ∀ w : VΩ, (w : SobolevSpace Ω p).value =ᵐ[mΩ]
          (fun x => ramp κ R hR (s * u x) * φ x) →
          R⁻¹ * (∫ x, {y | κ < s * u y ∧ s * u y < κ + R}.indicator
            (fun y => φ y * dot (b y (G y)) (G y)) x ∂mΩ) =
          (∫ x : MΩ, φ x ∂(if s = 1 then (a : Measure MΩ) else (c : Measure MΩ))) +
            s * (∫ᵛ x : MΩ, ramp κ R hR (s * ut x) * φ x ∂<•d) + s * L₀ w -
            s * (∫ x, ramp κ R hR (s * u x) *
              dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) ∂mΩ)) ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 → ∀ φ : MΩ →ᵇ ℝ,
      (∀ N : ℝ, 0 < N → Integrable (fun x =>
        {y | N < s * u y ∧ s * u y < 2 * N}.indicator (fun y => dot (b y (G y)) (G y)) x *
          (if hx : x ∈ Problem.neumann.carrier Ω then φ ⟨x, hx⟩ else 0)) mΩ) ∧
      Tendsto (fun N : ℝ => N⁻¹ * ∫ x,
        {y | N < s * u y ∧ s * u y < 2 * N}.indicator (fun y => dot (b y (G y)) (G y)) x *
          (if hx : x ∈ Problem.neumann.carrier Ω then φ ⟨x, hx⟩ else 0) ∂mΩ) atTop
        (𝓝 (∫ x, φ x ∂(if s = 1 then (a : Measure MΩ) else (c : Measure MΩ)))))) ∧
    IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ L₀ u := by
  have h1 : 1 < sStar n p hp hpn := lt_trans (by linarith) (sStar_spec n p hp hpn).1
  have htr (k : ℝ) (hk : 0 < k) := (hconv k hk).imp fun _ h => h.1
  have he (k : ℝ) (hk : 0 < k) := (hconv k hk).imp fun _ h => And.intro h.1 h.2.2
  obtain ⟨G₀, hG₀⟩ := hreg
  have hu₁ := hG₀ 1 le_rfl h1
  obtain ⟨r, hr⟩ := finite_rep hΩb hΩc hΩL hp hpn (memLp_one_iff_integrable.mp
    (by simpa using hu₁.1)) hconv
  obtain ⟨σ, hσ, hdiag⟩ := diagonal hΩb hΩc hΩL hp hpn (fun i _ hk => has_trunc (hs i) hk) hconv
  have hD (i : ℕ) : ∃ G : X → X, ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolev Ω s hs (v i) G := by
    obtain ⟨-, G, _, _, _, _, -, h, -⟩ := hs i
    exact ⟨G, h⟩
  choose D hv using hD
  have hqe (ut : X → ℝ) (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
      (vt : ℕ → X → ℝ) (hvt : ∀ i (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (v i x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (vt i x))) :
      QuasiEverywhereOn p (closure (Ω : Set X)) (fun x =>
        Tendsto (fun j => vt (σ j) x) atTop (𝓝 (ut x))) := by
    refine isPolar_mono ?_ (hdiag ut vt hut hvt)
    rintro x ⟨hx, hne⟩
    exact ⟨hx, fun h => hne h.2⟩
  have H (G : X → X) (hu : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G)
      (ut : X → ℝ)
      (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x))) :=
    pass_compact hΩc hb hd hs hL hv hu hconv hσ (hqe ut hut)
  have H' (G : X → X) (hu : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u
      G) (ut : X → ℝ)
      (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x))) :=
    let ⟨ha, hf, hg, ht⟩ := hdata D G (fun i => hv i 1 le_rfl h1) (hu 1 le_rfl h1)
    pass_strip hΩc hb hd hs hL hv hu hconv hσ (hqe ut hut) ha hf hg ht
  have H'' (G : X → X) (hu : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u
      G) (ut : X → ℝ)
      (hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[mΩ] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p .neumann Ω hΩb hΩL w (fun x => trunc k hk (ut x))) :=
    pass_bands hΩb hp hpn (hu 1 le_rfl h1)
      (hdata D G (fun i => hv i 1 le_rfl h1) (hu 1 le_rfl h1)).2.2.1 he
      (H' G hu ut hut) ⟨ν, Λ, hb⟩
  refine ⟨⟨⟨G₀, hG₀⟩, htr⟩, ⟨r, hr⟩, ⟨σ, hσ, hdiag⟩, fun G hu ut hut =>
    ⟨H G hu ut hut, H' G hu ut hut, H'' G hu ut hut⟩, ?_⟩
  refine ⟨hu₁.1.aemeasurable, G₀, r, d, a, c, hd, hG₀, htr, hr, H G₀ hG₀ r hr, ?_, ?_⟩
  · simpa only [one_mul, ite_true] using H'' G₀ hG₀ r hr 1 (Or.inl rfl)
  · simpa only [neg_one_mul, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)] using
      H'' G₀ hG₀ r hr (-1) (Or.inr rfl)


end PLaplace.Paper.lem_trunc_stab

end
