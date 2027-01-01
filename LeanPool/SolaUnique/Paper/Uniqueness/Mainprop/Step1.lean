/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Uniqueness.Pu
public import LeanPool.SolaUnique.Paper.Pure.Compact
public import LeanPool.SolaUnique.Paper.Loads.Loads
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.WeakGradient
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Mainprop: Step1 -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper.mainprop

variable {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
  (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
  (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "W" => SobolevSpace Ω p
local notation "V(" P ")" => (Problem.testSubmodule P Ω p)

/-- The frozen strict approximation predicates, with a prescribed trace sequence in the
Dirichlet case. -/
def StrictApproximation (P : Problem) (a : X → X → X)
    (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p)
    (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (ℒs : ℕ → V(P) →L[ℝ] ℝ)
    (gs : ℕ → PrescribedTrace P Ω hΩb hΩL p) (U : ℕ → W) : Prop :=
  match P, μ, ℒ, g, μs, ℒs, gs with
  | .dirichlet, μ, ℒ, g, μs, ℒs, gs =>
    IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g μs ℒs gs U
  | .neumann, μ, ℒ, _, μs, ℒs, _ =>
    IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ μs ℒs U

/-- The compatibility condition for the prescribed data, which is automatic in the
Dirichlet problem. -/
def Balanced (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ) : Prop :=
  match P, μ, ℒ with
  | .dirichlet, _, _ => True
  | .neumann, μ, ℒ => IsNeumannBalanced Ω hΩb p μ ℒ

/-- The trace or mean of the centered selection, in the form of `prop:loads`. -/
def Normalized (P : Problem) (g : PrescribedTrace P Ω hΩb hΩL p) (u : X → ℝ) : Prop :=
  letI : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  match P, g with
  | .dirichlet, g => ∀ H : W, Submodule.Quotient.mk H = g →
      ∃ w : zeroTraceSubspace Ω 1, (w : SobolevSpace Ω 1).value =ᵐ[mΩ]
        fun x => u x - H.value x
  | .neumann, _ => ∫ x, u x ∂mΩ = 0

/-- The characterization of the bounded-field load (eq:Pu), restricted to the test space. -/
def IsShiftLoad (P : Problem) (Pf : X → X → X) (G : X → X) (L : V(P) →L[ℝ] ℝ) : Prop :=
  ∀ φ : V(P), L φ = -∫ x, dot (Pf x (G x)) (WithLp.ofLp ((φ : W).grad x)) ∂mΩ

/-- The convergences in Step 1 along a cluster subsequence, with the weak gradient specified. -/
structure ClusterConvergence (hp : 2 < p) (hpn : p < n) (a : X → X → X) (U : ℕ → W)
    (u : X → ℝ) (G : X → X) : Prop where
  value_ae : ∀ᵐ x ∂mΩ, Tendsto (fun j => (U j).value x) atTop (𝓝 (u x))
  grad_ae : ∀ᵐ x ∂mΩ, Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (G x))
  sobolev : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
    MemSobolev Ω s hs u G ∧
    Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s) mΩ)
      atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x)
      (ENNReal.ofReal s) mΩ) atTop (𝓝 0)
  flux : ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
    (∀ j, MemLp (fun x => a x (WithLp.ofLp ((U j).grad x))) (ENNReal.ofReal q) mΩ) ∧
    MemLp (fun x => a x (G x)) (ENNReal.ofReal q) mΩ ∧
    Tendsto (fun j => eLpNorm (fun x => a x (WithLp.ofLp ((U j).grad x)) - a x (G x))
      (ENNReal.ofReal q) mΩ) atTop (𝓝 0)

private theorem variation_bounded {P : Problem} {μs : ℕ → SignedMeasure ↥(P.carrier Ω)}
    {μ : SignedMeasure ↥(P.carrier Ω)} (h : IsStrictlyConvergent P Ω hΩb μs μ) :
    (⨆ j, (μs j).totalVariation Set.univ) < ⊤ := by
  have ht : Tendsto (fun j => (μs j).totalVariation Set.univ)
      atTop (𝓝 (μ.totalVariation Set.univ)) := by
    cases P <;> exact h.2
  obtain ⟨M, hM, hlim⟩ := exists_between (measure_lt_top μ.totalVariation Set.univ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_lt_const hM)
  let K := (Finset.range N).sup (fun i => (μs i).totalVariation Set.univ)
  have hK : K < ⊤ := (Finset.sup_lt_iff (by simp)).2 fun i _ => measure_lt_top _ _
  refine (iSup_le (a := max M K) fun j => ?_).trans_lt (max_lt hlim hK)
  by_cases hj : j < N
  · exact (Finset.le_sup (f := fun i => (μs i).totalVariation Set.univ)
      (Finset.mem_range.2 hj)).trans (le_max_right _ _)
  · exact (hN j (le_of_not_gt hj)).le.trans (le_max_left _ _)

private theorem strict_subsequence {P : Problem} {μs : ℕ → SignedMeasure ↥(P.carrier Ω)}
    {μ : SignedMeasure ↥(P.carrier Ω)} (h : IsStrictlyConvergent P Ω hΩb μs μ)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    IsStrictlyConvergent P Ω hΩb (fun j => μs (k j)) μ := by
  cases P <;> exact ⟨fun φ => (h.1 φ).comp hk.tendsto_atTop, h.2.comp hk.tendsto_atTop⟩

private theorem tendsto_of_len_tendsto {f : ℕ → X → X} {r : ENNReal}
    (hf : ∀ j, AEStronglyMeasurable (f j) mΩ)
    (h : Tendsto (fun j => eLpNorm (fun x => len (f j x)) r mΩ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) r mΩ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun j => eLpNorm_mono_eNorm (hf j) fun x => by
      rw [← ofReal_norm, ← ofReal_norm, norm_len]
      exact ENNReal.ofReal_le_ofReal (norm_le_len _))

private theorem flux_memLp [IsFiniteMeasure mΩ] {a : X → X → X}
    (ha : IsCaratheodory Ω a) {p Λ r : ℝ} (hp : 1 < p)
    (hg : ∀ᵐ x ∂mΩ, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)))
    {G : X → X} (hG : MemLp G (ENNReal.ofReal r) mΩ) :
    MemLp (fun x => a x (G x)) (ENNReal.ofReal (r / (p - 1))) mΩ := by
  have hs : 0 < p - 1 := sub_pos.2 hp
  have hlen : MemLp (fun x => len (G x)) (ENNReal.ofReal r) mΩ :=
    (hG.norm.const_mul (Real.sqrt n)).of_le
      (continuous_len.comp_aestronglyMeasurable hG.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (len_nonneg _)]
        exact (len_le_sqrt_mul_norm _).trans (Real.le_norm_self _))
  have hpow := hlen.norm_rpow_div (q := ENNReal.ofReal (p - 1))
    (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_div_of_pos hs, ENNReal.toReal_ofReal hs.le] at hpow
  refine (((memLp_const (1 : ℝ)).add hpow).const_mul Λ).of_le
    (aestronglyMeasurable_caratheodory_comp ha hG.aestronglyMeasurable) ?_
  filter_upwards [hg] with x hx
  simpa only [Pi.add_apply, norm_len] using
    (norm_le_len (a x (G x))).trans ((hx (G x)).trans (Real.le_norm_self _))

omit [Fact (1 ≤ p)] in
private theorem selects_congr (hp : 2 < p) (hpn : p < n) (a : X → X → X)
    {U : ℕ → W} {u v : X → ℝ}
    (hu : Selects Ω hΩb p hp hpn a U u) (he : u =ᵐ[mΩ] v) :
    Selects Ω hΩb p hp hpn a U v := by
  obtain ⟨G, hs, hq⟩ := hu
  refine ⟨G, ?_, hq⟩
  intro s hs₁ hs₂
  obtain ⟨hmem, hval, hgrad⟩ := hs s hs₁ hs₂
  refine ⟨⟨hmem.1.ae_eq he, hmem.2.1, ?_⟩, ?_, hgrad⟩
  · exact hasWeakGradient_congr_ae hmem.2.2 he Filter.EventuallyEq.rfl
  · exact hval.congr fun j => eLpNorm_congr_ae
      (he.mono fun x hx => congrArg (fun t => (U j).value x - t) hx)

private theorem load_difference [IsFiniteMeasure mΩ] (P : Problem) (hp : 1 < p)
    {B C : X → X} (hBm : AEStronglyMeasurable B mΩ) (hCm : AEStronglyMeasurable C mΩ)
    {M : ℝ} (hB : ∀ᵐ x ∂mΩ, len (B x) ≤ M) (hC : ∀ᵐ x ∂mΩ, len (C x) ≤ M)
    {F H : V(P) →L[ℝ] ℝ}
    (hF : ∀ φ : V(P), F φ = -∫ x, dot (B x) (WithLp.ofLp ((φ : W).grad x)) ∂mΩ)
    (hH : ∀ φ : V(P), H φ = -∫ x, dot (C x) (WithLp.ofLp ((φ : W).grad x)) ∂mΩ) :
    ‖F - H‖ ≤ (∫ x, len (B x - C x) ^ (p / (p - 1)) ∂mΩ) ^ (1 / (p / (p - 1))) := by
  let r := p / (p - 1)
  have hc : r.HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have hvec (D : X → X) (hDm : AEStronglyMeasurable D mΩ)
      {K : ℝ} (hD : ∀ᵐ x ∂mΩ, len (D x) ≤ K) :
      MemLp (fun x => len (D x)) (ENNReal.ofReal r) mΩ :=
    MemLp.of_bound (continuous_len.comp_aestronglyMeasurable hDm) K
      (hD.mono fun x hx => (norm_len _).trans_le hx)
  have hdiff : ∀ᵐ x ∂mΩ, len (B x - C x) ≤ 2 * M := by
    filter_upwards [hB, hC] with x hx hy
    exact (len_sub_le (B x) 0 (C x)).trans (by
      simpa [len_neg] using (show len (B x) + len (C x) ≤ 2 * M by linarith))
  have hnon : 0 ≤ (∫ x, len (B x - C x) ^ r ∂mΩ) ^ (1 / r) :=
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (len_nonneg _) _) _
  let : NormedAddCommGroup (V(P)) := inferInstance
  let : NormedSpace ℝ (V(P)) := inferInstance
  refine @ContinuousLinearMap.opNorm_le_bound ℝ ℝ ↥(P.testSubmodule Ω p) ℝ
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) (F - H) _ hnon fun φ => ?_
  let D : X → X := fun x => WithLp.ofLp ((φ : W).grad x)
  have hDm : AEStronglyMeasurable D mΩ :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hD : MemLp (fun x => ‖(φ : W).grad x‖) (ENNReal.ofReal p) mΩ :=
    (Lp.memLp (φ : W).grad).norm
  let : (ENNReal.ofReal r).HolderTriple (ENNReal.ofReal p) 1 := hc.ennrealOfReal
  have hdoti (E : X → X) (hEm : AEStronglyMeasurable E mΩ)
      (hE : MemLp (fun x => len (E x)) (ENNReal.ofReal r) mΩ) :
      Integrable (fun x => dot (E x) (D x)) mΩ :=
    (hE.integrable_mul hD).mono'
      (continuous_dot.comp_aestronglyMeasurable (hEm.prodMk hDm))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Pi.mul_apply, norm_ofLp_eq_len]
        exact abs_dot_le _ _)
  have hHölder := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (ae_of_all mΩ fun x => len_nonneg (B x - C x))
    (ae_of_all mΩ fun x => norm_nonneg ((φ : W).grad x))
    (hvec _ (hBm.sub hCm) hdiff) hD
  have hg : (∫ x, ‖(φ : W).grad x‖ ^ p ∂mΩ) ^ (1 / p) = ‖(φ : W).grad‖ := by
    rw [integral_Lp_norm_rpow, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel (zero_lt_one.trans hp).ne', Real.rpow_one]
  rw [hg] at hHölder
  rw [sub_apply, hF, hH, neg_sub_neg, norm_sub_rev,
    ← integral_sub (hdoti _ hBm (hvec _ hBm hB))
      (hdoti _ hCm (hvec _ hCm hC))]
  calc
    ‖∫ x, (dot (B x) (D x) - dot (C x) (D x)) ∂mΩ‖ =
        ‖∫ x, dot (B x - C x) (D x) ∂mΩ‖ := by simp only [dot_sub_left]
    _ ≤ ∫ x, len (B x - C x) * ‖(φ : W).grad x‖ ∂mΩ :=
      norm_integral_le_of_norm_le ((hvec _ (hBm.sub hCm) hdiff).integrable_mul hD)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, norm_ofLp_eq_len]; exact abs_dot_le _ _)
    _ ≤ _ * ‖(φ : W).grad‖ := hHölder
    _ ≤ _ := mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ ((φ : W).val)) hnon

/-- Dual norm convergence of the bounded-field loads, with the Hölder estimate and its
integrable (p')-power on the right. -/
def ShiftLoadConvergence (P : Problem) (Pf : X → X → X) (U : ℕ → W) (G : X → X)
    (Pj : ℕ → V(P) →L[ℝ] ℝ) (Pu : V(P) →L[ℝ] ℝ) : Prop :=
    let r := p / (p - 1)
    let f (j : ℕ) (x : X) := len (Pf x (WithLp.ofLp ((U j).grad x)) - Pf x (G x)) ^ r
    (∀ j, Integrable (f j) mΩ ∧ ‖Pj j - Pu‖ ≤ (∫ x, f j x ∂mΩ) ^ (1 / r)) ∧
    Tendsto Pj atTop (𝓝 Pu)

private theorem load_convergence [IsFiniteMeasure mΩ] (P : Problem) (hp : 1 < p)
    (Pf : X → X → X) (hPf : IsCaratheodory Ω Pf) {M : ℝ}
    (hbound : ∀ᵐ x ∂mΩ, ∀ z, len (Pf x z) ≤ M)
    {U : ℕ → W} {G : X → X} (hG : AEStronglyMeasurable G mΩ)
    (hconv : ∀ᵐ x ∂mΩ, Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (G x)))
    (Pj : ℕ → V(P) →L[ℝ] ℝ) (Pu : V(P) →L[ℝ] ℝ)
    (hPj : ∀ j, IsShiftLoad Ω p P Pf (fun x => WithLp.ofLp ((U j).grad x)) (Pj j))
    (hPu : IsShiftLoad Ω p P Pf G Pu) :
    ShiftLoadConvergence Ω p P Pf U G Pj Pu := by
  unfold ShiftLoadConvergence
  intro r f
  have hr : 0 < r := div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)
  let B (j : ℕ) (x : X) := Pf x (WithLp.ofLp ((U j).grad x))
  let C (x : X) := Pf x (G x)
  have hb (j : ℕ) : AEStronglyMeasurable (B j) mΩ :=
    aestronglyMeasurable_caratheodory_comp hPf
      ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
  have hc : AEStronglyMeasurable C mΩ := aestronglyMeasurable_caratheodory_comp hPf hG
  have hrcont : Continuous fun t : ℝ => t ^ r :=
    continuous_iff_continuousAt.2 fun t => Real.continuousAt_rpow_const t r (Or.inr hr.le)
  have hfm (j : ℕ) : AEStronglyMeasurable (f j) mΩ :=
    (hrcont.comp continuous_len).comp_aestronglyMeasurable ((hb j).sub hc)
  have hdom (j : ℕ) : ∀ᵐ x ∂mΩ, ‖f j x‖ ≤ (2 * M) ^ r := by
    filter_upwards [hbound] with x hx
    change |len (B j x - C x) ^ r| ≤ _
    rw [abs_of_nonneg (Real.rpow_nonneg (len_nonneg _) _)]
    refine Real.rpow_le_rpow (len_nonneg _) (le_trans (len_sub_le _ 0 _) ?_) hr.le
    simp only [sub_zero, zero_sub, len_neg]
    linarith [hx (WithLp.ofLp ((U j).grad x)), hx (G x)]
  have hlim : Tendsto (fun j => ∫ x, f j x ∂mΩ) atTop (𝓝 0) := by
    rw [← integral_zero (α := X) (μ := mΩ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * M) ^ r)
      hfm (integrable_const _) hdom ?_
    filter_upwards [hPf.2, hconv] with x hPx hGx
    have h := (((hPx.tendsto (G x)).comp hGx).sub tendsto_const_nhds :
      Tendsto (fun j => B j x - C x) atTop (𝓝 (C x - C x)))
    rw [sub_self] at h
    have hh := ((hrcont.comp (continuous_len (n := n))).tendsto (0 : X)).comp h
    simpa only [f, B, C, Function.comp_def, len_zero, Real.zero_rpow hr.ne'] using hh
  have hpow : Tendsto (fun j => (∫ x, f j x ∂mΩ) ^ (1 / r))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.2 hr).ne'] using
      (Real.continuousAt_rpow_const 0 (1 / r) (Or.inr (one_div_nonneg.2 hr.le))).tendsto.comp hlim
  let : NormedAddCommGroup (V(P)) := inferInstance
  let : NormedSpace ℝ (V(P)) := inferInstance
  have hestimate (j : ℕ) : ‖Pj j - Pu‖ ≤ (∫ x, f j x ∂mΩ) ^ (1 / r) :=
    load_difference Ω p P hp (hb j) hc (hbound.mono fun _ hx => hx _) (hbound.mono fun _ hx => hx _)
      (hPj j) hPu
  refine ⟨fun j => ⟨Integrable.of_bound (hfm j) _ (hdom j), hestimate j⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ => norm_nonneg
      _) hestimate

/-- Every strict energy approximation of these data selects the specified function. -/
def IsSelection (hp : 2 < p) (hpn : p < n) (P : Problem) (b : X → X → X)
    (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) (u : X → ℝ) : Prop :=
  ∀ μs ℒs gs U, StrictApproximation Ω hΩb hΩL p P b μ ℒ g μs ℒs gs U →
    Selects Ω hΩb p hp hpn b U u

private theorem compact_clusters (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (P : Problem) (a : X → X → X)
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : V(P) →L[ℝ] ℝ) (ℒs : ℕ → V(P) →L[ℝ] ℝ)
    (μ : SignedMeasure ↥(P.carrier Ω)) (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (U : ℕ → W) (hμs : ∀ j, IsEnergyMeasure P Ω hΩb p (μs j))
    (hU : ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p a (μs j) (ℒs j) (U j))
    (hμ : IsStrictlyConvergent P Ω hΩb μs μ) (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hP : match P, μs, ℒs with
      | .dirichlet, _, _ => ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL
          p)‖ ≤ M
      | .neumann, μs, ℒs => (∀ j, IsNeumannBalanced Ω hΩb p (μs j) (ℒs j)) ∧
          ∀ j, ∫ x, (U j).value x ∂mΩ = 0) :
    ∀ k : ℕ → ℕ, StrictMono k → ∃ l : ℕ → ℕ, StrictMono l ∧
      ∃ (u : X → ℝ) (G : X → X),
        ClusterConvergence Ω p hp hpn a (fun j => U (k (l j))) u G := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  intro k hk
  obtain ⟨l, hl, u, G, hu, hg, hs, hq⟩ :=
    (lem_compact Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ P a ha hgrowth ℒ ℒs μs hμs U hU
      (variation_bounded Ω hΩb hμ) hℒ hP).2.1 k hk
  let D (j : ℕ) (x : X) := WithLp.ofLp ((U (k (l j))).grad x)
  have he (j : ℕ) : MemLp (D j) (ENNReal.ofReal p) mΩ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap.comp_memLp'
        (Lp.memLp _)
  have haBound : ∀ᵐ x ∂mΩ, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) :=
    hgrowth.mono fun x hx z => (hx z z z).1
  refine ⟨l, hl, u, G, hu, hg, ?_, ?_⟩
  · intro s hs₀ hs₁
    obtain ⟨hmem, hsum⟩ := hs s hs₀ hs₁
    refine ⟨hmem, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) (fun _ => le_self_add), ?_⟩
    refine tendsto_of_len_tendsto Ω ((fun _ => ?_) : ∀ j, AEStronglyMeasurable
      (fun x => D j x - G x) mΩ) ?_
    · exact (he _).aestronglyMeasurable.sub hmem.2.1.aestronglyMeasurable
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => bot_le) (fun _ => le_add_self)
  · intro q hq₀ hq₁
    let r := q * (p - 1)
    have hr₀ : 1 ≤ r := by dsimp [r]; nlinarith
    have hr₁ : r < sStar n p hp hpn := by
      unfold sStar
      rw [mul_comm (n : ℝ), mul_div_assoc]
      simpa only [r, mul_comm q] using mul_lt_mul_of_pos_left hq₁ (sub_pos.2 (show 1 < p by
          linarith))
    have hG := (hs r hr₀ hr₁).1.2.1
    have hqr : r / (p - 1) = q := mul_div_cancel_right₀ _ (by linarith)
    have hflux (F : X → X) (hF : MemLp F (ENNReal.ofReal r) mΩ) :
        MemLp (fun x => a x (F x)) (ENNReal.ofReal q) mΩ := by
      rw [← hqr]
      exact flux_memLp Ω ha (by linarith : 1 < p) haBound hF
    have hj (j : ℕ) := hflux (D j) ((he j).mono_exponent
      (ENNReal.ofReal_le_ofReal (hr₁.trans (sStar_spec n p hp hpn).2).le))
    have hG' := hflux G hG
    exact ⟨hj, hG', tendsto_of_len_tendsto Ω
      (fun j => (hj j).aestronglyMeasurable.sub hG'.aestronglyMeasurable) (hq q hq₀ hq₁)⟩

private theorem approximate_subsequence {P : Problem} {a : X → X → X}
    {μ : SignedMeasure ↥(P.carrier Ω)} {ℒ : V(P) →L[ℝ] ℝ}
    {g : PrescribedTrace P Ω hΩb hΩL p}
    {μs : ℕ → SignedMeasure ↥(P.carrier Ω)} {ℒs : ℕ → V(P) →L[ℝ] ℝ}
    {gs : ℕ → PrescribedTrace P Ω hΩb hΩL p} {U : ℕ → W}
    (h : StrictApproximation Ω hΩb hΩL p P a μ ℒ g μs ℒs gs U)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    StrictApproximation Ω hΩb hΩL p P a μ ℒ g
      (fun j => μs (k j)) (fun j => ℒs (k j)) (fun j => gs (k j)) (fun j => U (k j)) := by
  cases P
  · exact ⟨fun j => h.1 (k j), fun j => h.2.1 (k j),
      strict_subsequence Ω hΩb h.2.2.1 hk, h.2.2.2.1.comp hk.tendsto_atTop,
      h.2.2.2.2.comp hk.tendsto_atTop⟩
  · exact ⟨fun j => h.1 (k j), fun j => h.2.1 (k j),
      strict_subsequence Ω hΩb h.2.2.1 hk, h.2.2.2.1.comp hk.tendsto_atTop,
      fun j => h.2.2.2.2.1 (k j), fun j => h.2.2.2.2.2 (k j)⟩

private theorem shifted_approximation {P : Problem} {a b : X → X → X}
    {μ : SignedMeasure ↥(P.carrier Ω)} {ℒ Pu : V(P) →L[ℝ] ℝ}
    {g : PrescribedTrace P Ω hΩb hΩL p}
    {μs : ℕ → SignedMeasure ↥(P.carrier Ω)} {ℒs Pj : ℕ → V(P) →L[ℝ] ℝ}
    {gs : ℕ → PrescribedTrace P Ω hΩb hΩL p} {U : ℕ → W}
    (h : StrictApproximation Ω hΩb hΩL p P a μ ℒ g μs ℒs gs U)
    (hEq : ∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p a (μs j) (ℒs j) (U j) →
      SatisfiesEnergyEquation P Ω hΩb hΩL p b (μs j) (ℒs j + Pj j) (U j))
    (hadd : Tendsto (fun j => ℒs j + Pj j) atTop (𝓝 (ℒ + Pu)))
    (hzero : ∀ j, ∀ one : V(P), (one : W).value =ᵐ[mΩ] (fun _ => (1 : ℝ)) → Pj j one = 0) :
    StrictApproximation Ω hΩb hΩL p P b μ (ℒ + Pu) g μs (fun j => ℒs j + Pj j) gs U := by
  cases P
  · exact ⟨h.1, fun j => ⟨hEq j (h.2.1 j).1, (h.2.1 j).2⟩, h.2.2.1, hadd, h.2.2.2.2⟩
  · refine ⟨h.1, fun j => hEq j (h.2.1 j), h.2.2.1, hadd, ?_, h.2.2.2.2.2⟩
    intro j
    let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have h1 : (oneSobolev Ω hΩb p).value =ᵐ[mΩ] (fun _ => (1 : ℝ)) :=
      (memLp_const (1 : ℝ)).coeFn_toLp
    have hzero' := hzero j ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ h1
    unfold IsNeumannBalanced
    rw [add_apply, hzero', add_zero]
    exact h.2.2.2.2.1 j

private theorem centered_selection (hp : 2 < p) (hpn : p < n) (hΩc : IsConnected (Ω : Set X))
    (P : Problem) (b : X → X → X) (ν₁ Λ₁ : ℝ)
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hbrate : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    {μ : SignedMeasure ↥(P.carrier Ω)} {ℒ : V(P) →L[ℝ] ℝ}
    {g : PrescribedTrace P Ω hΩb hΩL p} {u : X → ℝ}
    {μs : ℕ → SignedMeasure ↥(P.carrier Ω)} {ℒs : ℕ → V(P) →L[ℝ] ℝ}
    {gs : ℕ → PrescribedTrace P Ω hΩb hΩL p} {U : ℕ → W}
    (hbal : Balanced Ω hΩb p P μ ℒ)
    (hshift : StrictApproximation Ω hΩb hΩL p P b μ ℒ g μs ℒs gs U)
    (hlim : Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) 1 mΩ) atTop (𝓝 0)) :
    IsSelection Ω hΩb hΩL p hp hpn P b μ ℒ g u ∧ Normalized Ω hΩb hΩL p P g u := by
  obtain ⟨_, _, hloads⟩ := prop_loads Ω hΩb hΩc hΩL p hp hpn ν₁
  obtain ⟨v, hselect, _⟩ := (hloads P b hbrate Λ₁ hb μ g).1 ℒ (by cases P <;> exact hbal)
  have hv : IsSelection Ω hΩb hΩL p hp hpn P b μ ℒ g v := by
    intro ms ls ts Ws hWs
    exact hselect.1 ms ls Ws (by
      cases P
      · exact ⟨ts, hWs⟩
      · exact hWs)
  obtain ⟨_, hsV, _⟩ := hv _ _ _ _ hshift
  have hs : 1 < sStar n p hp hpn := by
    have := (sStar_spec n p hp hpn).1
    linarith
  have huv : u =ᵐ[mΩ] v := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim)
    (tendstoInMeasure_of_tendsto_eLpNorm (by simp) (hsV 1 le_rfl hs).2.1)
  refine ⟨fun ms ls ts Ws hWs => selects_congr Ω hΩb p hp hpn b (hv ms ls ts Ws hWs) huv.symm, ?_⟩
  cases P
  · intro H hH
    obtain ⟨w, hw⟩ := hselect.2 H hH
    exact ⟨w, hw.trans (huv.symm.mono fun x hx => congrArg (· - H.value x) hx)⟩
  · exact (integral_congr_ae huv).trans hselect.2

/-- `mainprop#step1`. Every subsequence of a strict approximation has a
cluster subsequence. For every cluster point, the bounded-field loads converge in the dual and
yield a strict centered approximation with the original traces and balance. Its limit is the
centered selection with the prescribed trace or mean. -/
theorem step1 (hΩc : IsConnected (Ω : Set X))
    (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : X → X → X) (ha : IsCaratheodory Ω a)
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (b Pf : X → X → X) (ν₁ Λ₁ C_P : ℝ)
    (hsc1 : ∀ᵐ x ∂mΩ, ∀ z : X, a x z = b x z + Pf x z)
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hPf : IsCaratheodory Ω Pf) (hC_P : 1 ≤ C_P)
    (hPfbd : ∀ᵐ x ∂mΩ, ∀ z : X, len (Pf x z) ≤ C_P)
    (hbrate : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (P : Problem) (μ : SignedMeasure ↥(P.carrier Ω)) (ℒ : V(P) →L[ℝ] ℝ)
    (g : PrescribedTrace P Ω hΩb hΩL p) (hbal : Balanced Ω hΩb p P μ ℒ)
    (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (ℒs : ℕ → V(P) →L[ℝ] ℝ)
    (gs : ℕ → PrescribedTrace P Ω hΩb hΩL p) (U : ℕ → W)
    (happrox : StrictApproximation Ω hΩb hΩL p P a μ ℒ g μs ℒs gs U) :
    (∀ k : ℕ → ℕ, StrictMono k → ∃ l : ℕ → ℕ, StrictMono l ∧
      ∃ (u : X → ℝ) (G : X → X),
        ClusterConvergence Ω p hp hpn a (fun j => U (k (l j))) u G) ∧
    ∀ (k : ℕ → ℕ), StrictMono k → ∀ (u : X → ℝ) (G : X → X),
      ClusterConvergence Ω p hp hpn a (fun j => U (k j)) u G →
      let Represents (Pj : ℕ → V(P) →L[ℝ] ℝ) (Pu : V(P) →L[ℝ] ℝ) :=
        (∀ j, IsShiftLoad Ω p P Pf (fun x => WithLp.ofLp ((U (k j)).grad x)) (Pj j)) ∧
        IsShiftLoad Ω p P Pf G Pu
      (∃ (Pj : ℕ → V(P) →L[ℝ] ℝ) (Pu : V(P) →L[ℝ] ℝ), Represents Pj Pu) ∧
      ∀ Pj Pu, Represents Pj Pu →
        ShiftLoadConvergence Ω p P Pf (fun j => U (k j)) G Pj Pu ∧
        Balanced Ω hΩb p P μ (ℒ + Pu) ∧
        StrictApproximation Ω hΩb hΩL p P b μ (ℒ + Pu) g
          (fun j => μs (k j)) (fun j => ℒs (k j) + Pj j) (fun j => gs (k j)) (fun j => U (k j)) ∧
        IsSelection Ω hΩb hΩL p hp hpn P b μ (ℒ + Pu) g u ∧
        Normalized Ω hΩb hΩL p P g u := by
  classical
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hcomp := compact_clusters Ω hΩb hΩL p hΩc hp hpn ν Λ hν hνΛ P a ha hgrowth ℒ ℒs μ μs U
  constructor
  · cases P
    · have hsol (j : ℕ) : IsEnergyDirichletSolution Ω hΩb hΩL p a (μs j) (ℒs j) (gs j) (U j) :=
        happrox.2.1 j
      have ht : Tendsto (fun j => (gs j : TraceSpace Ω hΩb hΩL p)) atTop (𝓝 g) := happrox.2.2.2.2
      have hbounded : Bornology.IsBounded (Set.range
          (fun j => (gs j : TraceSpace Ω hΩb hΩL p))) :=
        Metric.isBounded_range_of_tendsto (fun j => (gs j : TraceSpace Ω hΩb hΩL p)) ht
      obtain ⟨M, hM⟩ := (isBounded_iff_forall_norm_le (E := TraceSpace Ω hΩb hΩL p)).1 hbounded
      exact hcomp happrox.1 (fun j => (hsol j).1) happrox.2.2.1 happrox.2.2.2.1
        ⟨M, fun j => (hsol j).2.symm ▸ hM _ (Set.mem_range_self j)⟩
    · exact hcomp happrox.1 happrox.2.1 happrox.2.2.1 happrox.2.2.2.1 happrox.2.2.2.2
  intro k hk u G hu Represents
  have hs : 1 < sStar n p hp hpn := by
    have := (sStar_spec n p hp hpn).1
    linarith
  have hmem := (hu.sobolev 1 le_rfl hs).1
  have hPu := eq_Pu Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate
    b Pf ν₁ Λ₁ C_P hsc1 hb hPf hC_P hPfbd hbrate
  have hex (v : X → ℝ) (D : X → X) (hv : MemSobolev Ω 1 le_rfl v D) :
      ∃ L : V(P) →L[ℝ] ℝ, IsShiftLoad Ω p P Pf D L ∧
        ∀ one : V(P), (one : W).value =ᵐ[mΩ] (fun _ => (1 : ℝ)) → L one = 0 := by
    obtain ⟨L, hL, _, h1⟩ := hPu.1 v D hv
    exact ⟨L.comp (P.testSubmodule Ω p).subtypeL, fun φ => (hL φ).2, fun one => h1 one⟩
  have henergyMem (j : ℕ) : MemSobolev Ω 1 le_rfl (U (k j)).value
      (fun x => WithLp.ofLp ((U (k j)).grad x)) := by
    have hm := memSobolev_of_sobolevSpace (U (k j))
    have hp₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 Fact.out
    exact ⟨by simpa using hm.1.mono_exponent hp₁, by simpa using hm.2.1.mono_exponent hp₁, hm.2.2⟩
  have hexU (j : ℕ) : ∃ L : V(P) →L[ℝ] ℝ,
      IsShiftLoad Ω p P Pf (fun x => WithLp.ofLp ((U (k j)).grad x)) L := by
    obtain ⟨L, hL, _⟩ := hex _ _ (henergyMem j)
    exact ⟨L, hL⟩
  choose PU hPU using hexU
  obtain ⟨L, hL, _⟩ := hex u G hmem
  refine ⟨⟨PU, L, hPU, hL⟩, ?_⟩
  intro Pj Pu hrep
  obtain ⟨hPj, hPuG⟩ := hrep
  have hload := load_convergence Ω p P (by linarith : 1 < p) Pf hPf hPfbd
    hmem.2.1.aestronglyMeasurable hu.grad_ae Pj Pu hPj hPuG
  have hconv := hload.2
  refine ⟨hload, ?_⟩
  have happk := approximate_subsequence Ω hΩb hΩL p happrox hk
  have hz (v : X → ℝ) (D : X → X) (hv : MemSobolev Ω 1 le_rfl v D)
      (F : V(P) →L[ℝ] ℝ) (hF : IsShiftLoad Ω p P Pf D F)
      (one : V(P)) (hone : (one : W).value =ᵐ[mΩ] (fun _ => (1 : ℝ))) :
      F one = 0 := by
    obtain ⟨H, hH, hz⟩ := hex v D hv
    exact (hF one).trans ((hH one).symm.trans (hz one hone))
  have hshiftBal : Balanced Ω hΩb p P μ (ℒ + Pu) := by
    cases P
    · trivial
    · have h1 : (oneSobolev Ω hΩb p).value =ᵐ[mΩ] (fun _ => (1 : ℝ)) :=
        (memLp_const (1 : ℝ)).coeFn_toLp
      have hzero := hz u G hmem Pu hPuG ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ h1
      change IsNeumannBalanced Ω hΩb p μ (ℒ + Pu)
      unfold IsNeumannBalanced
      rw [add_apply, hzero, add_zero]
      exact hbal
  let : NormedAddCommGroup (V(P)) := inferInstance
  let : NormedSpace ℝ (V(P)) := inferInstance
  have hadd : Tendsto (fun j => ℒs (k j) + Pj j) atTop (𝓝 (ℒ + Pu)) := by
    have hl : Tendsto (fun j => ℒs (k j)) atTop (𝓝 ℒ) := by
      cases P <;> exact happk.2.2.2.1
    exact hl.add hconv
  have hm (j : ℕ) : IsEnergyMeasure P Ω hΩb p (μs (k j)) := by
    cases P <;> exact happk.1 j
  have hshift := shifted_approximation Ω hΩb hΩL p happk
    (fun j => (hPu.2.1 P _ (hm j) _ _ _ (hPj j)).1) hadd
    (fun j => hz _ _ (henergyMem j) (Pj j) (hPj j))
  exact ⟨hshiftBal, hshift, centered_selection Ω hΩb hΩL p hp hpn hΩc P b ν₁ Λ₁ hb hbrate
    hshiftBal hshift (by simpa using (hu.sobolev 1 le_rfl hs).2.1)⟩

end PLaplace.Paper.mainprop

end
