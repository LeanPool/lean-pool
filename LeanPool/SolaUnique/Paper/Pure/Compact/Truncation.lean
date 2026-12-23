/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.PureEq.WithLoad
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import LeanPool.SolaUnique.Paper.Pure.Compact.DifferenceTest
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductIdentity

/-! # Compact: Truncation -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "W" => SobolevSpace Ω p
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "pr" => ENNReal.ofReal p
local notation "D[" η "]" => (fun x i => fderiv ℝ η x (Pi.single i 1))

private theorem truncation_fatou (μ : Measure X) {p : ℝ} (hp : 0 < p)
    (u : ℕ → X → ℝ) (G : ℕ → X → X) (v : X → ℝ) (H : X → X)
    (hum : ∀ j, AEMeasurable (u j) μ) (hGm : ∀ j, AEMeasurable (G j) μ)
    (hU : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hG : ∀ᵐ x ∂μ, Tendsto (fun j => G j x) atTop (𝓝 (H x)))
    (k : ℝ) :
    (∫⁻ x, ENNReal.ofReal (len (if |v x| < k then H x else 0) ^ p) ∂μ) ≤
      atTop.liminf (fun j => ∫⁻ x, ENNReal.ofReal (len (if |u j x| < k then G j x else 0) ^ p)
          ∂μ) := by
  let e (z : X) := ENNReal.ofReal (len z ^ p)
  have he : Continuous e :=
    ENNReal.continuous_ofReal.comp (continuous_len.rpow_const (fun _ => Or.inr hp.le))
  let F (j : ℕ) (x : X) := e (if |u j x| < k then G j x else 0)
  have hFm (j : ℕ) : AEMeasurable (F j) μ := by
    refine he.measurable.comp_aemeasurable ?_
    have hk : NullMeasurableSet {x | |u j x| < k} μ :=
      nullMeasurableSet_lt (continuous_abs.measurable.comp_aemeasurable (hum j)) aemeasurable_const
    classical
    refine ((hGm j).indicator₀ hk).congr (ae_of_all _ fun x => ?_)
    rw [Set.indicator_apply]
    rfl
  have hFatou := lintegral_liminf_le' (u := atTop) hFm
  refine (lintegral_mono_ae ?_).trans hFatou
  filter_upwards [hU, hG] with x hx hg
  by_cases hv : |v x| < k
  · have hh : ∀ᶠ j in atTop, |u j x| < k := hx.abs.eventually_lt_const hv
    have hlim : Tendsto (fun j => F j x) atTop (𝓝 (e (H x))) := by
      refine ((he.tendsto (H x)).comp hg).congr' ?_
      filter_upwards [hh] with j hj
      simp only [F, hj, ite_true, Function.comp_apply]
    change e (if |v x| < k then H x else 0) ≤ _
    simp only [hv, ite_true, hlim.liminf_eq, le_rfl]
  · have hz : e 0 = 0 := by simp [e, len_zero, Real.zero_rpow hp.ne']
    change e (if |v x| < k then H x else 0) ≤ _
    simp only [hv, ite_false, hz]
    exact zero_le

private theorem truncation_zero_flux_load (hb : Bornology.IsBounded (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (P : Problem) (B : X → X → X) (hB : IsCaratheodory Ω B)
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B) :
    ∃ L₀ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ,
      (∀ w : ↥(P.testSubmodule Ω p),
        let f := fun x => dot (B x 0) (WithLp.ofLp ((w : W).grad x))
        Integrable f mΩ ∧ (∫ x, f x ∂mΩ) = L₀ w) ∧
      (IsCenteredField Ω p hp hpn B → L₀ = 0 ∧ ∫ x, len (B x 0) ∂mΩ = 0) := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let q := ENNReal.ofReal (p / (p - 1))
  have hp₁ : 1 < p := one_lt_two.trans hp
  let : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr ((one_le_div (sub_pos.mpr hp₁)).2 (by linarith))⟩
  let : ENNReal.HolderConjugate q pr := (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
  let grad : ↥(P.testSubmodule Ω p) →L[ℝ] Lp E pr mΩ :=
    ((WithLp.sndL pr ℝ _ _).comp (sobolevSubmodule Ω p).subtypeL).comp
      (P.testSubmodule Ω p).subtypeL
  let F (x : X) := WithLp.toLp 2 (B x 0)
  have hgrow : ∀ᵐ x ∂mΩ, ∀ z, len (B x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
    filter_upwards [hg] with x hx z
    exact (hx z 0 0).1
  have hF : MemLp F q mΩ := by
    simpa only [F, WithLp.ofLp_zero] using
      memLp_flux hp₁ hB.1 hB.2 (memLp_const (1 : ℝ)) hgrow (memLp_const (0 : E))
  let ip : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let L₀ := (ip.lpPairing mΩ q pr (hF.toLp F)).comp grad
  have hdot (v w : E) : ip v w = dot (WithLp.ofLp v) (WithLp.ofLp w) := by
    rw [show ip v w = inner ℝ v w from rfl, PiLp.inner_apply]
    unfold dot
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hRep (w : ↥(P.testSubmodule Ω p)) :
      Integrable (fun x => dot (B x 0) (WithLp.ofLp ((w : W).grad x))) mΩ ∧
        (∫ x, dot (B x 0) (WithLp.ofLp ((w : W).grad x)) ∂mΩ) = L₀ w := by
    have hi := ip.memLp_of_bilin 1 hF (Lp.memLp (grad w))
    constructor
    · exact (memLp_one_iff_integrable.1 hi).congr
        (ae_of_all _ fun x => hdot (F x) ((grad w) x))
    · change _ = ip.lpPairing mΩ q pr (hF.toLp F) (grad w)
      rw [ip.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx, hdot]
      rfl
  refine ⟨L₀, hRep, fun hC => ?_⟩
  obtain ⟨_, _, _, _, _, _, hGrowth⟩ := hC
  have hZero : ∀ᵐ x ∂mΩ, B x 0 = 0 := by
    filter_upwards [hGrowth] with x hx
    have h := (hx 0 0 0).1
    rw [len_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] at h
    exact norm_le_zero_iff.mp ((norm_le_len _).trans h)
  constructor
  · ext w
    rw [zero_apply, ← (hRep w).2]
    have h : (fun x => dot (B x 0) (WithLp.ofLp ((w : W).grad x))) =ᵐ[mΩ] fun _ => 0 :=
      hZero.mono fun x hx => by
        change dot (B x 0) (WithLp.ofLp ((w : W).grad x)) = 0
        rw [hx]
        simp [dot]
    rw [integral_congr_ae h, integral_zero]
  · have h : (fun x => len (B x 0)) =ᵐ[mΩ] fun _ => 0 :=
      hZero.mono fun x hx => by
        change len (B x 0) = 0
        rw [hx, len_zero]
    rw [integral_congr_ae h, integral_zero]

private theorem truncation_cutoff {P : Problem} (K : Set X) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set X) ∨ (P = .neumann ∧ K = closure (Ω : Set X))) :
    ∃ (η : X → ℝ) (A : ℝ), ContDiff ℝ ∞ η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ K, η x = 1) ∧
      ((HasCompactSupport η ∧ tsupport η ⊆ (Ω : Set X)) ∨
        (P = .neumann ∧ K = closure (Ω : Set X) ∧ η = 1)) ∧
      0 ≤ A ∧ (∀ x, ‖fderiv ℝ η x‖ ≤ A ∧ len (D[η] x) ≤ A) ∧
      (P = .neumann → K = closure (Ω : Set X) → A = 0) := by
  classical
  by_cases hg : P = .neumann ∧ K = closure (Ω : Set X)
  · refine ⟨1, 0, contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl,
      Or.inr ⟨hg.1, hg.2, rfl⟩, le_rfl, ?_, fun _ _ => rfl⟩
    intro x
    have h : fderiv ℝ (fun _ : X => (1 : ℝ)) x = 0 := fderiv_const_apply _
    change ‖fderiv ℝ (fun _ : X => (1 : ℝ)) x‖ ≤ 0 ∧
      len (fun i => fderiv ℝ (fun _ : X => (1 : ℝ)) x (Pi.single i 1)) ≤ 0
    rw [h, show (fun i : Fin n => (0 : X →L[ℝ] ℝ) (Pi.single i 1)) = 0 from rfl, len_zero,
        norm_zero]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨η, hη, hηc, hηs, hη01, V, -, hKV, -, hηV⟩ :=
      exists_smooth_cutoff_eq_one Ω.isOpen hK (hKΩ.resolve_right hg)
    have hDc : HasCompactSupport (fderiv ℝ η) := hηc.fderiv (𝕜 := ℝ)
    obtain ⟨A, hA⟩ := (hη.continuous_fderiv (by simp)).bounded_above_of_compact_support hDc
    have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
    refine ⟨η, A + Real.sqrt n * A, hη, hη01, fun x hx => hηV x (hKV hx), Or.inl ⟨hηc, hηs⟩,
      by positivity, ?_, fun h₁ h₂ => (hg ⟨h₁, h₂⟩).elim⟩
    intro x
    refine ⟨(hA x).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
    have hd : ‖D[η] x‖ ≤ A := (pi_norm_le_iff_of_nonneg hA₀).2 fun i => by
      have h := (fderiv ℝ η x).le_opNorm (Pi.single i (1 : ℝ))
      rw [Pi.norm_single, norm_one, mul_one] at h
      exact h.trans (hA x)
    exact (len_le_sqrt_mul_norm _).trans ((mul_le_mul_of_nonneg_left hd
      (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_left hA₀))

private theorem truncation_zero_pairing (hb : Bornology.IsBounded (Ω : Set X))
    (hL : IsLipschitzDomain (Ω : Set X)) (P : Problem)
    (lam : SignedMeasure ↥(P.carrier Ω)) (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hLlam : IsEnergyPairing P Ω hb hL p lam L) :
    IsEnergyMeasure P Ω hb p 0 ∧ IsEnergyPairing P Ω hb hL p 0 0 := by
  have hZero : IsEnergyPairing P Ω hb hL p 0 0 := by
    intro f hf
    obtain ⟨w, hw, -, -⟩ := hLlam f hf
    refine ⟨w, hw, ?_, by simp⟩
    change Integrable _ (0 : SignedMeasure ↥(P.carrier Ω)).variation
    rw [VectorMeasure.variation_zero]
    exact integrable_zero_measure
  refine ⟨⟨0, fun f hf => ?_⟩, hZero⟩
  obtain ⟨w, hw, hi, he⟩ := hZero f hf
  exact ⟨w, hw, hi, by rw [← he, zero_apply, abs_zero, zero_mul]⟩

private theorem truncation_neumann_zero_balanced (hb : Bornology.IsBounded (Ω : Set X))
    (B : X → X → X) (L₀ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hL₀ : ∀ w : ↥(Problem.neumann.testSubmodule Ω p),
      let f := fun x => dot (B x 0) (WithLp.ofLp ((w : W).grad x))
      Integrable f mΩ ∧ (∫ x, f x ∂mΩ) = L₀ w) :
    IsNeumannBalanced Ω hb p 0 L₀ := by
  let one : ↥(Problem.neumann.testSubmodule Ω p) := ⟨oneSobolev Ω hb p, Submodule.mem_top⟩
  change (0 : SignedMeasure ↥(Problem.neumann.carrier Ω)) Set.univ + L₀ one = 0
  rw [zero_apply, zero_add, ← (hL₀ one).2]
  have hgrad : ⇑(one : W).grad =ᵐ[mΩ] fun _ => (0 : E) := Lp.coeFn_zero _ _ _
  have h : (fun x => dot (B x 0) (WithLp.ofLp ((one : W).grad x))) =ᵐ[mΩ] fun _ => 0 :=
    hgrad.mono fun x hx => by
      change dot (B x 0) (WithLp.ofLp ((one : W).grad x)) = 0
      rw [hx, WithLp.ofLp_zero, dot_zero]
  rw [integral_congr_ae h, integral_zero]

omit [Fact (1 ≤ p)] in
private theorem truncation_flux_zero_memLp (hb : Bornology.IsBounded (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {B : X → X → X} (hB : IsCaratheodory Ω B) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (q : ENNReal) : MemLp (fun x => len (B x 0)) q mΩ := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  refine MemLp.of_bound (continuous_len.comp_aestronglyMeasurable (hB.1 0).aestronglyMeasurable)
      Λ ?_
  filter_upwards [hg] with x hx
  have h := (hx 0 0 0).1
  rwa [len_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), add_zero, mul_one,
    ← Real.norm_of_nonneg (len_nonneg _)] at h

private theorem truncation_prepend_zero {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (P : Problem)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hlams : ∀ j, IsEnergyMeasure P Ω hΩb p (lams j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (lams j)
      (hlams j) (ℒs j) (U j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hP : match P, lams, ℒs with
      | .dirichlet, _, _ =>
          ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M
      | .neumann, lams, ℒs =>
          (∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j)) ∧
            ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0)
    (hFlux : ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      (⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)))) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤)
    (L₀ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hL₀ : ∀ w : ↥(P.testSubmodule Ω p),
      let f := fun x => dot (B x 0) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
      Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (∫ x in (Ω : Set (Fin n → ℝ)), f x) = L₀ w)
    (h0 : IsEnergyMeasure P Ω hΩb p 0) (h0P : IsEnergyPairing P Ω hΩb hΩL p 0 0) :
    let U' : ℕ → SobolevSpace Ω p := fun j => Nat.casesOn j 0 U
    let L' : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ := fun j => Nat.casesOn j L₀ ℒs
    let m' : ℕ → SignedMeasure ↥(P.carrier Ω) := fun j => Nat.casesOn j 0 lams
    let hm' : ∀ j, IsEnergyMeasure P Ω hΩb p (m' j) := fun j => Nat.casesOn j h0 hlams
    (∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth
      (m' j) (hm' j) (L' j) (U' j)) ∧
    (⨆ j, (m' j).totalVariation Set.univ) < ⊤ ∧ Tendsto L' atTop (𝓝 ℒ) ∧
    (match P, m', L' with
      | .dirichlet, _, _ =>
          ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U' j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M
      | .neumann, m', L' =>
          (∀ j, IsNeumannBalanced Ω hΩb p (m' j) (L' j)) ∧
            ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U' j).value x = 0) ∧
    ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      (⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U' j).grad x)))) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤ := by
  intro U' L' m' hm'
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hzgrad : ⇑(0 : SobolevSpace Ω p).grad =ᵐ[μ] fun _ => (0 : EuclideanSpace ℝ (Fin n)) :=
    Lp.coeFn_zero _ _ _
  have hzval : ⇑(0 : SobolevSpace Ω p).value =ᵐ[μ] fun _ => (0 : ℝ) :=
    Lp.coeFn_zero _ _ _
  refine ⟨?_, ?_, (tendsto_add_atTop_iff_nat 1).1 hℒ, ?_, ?_⟩
  · intro j
    cases j with
    | succ j => exact hU j
    | zero =>
      refine ⟨0, h0P, fun w => ?_⟩
      have he : (fun x => dot (B x 0) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) =ᵐ[μ]
          (fun x => dot (B x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) := by
        filter_upwards [hzgrad] with x hx
        rw [hx, WithLp.ofLp_zero]
      exact ⟨(hL₀ w).1.congr he, (integral_congr_ae he.symm).trans
        ((hL₀ w).2.trans (zero_add _).symm)⟩
  · refine (iSup_le (a := ⨆ j, (lams j).totalVariation Set.univ) fun j => ?_).trans_lt hTV
    cases j with
    | zero =>
      change (0 : SignedMeasure ↥(P.carrier Ω)).totalVariation Set.univ ≤ _
      rw [SignedMeasure.totalVariation_zero]
      exact zero_le
    | succ j => exact le_iSup (fun i => (lams i).totalVariation Set.univ) j
  · cases P with
    | dirichlet =>
      obtain ⟨R, hR⟩ := hP
      refine ⟨max R 0, fun j => ?_⟩
      cases j with
      | zero =>
        change ‖(Submodule.Quotient.mk (0 : SobolevSpace Ω p) : TraceSpace Ω hΩb hΩL p)‖ ≤ _
        have hzero : (‖(0 : TraceSpace Ω hΩb hΩL p)‖ : ℝ) = 0 := norm_zero
        rw [Submodule.Quotient.mk_zero, hzero]
        exact le_max_right _ _
      | succ j => exact (hR j).trans (le_max_left _ _)
    | neumann =>
      obtain ⟨hBal, hMean⟩ := hP
      constructor
      · intro j
        cases j with
        | zero => exact truncation_neumann_zero_balanced hΩb B L₀ hL₀
        | succ j => exact hBal j
      · intro j
        cases j with
        | zero => exact (integral_congr_ae hzval).trans (integral_zero _ _)
        | succ j => exact hMean j
  · intro q hq hqn
    let A := ⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)))) (ENNReal.ofReal q) μ
    let C := eLpNorm (fun x => len (B x 0)) (ENNReal.ofReal q) μ
    refine (iSup_le (a := C ⊔ A) fun j => ?_).trans_lt
      (sup_lt_iff.2 ⟨(truncation_flux_zero_memLp hΩb hB hgrowth _).eLpNorm_lt_top, hFlux q hq hqn⟩)
    cases j with
    | zero =>
      refine (le_of_eq (eLpNorm_congr_ae ?_)).trans le_sup_left
      filter_upwards [hzgrad] with x hx
      change len (B x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x))) = len (B x 0)
      rw [hx, WithLp.ofLp_zero]
    | succ j =>
      exact (le_iSup (fun i => eLpNorm
        (fun x => len (B x (WithLp.ofLp ((U i).grad x))))
        (ENNReal.ofReal q) μ) j).trans le_sup_right

private theorem truncation_remove_zero (P : Problem) (B : X → X → X)
    (U : W) (lam : SignedMeasure ↥(P.carrier Ω)) (L L₀ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (η : X → ℝ) (A ν k : ℝ) :
    let S (x : X) := len (if |U.value x| < k then WithLp.ofLp (U.grad x) else 0) ^ p
    let F (x : X) := η x * len
      (if |U.value x - (0 : W).value x| < k then
        WithLp.ofLp (U.grad x) - WithLp.ofLp ((0 : W).grad x) else 0) ^ p
    let I₀ := ∫ x, F x ∂mΩ
    let V := ((measureUnivNNReal mΩ : ℝ) ^ (pr).toReal⁻¹) * (1 + A)
    (Integrable F mΩ ∧ ν * I₀ ≤
      k * (lam.totalVariation Set.univ).toReal +
      k * ((0 : SignedMeasure ↥(P.carrier Ω)).totalVariation Set.univ).toReal +
      ‖L - L₀‖ * (k * V + I₀ ^ (1 / p)) +
      k * A * ((∫ x, len (B x (WithLp.ofLp (U.grad x))) ∂mΩ) +
        ∫ x, len (B x (WithLp.ofLp ((0 : W).grad x))) ∂mΩ)) →
    let I := ∫ x, η x * S x ∂mΩ
    Integrable (fun x => η x * S x) mΩ ∧ ν * I ≤ k * (lam.totalVariation Set.univ).toReal +
      ‖L - L₀‖ * (k * V + I ^ (1 / p)) +
      k * A * ((∫ x, len (B x (WithLp.ofLp (U.grad x))) ∂mΩ) + ∫ x, len (B x 0) ∂mΩ) := by
  intro S F I₀ V hTest I
  have hzgrad : ⇑(0 : W).grad =ᵐ[mΩ] fun _ => (0 : E) := Lp.coeFn_zero _ _ _
  have hzval : ⇑(0 : W).value =ᵐ[mΩ] fun _ => (0 : ℝ) := Lp.coeFn_zero _ _ _
  have hEq : F =ᵐ[mΩ] fun x => η x * S x := by
    filter_upwards [hzgrad, hzval] with x hx hy
    dsimp only [F, S]
    rw [hx, hy, WithLp.ofLp_zero, sub_zero, sub_zero]
  have hF0 : (∫ x, len (B x (WithLp.ofLp ((0 : W).grad x))) ∂mΩ) = ∫ x, len (B x 0) ∂mΩ := by
    apply integral_congr_ae
    filter_upwards [hzgrad] with x hx
    rw [hx, WithLp.ofLp_zero]
  have hE : I₀ = I := integral_congr_ae hEq
  have hI := hTest.2
  have hEqZero : ((0 : SignedMeasure ↥(P.carrier Ω)).totalVariation Set.univ).toReal = 0 := by
    rw [SignedMeasure.totalVariation_zero]
    rfl
  rw [hE, hF0, hEqZero, mul_zero, add_zero] at hI
  exact ⟨hTest.1.congr hEq, hI⟩

private theorem truncation_test_on_domain {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (P : Problem)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hlams : ∀ j, IsEnergyMeasure P Ω hΩb p (lams j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (lams j)
      (hlams j) (ℒs j) (U j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hP : match P, lams, ℒs with
      | .dirichlet, _, _ =>
          ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M
      | .neumann, lams, ℒs =>
          (∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j)) ∧
            ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0)
    (hFlux : ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      (⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)))) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤)
    (L₀ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hL₀ : ∀ w : ↥(P.testSubmodule Ω p),
      let f := fun x => dot (B x 0) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
      Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        (∫ x in (Ω : Set (Fin n → ℝ)), f x) = L₀ w) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let S (j : ℕ) (k : ℝ) (x : Fin n → ℝ) :=
      len (if |(U j).value x| < k then WithLp.ofLp ((U j).grad x) else 0) ^ p
    ∀ (K : Set (Fin n → ℝ)), IsCompact K →
      ∀ (η : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      (∀ x ∈ K, η x = 1) →
      ((HasCompactSupport η ∧ tsupport η ⊆ (Ω : Set (Fin n → ℝ))) ∨
        (P = .neumann ∧ K = closure (Ω : Set (Fin n → ℝ)) ∧ η = 1)) →
      ∀ (A : ℝ), 0 ≤ A → (∀ x, ‖fderiv ℝ η x‖ ≤ A ∧ len (D[η] x) ≤ A) →
      ∀ (j : ℕ) (k : ℝ), 0 < k →
        let I := ∫ x, η x * S j k x ∂μ
        Integrable (fun x => η x * S j k x) μ ∧
        ν * I ≤ k * ((lams j).totalVariation Set.univ).toReal +
          ‖ℒs j - L₀‖ * (k * (((measureUnivNNReal μ) : ℝ) ^ (ENNReal.ofReal p).toReal⁻¹ * (1 + A)) +
            I ^ (1 / p)) +
          k * A * ((∫ x, len (B x (WithLp.ofLp ((U j).grad x))) ∂μ) + ∫ x, len (B x 0) ∂μ) := by
  intro μ S K hK η hη hη01 hOne hηsup A hA hDA j k hk
  have hEq0 := (hU 0).choose_spec
  have hZeroPair := truncation_zero_pairing hΩb hΩL P (lams 0) (hU 0).choose hEq0.1
  have hAug :=
    truncation_prepend_zero Ω hΩb hΩL p hp hpn ν Λ hν hνΛ P B hB hgrowth
      ℒ ℒs lams hlams U hU hTV hℒ hP hFlux L₀ hL₀ hZeroPair.1 hZeroPair.2
  have hTest := (lem_compact.difference_test p hp ν hν).choose_spec.2 (n := n)
  let U' : ℕ → SobolevSpace Ω p := fun i => Nat.casesOn i 0 U
  let L' : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ := fun i => Nat.casesOn i L₀ ℒs
  let m' : ℕ → SignedMeasure ↥(P.carrier Ω) := fun i => Nat.casesOn i 0 lams
  have hm' : ∀ i, IsEnergyMeasure P Ω hΩb p (m' i) := fun i => Nat.casesOn i hZeroPair.1 hlams
  have h := hTest hpn Ω hΩb hΩc hΩL Λ hνΛ P B hB hgrowth ℒ L' m' hm' U' hAug.1 hAug.2.1 hAug.2.2.1
    (by cases P <;> exact hAug.2.2.2.1) hAug.2.2.2.2 K hK η hη hη01 hOne hηsup
  exact truncation_remove_zero (Ω := Ω) (p := p) P B (U j) (lams j) (ℒs j) L₀ η A ν k
    (h.1 A hA hDA (j + 1) 0 k hk)

private theorem truncation_energy_le_integral {μ : Measure X}
    (K : Set X) (hK : MeasurableSet K) (η f : X → ℝ) (hη₀ : ∀ x, 0 ≤ η x)
    (hOne : ∀ x ∈ K, η x = 1) (hf₀ : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => η x * f x) μ) :
    (∫⁻ x in K, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (∫ x, η x * f x ∂μ) := by
  classical
  rw [← lintegral_indicator hK, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => mul_nonneg (hη₀ x) (hf₀ x))]
  apply lintegral_mono
  intro x
  rw [Set.indicator_apply]
  split_ifs with hx
  · change ENNReal.ofReal (f x) ≤ ENNReal.ofReal (η x * f x)
    rw [hOne x hx, one_mul]
  · exact zero_le

private theorem truncation_limit_energy {p : ℝ} [Fact (1 ≤ p)] (hp : 0 < p)
    (K : Set X) (hK : MeasurableSet K) (U : ℕ → SobolevSpace Ω p)
    (u : X → ℝ) (G : X → X)
    (hu : ∀ᵐ x ∂mΩ, Tendsto (fun j => (U j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂mΩ, Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (G x)))
    (k : ℝ) :
    (∫⁻ x in K ∩ (Ω : Set X), ENNReal.ofReal (len (if |u x| < k then G x else 0) ^ p)) ≤
      atTop.liminf (fun j => ∫⁻ x in K ∩ (Ω : Set X), ENNReal.ofReal
        (len (if |(U j).value x| < k then WithLp.ofLp ((U j).grad x) else 0) ^ p)) := by
  simp only [← Measure.restrict_restrict hK]
  have hμ : (mΩ).restrict K ≤ mΩ := Measure.restrict_le_self
  exact truncation_fatou ((mΩ).restrict K) hp (fun j => ⇑(U j).value)
    (fun j x => WithLp.ofLp ((U j).grad x)) u G
    (fun j => (Lp.aestronglyMeasurable (U j).value).aemeasurable.mono_measure hμ)
    (fun j => ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (U j).grad)).aemeasurable.mono_measure hμ)
    (ae_mono hμ hu) (ae_mono hμ hG) k

private theorem truncation_affine_bound {p q ν Y C V M R A L k d I : ℝ} (hp : 0 < p)
    (hν : 0 < ν) (hq : 0 ≤ q) (hY : 0 ≤ Y) (hV : 0 ≤ V) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hk : 0 < k) (hI : 0 ≤ I) (hd₀ : 0 ≤ d) (hd : d ≤ R)
    (hYoung : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ ν / 2 * a ^ p + Y * b ^ q)
    (hC : C = (M + R * V + A * L) / (ν / 2) + (Y * R ^ q) / (ν / 2))
    (hTest : ν * I ≤ k * M + d * (k * V + I ^ (1 / p)) + k * A * L) :
    I ≤ C * (1 + k) := by
  have h := hYoung (I ^ (1 / p)) d (Real.rpow_nonneg hI _) hd₀
  rw [one_div, Real.rpow_inv_rpow hI hp.ne', mul_comm (I ^ p⁻¹) d] at h
  have hD₁ := mul_le_mul_of_nonneg_right hd (mul_nonneg hk.le hV)
  have hD₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd₀ hd hq) hY
  have hE : ν / 2 * I ≤ k * (M + R * V + A * L) + Y * R ^ q := by
    rw [one_div] at hTest
    linarith only [hTest, h, hD₁, hD₂]
  let C₁ := (M + R * V + A * L) / (ν / 2)
  let C₂ := (Y * R ^ q) / (ν / 2)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  calc
    I ≤ (k * (M + R * V + A * L) + Y * R ^ q) / (ν / 2) :=
      (le_div_iff₀ (half_pos hν)).2 (by simpa only [mul_comm I] using hE)
    _ = C₁ * k + C₂ := by dsimp only [C₁, C₂]; ring
    _ ≤ C * (1 + k) := by
      change C = C₁ + C₂ at hC
      rw [hC]
      linarith only [hC₁, mul_nonneg hC₂ hk.le]

private theorem truncation_numeric_bounds {μ : Measure X} {r q ν A V : ℝ}
    (hr : 0 < r) (hν : 0 < ν) (hPQ : r.HolderConjugate q) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (K : Set X) (hK : MeasurableSet K) (η : X → ℝ) (hη₀ : ∀ x, 0 ≤ η x)
    (hOne : ∀ x ∈ K, η x = 1)
    (f : ℕ → ℝ → X → ℝ) (hf₀ : ∀ j k x, 0 ≤ f j k x)
    (T : ℕ → ENNReal) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ j, (T j).toReal ≤ M) (hTfin : ∀ j, T j ≠ ⊤)
    (d : ℕ → ℝ) (R : ℝ) (hR : 0 ≤ R) (hd₀ : ∀ j, 0 ≤ d j) (hd : ∀ j, d j ≤ R)
    (J : ℕ → ℝ) (J₀ L : ℝ) (hL : 0 ≤ L) (hJ : ∀ j, J j + J₀ ≤ L)
    (hTest : ∀ (j : ℕ) (k : ℝ), 0 < k →
      let I := ∫ x, η x * f j k x ∂μ
      Integrable (fun x => η x * f j k x) μ ∧
        ν * I ≤ k * (T j).toReal + d j * (k * V + I ^ (1 / r)) + k * A * (J j + J₀)) :
    let energyAt (j : ℕ) (k : ℝ) := ∫⁻ x in K, ENNReal.ofReal (f j k x) ∂μ
    (∃ C : ℝ, ∀ (j : ℕ) (k : ℝ), 0 < k → energyAt j k ≤ ENNReal.ofReal (C * (1 + k))) ∧
    ((∀ j, d j = 0) →
      (∃ C : ℝ, ∀ (j : ℕ) (k : ℝ), 0 < k → energyAt j k ≤ ENNReal.ofReal (C * k)) ∧
      (A = 0 → ∀ (j : ℕ) (k : ℝ), 0 < k → ENNReal.ofReal ν * energyAt j k ≤ ENNReal.ofReal k * T
          j)) := by
  intro energyAt
  obtain ⟨Y, hY, hYoung⟩ := young_mul_le_with_constant hPQ (half_pos hν)
  constructor
  · let C := (M + R * V + A * L) / (ν / 2) + (Y * R ^ q) / (ν / 2)
    refine ⟨C, fun j k hk => ?_⟩
    obtain ⟨hi, hI⟩ := hTest j k hk
    have hI₀ : 0 ≤ ∫ x, η x * f j k x ∂μ :=
      integral_nonneg fun x => mul_nonneg (hη₀ x) (hf₀ j k x)
    have hEst := truncation_affine_bound hr hν hPQ.symm.pos.le hY hV hM hR hA hL hk hI₀ (hd₀ j)
      (hd j) hYoung (C := C) rfl
      (hI.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hT j) hk.le) le_rfl)
        (mul_le_mul_of_nonneg_left (hJ j) (mul_nonneg hk.le hA))))
    exact (truncation_energy_le_integral K hK η (f j k) hη₀ hOne (hf₀ j k) hi).trans
      (ENNReal.ofReal_le_ofReal hEst)
  · intro hZero
    constructor
    · refine ⟨(M + A * L) / ν, fun j k hk => ?_⟩
      obtain ⟨hi, hI⟩ := hTest j k hk
      rw [hZero j, zero_mul, add_zero] at hI
      refine (truncation_energy_le_integral K hK η (f j k) hη₀ hOne (hf₀ j k) hi).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have he := hI.trans (add_le_add (mul_le_mul_of_nonneg_left (hT j) hk.le)
        (mul_le_mul_of_nonneg_left (hJ j) (mul_nonneg hk.le hA)))
      calc
        _ ≤ (k * M + k * A * L) / ν := (le_div_iff₀ hν).2 (by simpa only [mul_comm ν] using he)
        _ = _ := by ring
    · intro hA₀ j k hk
      obtain ⟨hi, hI⟩ := hTest j k hk
      rw [hZero j, zero_mul, add_zero, hA₀, mul_zero, zero_mul, add_zero] at hI
      have h := truncation_energy_le_integral K hK η (f j k) hη₀ hOne (hf₀ j k) hi
      calc
        _ ≤ ENNReal.ofReal ν * ENNReal.ofReal (∫ x, η x * f j k x ∂μ) := by gcongr
        _ = ENNReal.ofReal (ν * ∫ x, η x * f j k x ∂μ) := (ENNReal.ofReal_mul hν.le).symm
        _ ≤ ENNReal.ofReal (k * (T j).toReal) := ENNReal.ofReal_le_ofReal hI
        _ = _ := by rw [ENNReal.ofReal_mul hk.le, ENNReal.ofReal_toReal (hTfin j)]

private theorem truncation_load_bound (P : Problem)
    (L : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (L₀ L₁ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hL : Tendsto L atTop (𝓝 L₁)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j, ‖L j - L₀‖ ≤ R := by
  let : NormedSpace ℝ ↥(P.testSubmodule Ω p) := Submodule.normedSpace _
  have hn (l : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) : 0 ≤ ‖l‖ :=
    @ContinuousLinearMap.opNorm_nonneg ℝ ℝ ↥(P.testSubmodule Ω p) ℝ _ _ _ _
      (Submodule.normedSpace _) _ _ l
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto L hL).exists_norm_le
  have hj (j : ℕ) := hR _ (Set.mem_range_self j)
  exact ⟨R + ‖L₀‖, add_nonneg ((hn _).trans (hj 0)) (hn _),
    fun j => (norm_sub_le (L j) L₀).trans (add_le_add (hj j) le_rfl)⟩

private theorem truncation_flux_L1_bound {μ : Measure X} (F : ℕ → X → X)
    (hF : (⨆ j, eLpNorm (fun x => len (F j x)) 1 μ) < ⊤) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j, (∫ x, len (F j x) ∂μ) ≤ L := by
  let L := (⨆ j, eLpNorm (fun x => len (F j x)) 1 μ).toReal
  refine ⟨L, ENNReal.toReal_nonneg, fun j => ?_⟩
  have hj := le_iSup (fun i => eLpNorm (fun x => len (F i x)) 1 μ) j
  have hm : MemLp (fun x => len (F j x)) 1 μ := hj.trans_lt hF
  have h := ENNReal.toReal_mono hF.ne hj
  rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hm.aestronglyMeasurable] at h
  have he : (∫ x, ‖len (F j x)‖ ∂μ) = ∫ x, len (F j x) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (len_nonneg _))
  rwa [he] at h

/-- `lem:compact#truncation`: uniform truncation energy estimates for
the solutions and for every limit in (cp2), including the centered and global Neumann bounds. -/
theorem lem_compact.truncation {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (P : Problem)
    (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hlams : ∀ j, IsEnergyMeasure P Ω hΩb p (lams j))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (lams j)
      (hlams j) (ℒs j) (U j))
    (hTV : (⨆ j, (lams j).totalVariation Set.univ) < ⊤)
    (hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (hP : match P, lams, ℒs with
      | .dirichlet, _, _ =>
          ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M
      | .neumann, lams, ℒs =>
          (∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j)) ∧
            ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0) :
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    -- the convergences of (cp2) of a sequence `V` to `u` with weak gradient `G`
    let converges (V : ℕ → SobolevSpace Ω p) (u : (Fin n → ℝ) → ℝ)
        (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
      (∀ᵐ x ∂μΩ, Tendsto (fun j => (V j).value x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂μΩ, Tendsto (fun j => WithLp.ofLp ((V j).grad x)) atTop (𝓝 (G x))) ∧
      (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
        MemSobolev Ω s hs u G ∧
        Tendsto (fun j => eLpNorm (fun x => (V j).value x - u x) (ENNReal.ofReal s) μΩ +
            eLpNorm (fun x => len (WithLp.ofLp ((V j).grad x) - G x)) (ENNReal.ofReal s) μΩ)
          atTop (𝓝 0)) ∧
      (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        Tendsto (fun j => eLpNorm
            (fun x => len (B x (WithLp.ofLp ((V j).grad x)) - B x (G x))) (ENNReal.ofReal q) μΩ)
          atTop (𝓝 0))
    -- the truncated energy `∫_K |DT_k v|^p` of `v` with weak gradient `G`
    let energy (K : Set (Fin n → ℝ)) (k : ℝ) (v : (Fin n → ℝ) → ℝ)
        (G : (Fin n → ℝ) → (Fin n → ℝ)) : ENNReal :=
      ∫⁻ x in K ∩ (Ω : Set (Fin n → ℝ)), ENNReal.ofReal (len (if |v x| < k then G x else 0) ^ p)
    (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      (⨆ j, eLpNorm (fun x => len (B x (WithLp.ofLp ((U j).grad x)))) (ENNReal.ofReal q) μΩ) < ⊤) →
    ((∀ K : Set (Fin n → ℝ), IsCompact K →
        (K ⊆ (Ω : Set (Fin n → ℝ)) ∨ (P = .neumann ∧ K = closure (Ω : Set (Fin n → ℝ)))) →
        ∃ C : ℝ,
          (∀ (j : ℕ) (k : ℝ), 0 < k →
            energy K k (fun x => (U j).value x) (fun x => WithLp.ofLp ((U j).grad x)) ≤
              ENNReal.ofReal (C * (1 + k))) ∧
          ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
            converges (fun j => U (ψ j)) u G →
            ∀ k : ℝ, 0 < k → energy K k u G ≤ ENNReal.ofReal (C * (1 + k))) ∧
      (IsCenteredField Ω p hp hpn B → (∀ j, ℒs j = 0) →
        (∀ K : Set (Fin n → ℝ), IsCompact K →
          (K ⊆ (Ω : Set (Fin n → ℝ)) ∨ (P = .neumann ∧ K = closure (Ω : Set (Fin n → ℝ)))) →
          ∃ C : ℝ,
            (∀ (j : ℕ) (k : ℝ), 0 < k →
              energy K k (fun x => (U j).value x) (fun x => WithLp.ofLp ((U j).grad x)) ≤
                ENNReal.ofReal (C * k)) ∧
            ∀ ψ : ℕ → ℕ, StrictMono ψ →
              ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
              converges (fun j => U (ψ j)) u G →
              ∀ k : ℝ, 0 < k → energy K k u G ≤ ENNReal.ofReal (C * k)) ∧
        (P = .neumann →
          (∀ (j : ℕ) (k : ℝ), 0 < k →
            ENNReal.ofReal ν *
                energy (closure (Ω : Set (Fin n → ℝ))) k (fun x => (U j).value x)
                  (fun x => WithLp.ofLp ((U j).grad x)) ≤
              ENNReal.ofReal k * (lams j).totalVariation Set.univ) ∧
          ∀ ψ : ℕ → ℕ, StrictMono ψ →
            ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
            converges (fun j => U (ψ j)) u G →
            ∀ k : ℝ, 0 < k →
              ENNReal.ofReal ν * energy (closure (Ω : Set (Fin n → ℝ))) k u G ≤
                ENNReal.ofReal k *
                  atTop.liminf (fun j => (lams (ψ j)).totalVariation Set.univ)))) := by
  intro μ converges energy hFlux
  let : NormedSpace ℝ ↥(P.testSubmodule Ω p) := Submodule.normedSpace _
  obtain ⟨L₀, hL₀, hZ⟩ := truncation_zero_flux_load hΩb P B hB hgrowth
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  have hq : (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨R, hR, hDR⟩ := truncation_load_bound P ℒs L₀ ℒ hℒ
  let F (j : ℕ) (x : Fin n → ℝ) := B x (WithLp.ofLp ((U j).grad x))
  have hFlux1 : (⨆ j, eLpNorm (fun x => len (F j x)) 1 μ) < ⊤ := by
    simpa only [ENNReal.ofReal_one] using hFlux 1 le_rfl hq
  obtain ⟨L, hL, hLBound⟩ := truncation_flux_L1_bound F hFlux1
  let J₀ := ∫ x, len (B x 0) ∂μ
  have hJ₀ : 0 ≤ J₀ := integral_nonneg fun _ => len_nonneg _
  let M := (⨆ j, (lams j).totalVariation Set.univ).toReal
  let d (j : ℕ) := ‖ℒs j - L₀‖
  let J (j : ℕ) := ∫ x, len (F j x) ∂μ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hMT (j : ℕ) : ((lams j).totalVariation Set.univ).toReal ≤ M :=
    ENNReal.toReal_mono hTV.ne (le_iSup (fun i => (lams i).totalVariation Set.univ) j)
  have hd₀ (j : ℕ) : 0 ≤ d j :=
    @ContinuousLinearMap.opNorm_nonneg ℝ ℝ ↥(P.testSubmodule Ω p) ℝ _ _ _ _
      (Submodule.normedSpace _) _ _ (ℒs j - L₀)
  let f (j : ℕ) (k : ℝ) (x : Fin n → ℝ) :=
    len (if |(U j).value x| < k then WithLp.ofLp ((U j).grad x) else 0) ^ p
  let energyAt (K : Set (Fin n → ℝ)) (j : ℕ) (k : ℝ) :=
    energy K k (⇑(U j).value) (fun x => WithLp.ofLp ((U j).grad x))
  have hLocal (K : Set (Fin n → ℝ)) (hK : IsCompact K)
      (hKΩ : K ⊆ (Ω : Set (Fin n → ℝ)) ∨
        (P = .neumann ∧ K = closure (Ω : Set (Fin n → ℝ)))) :
      (∃ C : ℝ, ∀ j k, 0 < k → energyAt K j k ≤ ENNReal.ofReal (C * (1 + k))) ∧
      ((∀ j, d j = 0) →
        (∃ C : ℝ, ∀ j k, 0 < k → energyAt K j k ≤ ENNReal.ofReal (C * k)) ∧
        (P = .neumann → K = closure (Ω : Set (Fin n → ℝ)) →
          ∀ j k, 0 < k → ENNReal.ofReal ν * energyAt K j k ≤
            ENNReal.ofReal k * (lams j).totalVariation Set.univ)) := by
    obtain ⟨η, A, hη, hη01, hOne, hηsupp, hA, hDA, hAZero⟩ := truncation_cutoff (P := P) K hK hKΩ
    let V := ((measureUnivNNReal μ : ℝ) ^ (ENNReal.ofReal p).toReal⁻¹) * (1 + A)
    have hV : 0 ≤ V := by positivity
    have hTest := truncation_test_on_domain Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ P B hB hgrowth
      ℒ ℒs lams hlams U hU hTV hℒ hP hFlux L₀ hL₀ K hK η hη hη01 hOne hηsupp A hA hDA
    have hb := truncation_numeric_bounds hp₀ hν (Real.HolderConjugate.conjExponent hp₁) hA hV
      K hK.measurableSet η (fun x => (hη01 x).1) hOne f (fun _ _ _ => Real.rpow_nonneg
          (len_nonneg _) _)
      (fun j => (lams j).totalVariation Set.univ) M hM hMT (fun _ => measure_ne_top _ _)
      d R hR hd₀ hDR J J₀ (L + J₀) (add_nonneg hL hJ₀)
      (fun j => add_le_add (hLBound j) le_rfl) hTest
    have he (j : ℕ) (k : ℝ) : energyAt K j k = ∫⁻ x in K, ENNReal.ofReal (f j k x) ∂μ := by
      change _ = ∫⁻ x, ENNReal.ofReal (f j k x) ∂(volume.restrict (Ω : Set (Fin n → ℝ))).restrict K
      rw [Measure.restrict_restrict hK.measurableSet]
    refine ⟨?_, fun hd => ?_⟩
    · simpa only [he] using hb.1
    · obtain ⟨hC, hN⟩ := hb.2 hd
      exact ⟨by simpa only [he] using hC, fun hP hK' j k hk =>
        (congrArg (fun z => ENNReal.ofReal ν * z) (he j k)).trans_le (hN (hAZero hP hK') j k hk)⟩
  have hPass (K : Set (Fin n → ℝ)) (hK : IsCompact K) (ψ : ℕ → ℕ)
      (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
      (hConv : converges (fun j => U (ψ j)) u G) (k : ℝ) :
      energy K k u G ≤ atTop.liminf (fun j => energyAt K (ψ j) k) :=
    truncation_limit_energy hp₀ K hK.measurableSet (fun j => U (ψ j)) u G hConv.1 hConv.2.1 k
  constructor
  · intro K hK hKΩ
    obtain ⟨⟨C, hC⟩, -⟩ := hLocal K hK hKΩ
    refine ⟨C, hC, fun ψ _ u G hConv k hk => (hPass K hK ψ u G hConv k).trans ?_⟩
    exact (liminf_le_liminf (Eventually.of_forall fun j => hC (ψ j) k hk)).trans_eq (liminf_const _)
  · intro hCentered hZero
    have hZ₀ := (hZ hCentered).1
    have hd (j : ℕ) : d j = 0 := by
      have hh : ℒs j - L₀ = 0 := by
        apply ContinuousLinearMap.ext
        intro z
        change ℒs j z - L₀ z = 0
        have h₁ : ℒs j z = 0 := DFunLike.congr_fun (hZero j) z
        have h₂ : L₀ z = 0 := DFunLike.congr_fun hZ₀ z
        exact sub_eq_zero.mpr (h₁.trans h₂.symm)
      change ‖ℒs j - L₀‖ = 0
      rw [hh]
      exact @norm_zero (↥(P.testSubmodule Ω p) →L[ℝ] ℝ) _
    constructor
    · intro K hK hKΩ
      obtain ⟨⟨C, hC⟩, -⟩ := (hLocal K hK hKΩ).2 hd
      refine ⟨C, hC, fun ψ _ u G hConv k hk => (hPass K hK ψ u G hConv k).trans ?_⟩
      exact (liminf_le_liminf (Eventually.of_forall fun j => hC (ψ j) k hk)).trans_eq
          (liminf_const _)
    · intro hP
      let K := closure (Ω : Set (Fin n → ℝ))
      have hK : IsCompact K := hΩb.isCompact_closure
      have hExact := ((hLocal K hK (Or.inr ⟨hP, rfl⟩)).2 hd).2 hP rfl
      refine ⟨hExact, fun ψ _ u G hConv k hk => ?_⟩
      calc
        _ ≤ ENNReal.ofReal ν * atTop.liminf (fun j => energyAt K (ψ j) k) := by
          gcongr
          exact hPass K hK ψ u G hConv k
        _ = atTop.liminf (fun j => ENNReal.ofReal ν * energyAt K (ψ j) k) :=
          (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
        _ ≤ atTop.liminf (fun j => ENNReal.ofReal k * (lams (ψ j)).totalVariation Set.univ) :=
          liminf_le_liminf (Eventually.of_forall fun j => hExact (ψ j) k hk)
        _ = _ := ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top

end PLaplace.Paper

end
