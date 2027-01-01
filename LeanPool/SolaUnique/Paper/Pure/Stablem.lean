/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.PureEq.WithLoad
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure.BoundedSmoothTests
import LeanPool.SolaUnique.Paper.Prelim.Poincare
import LeanPool.SolaUnique.Paper.Prelim.Sobolev
import LeanPool.SolaUnique.Paper.Prelim.Weak.Moments
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientMoments
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension

/-! # Pure: Stablem -/

public section

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal

namespace PLaplace.Paper

-- Pass the signed-measure estimate from smooth tests to the bounded Sobolev test.
private theorem pairing_sub_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) {P : Problem}
    {lam mu : SignedMeasure ↥(P.carrier Ω)}
    {L₁ L₂ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL₁ : IsEnergyPairing P Ω hΩb hΩL p lam L₁)
    (hL₂ : IsEnergyPairing P Ω hΩb hΩL p mu L₂)
    (z : P.testSubmodule Ω p) {t : ℝ} (ht : 0 < t)
    (hz : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |(z : SobolevSpace Ω p).value x| ≤ t) :
    L₁ z - L₂ z ≤ t * (lam - mu).totalVariation.real univ := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have hnorm : eLpNorm (z : SobolevSpace Ω p).value ⊤ m ≤ ENNReal.ofReal t := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    apply eLpNormEssSup_le_of_ae_bound
    simpa only [Real.norm_eq_abs] using hz
  have hzTop : MemLp (z : SobolevSpace Ω p).value ⊤ m :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 (hnorm.trans_lt ENNReal.ofReal_lt_top)
  have hamp : (eLpNorm (z : SobolevSpace Ω p).value ⊤ m).toReal ≤ t := by
    simpa only [ENNReal.toReal_ofReal ht.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
  suffices ∃ (φ : ℕ → (Fin n → ℝ) → ℝ) (v : ℕ → P.testSubmodule Ω p),
      Tendsto v atTop (𝓝 z) ∧ ∀ j, P.IsSmoothTest Ω (φ j) ∧
        (∀ x, |φ j x| ≤ t) ∧ (v j : SobolevSpace Ω p).value =ᵐ[m] φ j by
    obtain ⟨φ, v, hv, hφ⟩ := this
    have hlim := ((L₁.continuous.tendsto z).comp hv).sub ((L₂.continuous.tendsto z).comp hv)
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro j
    obtain ⟨v₁, hv₁, hi₁, he₁⟩ := hL₁ (φ j) (hφ j).1
    obtain ⟨v₂, hv₂, hi₂, he₂⟩ := hL₂ (φ j) (hφ j).1
    have same {u : P.testSubmodule Ω p}
        (hu : (u : SobolevSpace Ω p).value =ᵐ[m] φ j) : u = v j := by
      have h := hu.trans (hφ j).2.2.symm
      exact Subtype.ext (T4_ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h)))
    rw [same hv₁] at he₁
    rw [same hv₂] at he₂
    simp only [Function.comp_apply]
    rw [he₁, he₂, ← VectorMeasure.integral_sub_vectorMeasure hi₁ hi₂]
    exact (le_abs_self _).trans (Radon.R2_abs_integral_le (lam - mu) ht.le
      (fun x => (hφ j).2.1 (x : Fin n → ℝ)))
  have happrox := energylem_measure.bounded_smooth_tests Ω hΩb hΩc hΩL p hp hpn
  cases P with
  | dirichlet =>
    obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
    obtain ⟨ψ, _, level, v, _, _, _, hv, hlim, _⟩ :=
      happrox.2 Z (fun u => (hZ u).1) z hzTop
    let φ := fun j => mollifyAtLevel (level j)
      (fun x => max (-(eLpNorm (z : SobolevSpace Ω p).value ⊤ m).toReal)
        (min (ψ j x) (eLpNorm (z : SobolevSpace Ω p).value ⊤ m).toReal))
    refine ⟨φ, v, hlim, fun j => ?_⟩
    exact ⟨⟨(hv j).1, (hv j).2.1, (hv j).2.2.1⟩,
      (fun x => ((hv j).2.2.2.1 x).trans hamp), (hv j).2.2.2.2.1⟩
  | neumann =>
    obtain ⟨E, _, _, hE⟩ := exists_reflection_extension Ω hΩb hΩL p
    obtain ⟨_, v, hv, _, hlim⟩ :=
      happrox.1 E (fun w => (hE w).1) (fun w => (hE w).2.2.2.1)
        z hzTop (E (z : SobolevSpace Ω p)).value Filter.EventuallyEq.rfl
    let V : SobolevSpace Ω p → Problem.neumann.testSubmodule Ω p :=
      fun w => ⟨w, Submodule.mem_top⟩
    have hV : Continuous V := continuous_induced_rng.2 continuous_id
    have hzV : V z = z := Subtype.ext rfl
    refine ⟨(fun j => mollifyAtLevel j (E (z : SobolevSpace Ω p)).value), V ∘ v, hzV ▸
        (hV.tendsto (z : SobolevSpace Ω p)).comp hlim, fun j => ?_⟩
    exact ⟨(hv j).1, (fun x => ((hv j).2.1 x).trans hamp), (hv j).2.2.2⟩

private theorem strict_sublevel_le {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f : X → ℝ} {a : ℝ} {b : ℝ≥0∞}
    (h : ∀ r < a, m {x | f x < r} ≤ b) : m {x | f x < a} ≤ b := by
  let S : {r : ℚ // (r : ℝ) < a} → Set X := fun r => {x | f x < (r.val : ℝ)}
  have hS : Directed (· ⊆ ·) S := by
    intro i j
    rcases le_total i.val j.val with hij | hji
    · refine ⟨j, fun x (hx : f x < (i.val : ℝ)) => ?_, Subset.rfl⟩
      change f x < (j.val : ℝ)
      exact hx.trans_le (by exact_mod_cast hij)
    · refine ⟨i, Subset.rfl, fun x (hx : f x < (j.val : ℝ)) => ?_⟩
      change f x < (i.val : ℝ)
      exact hx.trans_le (by exact_mod_cast hji)
  have heq : {x | f x < a} = ⋃ r, S r := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hra⟩ := exists_rat_btwn (show f x < a from hx)
      exact mem_iUnion.2 ⟨⟨r, hra⟩, hr⟩
    · intro hx
      obtain ⟨r, hr⟩ := mem_iUnion.1 hx
      exact lt_trans hr r.property
  rw [heq, hS.measure_iUnion]
  exact iSup_le fun r => h _ r.property

-- The two strict tails at a median have at most half the mass, even in the presence of atoms.
private theorem exists_measure_median {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] {f : X → ℝ} (hf : Measurable f) :
    ∃ c : ℝ, m {x | c < f x} ≤ m univ / 2 ∧ m {x | f x < c} ≤ m univ / 2 := by
  by_cases hm : m = 0
  · subst m
    exact ⟨0, by simp⟩
  let b := m univ / 2
  have hb : b < m univ := ENNReal.half_lt_self (Measure.measure_univ_ne_zero.2 hm)
    (measure_ne_top m _)
  have hlarge (g : X → ℝ) : ∃ t : ℝ, b < m {x | g x < t} := by
    by_contra! h
    let S : ℝ → Set X := fun t => {x | g x < t}
    have hS : Monotone S := fun _ _ hab _ hx => lt_of_lt_of_le hx hab
    have hu : ⋃ t, S t = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      exact ⟨g x + 1, by change g x < g x + 1; linarith⟩
    exact hb.not_ge (hu ▸ hS.measure_iUnion.trans_le (iSup_le h))
  have hseparate {u v : ℝ} (hu : b < m {x | f x < u}) (hv : u ≤ v) :
      m {x | v < f x} ≤ b := by
    by_contra! h
    have hD : Disjoint {x | f x < u} {x | v < f x} := by
      refine disjoint_left.2 fun x (hx : f x < u) (hx' : v < f x) => ?_
      exact (lt_asymm hx (hv.trans_lt hx'))
    have hadd : m {x | f x < u} + m {x | v < f x} ≤ m univ := by
      rw [← measure_union hD (measurableSet_lt measurable_const hf)]
      exact measure_mono (subset_univ _)
    have htotal := ENNReal.toReal_mono (measure_ne_top m _) hadd
    rw [ENNReal.toReal_add (measure_ne_top m _) (measure_ne_top m _)] at htotal
    have hhalf := congrArg ENNReal.toReal (ENNReal.add_halves (m univ))
    change (b + b).toReal = (m univ).toReal at hhalf
    rw [ENNReal.toReal_add hb.ne_top hb.ne_top] at hhalf
    linarith [ENNReal.toReal_strict_mono (measure_ne_top m _) hu,
      ENNReal.toReal_strict_mono (measure_ne_top m _) h]
  let A : Set ℝ := {t | b < m {x | f x < t}}
  have hA : A.Nonempty := hlarge f
  obtain ⟨a, ha⟩ := hlarge (fun x => -f x)
  have ha' : b < m {x | -a < f x} := by simpa only [neg_lt] using ha
  have hAb : BddBelow A := ⟨-a, fun t ht => le_of_not_ge
    (fun h => ha'.not_ge (hseparate ht h))⟩
  let c := sInf A
  refine ⟨c, ?_, strict_sublevel_le (fun t ht => le_of_not_gt fun h =>
    ht.not_ge (csInf_le hAb h))⟩
  have hneg : m {x | -f x < -c} ≤ b := by
    apply strict_sublevel_le
    intro r hr
    have hr' : c < -r := by linarith
    obtain ⟨u, hu, hur⟩ := exists_lt_of_csInf_lt hA hr'
    have hset : {x | -f x < r} = {x | -r < f x} := by
      ext x
      simp only [mem_ofPred_eq, neg_lt]
    rw [hset]
    exact hseparate hu hur.le
  simpa only [neg_lt_neg_iff] using hneg

private theorem exists_truncation_test {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    (P : Problem) (w : SobolevSpace Ω p) (htrace : P = .dirichlet → w ∈ zeroTraceSubspace Ω p)
    (c : ℝ) (hc : P = .dirichlet → c = 0) (t : ℝ) (ht : 0 < t) :
    ∃ z : P.testSubmodule Ω p,
      ⇑(z : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc t ht (w.value x - c)) ∧
      ⇑(z : SobolevSpace Ω p).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |w.value x - c| < t then w.grad x else 0) := by
  cases P with
  | dirichlet =>
    rw [hc rfl]
    obtain ⟨z, hz, _⟩ := exists_truncation t ht w
    refine ⟨⟨z, truncW_mem_zero t ht (htrace rfl) hz⟩, ?_, ?_⟩
    · simpa only [sub_zero] using hz.1
    · simpa only [sub_zero] using hz.2
  | neumann =>
    have hw := memSobolev_of_sobolevSpace w
    have hconst := memSobolev_const Ω hΩb (Fact.out : 1 ≤ p) c
    have hshift : MemSobolev Ω p Fact.out (fun x => w.value x - c)
        (fun x => WithLp.ofLp (w.grad x)) := by
      refine ⟨hw.1.sub hconst.1, hw.2.1, ?_⟩
      simpa only [sub_zero] using hasWeakGradient_sub hw.2.2 hconst.2.2
    obtain ⟨v, hv, hvg⟩ := exists_sobolev_of_memSobolev_fact hshift
    obtain ⟨z, hz, _⟩ := exists_truncation t ht v
    refine ⟨⟨z, Submodule.mem_top⟩, hz.1.trans (hv.mono fun x hx => congrArg (trunc t ht) hx), ?_⟩
    filter_upwards [hz.2, hv, hvg] with x hx h1 h2
    rw [hx, h1, WithLp.ofLp_injective _ h2]

private theorem truncation_energy_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) {hpn : p < n}
    {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    {P : Problem} {lam mu : SignedMeasure ↥(P.carrier Ω)}
    {ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ} {U₁ U₂ : SobolevSpace Ω p}
    (hU₁ : SatisfiesEnergyEquation P Ω hΩb hΩL p B lam ℒ U₁)
    (hU₂ : SatisfiesEnergyEquation P Ω hΩb hΩL p B mu ℒ U₂)
    (z : P.testSubmodule Ω p) {t : ℝ} (ht : 0 < t)
    (hz : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |(z : SobolevSpace Ω p).value x| ≤ t)
    {c : ℝ} (hgrad : ⇑(z : SobolevSpace Ω p).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => if |(U₁ - U₂).value x - c| < t then (U₁ - U₂).grad x else 0)) :
    ν * ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) ^ p ≤
      t * (lam - mu).totalVariation.real univ := by
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  obtain ⟨L₁, hL₁, hEq₁⟩ := hU₁
  obtain ⟨L₂, hL₂, hEq₂⟩ := hU₂
  obtain ⟨hi₁, he₁⟩ := hEq₁ z
  obtain ⟨hi₂, he₂⟩ := hEq₂ z
  have hp0 : 0 < p := by linarith
  have hPt : ∀ᵐ x ∂m,
      (ν * len (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) ^ p) ≤
        dot (B x (WithLp.ofLp (U₁.grad x))) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) -
        dot (B x (WithLp.ofLp (U₂.grad x))) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) := by
    have hgsub : (U₁ - U₂).grad = U₁.grad - U₂.grad := rfl
    filter_upwards [hgrowth, hgrad, hgsub ▸ Lp.coeFn_sub U₁.grad U₂.grad] with x hx hz' hsub
    rw [← dot_sub_left, hz']
    split_ifs
    · rw [hsub, Pi.sub_apply, WithLp.ofLp_sub]
      exact (hx 0 _ _).2
    · simp [len_zero, dot_zero, Real.zero_rpow hp0.ne']
  have hi : Integrable (fun x => len (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) ^ p) m := by
    simpa only [← norm_ofLp_eq_len] using integrable_norm_rpow (z : SobolevSpace Ω p).grad
  have hmono := integral_mono_ae (hi.const_mul ν) (hi₁.sub hi₂) hPt
  simp only [Pi.sub_apply] at hmono
  rw [integral_const_mul, integral_sub hi₁ hi₂, he₁, he₂, add_sub_add_right_eq_sub] at hmono
  exact hmono.trans (pairing_sub_le hΩb hΩc hΩL hp hpn hL₁ hL₂ z ht hz)

private theorem dual_dimension_exponent {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < n) :
    (n : ℝ) / ((n : ℝ) - 1) * (1 / sStar n p hp hpn) = 1 / (p - 1) := by
  have hn : (0 : ℝ) < n := by linarith
  have hn₁ : (1 : ℝ) < n := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  dsimp [sStar]
  field_simp [hn.ne', (sub_pos.2 hn₁).ne', hp₁.ne']

/-- A power bound for the distribution function gives a weak-type bound for the supremum. -/
private theorem weak_supremum_le {X : Type*} [MeasurableSpace X] {m : Measure X} {g : X → ℝ}
    {C e d r β : ℝ} (hC : 0 < C) (he : 0 ≤ e) (hr : 0 < r) (hdr : d * (1 / r) = β)
    (hdist : ∀ α : ℝ, 0 < α → m {x | α < g x} ≤ ENNReal.ofReal (C * e ^ d * α ^ (-r))) :
    (⨆ (α : ℝ) (_ : 0 < α), ENNReal.ofReal α * (m {x | α < g x}) ^ (1 / r)) ≤
      ENNReal.ofReal (C ^ (1 / r) * e ^ β) := by
  refine iSup_le fun α => iSup_le fun hα => ?_
  have hαr : -r * (1 / r) = -1 := by field_simp [hr.ne']
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow (hdist α hα) (by positivity)) _).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hα.le, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC.le (Real.rpow_nonneg he _), ← Real.rpow_mul he, hdr,
    ← Real.rpow_mul hα.le, hαr, Real.rpow_neg_one]
  congr 1
  rw [show α * (C ^ (1 / r) * e ^ β * α⁻¹) = (C ^ (1 / r) * e ^ β) * (α * α⁻¹) by ring,
    mul_inv_cancel₀ hα.ne', mul_one]

private theorem integral_rpow_eq_average {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hV : 0 < volume.real Ω) {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) (s : ℝ) :
    (∫ x in Ω, f x) ^ s⁻¹ = volume.real Ω ^ (1 / s) * (⨍ x in Ω, f x) ^ (1 / s) := by
  have hi : 0 ≤ ∫ x in Ω, f x := integral_nonneg hf
  rw [setAverage_eq, smul_eq_mul, one_div,
    ← Real.mul_rpow hV.le (mul_nonneg (inv_nonneg.2 hV.le) hi), ← mul_assoc,
    mul_inv_cancel₀ hV.ne', one_mul]

/-- `stablem`: truncation stability. For a Carathéodory
field `B` with (growth), a load `ℒ ∈ V'` and energy solutions `U₁, U₂` for `(B, λ, ℒ)` and
`(B, μ, ℒ)` with the same trace (Dirichlet) or zero mean (Neumann), `w = U₁ - U₂` and `c_w = 0`
(Dirichlet) or any median of `w` (Neumann): `ν ∫_Ω |DT_t(w - c_w)|^p ≤ t ‖λ - μ‖` for every
`t > 0`, and `sup_{α>0} α |{|Dw| > α}|^{1/s*} + ‖w‖_{W^{1,s}(Ω)} ≤ c ‖λ - μ‖^{1/(p-1)}` with
`c = c(Ω, p, ν, s)`, for every `1 ≤ s < s*`. -/
theorem stablem {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν : ℝ) (hν : 0 < ν)
    (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ c : ℝ, 0 < c ∧
      ∀ (P : Problem) (Λ : ℝ) (hνΛ : ν < Λ) (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
        (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
        (lam mu : SignedMeasure ↥(P.carrier Ω))
        (hlam : IsEnergyMeasure P Ω hΩb p lam) (hmu : IsEnergyMeasure P Ω hΩb p mu)
        (U₁ U₂ : SobolevSpace Ω p),
        IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth lam hlam ℒ U₁ →
        IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth mu hmu ℒ U₂ →
        (match P with
          | .dirichlet =>
              (Submodule.Quotient.mk U₁ : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk U₂
          | .neumann =>
              (∫ x in (Ω : Set (Fin n → ℝ)), U₁.value x) = 0 ∧
                ∫ x in (Ω : Set (Fin n → ℝ)), U₂.value x = 0) →
        let w : SobolevSpace Ω p := U₁ - U₂
        -- first inequality of (eq:stab), for `c_w = 0` (Dirichlet) or any median `c_w` (Neumann)
        (∀ c_w : ℝ,
          (match P with
            | .dirichlet => c_w = 0
            | .neumann =>
                volume.restrict (Ω : Set (Fin n → ℝ)) {x | c_w < w.value x} ≤
                    volume (Ω : Set (Fin n → ℝ)) / 2 ∧
                  volume.restrict (Ω : Set (Fin n → ℝ)) {x | w.value x < c_w} ≤
                    volume (Ω : Set (Fin n → ℝ)) / 2) →
          ∀ (t : ℝ) (ht : 0 < t), ∃ H : (Fin n → ℝ) → (Fin n → ℝ),
            MemSobolev Ω p (by linarith) (fun x => trunc t ht (w.value x - c_w)) H ∧
            ν * ∫ x in (Ω : Set (Fin n → ℝ)), len (H x) ^ p ≤
              t * (SignedMeasure.totalVariation (lam - mu) Set.univ).toReal) ∧
        -- second inequality of (eq:stab)
        (⨆ (α : ℝ) (_ : 0 < α), ENNReal.ofReal α *
            (volume.restrict (Ω : Set (Fin n → ℝ))
              {x | α < len (WithLp.ofLp (w.grad x))}) ^ (1 / sStar n p hp hpn)) +
          (eLpNorm (⇑w.value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) +
            eLpNorm (⇑w.grad) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) ≤
          ENNReal.ofReal
            (c * (SignedMeasure.totalVariation (lam - mu) Set.univ).toReal ^ (1 / (p - 1))) := by
  dsimp only
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  let : Fact (1 ≤ s) := ⟨hs⟩
  let m := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure m := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let r := sStar n p hp hpn
  let β := 1 / (p - 1)
  let d := (n : ℝ) / ((n : ℝ) - 1)
  let V := volume.real (Ω : Set (Fin n → ℝ))
  have hr : 0 < r := (zero_lt_one.trans_le hs).trans hss
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hsp : s ≤ p := (hss.trans (sStar_spec n p hp hpn).2).le
  have hβ : 0 < β := one_div_pos.2 (by linarith)
  have hV : 0 < V := ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩc.nonempty).ne'
    hΩb.measure_lt_top.ne
  obtain ⟨C, hC, hS₀, hSₘ⟩ := eq_sobolev Ω hΩb hΩc hΩL p hp hpn
  let C_S := max 1 C
  have hC_S : 1 ≤ C_S := le_max_left _ _
  have hCS : ENNReal.ofReal C ≤ ENNReal.ofReal C_S := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  obtain ⟨C_d, hC_d, hdistribution⟩ := lem_weak.distribution n p hp hpn C_S hC_S
  obtain ⟨C_m, hC_m, hmoments⟩ := lem_weak.moments n p hp hpn C_S hC_S s hs hss
  obtain ⟨C_p, hC_p, hpoincare⟩ := eq_poincare Ω hΩb hΩc hΩL s
  have hCp : 0 ≤ C_p := zero_le_one.trans hC_p
  let C_w := C_d ^ (1 / r)
  let C_g := V ^ (1 / s) * C_m * V ^ (-1 / r)
  let c := (C_w + (C_p * C_g + C_g)) * ν⁻¹ ^ β
  have hCw : 0 < C_w := Real.rpow_pos_of_pos hC_d _
  have hCg : 0 < C_g := by dsimp [C_g]; positivity
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro P Λ hνΛ B hB hgrowth ℒ lam mu hlam hmu U₁ U₂ hU₁ hU₂ hboundary
  let w : SobolevSpace Ω p := U₁ - U₂
  let M := (lam - mu).totalVariation.real univ
  let e := M / ν
  let G := fun x => WithLp.ofLp (w.grad x)
  have he : 0 ≤ e := div_nonneg ENNReal.toReal_nonneg hν.le
  have htrace (hP : P = .dirichlet) : w ∈ zeroTraceSubspace Ω p := by
    subst P
    exact (Submodule.Quotient.eq _).1 hboundary
  let IsCenter (problem : Problem) (c_w : ℝ) : Prop :=
    match problem with
    | .dirichlet => c_w = 0
    | .neumann => m {x | c_w < w.value x} ≤ volume (Ω : Set (Fin n → ℝ)) / 2 ∧
        m {x | w.value x < c_w} ≤ volume (Ω : Set (Fin n → ℝ)) / 2
  have hw := memSobolev_of_sobolevSpace w
  have lower_jet (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ p) : MemSobolev Ω q hq w.value G :=
    ⟨hw.1.mono_exponent (ENNReal.ofReal_le_ofReal hqp),
      hw.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hqp), hw.2.2⟩
  have htests (c_w : ℝ) (hc_w : IsCenter P c_w) (t : ℝ) (ht : 0 < t) :
      ∃ H : (Fin n → ℝ) → (Fin n → ℝ),
        MemSobolev Ω p (by linarith) (fun x => trunc t ht (w.value x - c_w)) H ∧
        ν * (∫ x, len (H x) ^ p ∂m) ≤ t * M ∧
        eLpNorm (fun x => trunc t ht (w.value x - c_w))
            (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) m ≤
          ENNReal.ofReal C_S * eLpNorm (fun x => len (H x)) (ENNReal.ofReal p) m := by
    let f := fun x => trunc t ht (w.value x - c_w)
    obtain ⟨z, hzv, hzg⟩ := exists_truncation_test hΩb P w htrace c_w
      (fun hP => by subst P; exact hc_w) t ht
    let Z : SobolevSpace Ω p := z
    let H := fun x => WithLp.ofLp (Z.grad x)
    have hZ := memSobolev_of_sobolevSpace Z
    have hzBound : ∀ᵐ x ∂m, |Z.value x| ≤ t := hzv.mono fun x hx => by
      rw [hx]
      exact abs_trunc_le_height t ht (w.value x - c_w)
    refine ⟨H, ⟨hZ.1.ae_eq hzv, hZ.2.1, hasWeakGradient_congr_ae hZ.2.2 hzv .rfl⟩,
      truncation_energy_le hΩb hΩc hΩL hp hgrowth hU₁ hU₂ z ht hzBound hzg, ?_⟩
    have hSob : eLpNorm f (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) m ≤
        ENNReal.ofReal C * eLpNorm (⇑Z.grad) (ENNReal.ofReal p) m := by
      cases P with
      | dirichlet => exact hS₀ Z z.property f hzv.symm
      | neumann =>
        refine hSₘ Z f hzv.symm (le_trans (measure_mono ?_) hc_w.1)
          (le_trans (measure_mono ?_) hc_w.2)
        · intro x (hx : 0 < f x)
          change c_w < w.value x
          by_contra! h
          exact hx.not_ge (max_le (by linarith) ((min_le_left _ _).trans (sub_nonpos.2 h)))
        · intro x (hx : f x < 0)
          change w.value x < c_w
          by_contra! h
          exact hx.not_ge ((le_min (sub_nonneg.2 h) ht.le).trans (le_max_right _ _))
    rw [← eLpNorm_norm (⇑Z.grad) (Lp.aestronglyMeasurable Z.grad)] at hSob
    simp only [norm_ofLp_eq_len] at hSob
    exact hSob.trans (mul_le_mul_left hCS _)
  constructor
  · intro c_w hc_w t ht
    have hc : IsCenter P c_w := by cases P <;> exact hc_w
    obtain ⟨H, hH, hE, _⟩ := htests c_w hc t ht
    exact ⟨H, hH, hE⟩
  obtain ⟨c_w, hc_w⟩ : ∃ c_w, IsCenter P c_w := by
    cases P with
    | dirichlet => exact ⟨0, rfl⟩
    | neumann =>
      simpa only [IsCenter, m, Measure.restrict_apply_univ] using
        exists_measure_median m (Lp.stronglyMeasurable w.value).measurable
  have hetests (t : ℝ) (ht : 0 < t) :
      ∃ H : (Fin n → ℝ) → (Fin n → ℝ),
        MemSobolev Ω p (by linarith) (fun x => trunc t ht (w.value x - c_w)) H ∧
        (∫ x, len (H x) ^ p ∂m) ≤ t * e ∧
        eLpNorm (fun x => trunc t ht (w.value x - c_w))
            (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) m ≤
          ENNReal.ofReal C_S * eLpNorm (fun x => len (H x)) (ENNReal.ofReal p) m := by
    obtain ⟨H, hH, hE, hSob⟩ := htests c_w hc_w t ht
    refine ⟨H, hH, ?_, hSob⟩
    rw [show t * e = (t * M) / ν by simp only [e, div_eq_mul_inv, mul_assoc]]
    exact (le_div_iff₀ hν).2 (by simpa only [mul_comm _ ν] using hE)
  have hw₁ := lower_jet 1 le_rfl (by linarith)
  have hdist := hdistribution Ω hΩb w.value G hw₁ c_w e he hetests
  have hmoment := (hmoments Ω hΩb w.value G hw₁ c_w e he hetests).2
  have hweak : (⨆ (α : ℝ) (_ : 0 < α),
      ENNReal.ofReal α * (m {x | α < len (G x)}) ^ (1 / r)) ≤ ENNReal.ofReal (C_w * e ^ β) :=
    weak_supremum_le hC_d he hr (dual_dimension_exponent hp hpn) hdist
  have hgradNorm : eLpNorm (⇑w.grad) (ENNReal.ofReal s) m ≤ ENNReal.ofReal (C_g * e ^ β) := by
    have hwg : MemLp (⇑w.grad) (ENNReal.ofReal s) m :=
      (Lp.memLp w.grad).mono_exponent (ENNReal.ofReal_le_ofReal hsp)
    rw [← ofReal_lpNorm hwg, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hs₀).ne'
      ENNReal.ofReal_ne_top hwg.aestronglyMeasurable, ENNReal.toReal_ofReal hs₀.le]
    apply ENNReal.ofReal_le_ofReal
    have habs : (∫ x, ‖w.grad x‖ ^ s ∂m) ^ s⁻¹ =
        V ^ (1 / s) * (⨍ x in (Ω : Set (Fin n → ℝ)), len (G x) ^ s) ^ (1 / s) := by
      refine Eq.trans ?_
        (integral_rpow_eq_average hV (fun x => Real.rpow_nonneg (len_nonneg (G x)) s) s)
      simp only [G, m, norm_ofLp_eq_len]
    refine habs.trans_le ((mul_le_mul_of_nonneg_left hmoment (by positivity)).trans_eq ?_)
    dsimp [C_g, β, r]
    ring
  have hvalue : eLpNorm (⇑w.value) (ENNReal.ofReal s) m ≤
      ENNReal.ofReal C_p * eLpNorm (⇑w.grad) (ENNReal.ofReal s) m := by
    cases P with
    | dirichlet =>
      obtain ⟨v, hv, hva, hvg⟩ := DMOP.DE1_zeroTrace_lower hΩb hsp w (htrace rfl)
      simpa only [eLpNorm_congr_ae hva, eLpNorm_congr_ae hvg] using
        (hpoincare p hp hpn hsp).1 v hv
    | neumann =>
      obtain ⟨v, hv, hvg⟩ := exists_sobolev_of_memSobolev hs (lower_jet s hs hsp)
      have hvg' : ⇑v.grad =ᵐ[m] ⇑w.grad := hvg.mono fun _ hx => WithLp.ofLp_injective _ hx
      obtain ⟨hmean₁, hmean₂⟩ := hboundary
      have hsENN : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 Fact.out
      have hwsub : w.value = U₁.value - U₂.value := rfl
      have hmean : (∫ x, v.value x ∂m) = 0 := by
        rw [integral_congr_ae (hv.trans (hwsub ▸ Lp.coeFn_sub U₁.value U₂.value))]
        simp only [Pi.sub_apply, integral_sub ((Lp.memLp U₁.value).integrable hsENN)
          ((Lp.memLp U₂.value).integrable hsENN), hmean₁, hmean₂, sub_zero]
      have hP := (hpoincare p hp hpn hsp).2 v hmean
      rw [eLpNorm_congr_ae hv, eLpNorm_congr_ae hvg'] at hP
      exact hP
  refine (add_le_add hweak (add_le_add
    (hvalue.trans (mul_le_mul_right hgradNorm _)) hgradNorm)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hCp, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change C_w * e ^ β + (C_p * (C_g * e ^ β) + C_g * e ^ β) = c * M ^ β
  dsimp only [c, e]
  rw [div_eq_mul_inv, Real.mul_rpow (show 0 ≤ M from ENNReal.toReal_nonneg) (inv_nonneg.2 hν.le)]
  ring

end PLaplace.Paper

end
