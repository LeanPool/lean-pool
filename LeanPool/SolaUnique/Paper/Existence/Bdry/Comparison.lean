/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.DU
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
import LeanPool.SolaUnique.Library.DMOP.ReverseLevels.Tail
import LeanPool.SolaUnique.Library.Sobolev.Product.BoundedZero
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.NullPreimage
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bdry: Comparison -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem ramp_nonneg {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    0 ≤ ramp 0 δ hδ s :=
  le_min zero_le_one (div_nonneg (le_max_right _ _) hδ.le)

private theorem ramp_pair_le_one {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    ramp 0 δ hδ s + ramp 0 δ hδ (-s) ≤ 1 := by
  have hzero := (ramp_spec 0 δ hδ).1
  rcases le_total s 0 with hs | hs
  · rw [hzero s hs, zero_add]
    exact min_le_left _ _
  · rw [hzero (-s) (neg_nonpos.mpr hs), add_zero]
    exact min_le_left _ _

private theorem ramp_eq_scaled_posPart {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    ramp 0 δ hδ s = (1 / δ) * (max s 0 - max (s - δ) 0) := by
  obtain ⟨hzero, hone, -⟩ := ramp_spec 0 δ hδ
  by_cases hs : s ≤ 0
  · rw [hzero s hs, max_eq_right hs, max_eq_right (by linarith : s - δ ≤ 0), sub_self, mul_zero]
  · have hs' : 0 ≤ s := le_of_lt (lt_of_not_ge hs)
    by_cases h : δ ≤ s
    · rw [hone s (by simpa using h), max_eq_left hs', max_eq_left (sub_nonneg.mpr h)]
      rw [sub_sub_cancel, div_mul_cancel₀ _ hδ.ne']
    · unfold ramp
      rw [sub_zero, max_eq_left hs', max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), sub_zero,
        min_eq_right ((div_le_one hδ).mpr (le_of_not_ge h))]
      ring

/-- The ramp of a zero-trace element has zero trace. The endpoint `δ` can be included
in the gradient formula obtained by subtracting the two positive parts. -/
private theorem exists_zeroTrace_ramp {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] [IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))]
    (hp : 1 < p) (w : zeroTraceSubspace Ω p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : zeroTraceSubspace Ω p,
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        (z : SobolevSpace Ω p).value x = ramp 0 δ hδ ((w : SobolevSpace Ω p).value x)) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        WithLp.ofLp ((z : SobolevSpace Ω p).grad x) =
          (if 0 < (w : SobolevSpace Ω p).value x ∧ (w : SobolevSpace Ω p).value x ≤ δ
            then 1 / δ else 0) • WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) := by
  obtain ⟨z, hv, hg⟩ := exists_cut_zeroTrace hp (LipschitzWith.const (0 : ℝ)) (fun _ => le_rfl) w hδ
  let v : SobolevSpace Ω p := w
  let u : SobolevSpace Ω p := z
  refine ⟨(1 / δ) • z, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul (1 / δ) u.value, hv] with x hx hval
    change ((1 / δ) • u.value) x = ramp 0 δ hδ (v.value x)
    rw [hx, Pi.smul_apply, smul_eq_mul, ramp_eq_scaled_posPart]
    change u.value x = max (v.value x - 0 - 0) 0 - max (v.value x - 0 - δ) 0 at hval
    simp only [hval, sub_zero]
  · filter_upwards [Lp.coeFn_smul (1 / δ) u.grad, hg] with x hx hgrad
    change WithLp.ofLp (((1 / δ) • u.grad) x) = _
    rw [hx]
    change (1 / δ) • WithLp.ofLp (u.grad x) =
      (if 0 < v.value x ∧ v.value x ≤ δ then 1 / δ else 0) • WithLp.ofLp (v.grad x)
    have hconst : (fun i : Fin n => lineDeriv ℝ (fun _ : Fin n → ℝ => (0 : ℝ)) x (Pi.single i 1)) =
        0 := by
      funext i
      simp [lineDeriv]
    change WithLp.ofLp (u.grad x) =
      (if 0 < v.value x - 0 then WithLp.ofLp (v.grad x) -
        (fun i => lineDeriv ℝ (fun _ : Fin n → ℝ => (0 : ℝ)) x (Pi.single i 1)) else 0) -
      (if δ < v.value x - 0 then WithLp.ofLp (v.grad x) -
        (fun i => lineDeriv ℝ (fun _ : Fin n → ℝ => (0 : ℝ)) x (Pi.single i 1)) else 0) at hgrad
    rw [hgrad, hconst]
    simp only [sub_zero]
    by_cases hp : 0 < v.value x
    · by_cases hδx : δ < v.value x
      · simp [hp, hδx, not_le.mpr hδx]
      · simp [hp, hδx, le_of_not_gt hδx]
    · have hδx : ¬δ < v.value x := fun h => hp (hδ.trans h)
      simp [hp, hδx]

private theorem signed_ramp_error {δ k v s : ℝ} (hδ : 0 < δ) (hv : |v| ≤ k) :
    |(ramp 0 δ hδ s + ramp 0 δ hδ (-s)) * v +
        k * (ramp 0 δ hδ s - ramp 0 δ hδ (-s)) - v| ≤ k := by
  let r := ramp 0 δ hδ s
  let t := ramp 0 δ hδ (-s)
  have hr : 0 ≤ r := ramp_nonneg hδ s
  have ht : 0 ≤ t := ramp_nonneg hδ (-s)
  have hrs : r + t ≤ 1 := ramp_pair_le_one hδ s
  have hk : 0 ≤ k := (abs_nonneg v).trans hv
  change |(r + t) * v + k * (r - t) - v| ≤ k
  rw [show (r + t) * v + k * (r - t) - v = (r + t - 1) * v + k * (r - t) by ring]
  calc
    _ ≤ |(r + t - 1) * v| + |k * (r - t)| := abs_add_le _ _
    _ = (1 - (r + t)) * |v| + k * |r - t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
    _ ≤ (1 - (r + t)) * k + k * (r + t) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hrs)) ?_
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hk
    _ = k := by ring

/-- In the flux pairing, the two signed ramp strips contribute nonnegative terms. -/
private theorem exists_signedRampTest {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] [IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))]
    (hp : 1 < p) (w : zeroTraceSubspace Ω p) (φ : SobolevSpace Ω p)
    (hφ : MemLp φ.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    {k : ℝ}
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |φ.value x| ≤ k)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      0 ≤ dot (F x) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : zeroTraceSubspace Ω p,
      MemLp (ψ : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        |(ψ : SobolevSpace Ω p).value x - φ.value x| ≤ k) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        (ramp 0 δ hδ ((w : SobolevSpace Ω p).value x) +
          ramp 0 δ hδ (-((w : SobolevSpace Ω p).value x))) *
          dot (F x) (WithLp.ofLp (φ.grad x)) ≤
        dot (F x) (WithLp.ofLp ((ψ : SobolevSpace Ω p).grad x)) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let v : SobolevSpace Ω p := w
  obtain ⟨zPos, hPosVal, hPosGrad⟩ := exists_zeroTrace_ramp hp w hδ
  obtain ⟨zNeg, hNegVal, hNegGrad⟩ := exists_zeroTrace_ramp hp (-w) hδ
  let vPos : SobolevSpace Ω p := zPos
  let vNeg : SobolevSpace Ω p := zNeg
  let s : SobolevSpace Ω p := (zPos + zNeg : zeroTraceSubspace Ω p)
  let rPos := fun x => ramp 0 δ hδ (v.value x)
  let rNeg := fun x => ramp 0 δ hδ (-v.value x)
  have hNegVal' : ⇑vNeg.value =ᵐ[μ] rNeg := by
    filter_upwards [hNegVal, Lp.coeFn_neg v.value] with x hx hn
    change vNeg.value x = ramp 0 δ hδ ((-v.value) x) at hx
    simp only [hx, hn, Pi.neg_apply, rNeg]
  have hs : ⇑s.value =ᵐ[μ] fun x => rPos x + rNeg x := by
    filter_upwards [Lp.coeFn_add vPos.value vNeg.value, hPosVal, hNegVal'] with x ha hp hn
    change (vPos.value + vNeg.value) x = _
    rw [ha, Pi.add_apply, hp, hn]
  have hsb : MemLp s.value ⊤ μ :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (by
      filter_upwards [hs] with x hx
      rw [hx, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (ramp_nonneg hδ _) (ramp_nonneg hδ _))]
      exact ramp_pair_le_one hδ _)
  obtain ⟨t, htv, htg⟩ := mul_memW10_of_bounded (zPos + zNeg) φ hsb hφ
  let ψ : zeroTraceSubspace Ω p := t + k • (zPos - zNeg)
  let u : SobolevSpace Ω p := t
  let d : SobolevSpace Ω p := (zPos - zNeg : zeroTraceSubspace Ω p)
  have hψv : ∀ᵐ x ∂μ, (ψ : SobolevSpace Ω p).value x =
      (rPos x + rNeg x) * φ.value x + k * (rPos x - rNeg x) := by
    filter_upwards [Lp.coeFn_add u.value (k • d.value), Lp.coeFn_smul k d.value,
      Lp.coeFn_sub vPos.value vNeg.value, htv, hs, hPosVal, hNegVal'] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    change (u.value + k • d.value) x = _
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul]
    change u.value x = s.value x * φ.value x at h₄
    change d.value x = _ at h₃
    rw [h₄, h₅, h₃, Pi.sub_apply, h₆, h₇]
  have herr : ∀ᵐ x ∂μ, |(ψ : SobolevSpace Ω p).value x - φ.value x| ≤ k := by
    filter_upwards [hψv, hb] with x hx hbx
    rw [hx]
    exact signed_ramp_error hδ hbx
  refine ⟨ψ, memLp_top_of_bound (Lp.aestronglyMeasurable _) (2 * k) ?_, herr, ?_⟩
  · filter_upwards [herr, hb] with x he hφx
    rw [Real.norm_eq_abs]
    calc
      _ = |((ψ : SobolevSpace Ω p).value x - φ.value x) + φ.value x| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  · filter_upwards [Lp.coeFn_add u.grad (k • d.grad), Lp.coeFn_smul k d.grad,
      Lp.coeFn_sub vPos.grad vNeg.grad, Lp.coeFn_add vPos.grad vNeg.grad, Lp.coeFn_neg v.grad,
      Lp.coeFn_neg v.value, htg, hs, hPosGrad, hNegGrad, hb, hF]
      with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ hₛ h₉ h₁₀ hφx hFx
    change _ ≤ dot (F x) (WithLp.ofLp ((u.grad + k • d.grad) x))
    rw [h₁, Pi.add_apply, h₂]
    change _ ≤ dot (F x) (WithLp.ofLp (u.grad x) + k • WithLp.ofLp (d.grad x))
    change WithLp.ofLp (u.grad x) =
      s.value x • WithLp.ofLp (φ.grad x) + φ.value x • WithLp.ofLp (s.grad x) at h₇
    have hsg : WithLp.ofLp (s.grad x) =
        WithLp.ofLp (vPos.grad x) + WithLp.ofLp (vNeg.grad x) := congrArg WithLp.ofLp h₄
    have hdg : WithLp.ofLp (d.grad x) =
        WithLp.ofLp (vPos.grad x) - WithLp.ofLp (vNeg.grad x) := congrArg WithLp.ofLp h₃
    change WithLp.ofLp (vNeg.grad x) =
      (if 0 < (-v.value) x ∧ (-v.value) x ≤ δ then 1 / δ else 0) •
        WithLp.ofLp ((-v.grad) x) at h₁₀
    rw [h₆, Pi.neg_apply, h₅, Pi.neg_apply] at h₁₀
    let cPos : ℝ := if 0 < v.value x ∧ v.value x ≤ δ then 1 / δ else 0
    let cNeg : ℝ := if 0 < -v.value x ∧ -v.value x ≤ δ then 1 / δ else 0
    have hcPos : 0 ≤ cPos := by dsimp [cPos]; split_ifs <;> positivity
    have hcNeg : 0 ≤ cNeg := by dsimp [cNeg]; split_ifs <;> positivity
    have hgradNeg : WithLp.ofLp (vNeg.grad x) =
        -(cNeg • WithLp.ofLp (v.grad x)) := by
      change WithLp.ofLp (vNeg.grad x) = cNeg • (-WithLp.ofLp (v.grad x)) at h₁₀
      simpa only [smul_neg] using h₁₀
    have hgradPos : WithLp.ofLp (vPos.grad x) = cPos • WithLp.ofLp (v.grad x) := h₉
    rw [h₇, hₛ, hsg, hdg, hgradPos, hgradNeg]
    simp only [dot_add_right, dot_smul, ← dot_sub_right]
    have hneg : dot (F x) (-(cNeg • WithLp.ofLp (v.grad x))) =
        -(cNeg * dot (F x) (WithLp.ofLp (v.grad x))) := by
      rw [← neg_one_smul ℝ, dot_smul, dot_smul, neg_one_mul]
    rw [hneg]
    change (rPos x + rNeg x) * dot (F x) (WithLp.ofLp (φ.grad x)) ≤ _
    have hpos' := mul_nonneg (sub_nonneg.mpr (abs_le.mp hφx).2) (mul_nonneg hcNeg hFx)
    nlinarith [mul_nonneg (show 0 ≤ φ.value x + k by linarith [(abs_le.mp hφx).1])
      (mul_nonneg hcPos hFx), hpos']

section LemBdryComparison

variable {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (Gℒ : (Fin n → ℝ) → (Fin n → ℝ))
    (hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGℒeq : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hα : IsEnergyMeasure Problem.dirichlet Ω hΩb p α)
    (U : SobolevSpace Ω p) (hU : SatisfiesEnergyEquation Problem.dirichlet Ω hΩb hΩL p a α ℒ U)
    (β : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hβ : IsEnergyMeasure Problem.dirichlet Ω hΩb p β)
    (W : SobolevSpace Ω p) (hW : SatisfiesEnergyEquation Problem.dirichlet Ω hΩb hΩL p a β ℒ W)
    (htr : (Submodule.Quotient.mk W : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk U)
    (φ : SobolevSpace Ω p) (hφ : MemLp φ.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (d₁ d₂ : ℝ)
    (hd₁ : IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
      φ hφ d₁)
    (hd₂ : IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq β hβ W hW
      φ hφ d₂)

include Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU β hβ W hW htr φ hφ
  d₁ d₂ hd₁ hd₂

/-- `lem:bdry#comparison`: for energy solutions
with the same trace and fixed load representative, the difference of the boundary actions
on each bounded Sobolev test is bounded by the essential supremum times the total variation
of the difference of the energy measures. -/
theorem lem_bdry.comparison :
    |d₁ - d₂| ≤ (eLpNorm φ.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal *
      (SignedMeasure.totalVariation (α - β) Set.univ).toReal := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₁ : 1 < p := one_lt_two.trans hp
  let q := ENNReal.ofReal (conjExponent n p hp hpn)
  let : q.HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
  let F : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun x => a x (WithLp.ofLp (U.grad x)) - a x (WithLp.ofLp (W.grad x))
  have hflux (V : SobolevSpace Ω p) : MemLp (fun x => a x (WithLp.ofLp (V.grad x))) q μ := by
    have hgrow : ∀ᵐ x ∂μ, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) :=
      hgrowth.mono fun _ hx z => (hx z z z).1
    have h := memLp_flux hp₁ ha.1 ha.2 (memLp_const (μ := μ) (1 : ℝ)) hgrow (Lp.memLp V.grad)
    exact (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' h
  have hdot (ψ : SobolevSpace Ω p) :
      Integrable (fun x => dot (F x) (WithLp.ofLp (ψ.grad x))) μ :=
    integrable_dot ((hflux U).sub (hflux W)) (memLp_gradField ψ)
  let w : zeroTraceSubspace Ω p := ⟨U - W, (Submodule.Quotient.eq _).mp htr.symm⟩
  let v : SobolevSpace Ω p := w
  have hgradw : ∀ᵐ x ∂μ, WithLp.ofLp (v.grad x) =
      WithLp.ofLp (U.grad x) - WithLp.ofLp (W.grad x) := by
    filter_upwards [Lp.coeFn_sub U.grad W.grad] with x hx
    exact congrArg WithLp.ofLp hx
  have hmono : ∀ᵐ x ∂μ, 0 ≤ dot (F x) (WithLp.ofLp (v.grad x)) := by
    filter_upwards [hgrowth, hgradw] with x hx hwx
    rw [hwx]
    exact (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)).trans (hx 0 _ _).2
  have hlocal : MemSobolevLoc Ω p Fact.out (⇑v.value) (fun x => WithLp.ofLp (v.grad x)) := by
    have hv := P6_memSobolev (show 1 ≤ p from Fact.out) v
    exact ⟨fun V _ hV => hv.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      fun V _ hV => hv.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      hv.2.2⟩
  have hvanish : ∀ᵐ x ∂μ, v.value x = 0 → F x = 0 := by
    have hlevel := grad_zero_on_null_preimage Fact.out hlocal (measure_singleton (0 : ℝ))
    filter_upwards [hlevel, hgradw] with x hx hg hwx
    have hd := hx (Set.mem_singleton_iff.mpr hwx)
    rw [hg] at hd
    simp only [F, sub_eq_zero.mp hd, sub_self]
  let σ : SignedMeasure ↥(Problem.dirichlet.carrier Ω) := α - β
  have : IsFiniteMeasure σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hpairα := (energylem_measure Ω hΩb hΩc hΩL p hp hpn).1 Problem.dirichlet α hα
  have hpairβ := (energylem_measure Ω hΩb hΩc hΩL p hp hpn).1 Problem.dirichlet β hβ
  have hσ : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → σ.variation E = 0 := by
    intro E hE hpol
    have hαE : α.variation E = 0 := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      exact hpairα.1 E hE hpol
    have hβE : β.variation E = 0 := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      exact hpairβ.1 E hE hpol
    apply le_antisymm _ bot_le
    calc σ.variation E ≤ (α.variation + β.variation) E :=
           Measure.le_iff'.mp VectorMeasure.variation_sub_le E
      _ = 0 := by rw [add_apply, hαE, hβE, add_zero]
  have hEq (ψ : zeroTraceSubspace Ω p) (hψ : MemLp (ψ : SobolevSpace Ω p).value ⊤ μ)
      (f : (Fin n → ℝ) → ℝ) (hf : IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL ψ f) :
      σ.Integrable (fun x => f (x : Fin n → ℝ)) ∧
        (∫ x, dot (F x) (WithLp.ofLp ((ψ : SobolevSpace Ω p).grad x)) ∂μ) =
          ∫ᵛ x, f (x : Fin n → ℝ) ∂<•σ := by
    obtain ⟨A, hA, hEU⟩ := hU
    obtain ⟨B, hB, hEW⟩ := hW
    obtain ⟨hAi, hAe⟩ := hpairα.2.2 A hA ψ hψ f hf
    obtain ⟨hBi, hBe⟩ := hpairβ.2.2 B hB ψ hψ f hf
    refine ⟨hAi.sub_vectorMeasure hBi, ?_⟩
    simp only [F, dot_sub_left]
    rw [integral_sub (hEU ψ).1 (hEW ψ).1, (hEU ψ).2, (hEW ψ).2]
    change A ψ + ℒ ψ - (B ψ + ℒ ψ) = ∫ᵛ x, f (x : Fin n → ℝ) ∂<• (α - β)
    rw [VectorMeasure.integral_sub_vectorMeasure hAi hBi, ← hAe, ← hBe]
    ring
  -- Apply the signed ramp at a sequence of positive widths tending to zero.
  have hupper (η : SobolevSpace Ω p) (hη : MemLp η.value ⊤ μ)
      (f : (Fin n → ℝ) → ℝ) (hf : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f)
      (hfa : f =ᵐ[μ] η.value) (hfi : σ.Integrable (fun x => f (x : Fin n → ℝ))) :
      (∫ x, dot (F x) (WithLp.ofLp (η.grad x)) ∂μ) -
          (∫ᵛ x, f (x : Fin n → ℝ) ∂<•σ) ≤ lpNorm η.value ⊤ μ * (σ.variation Set.univ).toReal := by
    let k := lpNorm η.value ⊤ μ
    have hk : 0 ≤ k := lpNorm_nonneg
    have hb : ∀ᵐ x ∂μ, |η.value x| ≤ k := by
      simpa only [Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hη
    let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
    have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
    let J : (Fin n → ℝ) → ℝ := fun x => dot (F x) (WithLp.ofLp (η.grad x))
    let P (j : ℕ) : ℝ → ℝ := ramp 0 (δ j) (hδ j)
    let T (j : ℕ) (x : Fin n → ℝ) := (P j (v.value x) + P j (-v.value x)) * J x
    have hTmeas (j : ℕ) : AEStronglyMeasurable (T j) μ := by
      have hPc : Continuous (P j) := by
        unfold P ramp
        fun_prop
      have hvm := Lp.aestronglyMeasurable v.value
      exact ((hPc.comp_aestronglyMeasurable hvm).add
        (hPc.comp_aestronglyMeasurable hvm.neg)).mul (hdot η).aestronglyMeasurable
    have hTbound (j : ℕ) : ∀ᵐ x ∂μ, ‖T j x‖ ≤ ‖J x‖ := by
      refine ae_of_all _ fun x => ?_
      dsimp only [T, P]
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (ramp_nonneg _ _) (ramp_nonneg _
          _))]
      exact mul_le_of_le_one_left (norm_nonneg _) (ramp_pair_le_one _ _)
    have hlim : Tendsto (fun j => ∫ x, T j x ∂μ) atTop (𝓝 (∫ x, J x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖J x‖)
        hTmeas (hdot η).norm hTbound ?_
      filter_upwards [hvanish] with x hx
      by_cases h0 : v.value x = 0
      · have hJ0 : J x = 0 := by simp only [J, hx h0, dot, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero]
        simpa only [T, hJ0, mul_zero] using tendsto_const_nhds (x := (0 : ℝ))
      · have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hδsmall : ∀ᶠ j in atTop, δ j < |v.value x| :=
          hδt.eventually (Iio_mem_nhds (abs_pos.mpr h0))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hδsmall] with j hj
        have hzero := (ramp_spec 0 (δ j) (hδ j)).1
        have hone := (ramp_spec 0 (δ j) (hδ j)).2.1
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · rw [abs_of_neg hneg] at hj
          change J x = (P j (v.value x) + P j (-v.value x)) * J x
          dsimp only [P]
          rw [hzero _ hneg.le, hone _ (by linarith), zero_add, one_mul]
        · rw [abs_of_pos hpos] at hj
          change J x = (P j (v.value x) + P j (-v.value x)) * J x
          dsimp only [P]
          rw [hone _ (by linarith), hzero _ (by linarith), add_zero, one_mul]
    have hbound (j : ℕ) : (∫ x, T j x ∂μ) ≤
        (∫ᵛ x, f (x : Fin n → ℝ) ∂<•σ) + k * (σ.variation Set.univ).toReal := by
      obtain ⟨ψ, hψ, herr, hgrad⟩ := exists_signedRampTest hp₁ w η hη hb F hmono (hδ j)
      have hleft := integral_mono_ae ((hdot η).norm.mono' (hTmeas j) (hTbound j)) (hdot ψ) hgrad
      obtain ⟨d, hd⟩ := eq_DU.exists_value Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth
        ℒ Gℒ hGℒ hGℒeq α hα U hU ψ hψ
      obtain ⟨g, hg⟩ := hd.2.1
      obtain ⟨hgi, hEqψ⟩ := hEq ψ hψ g hg
      have hq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => g x - f x) :=
        DMOP.DR1_qc_comp₂ hp₁ (by fun_prop : Continuous (Function.uncurry (· - · : ℝ → ℝ → ℝ)))
          hg.1 hf
      have hga : (fun x => g x - f x) =ᵐ[μ] fun x => (ψ : SobolevSpace Ω p).value x - η.value x
          := by
        filter_upwards [hg.2.1, hfa] with x hgx hfx
        rw [hgx, hfx]
      have hqe := DMOP.DR1_qe_bound hp₁ hk hq hga herr
      have hae : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂σ.variation,
          ‖g (x : Fin n → ℝ) - f (x : Fin n → ℝ)‖ ≤ k := by
        simpa only [Real.norm_eq_abs] using DMOP.DR1_ae_of_qe hp₁ hσ hqe
      have hvar : |∫ᵛ x, g (x : Fin n → ℝ) - f (x : Fin n → ℝ) ∂<•σ| ≤
          k * (σ.variation Set.univ).toReal := by
        simpa only [Real.norm_eq_abs, ContinuousLinearMap.opNorm_flip,
          ContinuousLinearMap.opNorm_lsmul, mul_one, Measure.real_def] using
          (VectorMeasure.norm_integral_le_of_norm_le_const
            (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip) hae)
      rw [VectorMeasure.integral_fun_sub hgi hfi] at hvar
      rw [hEqψ] at hleft
      exact hleft.trans (by linarith only [(abs_le.mp hvar).2])
    have hlimBound := le_of_tendsto hlim (Eventually.of_forall hbound)
    change (∫ x, J x ∂μ) - (∫ᵛ x, f (x : Fin n → ℝ) ∂<•σ) ≤ k * (σ.variation Set.univ).toReal
    linarith only [hlimBound]
  -- The common load representative cancels from the difference of the actions.
  obtain ⟨f, hf⟩ := hd₁.2.1
  obtain ⟨hfi₁, he₁⟩ := hd₁.2.2 f hf
  obtain ⟨hfi₂, he₂⟩ := hd₂.2.2 f hf
  let I := ∫ x, dot (F x) (WithLp.ofLp (φ.grad x)) ∂μ
  let M := ∫ᵛ x, f (x : Fin n → ℝ) ∂<•σ
  have hI : I =
      (∫ x, dot (a x (WithLp.ofLp (U.grad x)) - Gℒ x) (WithLp.ofLp (φ.grad x)) ∂μ) -
        ∫ x, dot (a x (WithLp.ofLp (W.grad x)) - Gℒ x) (WithLp.ofLp (φ.grad x)) ∂μ := by
    rw [← integral_sub hd₁.1 hd₂.1]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [F, dot_sub_left]; ring
  have he : d₁ - d₂ = I - M := by
    rw [he₁, he₂, hI, show M = _ from VectorMeasure.integral_sub_vectorMeasure hfi₁ hfi₂]
    ring
  have hfi := hfi₁.sub_vectorMeasure hfi₂
  have hu := hupper φ hφ f hf.1 hf.2.1 hfi
  -- Negating the same test gives the other inequality with the same essential supremum.
  have hnegVal : ⇑(-φ).value =ᵐ[μ] -⇑φ.value := Lp.coeFn_neg _
  have hneg : MemLp (-φ).value ⊤ μ := (memLp_congr_ae hnegVal).2 hφ.neg
  have hnegA : (fun x => -f x) =ᵐ[μ] (-φ).value := by
    filter_upwards [hf.2.1, hnegVal] with x hx hn
    simp only [hx, hn, Pi.neg_apply]
  have hnegI : (∫ x, dot (F x) (WithLp.ofLp ((-φ).grad x)) ∂μ) = -I := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg φ.grad] with x hx
    change dot (F x) (WithLp.ofLp ((-φ.grad) x)) = _
    rw [hx, Pi.neg_apply]
    change dot (F x) (-WithLp.ofLp (φ.grad x)) = _
    rw [← neg_one_smul ℝ, dot_smul, neg_one_mul]
  have hnegK : lpNorm (⇑(-φ).value) ⊤ μ = lpNorm φ.value ⊤ μ := by
    simp only [lpNorm, eLpNorm_congr_ae hnegVal, eLpNorm_neg]
  have hl := hupper (-φ) hneg (fun x => -f x) (DMOP.DR1_qc_comp continuous_neg hf.1)
    hnegA hfi.neg
  rw [hnegI, hnegK, VectorMeasure.integral_fun_neg] at hl
  rw [he, SignedMeasure.totalVariation_eq_variation]
  apply abs_le.mpr
  change -(lpNorm φ.value ⊤ μ * (σ.variation Set.univ).toReal) ≤ I - M ∧
    I - M ≤ lpNorm φ.value ⊤ μ * (σ.variation Set.univ).toReal
  change -I - (-M) ≤ _ at hl
  exact ⟨by linarith only [hl], hu⟩

end LemBdryComparison

end PLaplace.Paper

end
