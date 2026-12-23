/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Library.Sobolev.Product.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import LeanPool.SolaUnique.Paper.Pure.Compact
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Prelim.LocalReg
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.EuclideanBalls
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
import LeanPool.SolaUnique.Library.Sobolev.Product.ZeroMultiplier
import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Quotient
import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Density
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! # Bdry E: Energy -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

namespace PLaplace.Paper.lem_bdry_E

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

private theorem bounded_continuous_memLp_top {E : Type} [NormedAddCommGroup E]
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {f : (Fin n → ℝ) → E}
    (hf : Continuous f) : MemLp f ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.bddAbove_image hf.norm.continuousOn
  refine memLp_top_of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hC ⟨x, subset_closure hx, rfl⟩

private theorem eq_of_values {v w : SobolevSpace Ω p}
    (h : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) : v = w := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))

private theorem smooth_pairing_zero
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {K : Set (Fin n → ℝ)} {α : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hαK : α.totalVariation {x | (x : Fin n → ℝ) ∉ K} = 0)
    {L : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing Problem.dirichlet Ω hΩb hΩL p α L)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Problem.dirichlet.IsSmoothTest Ω ψ)
    (hψK : ∀ x ∈ K, ψ x = 0) {w : ↥(zeroTraceSubspace Ω p)}
    (hw : (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ψ) :
    L w = 0 := by
  obtain ⟨v, hv, _, hLv⟩ := hL ψ hψ
  have he : v = w := Subtype.ext (eq_of_values (hv.trans hw.symm))
  rw [← he, hLv]
  have hae : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂α.variation, (x : Fin n → ℝ) ∈ K := by
    rw [← SignedMeasure.totalVariation_eq_variation, ae_iff]
    exact hαK
  rw [VectorMeasure.integral_congr_ae (g := fun _ => 0) (by
    filter_upwards [hae] with x hx
    exact hψK _ hx), VectorMeasure.integral_zero]

private theorem pairing_zero_on_neighborhood
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {K W : Set (Fin n → ℝ)} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {α : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hαK : α.totalVariation {x | (x : Fin n → ℝ) ∉ K} = 0)
    {L : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing Problem.dirichlet Ω hΩb hΩL p α L)
    (hp : 1 < p) (φ : ↥(zeroTraceSubspace Ω p))
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∈ W →
      (φ : SobolevSpace Ω p).value x = 0) : L φ = 0 := by
  obtain ⟨η, hη, _, hηW, _, W', _, hKW', _, hη1⟩ := exists_smooth_cutoff_eq_one hW hK hKW
  let ψ := fun x => 1 - η x
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.sub hη
  let H := fun (x : Fin n → ℝ) (i : Fin n) => fderiv ℝ ψ x (Pi.single i 1)
  have hH : Continuous H :=
    continuous_pi fun i => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (Ω := Ω) (r := p) (η := ψ) (H := H)
    (bounded_continuous_memLp_top hΩb hψ.continuous) (bounded_continuous_memLp_top hΩb hH)
    (hasWeakGradient_of_contDiff hψ)
  have hfix : M (φ : SobolevSpace Ω p) = φ := by
    apply eq_of_values
    filter_upwards [(hM φ).1, hφ] with x hx hx'
    rw [hx]
    by_cases h : x ∈ W
    · simp [hx' h]
    · have hzero := image_eq_zero_of_notMem_tsupport (f := η) (fun hs => h (hηW hs))
      simp [ψ, hzero]
  obtain ⟨ζ, z, hz, hzlim⟩ := Capacity.exists_smooth_approx_zero hp Ω φ
  let w (j : ℕ) : ↥(zeroTraceSubspace Ω p) :=
    ⟨M (z j), P5_map_mem M (fun v => (hM v).1) (z j).2⟩
  have hwlim : Tendsto w atTop (𝓝 φ) := by
    apply tendsto_subtype_rng.2
    change Tendsto (fun j => M (z j)) atTop (𝓝 (φ : SobolevSpace Ω p))
    rw [← hfix]
    exact (M.continuous.tendsto (φ : SobolevSpace Ω p)).comp
      ((continuous_subtype_val.tendsto φ).comp hzlim)
  have hw : ∀ j, L (w j) = 0 := by
    intro j
    obtain ⟨hs, hc, hsupport, hv, -⟩ := hz j
    apply smooth_pairing_zero hαK hL
      (ψ := fun x => ψ x * ζ j x) ⟨hψ.mul hs, hc.mul_left, tsupport_mul_subset_right.trans hsupport⟩
    · intro x hx
      simp [ψ, hη1 x (hKW' hx)]
    · filter_upwards [hv, (hM (z j)).1] with x h₁ h₂
      change (M (z j)).value x = _
      rw [h₂, h₁]
  exact tendsto_nhds_unique ((L.continuous.tendsto φ).comp hwlim)
    (tendsto_const_nhds.congr (fun j => (hw j).symm))

private theorem c1_weakGradient {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    HasWeakGradient Ω f (fun x i => fderiv ℝ f x (Pi.single i 1)) := by
  intro i φ hφ hc hs
  let e : Fin n → ℝ := Pi.single i 1
  let df := fun x => fderiv ℝ f x e
  let dφ := fun x => fderiv ℝ φ x e
  have hdf : Continuous df := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have I₁ : Integrable (fun x => f x * dφ x) volume :=
    (hf.continuous.mul hdφ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e).mul_left
  have I₂ : Integrable (fun x => df x * φ x) volume :=
    (hdf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have I₃ : Integrable (fun x => f x * φ x) volume :=
    (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  refine ⟨I₁.restrict, I₂.restrict, ?_⟩
  change (∫ x in (Ω : Set (Fin n → ℝ)), f x * dφ x) =
    -(∫ x in (Ω : Set (Fin n → ℝ)), df x * φ x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hzero : dφ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (hs (tsupport_fderiv_apply_subset ℝ e h))
      rw [hzero, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable I₂ I₁ I₃
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)

private theorem local_zero_equation
    {Q : TopologicalSpace.Opens (Fin n → ℝ)} {K : Set (Fin n → ℝ)}
    (hQΩ : (Q : Set (Fin n → ℝ)) ⊆ Ω) (hQK : Disjoint (Q : Set (Fin n → ℝ)) K)
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {α : SignedMeasure ↥(Problem.dirichlet.carrier Ω)} {U : SobolevSpace Ω p}
    (hαK : α.totalVariation {x | (x : Fin n → ℝ) ∉ K} = 0)
    (hU : SatisfiesEnergyEquation Problem.dirichlet Ω hΩb hΩL p b α 0 U)
    (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) :
    ∫ x in (Q : Set (Fin n → ℝ)),
      dot (b x (WithLp.ofLp (U.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := by
  obtain ⟨L, hL, heq⟩ := hU
  obtain ⟨w, hw₀, hwv, hwg⟩ := exists_zeroTrace_of_smooth_compactSupport Ω p φ hφ hc (hs.trans hQΩ)
  let z : ↥(zeroTraceSubspace Ω p) := ⟨w, hw₀⟩
  have hL0 := smooth_pairing_zero (w := z) hαK hL ⟨hφ, hc, hs.trans hQΩ⟩
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun hx' => disjoint_left.1 hQK (hs hx') hx)) hwv
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hQΩ
    (fun x hx => by
      have h0 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx.2 (hs (tsupport_fderiv_subset ℝ h))
      simp [h0, dot])]
  have hcongr := integral_congr_ae (hwg.mono fun x hx =>
    congrArg (dot (b x (WithLp.ofLp (U.grad x)))) hx)
  rw [← hcongr]
  have hload : (0 : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) z = 0 := rfl
  simpa only [z, hL0, hload, add_zero] using (heq z).2

private theorem compact_subsolution_bound
    {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {ν Λ : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hQΩ : (Q : Set (Fin n → ℝ)) ⊆ Ω)
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b)
    (hbneg : SatisfiesCenteredStructure Q p hp hpn ν Λ (conjugateField b))
    {D : Set (Fin n → ℝ)} (hD : IsCompact D) (hDQ : D ⊆ (Q : Set (Fin n → ℝ)))
    (v : ℕ → (Fin n → ℝ) → ℝ)
    (hv : ∀ j, IsLocalWeakSolution Q p hp hpn b ⟨ν, Λ, hb⟩ (v j) .lt)
    (hvneg : ∀ j, IsLocalWeakSolution Q p hp hpn (conjugateField b)
      ⟨ν, Λ, hbneg⟩ (fun x => -v j x) .lt)
    (A : ENNReal) (hA : A < ⊤)
    (hL1 : ∀ j, (∫⁻ x in (Ω : Set (Fin n → ℝ)), ENNReal.ofReal |v j x|) ≤ A) :
    ∃ N : Set (Fin n → ℝ), IsOpen N ∧ D ⊆ N ∧ N ⊆ (Q : Set (Fin n → ℝ)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        x ∈ N → |v j x| ≤ B := by
  obtain ⟨c, β, hc, _, _, hreg⟩ := lem_local_reg n p hp hpn ν Λ
  have hradius (x : D) : ∃ r : ℝ, 0 < r ∧
      {y | len (y - x.val) ≤ 2 * r} ⊆ (Q : Set (Fin n → ℝ)) := by
    obtain ⟨s, hs, hsQ⟩ := exists_euclidBall_sub Q.isOpen (hDQ x.property)
    refine ⟨s / 3, by positivity, fun y hy => hsQ ?_⟩
    change len (y - x.val) < s
    exact (show len (y - x.val) ≤ 2 * (s / 3) from hy).trans_lt (by linarith)
  choose r hr hrQ using hradius
  let S (x : D) := (euclidBall x.val (r x) : Set (Fin n → ℝ))
  let T (x : D) := (euclidBall x.val (2 * r x) : Set (Fin n → ℝ))
  have hTQ (x : D) : T x ⊆ (Q : Set (Fin n → ℝ)) :=
    fun y hy => hrQ x (show len (y - x.val) < 2 * r x from hy).le
  obtain ⟨s, hs⟩ := hD.elim_finite_subcover S (fun x => (euclidBall x.val (r x)).isOpen)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_euclidBall_self x (hr ⟨x, hx⟩)⟩)
  let C (x : D) := ENNReal.ofReal c * (A / volume (T x))
  have hC (x : D) : C x < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.div_lt_top hA.ne (volume_euclidBall_ne_zero x.val (mul_pos two_pos (hr x))))
  let B := ∑ x ∈ s, C x
  have hB : B < ⊤ := ENNReal.sum_lt_top.2 fun x _ => hC x
  let N := ⋃ x ∈ s, S x
  have hN : IsOpen N := isOpen_iUnion fun x => isOpen_iUnion fun _ : x ∈ s =>
    (euclidBall x.val (r x)).isOpen
  have hNQ : N ⊆ (Q : Set (Fin n → ℝ)) := iUnion_subset fun x => iUnion_subset fun _ =>
    (euclidBall_mono x.val (by linarith [hr x])).trans (hTQ x)
  refine ⟨N, hN, hs, hNQ, B.toReal, ENNReal.toReal_nonneg, fun j => ?_⟩
  have hball (x : D) (hx : x ∈ s) :
      ∀ᵐ y ∂volume.restrict (S x), |v j y| ≤ B.toReal := by
    have havg (f : (Fin n → ℝ) → ℝ) (hf : ∀ y, f y ≤ |v j y|) :
        (⨍⁻ y in T x, ENNReal.ofReal (f y) ∂volume) ≤ A / volume (T x) := by
      rw [laverage_eq, Measure.restrict_apply_univ]
      gcongr
      exact ((lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hf y)).trans
        (lintegral_mono_set ((hTQ x).trans hQΩ))).trans (hL1 j)
    have hpos := (hreg Q b hb).1 (v j) (hv j) x.val (r x) (hr x) (hrQ x)
    have hneg := (hreg Q (conjugateField b) hbneg).1 _ (hvneg j) x.val (r x) (hr x) (hrQ x)
    have hsum : C x ≤ B := Finset.single_le_sum (fun _ _ => zero_le) hx
    have hpos' := hpos.trans ((mul_le_mul_right (havg _ (fun y => le_abs_self _)) _).trans hsum)
    have hneg' := hneg.trans ((mul_le_mul_right (havg _ (fun y => neg_le_abs _)) _).trans hsum)
    filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (S x))
      (fun y => ENNReal.ofReal (v j y)), ENNReal.ae_le_essSup (μ := volume.restrict (S x))
      (fun y => ENNReal.ofReal (-v j y))] with y hy hy'
    have h₁ := ENNReal.toReal_mono hB.ne (hy.trans hpos')
    have h₂ := ENNReal.toReal_mono hB.ne (hy'.trans hneg')
    rw [ENNReal.toReal_ofReal'] at h₁ h₂
    exact abs_le.2 ⟨by linarith [le_max_left (-v j y) 0], by linarith [le_max_left (v j y) 0]⟩
  have hball' (x : {x : D // x ∈ s}) :
      ∀ᵐ y ∂volume, y ∈ S x.val → |v j y| ≤ B.toReal :=
    (ae_restrict_iff' (euclidBall x.val.val (r x.val)).isOpen.measurableSet).1 (hball x.val
        x.property)
  refine ae_mono Measure.restrict_le_self ?_
  filter_upwards [ae_all_iff.2 hball'] with y hy hyN
  obtain ⟨x, hx⟩ := mem_iUnion.1 hyN
  obtain ⟨hxs, hyS⟩ := mem_iUnion.1 hx
  exact hy ⟨x, hxs⟩ hyS

private theorem absorb_pointwise {p ν Λ t d J c : ℝ} (hp : 1 < p)
    (ht : 0 ≤ t) (hJ : 0 ≤ J)
    (hYoung : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * b ≤ (ν / 2) * a ^ (p / (p - 1)) + c * b ^ p)
    {z y H F w : Fin n → ℝ}
    (hcoer : ν * len z ^ p ≤ dot F z) (hg : len F ≤ Λ * len z ^ (p - 1))
    (hw : w = t ^ p • (z - y) + d • ((p * t ^ (p - 1)) • H))
    (hB : Λ * len (t • y - (p * d) • H) ≤ J) :
    (ν / 2) * (t ^ p * len z ^ p) ≤ dot F w + c * J ^ p := by
  let B := t • y - (p * d) • H
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ht' : t ^ p = t ^ (p - 1) * t := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    exact Real.rpow_add_one' ht (by linarith)
  have he : w = t ^ (p - 1) • (t • z - B) := by
    rw [hw, ht']
    ext i
    simp only [B, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdot : t ^ p * dot F z = dot F w + t ^ (p - 1) * dot F B := by
    rw [he, dot_smul, ← dot_sub_right, dot_smul, ht']
    ring
  have hterm : t ^ (p - 1) * dot F B ≤ t ^ (p - 1) * len z ^ (p - 1) * J := by
    calc
      _ ≤ t ^ (p - 1) * (len F * len B) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_dot_le _ _)) (Real.rpow_nonneg ht _)
      _ ≤ t ^ (p - 1) * ((Λ * len z ^ (p - 1)) * len B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (len_nonneg _))
          (Real.rpow_nonneg ht _)
      _ = t ^ (p - 1) * len z ^ (p - 1) * (Λ * len B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB
          (mul_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg (len_nonneg _) _))
  have h1 := mul_le_mul_of_nonneg_left hcoer (Real.rpow_nonneg ht p)
  rw [hdot] at h1
  have h2 := hYoung ((t * len z) ^ (p - 1)) J
    (Real.rpow_nonneg (mul_nonneg ht (len_nonneg _)) _) hJ
  have hpow : ((t * len z) ^ (p - 1)) ^ (p / (p - 1)) = t ^ p * len z ^ p := by
    rw [← Real.rpow_mul (mul_nonneg ht (len_nonneg _)),
      show (p - 1) * (p / (p - 1)) = p by field_simp, Real.mul_rpow ht (len_nonneg _)]
  rw [hpow, Real.mul_rpow ht (len_nonneg _)] at h2
  nlinarith only [h1, hterm, h2]

private theorem energy_from_test
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hp : 1 < p)
    {χ : (Fin n → ℝ) → ℝ} (hχ : Continuous χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {H : (Fin n → ℝ) → (Fin n → ℝ)} {B D M : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hH : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), len (H x) ≤ B)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ)
    (hcoer : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, ν * len z ^ p ≤ dot (b x z) z)
    (hgr : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z, len (b x z) ≤ Λ * len z ^ (p - 1))
    (U G W : ℕ → SobolevSpace Ω p) (hG : ∀ j, ‖G j‖ ≤ M)
    (hUD : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      |(U j).value x| * len (H x) ≤ D * B)
    (hW : ∀ j, IsMulOf (fun x => χ x ^ p) (fun x => (p * χ x ^ (p - 1)) • H x)
      (U j - G j) (W j))
    (htest : ∀ j,
      let f := fun x => dot (b x (WithLp.ofLp ((U j).grad x))) (WithLp.ofLp ((W j).grad x))
      Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), f x = 0) :
    (⨆ j, ∫⁻ x in (Ω : Set (Fin n → ℝ)),
      ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p)) < ⊤ := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let P := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hP : 1 ≤ P := by simpa [P] using ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ p)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩb.measure_lt_top (μ := volume)⟩
  have hpq := (Real.holderConjugate_iff_eq_conjExponent hp).2 (rfl : p / (p - 1) = _)
  obtain ⟨c, hc, hYoung⟩ := young_mul_le_with_constant hpq.symm (half_pos hν)
  let a := p * B
  let T := eLpNorm (fun _ : Fin n → ℝ => a * D) P μ
  let C := ENNReal.ofReal Λ * (ENNReal.ofReal M + (ENNReal.ofReal a * ENNReal.ofReal M + T))
  have hT : T < ⊤ := (memLp_const (p := P) (μ := μ) (a * D)).eLpNorm_lt_top
  have hC : C < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, ?_⟩)
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top, hT⟩
  have hbound (j : ℕ) :
      ∫⁻ x, ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p) ∂μ ≤
        ENNReal.ofReal (c / (ν / 2)) * C ^ p := by
    let J := fun x => Λ * (‖(G j).grad x‖ + (a * ‖(G j).value x‖ + a * D))
    have hj0 (x) : 0 ≤ J x := by dsimp [J, a]; positivity
    have hJ : MemLp J P μ := ((Lp.memLp (G j).grad).norm.add
      (((Lp.memLp (G j).value).norm.const_mul a).add (memLp_const (a * D)))).const_mul Λ
    have hnG {E : Type} [NormedAddCommGroup E] {f : Lp E P μ} (hf : ‖f‖ ≤ M) :
        eLpNorm (⇑f) P μ ≤ ENNReal.ofReal M := by
      have h := ENNReal.ofReal_le_ofReal hf
      rwa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)] at h
    have hJb : eLpNorm J P μ ≤ C := by
      have hg : eLpNorm (⇑(G j).grad) P μ ≤ ENNReal.ofReal M :=
        hnG ((WithLp.norm_snd_le (x := (G j).1)).trans (hG j))
      have hv := hnG ((sobolev_norm_value_le (G j)).trans (hG j))
      change eLpNorm (Λ • ((fun x => ‖(G j).grad x‖) +
        (a • (fun x => ‖(G j).value x‖) + fun _ => a * D))) P μ ≤ C
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hΛ]
      apply mul_le_mul_right
      refine (eLpNorm_add_le hP).trans (add_le_add ?_ ((eLpNorm_add_le hP).trans (add_le_add ?_
          le_rfl)))
      · rwa [eLpNorm_norm (⇑(G j).grad) (Lp.aestronglyMeasurable (G j).grad)]
      · rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (mul_nonneg hp0.le hB),
          eLpNorm_norm (⇑(G j).value) (Lp.aestronglyMeasurable (G j).value)]
        exact mul_le_mul_right hv _
    let E := fun x => χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p
    have hE0 (x) : 0 ≤ E x := mul_nonneg (Real.rpow_nonneg (hχ01 x).1 _) (Real.rpow_nonneg
        (len_nonneg _) _)
    have hEi : Integrable E μ := by
      refine (integrable_norm_rpow (U j).grad).mono' ?_ (Eventually.of_forall fun x => ?_)
      · have hm := (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (U j).grad).norm
        exact (hχ.rpow_const (fun _ => Or.inr hp0.le)).aestronglyMeasurable.mul
          (hm.congr (Eventually.of_forall fun x => by dsimp [Function.comp_def]; rw
              [norm_ofLp_eq_len]))
      · rw [Real.norm_of_nonneg (hE0 x), norm_ofLp_eq_len]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (len_nonneg _) _)
          (Real.rpow_le_one (hχ01 x).1 (hχ01 x).2 hp0.le)
    have hJi : Integrable (fun x => J x ^ p) μ := by
      simpa only [P, ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hj0 _)] using
        hJ.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    let f := fun x => dot (b x (WithLp.ofLp ((U j).grad x))) (WithLp.ofLp ((W j).grad x))
    have hpoint : ∀ᵐ x ∂μ, (ν / 2) * E x ≤ f x + c * J x ^ p := by
      have hvsub : (U j - G j).value = (U j).value - (G j).value := rfl
      have hgsub : (U j - G j).grad = (U j).grad - (G j).grad := rfl
      have hWg := (hW j).2
      rw [hvsub, hgsub] at hWg
      filter_upwards [hcoer, hgr, hWg, hH, hUD j,
        Lp.coeFn_sub (U j).value (G j).value, Lp.coeFn_sub (U j).grad (G j).grad]
        with x hco hg hw hxH hxU hvs hgs
      rw [hvs, hgs, Pi.sub_apply, Pi.sub_apply, WithLp.ofLp_sub] at hw
      have hcompare : len (χ x • WithLp.ofLp ((G j).grad x) -
          (p * ((U j).value x - (G j).value x)) • H x) ≤
          ‖(G j).grad x‖ + (a * ‖(G j).value x‖ + a * D) := by
        rw [sub_eq_add_neg]
        refine (len_add_le _ _).trans ?_
        rw [len_neg, len_smul_of_nonneg (hχ01 x).1, len_smul, ← norm_ofLp_eq_len,
          abs_mul, abs_of_nonneg hp0.le, Real.norm_eq_abs]
        have hδ : |(U j).value x - (G j).value x| * len (H x) ≤
            D * B + |(G j).value x| * B := by
          calc
            _ ≤ (|(U j).value x| + |(G j).value x|) * len (H x) :=
              mul_le_mul_of_nonneg_right (abs_sub _ _) (len_nonneg _)
            _ ≤ _ := by
              rw [add_mul]
              exact add_le_add hxU (mul_le_mul_of_nonneg_left hxH (abs_nonneg _))
        have hδ' := mul_le_mul_of_nonneg_left hδ hp0.le
        have hχ' := mul_le_of_le_one_left (norm_nonneg ((G j).grad x)) (hχ01 x).2
        dsimp [a]
        linarith
      exact absorb_pointwise hp (hχ01 x).1 (hj0 x) hYoung
        (hco _) (hg _) hw (mul_le_mul_of_nonneg_left hcompare hΛ)
    have hft : Integrable f μ ∧ ∫ x, f x ∂μ = 0 := htest j
    have hI : (∫ x, (ν / 2) * E x ∂μ) ≤ ∫ x, f x + c * J x ^ p ∂μ :=
      integral_mono_ae (hEi.const_mul (ν / 2)) (hft.1.add (hJi.const_mul c)) hpoint
    rw [integral_const_mul, integral_add hft.1 (hJi.const_mul c), hft.2,
      zero_add, integral_const_mul] at hI
    have hI' : (∫ x, E x ∂μ) ≤ (c / (ν / 2)) * ∫ x, J x ^ p ∂μ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hν), mul_comm _ (ν / 2)]
      exact hI
    calc
      _ = ENNReal.ofReal (∫ x, E x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hEi (Eventually.of_forall hE0)).symm
      _ ≤ ENNReal.ofReal (c / (ν / 2) * ∫ x, J x ^ p ∂μ) := ENNReal.ofReal_le_ofReal hI'
      _ = ENNReal.ofReal (c / (ν / 2)) * eLpNorm J P μ ^ p := by
        rw [ENNReal.ofReal_mul (div_nonneg hc (half_pos hν).le),
          ofReal_integral_eq_lintegral_ofReal hJi
            (Eventually.of_forall fun x => Real.rpow_nonneg (hj0 x) _),
          ← lintegral_ofReal_norm_rpow_eq hp0 hJ.aestronglyMeasurable]
        congr 1
        exact lintegral_congr fun x => by rw [Real.norm_of_nonneg (hj0 x)]
      _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow hJb hp0.le) _
  exact (iSup_le hbound).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le hC.ne))

/-- `lem:bdry-E#energy`: the solution values have a uniform essential
bound on a neighborhood of the transition set in `Ω \ K₀`. There are factor-two trace lifts and
zero-trace tests
`χ^p(U_j-G_j)` with zero energy-measure pairing. Their use yields the weighted energy bound
(co1). -/
theorem energy (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hb : IsCenteredField Ω p hp hpn b)
    (K₀ : Set (Fin n → ℝ)) (hK₀ : IsCompact K₀) (hK₀Ω : K₀ ⊆ (Ω : Set (Fin n → ℝ)))
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχK₀ : ∃ W : Set (Fin n → ℝ), IsOpen W ∧ K₀ ⊆ W ∧ ∀ x ∈ W, χ x = 0)
    (hχbdry : ∃ W : Set (Fin n → ℝ), IsOpen W ∧ frontier (Ω : Set (Fin n → ℝ)) ⊆ W ∧
      ∀ x ∈ W, χ x = 1)
    (α : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hα : ∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (α j))
    (hαK₀ : ∀ j, (α j).totalVariation {x | (x : Fin n → ℝ) ∉ K₀} = 0)
    (hαbd : (⨆ j, (α j).totalVariation Set.univ) < ⊤)
    (gs : ℕ → TraceSpace Ω hΩb hΩL p) (hgs : Bornology.IsBounded (Set.range gs))
    (U : ℕ → SobolevSpace Ω p)
    (hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p b (α j) 0 (gs j) (U j)) :
    (∃ N : Set (Fin n → ℝ), IsOpen N ∧
      closure (Ω : Set (Fin n → ℝ)) ∩ tsupport (fderiv ℝ χ) ⊆ N ∧
      N ⊆ (Ω : Set (Fin n → ℝ)) \ K₀ ∧
      ∃ A : ℝ, ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        x ∈ N → |(U j).value x| ≤ A) ∧
    (∀ j, ∃ (G : SobolevSpace Ω p) (w : ↥(zeroTraceSubspace Ω p)),
      Submodule.Quotient.mk G = gs j ∧ ‖G‖ ≤ 2 * ‖gs j‖ ∧
      IsMulOf (fun x => χ x ^ p)
        (fun x => (p * χ x ^ (p - 1)) • (fun i => fderiv ℝ χ x (Pi.single i 1)))
        (U j - G) w ∧
      ∀ L : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ,
        IsEnergyPairing Problem.dirichlet Ω hΩb hΩL p (α j) L → L w = 0) ∧
    (⨆ j, ∫⁻ x in (Ω : Set (Fin n → ℝ)),
      ENNReal.ofReal (χ x ^ p * len (WithLp.ofLp ((U j).grad x)) ^ p)) < ⊤ := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hp' : 1 < p := one_lt_two.trans hp
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  obtain ⟨W₀, hW₀, hKW₀, hχW₀⟩ := hχK₀
  let W := W₀ ∩ (Ω : Set (Fin n → ℝ))
  have hW : IsOpen W := hW₀.inter Ω.isOpen
  have hKW : K₀ ⊆ W := subset_inter hKW₀ hK₀Ω
  have hχW : ∀ x ∈ W, χ x = 0 := fun x hx => hχW₀ x hx.1
  obtain ⟨W', hW', hbW', hχW'⟩ := hχbdry
  let D := closure (Ω : Set (Fin n → ℝ)) ∩ tsupport (fderiv ℝ χ)
  let Q : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨(Ω : Set (Fin n → ℝ)) \ K₀, Ω.isOpen.sdiff hK₀.isClosed⟩
  have hD : IsCompact D := hΩb.isCompact_closure.inter_right (isClosed_tsupport _)
  have hQΩ : (Q : Set (Fin n → ℝ)) ⊆ Ω := sdiff_subset
  have hQK : Disjoint (Q : Set (Fin n → ℝ)) K₀ := disjoint_sdiff_left
  have hzero {S : Set (Fin n → ℝ)} {a : ℝ} (hS : IsOpen S) (hχS : ∀ x ∈ S, χ x = a) :
      Disjoint (tsupport (fderiv ℝ χ)) S := by
    refine Set.disjoint_left.2 fun x hx hxS => ?_
    have hsub : Function.support (fderiv ℝ χ) ⊆ Sᶜ := by
      intro y hy hyS
      have hye : χ =ᶠ[𝓝 y] fun _ => a := Filter.Eventually.mono (hS.mem_nhds hyS) (hχS ·)
      exact hy (hasFDerivAt_zero_of_eventually_const a hye).fderiv
    exact (closure_minimal hsub hS.isClosed_compl hx) hxS
  have hDQ : D ⊆ (Q : Set (Fin n → ℝ)) := by
    intro x hx
    refine ⟨?_, fun hxK => Set.disjoint_left.1 (hzero hW hχW) hx.2 (hKW hxK)⟩
    by_contra hxΩ
    exact Set.disjoint_left.1 (hzero hW' hχW') hx.2 (hbW' ⟨hx.1, by
      rwa [Ω.isOpen.interior_eq]⟩)
  obtain ⟨ν, Λ, hstruct⟩ := hb
  have hν := hstruct.2.1
  have hΛ : 0 ≤ Λ := zero_le_one.trans hstruct.2.2.2.1
  have hgr : ∀ᵐ x ∂μ, ∀ z, len (b x z) ≤ Λ * len z ^ (p - 1) := by
    filter_upwards [hstruct.2.2.2.2] with x hx z
    exact (hx z z z).1
  have hcoer := ((fieldlem Ω p hp hpn ν Λ b hstruct).1).mono fun _ hx => hx.2
  have hgrowth : SatisfiesGrowth Ω p hp hpn (ν / 2) Λ (half_pos hν)
      ((half_lt_self hν).trans_le (hstruct.2.2.1.trans hstruct.2.2.2.1)) b := by
    filter_upwards [hstruct.2.2.2.2] with x hx z z₁ z₂
    exact ⟨(hx z z₁ z₂).1.trans (by gcongr; exact le_add_of_nonneg_left zero_le_one),
      (mul_le_mul_of_nonneg_right (half_lt_self hν).le (Real.rpow_nonneg (len_nonneg _) _)).trans
        (hx z z₁ z₂).2⟩
  obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.1 hgs
  have hcp := (lem_compact Ω hΩb hΩc hΩL p hp hpn (ν / 2) Λ _ _ Problem.dirichlet b
    hstruct.1 hgrowth 0 (fun _ => 0) α hα U (fun j => (hU j).1) hαbd tendsto_const_nhds
    ⟨Cg, fun j => by rw [(hU j).2]; exact hCg _ (mem_range_self j)⟩).1.1
    1 le_rfl ((by linarith : 1 < p - 1).trans (sStar_spec n p hp hpn).1)
  let A := ⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal 1) μ +
    eLpNorm (⇑(U j).grad) (ENNReal.ofReal 1) μ
  have hA (j : ℕ) : (∫⁻ x, ENNReal.ofReal |(U j).value x| ∂μ) ≤ A := by
    simp only [← Real.norm_eq_abs, ofReal_norm]
    calc
      _ ≤ (∫⁻ x, ‖(U j).value x‖ₑ ∂μ) + eLpNorm (⇑(U j).grad) 1 μ := le_add_of_nonneg_right bot_le
      _ ≤ A := by
        rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (U j).value)]
        change _ ≤ ⨆ k, eLpNorm (⇑(U k).value) (ENNReal.ofReal 1) μ +
          eLpNorm (⇑(U k).grad) (ENNReal.ofReal 1) μ
        simpa only [ENNReal.ofReal_one] using le_iSup (fun k =>
          eLpNorm (⇑(U k).value) 1 μ + eLpNorm (⇑(U k).grad) 1 μ) j
  have hμQ := Measure.restrict_mono (μ := volume) hQΩ le_rfl
  have hstructQ : SatisfiesCenteredStructure Q p hp hpn ν Λ b :=
    ⟨⟨fun z => (hstruct.1.1 z).mono_measure hμQ, ae_mono hμQ hstruct.1.2⟩, hν,
      hstruct.2.2.1, hstruct.2.2.2.1, ae_mono hμQ hstruct.2.2.2.2⟩
  have hneg := (fieldlem Q p hp hpn ν Λ b hstructQ).2.1.1
  have hloc (j : ℕ) : MemSobolevLoc Q p Fact.out (⇑(U j).value)
      (fun x => WithLp.ofLp ((U j).grad x)) := by
    have h := memSobolevLoc_of_sobolevSpace Fact.out (U j)
    exact ⟨fun V hV hVQ => h.1 V hV (hVQ.trans hQΩ),
      fun V hV hVQ => h.2.1 V hV (hVQ.trans hQΩ), hasWeakGradient_mono h.2.2 hQΩ⟩
  have hsub (j : ℕ) : IsLocalWeakSolution Q p hp hpn b ⟨ν, Λ, hstructQ⟩ (⇑(U j).value) .lt := by
    refine ⟨_, hloc j, fun φ hφ hc hs _ => ?_⟩
    rw [local_zero_equation hQΩ hQK (hαK₀ j) (hU j).1 φ hφ hc hs]
  have hsubneg (j : ℕ) : IsLocalWeakSolution Q p hp hpn (conjugateField b)
      ⟨ν, Λ, hneg⟩ (fun x => -(U j).value x) .lt := by
    refine ⟨_, memSobolevLoc_neg (hloc j), fun φ hφ hc hs _ => ?_⟩
    simp only [conjugateField, neg_neg, dot_neg_left, integral_neg,
      local_zero_equation hQΩ hQK (hαK₀ j) (hU j).1 φ hφ hc hs, neg_zero, le_refl]
  obtain ⟨N, hN, hDN, hNQ, B, hB, hBN⟩ := compact_subsolution_bound hQΩ hstructQ hneg hD hDQ
    (fun j => ⇑(U j).value) hsub hsubneg A hcp hA
  choose G hG hGnorm using fun j => exists_lift_le_two hn Ω hΩb hΩL p hp' (gs j)
  let H := fun (x : Fin n → ℝ) (i : Fin n) => fderiv ℝ χ x (Pi.single i 1)
  have hHc : Continuous H :=
    continuous_pi fun i => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  let η := fun x => χ x ^ p
  let Hη := fun x => (p * χ x ^ (p - 1)) • H x
  have hη : ContDiff ℝ 1 η :=
    (hχ.of_le (by simp) : ContDiff ℝ 1 χ).rpow_const_of_le (by simpa using hp'.le)
  have hHη : Hη = fun x i => fderiv ℝ η x (Pi.single i 1) := by
    funext x i
    have hd := ((hχ.differentiable (by simp) x).hasFDerivAt).rpow_const (Or.inr hp'.le)
    rw [show fderiv ℝ η x = (p * χ x ^ (p - 1)) • fderiv ℝ χ x from hd.fderiv]
    rfl
  have hHηc : Continuous Hη := hHη.symm ▸
    (continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (Ω := Ω) (r := p) (η := η) (H := Hη)
    (bounded_continuous_memLp_top hΩb hη.continuous) (bounded_continuous_memLp_top hΩb hHηc)
    (hHη.symm ▸ c1_weakGradient hη)
  let w (j : ℕ) : ↥(zeroTraceSubspace Ω p) :=
    ⟨M (U j - G j), P5_map_mem M (fun v => (hM v).1) (by
      apply (Submodule.Quotient.mk_eq_zero _).1
      rw [Submodule.Quotient.mk_sub, (hU j).2, hG j, sub_self])⟩
  have hw (j : ℕ) : IsMulOf η Hη (U j - G j) (w j) := hM _
  have hw0 (j : ℕ) (L : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
      (hL : IsEnergyPairing Problem.dirichlet Ω hΩb hΩL p (α j) L) : L (w j) = 0 := by
    apply pairing_zero_on_neighborhood hK₀ hW hKW (hαK₀ j) hL hp'
    filter_upwards [(hw j).1] with x hx hxW
    simp [hx, η, hχW x hxW, Real.zero_rpow (by linarith : p ≠ 0)]
  refine ⟨⟨N, hN, hDN, hNQ, B, hBN⟩, fun j => ⟨G j, w j, hG j, hGnorm j, hw j, hw0 j⟩, ?_⟩
  obtain ⟨R, hR⟩ := hΩb.isCompact_closure.bddAbove_image
    (continuous_len.comp hHc).continuousOn
  have hR' : ∀ᵐ x ∂μ, len (H x) ≤ max R 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (hR ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)
  have huH (j : ℕ) : ∀ᵐ x ∂μ, |(U j).value x| * len (H x) ≤ B * max R 0 := by
    filter_upwards [hBN j, hR', ae_restrict_mem Ω.isOpen.measurableSet] with x hx hRx hxΩ
    by_cases hs : x ∈ tsupport (fderiv ℝ χ)
    · exact mul_le_mul (hx (hDN ⟨subset_closure hxΩ, hs⟩)) hRx (len_nonneg _) hB
    · have hzero : H x = 0 := by
        funext i
        simp [H, image_eq_zero_of_notMem_tsupport hs]
      rw [hzero, len_zero, mul_zero]
      exact mul_nonneg hB (le_max_right _ _)
  have hwtest (j : ℕ) :
      let f := fun x => dot (b x (WithLp.ofLp ((U j).grad x))) (WithLp.ofLp ((w j).val.grad x))
      Integrable f μ ∧ ∫ x, f x ∂μ = 0 := by
    obtain ⟨L, hL, hLt⟩ := (hU j).1
    obtain ⟨hi, he⟩ := hLt (w j)
    have hload : (0 : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (w j) = 0 := rfl
    exact ⟨hi, he.trans (by rw [hw0 j L hL, hload, add_zero])⟩
  exact energy_from_test hΩb hp' hχ.continuous hχ01 (le_max_right _ _) hB
    hR' hν hΛ hcoer hgr U G (fun j => (w j).val)
    (fun j => (hGnorm j).trans (mul_le_mul_of_nonneg_left (hCg _ (mem_range_self j)) zero_le_two))
    huH hw hwtest

end PLaplace.Paper.lem_bdry_E

end
