/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.PureEq.WithLoad
public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import LeanPool.SolaUnique.Library.Sobolev.Product.Global
import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ProductIdentity
import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure
import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities

/-! # Compact: Difference Test -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
variable {p : ℝ} [Fact (1 ≤ p)]

local notation "X" => (Fin n → ℝ)
local notation "W" => SobolevSpace Ω p
local notation "mΩ" => volume.restrict (Ω : Set X)
local notation "pr" => ENNReal.ofReal p
local notation "D[" η "]" => (fun x i => fderiv ℝ η x (Pi.single i 1))

private theorem test_cutoff_deriv_bound (η : X → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηsup : HasCompactSupport η ∨ η = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ η x‖ ≤ C ∧ len (D[η] x) ≤ C := by
  rcases hηsup with hηc | rfl
  · have hs : HasCompactSupport (fderiv ℝ η) := hηc.fderiv (𝕜 := ℝ)
    obtain ⟨C, hC⟩ := (hη.continuous_fderiv (by simp)).bounded_above_of_compact_support hs
    have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hC' (x : X) : ‖D[η] x‖ ≤ C := by
      apply (pi_norm_le_iff_of_nonneg hc).2
      intro i
      calc
        ‖(fderiv ℝ η x) (Pi.single i 1)‖ ≤ ‖fderiv ℝ η x‖ * ‖(Pi.single i 1 : X)‖ :=
          (fderiv ℝ η x).le_opNorm _
        _ ≤ C := by simpa only [Pi.norm_single, norm_one, mul_one] using hC x
    refine ⟨C + Real.sqrt n * C, by positivity, fun x => ⟨?_, ?_⟩⟩
    · exact (hC x).trans (le_add_of_nonneg_right (by positivity))
    · exact (len_le_sqrt_mul_norm _).trans
        ((mul_le_mul_of_nonneg_left (hC' x) (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_left hc))
  · refine ⟨0, le_rfl, fun x => ?_⟩
    have h : fderiv ℝ (fun _ : X => (1 : ℝ)) x = 0 := fderiv_const_apply _
    change ‖fderiv ℝ (fun _ : X => (1 : ℝ)) x‖ ≤ 0 ∧
      len (fun i => fderiv ℝ (fun _ : X => (1 : ℝ)) x (Pi.single i 1)) ≤ 0
    rw [h, show (fun i : Fin n => (0 : X →L[ℝ] ℝ) (Pi.single i 1)) = 0 from rfl, len_zero,
        norm_zero]
    exact ⟨le_rfl, le_rfl⟩

private theorem exists_localized_truncation_test (hb : Bornology.IsBounded (Ω : Set X))
    (P : Problem) (η : X → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hηDir : P = .dirichlet → HasCompactSupport η ∧ tsupport η ⊆ (Ω : Set X))
    (A : ℝ) (hA : 0 ≤ A) (hDA : ∀ x, ‖fderiv ℝ η x‖ ≤ A ∧ len (D[η] x) ≤ A)
    (w : W) (t : ℝ) (ht : 0 < t) :
    ∃ z : W, IsTruncationOf t ht w z ∧ ∃ v : ↥(P.testSubmodule Ω p),
      (∀ᵐ x ∂mΩ, ((v : W).value x) = η x * z.value x) ∧
      (∀ᵐ x ∂mΩ, WithLp.ofLp ((v : W).grad x) = η x • WithLp.ofLp (z.grad x) +
        z.value x • D[η] x) ∧
      (∀ᵐ x ∂mΩ, |(v : W).value x| ≤ t) ∧
      Integrable (fun x => η x * ‖z.grad x‖ ^ p) mΩ ∧
      ‖v‖ ≤ t * (((measureUnivNNReal mΩ) : ℝ) ^ (pr).toReal⁻¹ * (1 + A)) +
        (∫ x, η x * ‖z.grad x‖ ^ p ∂mΩ) ^ (1 / p) := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hp₁ : 1 ≤ p := Fact.out
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  obtain ⟨z, hz, _⟩ := exists_truncation t ht w
  have hz₀ : ∀ᵐ x ∂mΩ, ‖z.value x‖ ≤ t := by
    filter_upwards [hz.1] with x hx
    rw [hx, Real.norm_eq_abs]
    exact abs_trunc_le_height t ht _
  have hztop : MemLp (⇑z.value) ⊤ mΩ := MemLp.of_bound (Lp.aestronglyMeasurable _) t hz₀
  have hηtop : MemLp η ⊤ mΩ := MemLp.of_bound hη.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hη01 x).1]; exact (hη01 x).2)
  have hηW := memSobolev_of_bounded_smooth hb hp₁ hη
    (C := 1 + A) (fun x => by rw [abs_of_nonneg (hη01 x).1]; linarith [(hη01 x).2])
    (fun x => (hDA x).1.trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨v, hv, hvg⟩ := exists_sobolev_of_memSobolev hp₁
    (bounded_mul_jet hp₁ hηW (memSobolev_of_sobolevSpace z) hηtop hztop).1
  have hvV : v ∈ P.testSubmodule Ω p := by
    cases P with
    | dirichlet =>
      obtain ⟨hηc, hηs⟩ := hηDir rfl
      refine mem_zeroTraceSubspace_of_isCompact v hηc hηs ?_
      filter_upwards [hv] with x hx hn
      rw [hx, image_eq_zero_of_notMem_tsupport hn, zero_mul]
    | neumann => exact Submodule.mem_top
  have hv₀ : ∀ᵐ x ∂mΩ, |v.value x| ≤ t := by
    filter_upwards [hv, hz₀] with x hx hz'
    rw [hx, abs_mul, abs_of_nonneg (hη01 x).1, ← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hη01 x).2 (norm_nonneg _)).trans (by simpa only [one_mul]
        using hz')
  have hi : Integrable (fun x => η x * ‖z.grad x‖ ^ p) mΩ := by
    refine (integrable_norm_rpow z.grad).mono' (hη.continuous.aestronglyMeasurable.mul
      (((continuous_id.rpow_const (fun _ => Or.inr hp₀.le)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable z.grad).norm))) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hη01 x).1 (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (hη01 x).2
  refine ⟨z, hz, ⟨v, hvV⟩, hv, hvg, hv₀, hi, ?_⟩
  let μp := ((measureUnivNNReal mΩ) : ℝ) ^ (pr).toReal⁻¹
  let g (x : X) := η x • z.grad x
  let b (x : X) := z.value x • WithLp.toLp 2 (D[η] x)
  have hgm : MemLp g pr mΩ := hηtop.smul (Lp.memLp z.grad)
  have hDb : Continuous fun x => WithLp.toLp 2 (D[η] x) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hba : ∀ᵐ x ∂mΩ, ‖b x‖ ≤ t * A := by
    filter_upwards [hz₀] with x hx
    rw [norm_smul, norm_toLp_eq_len]
    exact mul_le_mul hx (hDA x).2 (len_nonneg _) ht.le
  have hbm : MemLp b pr mΩ := MemLp.of_bound
    ((Lp.aestronglyMeasurable z.value).smul hDb.aestronglyMeasurable) _ hba
  have heq : v.grad = hgm.toLp g + hbm.toLp b := by
    apply Lp.ext
    filter_upwards [hvg, Lp.coeFn_add (hgm.toLp g) (hbm.toLp b),
      hgm.coeFn_toLp, hbm.coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₂, Pi.add_apply, h₃, h₄]
    apply WithLp.ofLp_injective
    simpa only [g, b, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp] using h₁
  have hbn : ‖hbm.toLp b‖ ≤ μp * (t * A) := by
    apply Lp.norm_le_of_ae_bound (mul_nonneg ht.le hA)
    filter_upwards [hba, hbm.coeFn_toLp] with x hx he
    simpa only [he] using hx
  have hvn : ‖v.value‖ ≤ μp * t := by
    apply Lp.norm_le_of_ae_bound ht.le
    simpa only [Real.norm_eq_abs] using hv₀
  let I := ∫ x, η x * ‖z.grad x‖ ^ p ∂mΩ
  have hI : 0 ≤ I := integral_nonneg fun x => mul_nonneg (hη01 x).1
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hgn : ‖hgm.toLp g‖ ≤ I ^ (1 / p) := by
    have hge : ‖hgm.toLp g‖ ^ p ≤ I := by
      rw [← integral_Lp_norm_rpow]
      refine integral_mono_ae (integrable_norm_rpow _) hi ?_
      filter_upwards [hgm.coeFn_toLp] with x hx
      rw [hx, norm_smul, Real.norm_of_nonneg (hη01 x).1,
        Real.mul_rpow (hη01 x).1 (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one (hη01 x).1 (hη01 x).2 hp₁)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hge
      (one_div_nonneg.mpr hp₀.le)
    rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp₀.ne'] at h
    simpa only [one_div] using h
  change ‖v‖ ≤ _
  calc
    ‖v‖ ≤ ‖v.value‖ + ‖v.grad‖ := sobolev_norm_le_add v
    _ ≤ μp * t + (I ^ (1 / p) + μp * (t * A)) := by
      refine add_le_add hvn ?_
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add hgn hbn)
    _ = _ := by ring

private theorem bounded_energy_pairing {hp : 2 < p} {hpn : p < n}
    (hb : Bornology.IsBounded (Ω : Set X)) (hc : IsConnected (Ω : Set X))
    (hL : IsLipschitzDomain (Ω : Set X)) (P : Problem)
    (lam : SignedMeasure ↥(P.carrier Ω)) (hlam : IsEnergyMeasure P Ω hb p lam)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hPair : IsEnergyPairing P Ω hb hL p lam L)
    (v : ↥(P.testSubmodule Ω p)) {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ᵐ x ∂mΩ, |(v : W).value x| ≤ t) :
    |L v| ≤ t * (lam.totalVariation Set.univ).toReal := by
  have hvtop : MemLp (⇑(v : W).value) ⊤ mΩ := by
    let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
    exact MemLp.of_bound (Lp.aestronglyMeasurable _) t (by simpa only [Real.norm_eq_abs] using hv)
  have hLip := (lem_qc.closure_representative p hp hpn).1 Ω hb hc hL
  obtain ⟨f, hf, _⟩ := hLip.1 (v : W)
  have hband (x : X) : |f x| ≤ (eLpNorm (⇑(v : W).value) ⊤ mΩ).toReal → |f x| ≤ t := by
    intro hx
    refine hx.trans ?_
    have h := eLpNormEssSup_le_of_ae_bound (f := ⇑(v : W).value) (C := t)
      (by simpa only [Real.norm_eq_abs] using hv)
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal ht)
  have hqe : QuasiEverywhereOn p (closure (Ω : Set X)) (fun x => |f x| ≤ t) := by
    have h := ((lem_qc.identities p hp hpn).1 Ω hb hc hL (v : W) (v : W)
      f f hf hf).2.2.2.1 hvtop
    unfold QuasiEverywhereOn at h ⊢
    refine isPolar_mono ?_ h
    exact fun x hx => ⟨hx.1, fun h₂ => hx.2 (hband x h₂)⟩
  have hs : P.carrier Ω ⊆ closure (Ω : Set X) := by
    cases P with
    | dirichlet => exact subset_closure
    | neumann => exact Set.Subset.rfl
  have hSm : MeasurableSet (P.carrier Ω) := by
    cases P with
    | dirichlet => exact Ω.isOpen.measurableSet
    | neumann => exact isClosed_closure.measurableSet
  have hrep : IsQuasiRepOn p P Ω hb hL (v : W) f := by
    refine ⟨?_, hf.2.1, fun z g hzg hgf => ?_⟩
    · intro ε hε
      obtain ⟨O, hO, hcap, hcont⟩ := hf.1 ε hε
      exact ⟨O, hO, hcap, hcont.mono (Set.sdiff_subset_sdiff_left hs)⟩
    · have h := hf.2.2 z g hzg hgf
      unfold QuasiEverywhereOn at h ⊢
      refine isPolar_mono ?_ h
      exact fun _ hx => ⟨hs hx.1, hx.2⟩
  obtain ⟨hDiff, -, hAct⟩ := (energylem_measure Ω hb hc hL p hp hpn).1 P lam hlam
  obtain ⟨-, hAct⟩ := hAct L hPair v hvtop f hrep
  have ha := Capacity.ae_of_qe_of_diffuse (one_lt_two.trans hp) (P.carrier Ω) hSm hDiff
    (P₀ := fun x => |f (x : X)| ≤ t)
    (isPolar_mono (by rintro x ⟨y, hy, rfl⟩; exact ⟨hs y.property, hy⟩) hqe)
  rw [hAct, ← Real.norm_eq_abs]
  have hvEq := SignedMeasure.totalVariation_eq_variation lam
  have : IsFiniteMeasure lam.variation := hvEq ▸ (inferInstance : IsFiniteMeasure
      lam.totalVariation)
  have hNorm : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  have h := VectorMeasure.norm_integral_le_of_norm_le_const
    (μ := lam) (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip)
    (f := fun x : ↥(P.carrier Ω) => f (x : X)) (by rw [← hvEq]; simpa only [Real.norm_eq_abs]
        using ha)
  rw [← hvEq, Measure.real] at h
  calc
    _ ≤ t * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ *
        (lam.totalVariation Set.univ).toReal := h
    _ ≤ t * 1 * (lam.totalVariation Set.univ).toReal :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm ht) ENNReal.toReal_nonneg
    _ = _ := by rw [mul_one]

omit [Fact (1 ≤ p)] in
private theorem diff_flux_memLp (hb : Bornology.IsBounded (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {B : X → X → X} (hB : IsCaratheodory Ω B)
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B) (U : W) :
    MemLp (fun x => B x (WithLp.ofLp (U.grad x))) (ENNReal.ofReal (p / (p - 1))) mΩ := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hgrow : ∀ᵐ x ∂mΩ, ∀ z, len (B x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
    filter_upwards [hg] with x hx z
    exact (hx z 0 0).1
  have h := memLp_flux (one_lt_two.trans hp) hB.1 hB.2 (memLp_const (1 : ℝ)) hgrow
    (Lp.memLp U.grad)
  exact (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' h

private theorem diff_integrable_len (hb : Bornology.IsBounded (Ω : Set X))
    {F : X → X} {r : ℝ} (hr : 1 ≤ r) (hF : MemLp F (ENNReal.ofReal r) mΩ) :
    Integrable (fun x => len (F x)) mΩ := by
  let : IsFiniteMeasure mΩ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hF₁ := hF.integrable (ENNReal.one_le_ofReal.mpr hr)
  exact (hF₁.norm.const_mul (Real.sqrt n)).mono'
    (continuous_len.comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (len_nonneg _)]
      exact len_le_sqrt_mul_norm _)

private theorem diff_load_apply_le (P : Problem)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (v : ↥(P.testSubmodule Ω p)) :
    L v ≤ ‖L‖ * ‖v‖ :=
  (Real.le_norm_self _).trans (@ContinuousLinearMap.le_opNorm ℝ ℝ ↥(P.testSubmodule Ω p) ℝ _ _ _ _
    (Submodule.normedSpace _) _ _ _ L v)

private theorem diff_load_norm_nonneg (P : Problem)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) : 0 ≤ ‖L‖ :=
  @ContinuousLinearMap.opNorm_nonneg ℝ ℝ ↥(P.testSubmodule Ω p) ℝ _ _ _ _
    (Submodule.normedSpace _) _ _ L

private theorem difference_test_pair (hb : Bornology.IsBounded (Ω : Set X))
    (hc : IsConnected (Ω : Set X)) (hL : IsLipschitzDomain (Ω : Set X))
    {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {P : Problem} {B : X → X → X} (hB : IsCaratheodory Ω B)
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
    (U₁ U₂ : W) (lam₁ lam₂ : SignedMeasure ↥(P.carrier Ω))
    (hlam₁ : IsEnergyMeasure P Ω hb p lam₁) (hlam₂ : IsEnergyMeasure P Ω hb p lam₂)
    (L₁ L₂ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hU₁ : IsEnergySolutionFor P Ω hb hL p hp hpn ν Λ hν hνΛ B hB hg lam₁ hlam₁ L₁ U₁)
    (hU₂ : IsEnergySolutionFor P Ω hb hL p hp hpn ν Λ hν hνΛ B hB hg lam₂ hlam₂ L₂ U₂)
    (η : X → ℝ) (hη : ContDiff ℝ ∞ η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hηDir : P = .dirichlet → HasCompactSupport η ∧ tsupport η ⊆ (Ω : Set X))
    (A : ℝ) (hA : 0 ≤ A) (hDA : ∀ x, ‖fderiv ℝ η x‖ ≤ A ∧ len (D[η] x) ≤ A)
    (t : ℝ) (ht : 0 < t) :
    let G (x : X) := if |U₁.value x - U₂.value x| < t then
      WithLp.ofLp (U₁.grad x) - WithLp.ofLp (U₂.grad x) else 0
    let I := ∫ x, η x * len (G x) ^ p ∂mΩ
    let F (U : W) (x : X) := B x (WithLp.ofLp (U.grad x))
    Integrable (fun x => len (G x) ^ p) mΩ ∧ Integrable (fun x => η x * len (G x) ^ p) mΩ ∧
    ν * I ≤ t * ((lam₁.totalVariation Set.univ).toReal + (lam₂.totalVariation Set.univ).toReal) +
      ‖L₁ - L₂‖ * (t * (((measureUnivNNReal mΩ) : ℝ) ^ (pr).toReal⁻¹ * (1 + A)) +
        I ^ (1 / p)) +
      t * A * ((∫ x, len (F U₁ x) ∂mΩ) + ∫ x, len (F U₂ x) ∂mΩ) := by
  intro G I F
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hq : 1 ≤ p / (p - 1) := (one_le_div (sub_pos.mpr hp₁)).2 (by linarith)
  obtain ⟨z, hz, v, -, hvg, hvb, hI, hvn⟩ :=
    exists_localized_truncation_test hb P η hη hη01 hηDir A hA hDA (U₁ - U₂) t ht
  have hval : ⇑(U₁ - U₂).value =ᵐ[mΩ] fun x => U₁.value x - U₂.value x :=
    Lp.coeFn_sub _ _
  have hgrad : ⇑(U₁ - U₂).grad =ᵐ[mΩ] fun x => U₁.grad x - U₂.grad x :=
    Lp.coeFn_sub _ _
  have hzG : (fun x => WithLp.ofLp (z.grad x)) =ᵐ[mΩ] G := by
    filter_upwards [hz.2, hval, hgrad] with x h₁ h₂ h₃
    rw [h₁, h₂]
    dsimp only [G]
    split_ifs
    · rw [h₃, WithLp.ofLp_sub]
    · rfl
  have hzP : (fun x => ‖z.grad x‖ ^ p) =ᵐ[mΩ] fun x => len (G x) ^ p := by
    filter_upwards [hzG] with x hx
    rw [norm_ofLp_eq_len, hx]
  have hzi := (integrable_norm_rpow z.grad).congr hzP
  have hηz := hI.congr ((EventuallyEq.refl _ η).mul hzP)
  have heI : (∫ x, η x * ‖z.grad x‖ ^ p ∂mΩ) = I :=
    integral_congr_ae ((EventuallyEq.refl _ η).mul hzP)
  refine ⟨hzi, hηz, ?_⟩
  let f (x : X) := F U₁ x - F U₂ x
  have hf₁ := diff_flux_memLp hb hB hg U₁
  have hf₂ := diff_flux_memLp hb hB hg U₂
  have hf : MemLp f (ENNReal.ofReal (p / (p - 1))) mΩ := hf₁.sub hf₂
  have hi₁ := diff_integrable_len hb hq hf₁
  have hi₂ := diff_integrable_len hb hq hf₂
  let main (x : X) := η x * dot (f x) (WithLp.ofLp (z.grad x))
  let cross (x : X) := z.value x * dot (f x) (D[η] x)
  let bound (x : X) := t * A * (len (F U₁ x) + len (F U₂ x))
  have hmaini : Integrable main mΩ := by
    have hi := DMOP.DE1_integrable_dot hp₁ hf (memSobolev_of_sobolevSpace z).2.1
    refine hi.norm.mono' (hη.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with x
    change ‖η x * dot (f x) (WithLp.ofLp (z.grad x))‖ ≤ ‖dot (f x) (WithLp.ofLp (z.grad x))‖
    rw [norm_mul, Real.norm_of_nonneg (hη01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη01 x).2
  have hboundi : Integrable bound mΩ := (hi₁.add hi₂).const_mul _
  have hDmeas : AEStronglyMeasurable D[η] mΩ :=
    (continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable
  have hcrossm : AEStronglyMeasurable cross mΩ :=
    (Lp.aestronglyMeasurable z.value).mul
      (continuous_dot.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hDmeas))
  have hcrossle : ∀ᵐ x ∂mΩ, ‖cross x‖ ≤ bound x := by
    filter_upwards [hz.1] with x hx
    change ‖z.value x * dot (f x) (D[η] x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, hx]
    have hlen : len (f x) ≤ len (F U₁ x) + len (F U₂ x) := by
      rw [show f x = F U₁ x - F U₂ x from rfl, ← WithLp.ofLp_toLp 2 (F U₁ x - F U₂ x),
        ← norm_ofLp_eq_len, WithLp.toLp_sub]
      exact (norm_sub_le _ _).trans_eq (by simp only [norm_toLp_eq_len])
    have hd := (abs_dot_le (f x) (D[η] x)).trans
      (mul_le_mul hlen (hDA x).2 (len_nonneg _) (add_nonneg (len_nonneg _) (len_nonneg _)))
    calc
      _ ≤ t * ((len (F U₁ x) + len (F U₂ x)) * A) :=
        mul_le_mul (abs_trunc_le_height t ht _) hd (abs_nonneg _) ht.le
      _ = bound x := by dsimp only [bound]; ring
  have hcrossi : Integrable cross mΩ := hboundi.mono' hcrossm hcrossle
  have hcrossI : -(∫ x, cross x ∂mΩ) ≤ t * A *
      ((∫ x, len (F U₁ x) ∂mΩ) + ∫ x, len (F U₂ x) ∂mΩ) := by
    have hnon := integral_mono_ae hcrossi.neg hboundi (hcrossle.mono fun _ hx =>
      (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hx))
    change (∫ x, -cross x ∂mΩ) ≤ ∫ x, t * A * (len (F U₁ x) + len (F U₂ x)) ∂mΩ at hnon
    rw [integral_neg, integral_const_mul, integral_add hi₁ hi₂] at hnon
    exact hnon
  have hmainI : ν * I ≤ ∫ x, main x ∂mΩ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hηz.const_mul ν) hmaini ?_
    filter_upwards [hg, hzG] with x hmono hx
    change ν * (η x * len (G x) ^ p) ≤ η x * dot (f x) (WithLp.ofLp (z.grad x))
    rw [mul_left_comm, hx]
    apply mul_le_mul_of_nonneg_left _ (hη01 x).1
    dsimp only [G]
    split_ifs
    · exact (hmono 0 (WithLp.ofLp (U₁.grad x)) (WithLp.ofLp (U₂.grad x))).2
    · simp [len_zero, Real.zero_rpow (zero_lt_one.trans hp₁).ne', dot_zero]
  obtain ⟨M₁, hM₁, hEq₁⟩ := hU₁
  obtain ⟨M₂, hM₂, hEq₂⟩ := hU₂
  have hEq : (∫ x, main x ∂mΩ) + ∫ x, cross x ∂mΩ =
      M₁ v - M₂ v + (L₁ - L₂) v := by
    rw [← integral_add hmaini hcrossi]
    have he : (main + cross) =ᵐ[mΩ] (fun x =>
        dot (F U₁ x) (WithLp.ofLp ((v : W).grad x)) -
          dot (F U₂ x) (WithLp.ofLp ((v : W).grad x))) := by
      filter_upwards [hvg] with x hx
      rw [Pi.add_apply, ← dot_sub_left, hx, dot_add_smul]
    change (∫ x, (main + cross) x ∂mΩ) = _
    calc
      _ = ∫ x, dot (F U₁ x) (WithLp.ofLp ((v : W).grad x)) -
          dot (F U₂ x) (WithLp.ofLp ((v : W).grad x)) ∂mΩ := integral_congr_ae he
      _ = M₁ v + L₁ v - (M₂ v + L₂ v) :=
        (integral_sub (hEq₁ v).1 (hEq₂ v).1).trans (congrArg₂ (· - ·) (hEq₁ v).2 (hEq₂ v).2)
      _ = _ := by
        change M₁ v + L₁ v - (M₂ v + L₂ v) = M₁ v - M₂ v + (L₁ v - L₂ v)
        ring
  have hMle₁ := bounded_energy_pairing (hp := hp) (hpn := hpn) hb hc hL P lam₁ hlam₁ M₁ hM₁ v
      ht.le hvb
  have hMle₂ := bounded_energy_pairing (hp := hp) (hpn := hpn) hb hc hL P lam₂ hlam₂ M₂ hM₂ v
      ht.le hvb
  rw [heI] at hvn
  have hload := (diff_load_apply_le P (L₁ - L₂) v).trans
    (mul_le_mul_of_nonneg_left hvn (diff_load_norm_nonneg P _))
  have hMe₁ := le_abs_self (M₁ v)
  have hMe₂ := neg_le_abs (M₂ v)
  rw [mul_add]
  linarith only [hmainI, hEq, hcrossI, hMle₁, hMle₂, hload, hMe₁, hMe₂]

private theorem diff_chebyshev {p : ℝ} (hp : 0 < p) {μ : Measure X}
    (K : Set X) (hK : MeasurableSet K) (w : X → ℝ) (G : X → X) (t α : ℝ)
    (hα : 0 < α) (hi : Integrable (fun x => len (if |w x| < t then G x else 0) ^ p) μ)
    (D : ENNReal)
    (hD : (∫⁻ x in K, ENNReal.ofReal (len (if |w x| < t then G x else 0) ^ p) ∂μ) ≤ D) :
    μ (K ∩ {x | α < len (G x)}) ≤ μ {x | t ≤ |w x|} + ENNReal.ofReal (α ^ (-p)) * D := by
  let g (x : X) := ENNReal.ofReal (len (if |w x| < t then G x else 0) ^ p)
  let a := ENNReal.ofReal (α ^ p)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hα _)).ne'
  let A := {x : X | t ≤ |w x|}
  let E := {x : X | a ≤ g x}
  have hCover : K ∩ {x | α < len (G x)} ⊆ A ∪ (E ∩ K) := by
    rintro x ⟨hxK, hx⟩
    by_cases hw : |w x| < t
    · refine Or.inr ⟨?_, hxK⟩
      change ENNReal.ofReal (α ^ p) ≤ ENNReal.ofReal (len (if |w x| < t then G x else 0) ^ p)
      simpa only [hw, ite_true] using ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hα.le hx.le hp.le)
    · exact Or.inl (le_of_not_gt hw)
  have he : μ (E ∩ K) ≤ D / a := by
    rw [← Measure.restrict_apply' hK]
    exact (meas_ge_le_lintegral_div (hi.restrict.aemeasurable.ennreal_ofReal) ha
        ENNReal.ofReal_ne_top).trans
      (by gcongr)
  have heq : D / a = ENNReal.ofReal (α ^ (-p)) * D := by
    rw [div_eq_mul_inv, mul_comm, Real.rpow_neg hα.le, ENNReal.ofReal_inv_of_pos
        (Real.rpow_pos_of_pos hα _)]
  exact (measure_mono hCover).trans
    ((measure_union_le A (E ∩ K)).trans (add_le_add le_rfl (he.trans_eq heq)))

private theorem diff_integral_on_compact_le {μ : Measure X} (K : Set X) (hK : MeasurableSet K)
    {η f : X → ℝ} (hη : ∀ x, 0 ≤ η x) (hηK : ∀ x ∈ K, η x = 1) (hf : ∀ x, 0 ≤ f x)
    (hfi : Integrable f μ) (hi : Integrable (fun x => η x * f x) μ) :
    (∫⁻ x in K, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (∫ x, η x * f x ∂μ) := by
  classical
  rw [← ofReal_integral_eq_lintegral_ofReal hfi.restrict (ae_of_all _ hf), ← integral_indicator hK]
  refine ENNReal.ofReal_le_ofReal (integral_mono (hfi.indicator hK) hi fun x => ?_)
  rw [Set.indicator_apply]
  split_ifs with hx
  · rw [hηK x hx, one_mul]
  · exact mul_nonneg (hη x) (hf x)

private theorem diff_absorb {p ν Q Y S A M V t l I : ℝ} (hp : 0 < p) (hν : 0 < ν)
    (hV : 0 ≤ V) (ht : 0 < t)
    (hI : 0 ≤ I) (hl : 0 ≤ l) (hlMax : l ≤ 2 * S)
    (hY : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ ν / 2 * a ^ p + Y * b ^ Q)
    (hE : ν * I ≤ t * (2 * M) + l * (t * V + I ^ (1 / p)) + t * A * (2 * S)) :
    I ≤ (2 * (2 * M + 2 * S * V + A * (2 * S)) / ν) * t + (2 * Y / ν) * l ^ Q := by
  have h := hY (I ^ (1 / p)) l (Real.rpow_nonneg hI _) hl
  rw [one_div, Real.rpow_inv_rpow hI hp.ne', mul_comm (I ^ p⁻¹) l] at h
  have hprod := mul_le_mul_of_nonneg_right hlMax (mul_nonneg ht.le hV)
  have hhalf : ν / 2 * I ≤ (2 * M + 2 * S * V + A * (2 * S)) * t + Y * l ^ Q := by
    rw [one_div] at hE
    linarith only [hE, h, hprod]
  calc
    I ≤ ((2 * M + 2 * S * V + A * (2 * S)) * t + Y * l ^ Q) / (ν / 2) :=
      (le_div_iff₀ (half_pos hν)).2 (by simpa only [mul_comm I] using hhalf)
    _ = _ := by ring

private theorem difference_flux_L1_bound {μ : Measure X} (F : ℕ → X → X)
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

private theorem difference_uniform {μ : Measure X} {r q ν Y M S V A : ℝ}
    (hr : 0 < r) (hν : 0 < ν) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hV : 0 ≤ V) (hA : 0 ≤ A)
    (hY : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ ν / 2 * a ^ r + Y * b ^ q)
    (w : ℕ → ℕ → X → ℝ) (g : ℕ → ℕ → X → X) (d : ℕ → ℕ → ℝ)
    (hd₀ : ∀ j l, 0 ≤ d j l) (hd : ∀ j l, d j l ≤ 2 * S)
    (K : Set X) (hK : MeasurableSet K) (η : X → ℝ) (hη₀ : ∀ x, 0 ≤ η x)
    (hηK : ∀ x ∈ K, η x = 1) :
    let G (j l : ℕ) (t : ℝ) (x : X) := len (if |w j l x| < t then g j l x else 0) ^ r
    let I (j l : ℕ) (t : ℝ) := ∫ x, η x * G j l t x ∂μ
    (∀ (j l : ℕ) (t : ℝ), 0 < t →
      Integrable (G j l t) μ ∧ Integrable (fun x => η x * G j l t x) μ ∧
      ν * I j l t ≤ t * (2 * M) + d j l * (t * V + (I j l t) ^ (1 / r)) + t * A * (2 * S)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j l : ℕ) (t : ℝ), 0 < t →
      (∫⁻ x in K, ENNReal.ofReal (G j l t x) ∂μ) ≤
        ENNReal.ofReal (C * t + (2 * Y / ν) * d j l ^ q) ∧
      ∀ α : ℝ, 0 < α →
        μ (K ∩ {x | α < len (g j l x)}) ≤ μ {x | t ≤ |w j l x|} +
          ENNReal.ofReal (α ^ (-r)) * ENNReal.ofReal (C * t + (2 * Y / ν) * d j l ^ q) := by
  intro G I hPair
  let C := 2 * (2 * M + 2 * S * V + A * (2 * S)) / ν
  refine ⟨C, by positivity, fun j l t ht => ?_⟩
  obtain ⟨hi, hηi, hE⟩ := hPair j l t ht
  have hG₀ (x : X) : 0 ≤ G j l t x := Real.rpow_nonneg (len_nonneg _) _
  have hI₀ : 0 ≤ I j l t := integral_nonneg fun x => mul_nonneg (hη₀ x) (hG₀ x)
  have hI := diff_absorb hr hν hV ht hI₀ (hd₀ j l) (hd j l) hY hE
  have hb : (∫⁻ x in K, ENNReal.ofReal (G j l t x) ∂μ) ≤
      ENNReal.ofReal (C * t + (2 * Y / ν) * d j l ^ q) :=
    (diff_integral_on_compact_le K hK hη₀ hηK hG₀ hi hηi).trans (ENNReal.ofReal_le_ofReal hI)
  exact ⟨hb, fun α hα => diff_chebyshev hr K hK (w j l) (g j l) t α hα hi _ hb⟩

private theorem difference_load_bound (P : Problem)
    (L : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (L₀ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hL : Tendsto L atTop (𝓝 L₀)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j l : ℕ, ‖L j - L l‖ ≤ 2 * R := by
  let : NormedSpace ℝ ↥(P.testSubmodule Ω p) := Submodule.normedSpace _
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto L hL).exists_norm_le
  have h (j : ℕ) := hR _ (Set.mem_range_self j)
  exact ⟨R, (diff_load_norm_nonneg P (L 0)).trans (h 0), fun j l =>
    (norm_sub_le (L j) (L l)).trans (by rw [two_mul]; exact add_le_add (h j) (h l))⟩

private theorem difference_estimate_from_pairs {μ : Measure X} {r q ν Y A V : ℝ}
    (hr : 0 < r) (hν : 0 < ν) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hY : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ ν / 2 * a ^ r + Y * b ^ q)
    (K : Set X) (hK : MeasurableSet K) (η : X → ℝ) (hη₀ : ∀ x, 0 ≤ η x)
    (hηK : ∀ x ∈ K, η x = 1)
    (T : ℕ → ENNReal) (hT : (⨆ j, T j) < ⊤)
    (F : ℕ → X → X) (hF : (⨆ j, eLpNorm (fun x => len (F j x)) 1 μ) < ⊤)
    (d : ℕ → ℕ → ℝ) (hd₀ : ∀ j l, 0 ≤ d j l)
    (hDb : ∃ R : ℝ, 0 ≤ R ∧ ∀ j l, d j l ≤ 2 * R)
    (w : ℕ → ℕ → X → ℝ) (g : ℕ → ℕ → X → X) :
    let G (j l : ℕ) (t : ℝ) (x : X) := len (if |w j l x| < t then g j l x else 0) ^ r
    let I (j l : ℕ) (t : ℝ) := ∫ x, η x * G j l t x ∂μ
    (∀ (j l : ℕ) (t : ℝ), 0 < t →
      Integrable (G j l t) μ ∧ Integrable (fun x => η x * G j l t x) μ ∧
      ν * I j l t ≤ t * ((T j).toReal + (T l).toReal) +
        d j l * (t * V + (I j l t) ^ (1 / r)) +
        t * A * ((∫ x, len (F j x) ∂μ) + ∫ x, len (F l x) ∂μ)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j l : ℕ) (t : ℝ), 0 < t →
      (∫⁻ x in K, ENNReal.ofReal (G j l t x) ∂μ) ≤
        ENNReal.ofReal (C * t + (2 * Y / ν) * d j l ^ q) ∧
      ∀ α : ℝ, 0 < α →
        μ (K ∩ {x | α < len (g j l x)}) ≤ μ {x | t ≤ |w j l x|} +
          ENNReal.ofReal (α ^ (-r)) * ENNReal.ofReal (C * t + (2 * Y / ν) * d j l ^ q) := by
  intro G I hPair
  let M := (⨆ j, T j).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hMV (j : ℕ) : (T j).toReal ≤ M := ENNReal.toReal_mono hT.ne (le_iSup T j)
  obtain ⟨R, hR, hD⟩ := hDb
  obtain ⟨L, -, hLj⟩ := difference_flux_L1_bound F hF
  let S := max R L
  have hS : 0 ≤ S := hR.trans (le_max_left _ _)
  have hDS (j l : ℕ) : d j l ≤ 2 * S :=
    (hD j l).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  refine difference_uniform hr hν hM hS hV hA hY w g d hd₀ hDS K hK η hη₀ hηK
    (fun j l t ht => ?_)
  obtain ⟨hi, hηi, hE⟩ := hPair j l t ht
  refine ⟨hi, hηi, hE.trans (add_le_add (add_le_add ?_ le_rfl) ?_)⟩
  · rw [two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hMV j) (hMV l)) ht.le
  · rw [two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add ((hLj j).trans (le_max_right _ _))
      ((hLj l).trans (le_max_right _ _))) (mul_nonneg ht.le hA)

/-- `lem:compact#difference-test`: the localized difference test, its
bound after Young's inequality, and the resulting gradient level-set estimate. -/
theorem lem_compact.difference_test (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ c : ℝ, 0 ≤ c ∧
    ∀ {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
      (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
      (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
      (Λ : ℝ) (hνΛ : ν < Λ) (P : Problem)
      (B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
      (hB : IsCaratheodory Ω B) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ B)
      (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
      (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
      (lams : ℕ → SignedMeasure ↥(P.carrier Ω))
      (hlams : ∀ j, IsEnergyMeasure P Ω hΩb p (lams j))
      (U : ℕ → SobolevSpace Ω p),
      (∀ j, IsEnergySolutionFor P Ω hΩb hΩL p hp hpn ν Λ hν hνΛ B hB hgrowth (lams j)
        (hlams j) (ℒs j) (U j)) →
      (⨆ j, SignedMeasure.totalVariation (lams j) Set.univ) < ⊤ →
      Tendsto ℒs atTop (𝓝 ℒ) →
      (match P, lams, ℒs with
        | .dirichlet, _, _ =>
          ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M
        | .neumann, lams, ℒs =>
          (∀ j, IsNeumannBalanced Ω hΩb p (lams j) (ℒs j)) ∧
            ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0) →
      let μ := volume.restrict (Ω : Set (Fin n → ℝ))
      let F (j : ℕ) (x : Fin n → ℝ) := B x (WithLp.ofLp ((U j).grad x))
      let w (j l : ℕ) (x : Fin n → ℝ) := (U j).value x - (U l).value x
      let g (j l : ℕ) (x : Fin n → ℝ) := WithLp.ofLp ((U j).grad x) - WithLp.ofLp ((U l).grad x)
      let H (j l : ℕ) (t : ℝ) (x : Fin n → ℝ) := if |w j l x| < t then g j l x else 0
      (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        (⨆ j, eLpNorm (fun x => len (F j x)) (ENNReal.ofReal q) μ) < ⊤) →
      ∀ (K : Set (Fin n → ℝ)), IsCompact K →
        ∀ (η : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
        (∀ x ∈ K, η x = 1) →
        ((HasCompactSupport η ∧ tsupport η ⊆ (Ω : Set (Fin n → ℝ))) ∨
          (P = .neumann ∧ K = closure (Ω : Set (Fin n → ℝ)) ∧ η = 1)) →
        let I (j l : ℕ) (t : ℝ) := ∫ x, η x * len (H j l t x) ^ p ∂μ
        (∀ A : ℝ, 0 ≤ A → (∀ x, ‖fderiv ℝ η x‖ ≤ A ∧ len (D[η] x) ≤ A) →
          ∀ (j l : ℕ) (t : ℝ), 0 < t →
            Integrable (fun x => η x * len (H j l t x) ^ p) μ ∧
            ν * I j l t ≤ t * (SignedMeasure.totalVariation (lams j) Set.univ).toReal +
              t * (SignedMeasure.totalVariation (lams l) Set.univ).toReal +
              ‖ℒs j - ℒs l‖ * (t * (((measureUnivNNReal μ) : ℝ) ^ (ENNReal.ofReal p).toReal⁻¹ *
                  (1 + A)) +
                (I j l t) ^ (1 / p)) +
              t * A * ((∫ x, len (F j x) ∂μ) + ∫ x, len (F l x) ∂μ)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (j l : ℕ) (t : ℝ), 0 < t →
          (∫⁻ x in K, ENNReal.ofReal (len (H j l t x) ^ p) ∂μ) ≤
            ENNReal.ofReal (C * t + c * ‖ℒs j - ℒs l‖ ^ (p / (p - 1))) ∧
          ∀ α : ℝ, 0 < α →
            μ (K ∩ {x | α < len (g j l x)}) ≤
              μ {x | t ≤ |w j l x|} +
              ENNReal.ofReal (α ^ (-p)) * ENNReal.ofReal (C * t + c * ‖ℒs j - ℒs l‖ ^ (p / (p -
                  1))) := by
  have hp₁ : 1 < p := one_lt_two.trans hp
  have hp₀ : 0 < p := zero_lt_one.trans hp₁
  obtain ⟨Y, hY, hYoung⟩ :=
    young_mul_le_with_constant (Real.HolderConjugate.conjExponent hp₁) (half_pos hν)
  let c := 2 * Y / ν
  refine ⟨c, by positivity, ?_⟩
  intro n hpn Ω hΩb hΩc hΩL Λ hνΛ P B hB hgrowth ℒ ℒs lams hlams U hU hTV hℒ _ μ F w g H
    hFlux K hK η hη hη01 hηK hηsupp I
  have hηD (hP : P = .dirichlet) : HasCompactSupport η ∧ tsupport η ⊆ (Ω : Set (Fin n → ℝ)) := by
    rcases hηsupp with h | h
    · exact h
    · cases hP.symm.trans h.1
  have hηc : HasCompactSupport η ∨ η = 1 :=
    hηsupp.imp And.left (fun h => h.2.2)
  have hPair (A : ℝ) (hA : 0 ≤ A) (hDA : ∀ x, ‖fderiv ℝ η x‖ ≤ A ∧ len (D[η] x) ≤ A)
      (j l : ℕ) (t : ℝ) (ht : 0 < t) :=
    difference_test_pair hΩb hΩc hΩL hB hgrowth (U j) (U l) (lams j) (lams l) (hlams j) (hlams l)
      (ℒs j) (ℒs l) (hU j) (hU l) η hη hη01 hηD A hA hDA t ht
  constructor
  · intro A hA hDA j l t ht
    have h := hPair A hA hDA j l t ht
    refine ⟨h.2.1, ?_⟩
    rw [← mul_add]
    exact h.2.2
  have hCut := test_cutoff_deriv_bound η hη hηc
  let A := hCut.choose
  have hA := hCut.choose_spec.1
  have hDA := hCut.choose_spec.2
  have hq : (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hLfin : (⨆ j, eLpNorm (fun x => len (F j x)) 1 μ) < ⊤ := by
    simpa only [ENNReal.ofReal_one] using hFlux 1 le_rfl hq
  have hb : ∃ R : ℝ, 0 ≤ R ∧ ∀ j l : ℕ, ‖ℒs j - ℒs l‖ ≤ 2 * R :=
    difference_load_bound (Ω := Ω) (p := p) P ℒs ℒ hℒ
  let V := ((measureUnivNNReal μ : ℝ) ^ (ENNReal.ofReal p).toReal⁻¹) * (1 + A)
  exact difference_estimate_from_pairs hp₀ hν hA (by positivity : 0 ≤ V) hYoung
    K hK.measurableSet η (fun x => (hη01 x).1) hηK
    (fun j => (lams j).totalVariation Set.univ) hTV F hLfin (fun j l => ‖ℒs j - ℒs l‖)
    (fun j l => diff_load_norm_nonneg P (ℒs j - ℒs l)) hb w g (hPair A hA hDA)

end PLaplace.Paper

end
