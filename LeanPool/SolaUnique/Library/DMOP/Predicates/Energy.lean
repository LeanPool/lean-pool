/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Capacity.Representative.Obstacle
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Capacity.Outer.ZeroTrace
public import LeanPool.SolaUnique.Library.Capacity.Outer.Null
public import LeanPool.SolaUnique.Library.Capacity.Outer.Union
public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Morrey
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityEnergy
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityRepresentatives
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-!
# The truncation energy bound and q.e. finiteness of tail solutions

Under the DMOP field hypotheses, a tail solution `(u, G, U)` (`IsTail`) for the capacitary
decomposition `μ = μd + μp - μm` satisfies `ν ∫_Ω |D T_k u|^p ≤ k |μ|(Ω)` for every `k > 0`, and
its extended-real representative `U` is finite quasi everywhere on `Ω`
`energy_and_qe_finite_of_isTail`.

* Energy bound (`DP3_energy`). Test the tail identity with `w = v`, the given class of `T_k u`,
  the constant partners `wp = k`, `wm = -k` (`memSobolev_const`), and a quasi continuous
  version `wt` of `v` on `Ω` (`exists_quasiContinuous_zeroTrace_extension`: the precise
  representative of the zero
  extension). The gradient of `v` is that of the class given by `TruncationRep`
  (`sobolev_grad_ae_eq`, uniqueness of weak gradients), `1_{|u| < k} G`, so coercivity bounds the
  left
  side from below by `ν ∫ |Dv|^p`. On the right `|wt| ≤ k` q.e. on `Ω` (`TruncationRep`,
  `DP3_abs_toReal_clamp_le`), hence `|μd|`-a.e. `ae_of_qe_of_diffuse`. The three terms are the
  signed integral against `μ` of one function bounded by `k` (`DP3_integral_le_variation`: `k` on
  a polar carrier of `μp`, `-k` on one of `μm`, `T_k wt` elsewhere), so their sum is at most
  `k |μ|(Ω)`.
* q.e. finiteness. For `c = ±k`, the class `v / c` of `TruncationRep` lies in `W^{1,p}_0(Ω)` and
  the precise representative of its zero extension is `≥ 1` q.e. on `{U = ±∞}`; the capacity bound
  for zero-trace superlevel sets gives
  `condenser Ω p {U = ±∞} ≤ k^{-p} ∫ |Dv|^p ≤ k^{1-p} |μ|(Ω) / ν → 0`
  (`condenser_le_of_quasiEverywhere_eq_const`,
  `isPolar_of_zeroTrace_levels`), and condenser-null sets are polar. The two polar sets are united
  by countable subadditivity (`isPolar_union`).

The proof uses `PLaplace.Capacity.exists_preciseRep`, for a quasi
continuous version of a `W^{1,p}_0(Ω)` class, without which the quantifiers over quasi continuous
versions in `IsTail` and `TruncationRep` give nothing; and `PLaplace.Capacity.wholeCap_iUnion_le`
(capacity subadditivity), to unite `{U = +∞}` and `{U = -∞}`, since every available test is odd in
`u`.
-/

public section

section DP3Helpers

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

/-- The real value of `T_k e = max (-k) (min k e)` for `e : EReal` lies in `[-k, k]`. -/
theorem DP3_abs_toReal_clamp_le {k : ℝ} (hk : 0 < k) (e : EReal) :
    |(max ((-k : ℝ) : EReal) (min (k : EReal) e)).toReal| ≤ k := by
  set m := max ((-k : ℝ) : EReal) (min (k : EReal) e) with hm
  have h1 : ((-k : ℝ) : EReal) ≤ m := le_max_left _ _
  have h2 : m ≤ (k : EReal) :=
    max_le (EReal.coe_le_coe_iff.2 (by linarith)) (min_le_left _ _)
  have htop : m ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top k) h2
  have hbot : m ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
  have h3 := EReal.toReal_le_toReal h1 (EReal.coe_ne_bot _) htop
  have h4 := EReal.toReal_le_toReal h2 hbot (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at h3 h4
  exact abs_le.2 ⟨h3, h4⟩

/-- The signed integral of `f` against `μd`, plus `k μp(X)` and `k μm(X)`, is at most
`k |μ|(X)`, when `μ = μd + μp - μm`, `|f| ≤ k` `|μd|`-a.e., and `μp`, `μm` are carried by disjoint
`|μd|`-null sets. -/
theorem DP3_integral_le_variation {X : Type*} [MeasurableSpace X] (μ μd : SignedMeasure X)
    (μp μm : Measure X) [IsFiniteMeasure μp] [IsFiniteMeasure μm]
    (hμ : μ = μd + μp.toSignedMeasure - μm.toSignedMeasure) {A B : Set X}
    (hAB : Disjoint A B) (hdAB : μd.variation (A ∪ B) = 0) (hpA : μp Aᶜ = 0) (hmB : μm Bᶜ = 0)
    {k : ℝ} (hk : 0 ≤ k) {f : X → ℝ} (hfi : μd.Integrable f)
    (hfb : ∀ᵐ x ∂μd.variation, |f x| ≤ k) :
    (∫ᵛ x, f x ∂<•μd) + (∫ _x, k ∂μp) - ∫ _x, -k ∂μm ≤ k * μ.variation.real Set.univ := by
  classical
  let c : X → ℝ := fun x => max (-k) (min (f x) k)
  let h : X → ℝ := fun x => if x ∈ A then k else if x ∈ B then -k else c x
  have hcb : ∀ x, |c x| ≤ k := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hb : ∀ x, ‖h x‖ ≤ k := by
    intro x
    rw [Real.norm_eq_abs]
    simp only [h]
    split_ifs
    · rw [abs_of_nonneg hk]
    · rw [abs_neg, abs_of_nonneg hk]
    · exact hcb x
  have hcf : c =ᵐ[μd.variation] f := hfb.mono fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    simp only [c]
    rw [min_eq_left h2, max_eq_right h1]
  have hhd : h =ᵐ[μd.variation] c := by
    have hn : ∀ᵐ x ∂μd.variation, x ∉ A ∪ B := measure_eq_zero_iff_ae_notMem.1 hdAB
    filter_upwards [hn] with x hx
    have hxA : x ∉ A := fun h' => hx (Or.inl h')
    have hxB : x ∉ B := fun h' => hx (Or.inr h')
    simp [h, hxA, hxB]
  have hhp : h =ᵐ[μp] fun _ => k := by
    have hn : ∀ᵐ x ∂μp, x ∉ Aᶜ := measure_eq_zero_iff_ae_notMem.1 hpA
    filter_upwards [hn] with x hx
    have hxA : x ∈ A := not_not.1 hx
    simp [h, hxA]
  have hhm : h =ᵐ[μm] fun _ => -k := by
    have hn : ∀ᵐ x ∂μm, x ∉ Bᶜ := measure_eq_zero_iff_ae_notMem.1 hmB
    filter_upwards [hn] with x hx
    have hxB : x ∈ B := not_not.1 hx
    have hxA : x ∉ A := fun h' => Set.disjoint_left.1 hAB h' hxB
    simp [h, hxA, hxB]
  have iμd : μd.Integrable h := (hfi.congr hcf.symm).congr hhd.symm
  have iμp : (μp.toSignedMeasure).Integrable h := by
    change Integrable h μp.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact (integrable_const k).congr hhp.symm
  have iμm : (μm.toSignedMeasure).Integrable h := by
    change Integrable h μm.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact (integrable_const (-k)).congr hhm.symm
  have hint : ∫ᵛ x, h x ∂<•μ = (∫ᵛ x, f x ∂<•μd) + (∫ _x, k ∂μp) - ∫ _x, -k ∂μm := by
    rw [hμ, VectorMeasure.integral_sub_vectorMeasure (iμd.add_vectorMeasure iμp) iμm,
      VectorMeasure.integral_add_vectorMeasure iμd iμp, VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_congr_ae (hhd.trans hcf),
      integral_congr_ae hhp, integral_congr_ae hhm]
  have : IsFiniteMeasure μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  rw [← hint]
  calc ∫ᵛ x, h x ∂<•μ ≤ ‖∫ᵛ x, h x ∂<•μ‖ := Real.le_norm_self _
    _ ≤ k * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ *
        μ.variation.real Set.univ :=
          VectorMeasure.norm_integral_le_of_norm_le_const (Eventually.of_forall hb)
    _ ≤ k * 1 * μ.variation.real Set.univ := by
          gcongr
    _ = k * μ.variation.real Set.univ := by rw [mul_one]

/-- The energy bound of a tail solution: `ν ∫_Ω |D T_k u|^p ≤ k |μ|(Ω)`. -/
theorem DP3_energy {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ)
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z)
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : IsTail hn Ω hΩ p hp a μd μp μm u G U)
    (k : ℝ) (hk : 0 < k) (v : SobolevSpace Ω p) (hv : v ∈ zeroTraceSubspace Ω p)
    (hval : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x))) :
    ν * ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp (v.grad x)) ^ p ≤
      k * μ.totalVariation.real Set.univ := by
  have hp0 : 0 < p := by linarith
  have hn0 : 0 < n := by omega
  obtain ⟨⟨-, -, -, -, hrep⟩, -, htail⟩ := hT
  obtain ⟨v', -, hv'val, hv'grad, hv'qe⟩ := hrep k hk
  -- the gradient of `v` is `1_{|u| < k} G`
  have hDv : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < k}.indicator G := by
    have hg := sobolev_grad_ae_eq (hval.trans hv'val.symm)
    filter_upwards [hg, hv'grad] with x h1 h2
    rw [h1]
    exact h2
  -- a quasi continuous version of `v` on `Ω`
  obtain ⟨-, wt, -, -, hwt, hwtae⟩ := exists_quasiContinuous_zeroTrace_extension hn0 hp Ω ⟨v, hv⟩
  have hwtae' : wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v'.value :=
    hwtae.trans (hval.trans hv'val.symm)
  have hqe := hv'qe wt hwt hwtae'
  -- the tail identity with `w = v`, `wp = k`, `wm = -k`
  have hr1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have htb : ∀ t : ℝ, |trunc k hk t| ≤ k := fun t =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hvtop : MemLp v.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) k (hval.mono fun x hx => by
      rw [hx, Real.norm_eq_abs]
      exact htb (u x))
  obtain ⟨hI1, hI2, -, -, heq⟩ := htail v hv hvtop k ((n : ℝ) + 1) (fun _ => k) (fun _ => -k) hk
    (by linarith) ⟨0, memSobolev_const Ω hΩ hr1 k⟩ ⟨0, memSobolev_const Ω hΩ hr1 (-k)⟩
    (memLp_top_const k) (memLp_top_const (-k)) continuousOn_const continuousOn_const
    (hval.mono fun x hx hux => by
      rw [hx]
      simp only [trunc]
      rw [min_eq_right hux.le, max_eq_right (by linarith)])
    (hval.mono fun x hx hux => by
      rw [hx]
      simp only [trunc]
      rw [min_eq_left (by linarith), max_eq_left hux.le])
    wt hwt hwtae
  -- the left side
  have hlen : Integrable (fun x => len (WithLp.ofLp (v.grad x)) ^ p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := (Lp.memLp v.grad).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h
    simpa only [← norm_ofLp_eq_len] using h
  have hleft : ν * ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp (v.grad x)) ^ p ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (WithLp.ofLp (v.grad x)) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hlen.const_mul ν) hI1 ?_
    filter_upwards [hcoer, hDv] with x hc hx
    rw [hx]
    by_cases hux : |u x| < k
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hux)]
      exact hc (G x)
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hux)]
      simp [len, dot, Real.zero_rpow hp0.ne']
  -- the right side
  obtain ⟨hμ, hdiff, hsing, ⟨Ep, hEpm, hEpP, hEpc⟩, ⟨Em, hEmm, hEmP, hEmc⟩⟩ := hd
  obtain ⟨S, hSm, hpS, hmS⟩ := hsing
  have hXm : MeasurableSet (Problem.dirichlet.carrier Ω) := Ω.isOpen.measurableSet
  have hdA : μd.variation ((Ep ∩ Sᶜ) ∪ (Em ∩ S)) = 0 := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact measure_union_null
      (hdiff _ (hEpm.inter hSm.compl) (isPolar_mono (Set.image_mono Set.inter_subset_left)
        hEpP))
      (hdiff _ (hEmm.inter hSm) (isPolar_mono (Set.image_mono Set.inter_subset_left) hEmP))
  have hpA : (μp : Measure ↥(Problem.dirichlet.carrier Ω)) (Ep ∩ Sᶜ)ᶜ = 0 := by
    rw [Set.compl_inter, compl_compl]
    exact measure_union_null hEpc hpS
  have hmB : (μm : Measure ↥(Problem.dirichlet.carrier Ω)) (Em ∩ S)ᶜ = 0 := by
    rw [Set.compl_inter]
    exact measure_union_null hEmc hmS
  have hAB : Disjoint (Ep ∩ Sᶜ) (Em ∩ S) :=
    Set.disjoint_left.2 fun x hx hx' => hx.2 hx'.2
  have hfb : ∀ᵐ x : ↥(Problem.dirichlet.carrier Ω) ∂μd.variation,
      |wt (x : Fin n → ℝ)| ≤ k := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    refine Capacity.ae_of_qe_of_diffuse hp (Problem.dirichlet.carrier Ω) hXm hdiff
      (P₀ := fun x : ↥(Problem.dirichlet.carrier Ω) => |wt (x : Fin n → ℝ)| ≤ k)
      (isPolar_mono ?_ hqe)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, fun h => hx ?_⟩
    change |wt (x : Fin n → ℝ)| ≤ k
    rw [h]
    exact DP3_abs_toReal_clamp_le hk _
  have hright := DP3_integral_le_variation μ μd (μp : Measure ↥(Problem.dirichlet.carrier Ω))
    (μm : Measure ↥(Problem.dirichlet.carrier Ω)) hμ hAB hdA hpA hmB hk.le hI2 hfb
  rw [SignedMeasure.totalVariation_eq_variation]
  calc ν * ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp (v.grad x)) ^ p
      ≤ ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (WithLp.ofLp (v.grad x)) := hleft
    _ = (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•μd) +
          (∫ _x, k ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          ∫ _x, -k ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) := heq
    _ ≤ k * μ.variation.real Set.univ := hright

end PLaplace.DMOP

end DP3Helpers

open MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction

namespace PLaplace.DMOP

/-- Under the DMOP field hypotheses (coercivity `ν > 0`), a tail solution for the capacitary
decomposition of `μ` has `ν ∫_Ω |D T_k u|^p ≤ k |μ|(Ω)` for every `k > 0`, and its extended-real
representative `U` is finite quasi everywhere on `Ω`. -/
theorem energy_and_qe_finite_of_isTail {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : IsTail hn Ω hΩ p hp a μd μp μm u G U) :
    (∀ (k : ℝ) (hk : 0 < k) (v : SobolevSpace Ω p), v ∈ zeroTraceSubspace Ω p →
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      ν * ∫ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp (v.grad x)) ^ p ≤
        k * μ.totalVariation.real Set.univ) ∧
      QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => U x ≠ ⊥ ∧ U x ≠ ⊤) := by
  have _ := hpn
  have _ := ha
  have _ := hΛ
  have _ := hk₀
  have hn0 : 0 < n := by omega
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z :=
    hfield.mono fun x hx z => (hx.2.1 z).1
  have hen := DP3_energy hn Ω hΩ p hp a ν hcoer μ μd μp μm hd hT
  refine ⟨hen, ?_⟩
  have hrep := hT.1.2.2.2.2
  -- `{U = ⊤}` and `{U = ⊥}` are polar
  have hlev : ∀ e : EReal, (e = ⊤ ∨ e = ⊥) →
      IsPolar p {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ U x = e} := by
    intro e he
    refine isPolar_of_zeroTrace_levels hn0 hp Ω hΩ (fun x hx => hx.1)
      (M := μ.totalVariation.real Set.univ) hν fun k hk => ?_
    obtain ⟨v, hv, hval, -, hqe⟩ := hrep k hk
    refine ⟨v, hv, hen k hk v hv hval, if e = ⊤ then k else -k, ?_, fun vt hvt hvtae => ?_⟩
    · split_ifs
      · exact abs_of_pos hk
      · rw [abs_neg, abs_of_pos hk]
    · refine isPolar_mono ?_ (hqe vt hvt hvtae)
      rintro x ⟨⟨hxΩ, hxe⟩, hx⟩
      refine ⟨hxΩ, fun h => hx ?_⟩
      change vt x = if e = ⊤ then k else -k
      rw [show vt x = _ from h, hxe]
      rcases he with rfl | rfl
      · rw [min_eq_left le_top, max_eq_right (EReal.coe_le_coe_iff.2 (by linarith)),
          EReal.toReal_coe]
        simp
      · rw [min_eq_right bot_le, max_eq_left bot_le, EReal.toReal_coe]
        simp
  refine isPolar_mono ?_ (isPolar_union hp (hlev ⊤ (Or.inl rfl)) (hlev ⊥ (Or.inr rfl)))
  rintro x ⟨hxΩ, hx⟩
  by_cases hbot : U x = ⊥
  · exact Or.inr ⟨hxΩ, hbot⟩
  · refine Or.inl ⟨hxΩ, ?_⟩
    by_contra htop
    exact hx ⟨hbot, htop⟩

end PLaplace.DMOP

end
