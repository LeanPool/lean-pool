/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.THyp
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Measure.IsStrictlyConvergent
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.Step1
public import LeanPool.SolaUnique.Paper.Prelim.CapDec.Carriers
public import LeanPool.SolaUnique.Frozen.WellDefined.ExistsUniqueCapacitaryDecomposition
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics

/-! # No Excessp: Limit Closure -/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction CompactlySupported

namespace PLaplace.Paper.no_excessp

section Limits

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem recover {i : X → Y} (hi : MeasurableEmbedding i) (B : FiniteMeasure Y)
    {N : Set X} (h : (B : Measure Y) (i '' N)ᶜ = 0) :
    (B.comap i : Measure X) Nᶜ = 0 ∧ (B.comap i : Measure X) Set.univ =
      (B : Measure Y) Set.univ ∧ (B.comap i).map i = B := by
  have hr : ∀ᵐ y ∂(B : Measure Y), y ∈ Set.range i :=
    ae_iff.mpr (measure_mono_null (Set.compl_subset_compl.mpr (Set.image_subset_range _ _)) h)
  have he : ((B.comap i).map i : Measure Y) = (B : Measure Y) := by
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_comap, hi.map_comap,
      Measure.restrict_eq_self_of_ae_mem hr]
  refine ⟨?_, ?_, Subtype.ext he⟩
  · rw [FiniteMeasure.toMeasure_comap, hi.comap_apply]
    apply measure_mono_null _ h
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
    exact hx (hi.injective heq ▸ hz)
  · have H := congrArg (fun μ : Measure Y => μ Set.univ) he
    simpa only [FiniteMeasure.toMeasure_map, hi.map_apply, Set.preimage_univ] using H

private theorem subtraction_bound (d t : SignedMeasure X) (b c : FiniteMeasure X) :
    SignedMeasure.totalVariation (d + t + (b : Measure X).toSignedMeasure -
      (c : Measure X).toSignedMeasure) Set.univ ≤
    d.totalVariation Set.univ + t.totalVariation Set.univ +
      (b : Measure X) Set.univ + (c : Measure X) Set.univ := by
  simp only [SignedMeasure.totalVariation_eq_variation]
  apply le_trans (VectorMeasure.variation_sub_le _)
  rw [add_apply, Measure.variation_toSignedMeasure]
  apply add_le_add_left
  apply le_trans (VectorMeasure.variation_add_le _)
  rw [add_apply, Measure.variation_toSignedMeasure]
  apply add_le_add_left
  exact VectorMeasure.variation_add_le _

variable [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [LocallyCompactSpace X]

private theorem shifted_mass (m t : ℝ → SignedMeasure X) (μ d f : SignedMeasure X)
    (b c : ℝ → FiniteMeasure X) (B C : FiniteMeasure X)
    (hv : ∀ φ : C_c(X, ℝ), Tendsto (fun k => ∫ᵛ x, φ x ∂<•(m k)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)))
    (hs : ∀ k : ℝ, 0 < k → m k = t k + (b k : Measure X).toSignedMeasure -
      (c k : Measure X).toSignedMeasure)
    (ht : Tendsto (fun k => (t k - d).totalVariation Set.univ) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C))
    (he : (μ - f).totalVariation Set.univ = (d - f).totalVariation Set.univ +
      (B : Measure X) Set.univ + (C : Measure X) Set.univ)
    (ks : ℕ → ℝ) (hk : Tendsto ks atTop atTop) :
    (∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ᵛ x, φ x ∂<•(m (ks j) - f)) atTop
      (𝓝 (∫ᵛ x, φ x ∂<•(μ - f)))) ∧
    Tendsto (fun j => (m (ks j) - f).totalVariation Set.univ) atTop
      (𝓝 ((μ - f).totalVariation Set.univ)) := by
  have hφ (φ : C_c(X, ℝ)) : Tendsto (fun j => ∫ᵛ x, φ x ∂<•(m (ks j) - f)) atTop
      (𝓝 (∫ᵛ x, φ x ∂<•(μ - f))) := by
    have H := ((hv φ).comp hk).sub_const (∫ᵛ x, φ x ∂<•f)
    change Tendsto (fun j => ∫ᵛ x, Radon.R3_incl φ x ∂<•(m (ks j) - f)) atTop
      (𝓝 (∫ᵛ x, Radon.R3_incl φ x ∂<•(μ - f)))
    simp only [Radon.R4_vint_sub]
    exact H
  refine ⟨hφ, tendsto_of_le_liminf_of_limsup_le
    (Radon.tv_le_liminf (s := fun j => m (ks j) - f) (t := μ - f) hφ) ?_⟩
  have mass (a : ℝ → FiniteMeasure X) (A : FiniteMeasure X) (ha : Tendsto a atTop (𝓝 A)) :
      Tendsto (fun j => (a (ks j) : Measure X) Set.univ) atTop (𝓝 ((A : Measure X) Set.univ)) := by
    simpa only [Function.comp_def, FiniteMeasure.ennreal_mass] using
      (ENNReal.continuous_coe.tendsto _).comp (ha.comp hk).mass
  have hu := (((ht.comp hk).const_add ((d - f).totalVariation Set.univ)).add
    (mass b B hb)).add (mass c C hc)
  rw [add_zero, ← he] at hu
  refine le_trans (limsup_le_limsup ?_) hu.limsup_eq.le
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with j hj
  have H := subtraction_bound (d - f) (t (ks j) - d) (b (ks j)) (c (ks j))
  rw [hs _ hj, show t (ks j) + (b (ks j) : Measure X).toSignedMeasure -
      (c (ks j) : Measure X).toSignedMeasure - f =
    (d - f) + (t (ks j) - d) + (b (ks j) : Measure X).toSignedMeasure -
      (c (ks j) : Measure X).toSignedMeasure by abel]
  exact H

end Limits



private theorem shifted_strict {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (m t : ℝ → SignedMeasure ↥(P.carrier Ω)) (μ d : SignedMeasure ↥(P.carrier Ω))
    (b c : ℝ → FiniteMeasure ↥(P.carrier Ω)) (B C : FiniteMeasure ↥(P.carrier Ω))
    (hv : ∀ φ : C_c(↥(P.carrier Ω), ℝ),
      Tendsto (fun k => ∫ᵛ x, φ x ∂<•(m k)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)))
    (hs : ∀ k : ℝ, 0 < k → m k = t k + (b k : Measure ↥(P.carrier Ω)).toSignedMeasure -
      (c k : Measure ↥(P.carrier Ω)).toSignedMeasure)
    (ht : Tendsto (fun k => (t k - d).totalVariation Set.univ) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C))
    (hd : IsCapacitaryDecomposition p P Ω hΩb μ d B C)
    (f : SignedMeasure ↥(P.carrier Ω)) (hf : ∀ E : Set ↥(P.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → f.totalVariation E = 0)
    (ks : ℕ → ℝ) (hk : Tendsto ks atTop atTop) :
    IsStrictlyConvergent P Ω hΩb (fun j => m (ks j) - f) (μ - f) := by
  have := locallyCompactSpace_problemCarrier P Ω
  have hdf : IsCapacitaryDecomposition p P Ω hΩb (μ - f) (d - f) B C := by
    refine ⟨?_, ?_, hd.2.2⟩
    · rw [hd.1]
      abel
    · intro E hE hpol
      rw [SignedMeasure.totalVariation_eq_variation]
      refine le_antisymm ((VectorMeasure.variation_sub_le E).trans ?_) bot_le
      rw [add_apply, ← SignedMeasure.totalVariation_eq_variation,
        ← SignedMeasure.totalVariation_eq_variation, hd.2.1 E hE hpol, hf E hE hpol, zero_add]
  obtain ⟨hpos, hneg, -⟩ :=
    cap_dec.carriers P Ω hΩb hΩc hΩL p hp hpn (μ - f) (d - f) B C hdf
  have he : (μ - f).totalVariation Set.univ = (d - f).totalVariation Set.univ +
      (B : Measure ↥(P.carrier Ω)) Set.univ + (C : Measure ↥(P.carrier Ω)) Set.univ := by
    simp only [SignedMeasure.totalVariation, hpos, hneg, add_apply]
    ac_rfl
  obtain ⟨hφ, hm⟩ := shifted_mass m t μ d f b c B C hv hs ht hb hc he ks hk
  cases P with
  | dirichlet => exact ⟨hφ, hm⟩
  | neumann =>
    have : CompactSpace ↥(Problem.neumann.carrier Ω) :=
      isCompact_iff_compactSpace.mp hΩb.isCompact_closure
    exact ⟨fun φ => hφ ⟨φ, HasCompactSupport.of_compactSpace _⟩, hm⟩

private theorem density_diffuse {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (E : Set ↥D) (hE : MeasurableSet E) (hpol : IsPolar p (Subtype.val '' E)) :
    SignedMeasure.totalVariation ((volume.comap (Subtype.val : ↥D → (Fin n → ℝ))).withDensityᵥ
      (fun x => f x)) E = 0 := by
  let v := volume.comap (Subtype.val : ↥D → (Fin n → ℝ))
  have ha := (SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mp
    (v.withDensityᵥ_absolutelyContinuous (fun x => f x))
  rw [VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at ha
  apply ha
  refine le_antisymm ((Measure.comap_apply_le _ _ hE.nullMeasurableSet).trans ?_) bot_le
  exact (Capacity.volume_le_wholeCap (by linarith : 1 < p) _).trans_eq hpol

private theorem shifted_solution {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (m : SignedMeasure ↥(Problem.neumann.carrier Ω)) (w U : SobolevSpace Ω p)
    (z : ℝ) (h : U.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => w.value x - z)
    (hw : SatisfiesEnergyEquation .neumann Ω hΩb hΩL p a m 0 w) :
    IsEnergyNeumannSolution Ω hΩb hΩL p a m 0 U := by
  obtain ⟨Z, hZ, hdZ⟩ := exists_sobolev_of_memSobolev_fact
    (memSobolev_const Ω hΩb (r := p) Fact.out z)
  have he : (U + Z).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := by
    rw [sobolev_value_add]
    filter_upwards [Lp.coeFn_add U.value Z.value, hZ, h] with x hx hz hu
    rw [hx, Pi.add_apply, hz, hu, sub_add_cancel]
  have hg : U.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.grad := by
    have H := sobolev_grad_ae_eq he
    rw [sobolev_grad_add] at H
    filter_upwards [H, Lp.coeFn_add U.grad Z.grad, hdZ] with x hx ha hz
    have hzero : Z.grad x = 0 := WithLp.ofLp_injective _ hz
    rw [ha, Pi.add_apply, hzero, add_zero] at hx
    exact hx
  obtain ⟨L, hL, hsol⟩ := hw
  refine ⟨L, hL, fun φ => ?_⟩
  have H := hsol φ
  have hfg : (fun x => dot (a x (WithLp.ofLp (w.grad x)))
      (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => dot (a x (WithLp.ofLp (U.grad x)))
        (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) :=
    hg.mono fun _ hx => by simp only [hx]
  exact ⟨H.1.congr hfg, (integral_congr_ae hfg.symm).trans H.2⟩


private theorem integer_approximation {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ)
    (m : ℝ → SignedMeasure ↥(P.carrier Ω)) (μ : SignedMeasure ↥(P.carrier Ω))
    (hv : ∀ (k : ℝ) (hk : 0 < k), ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)))
    (he : ∀ (k : ℝ) (hk : 0 < k), IsEnergyMeasure P Ω hΩb p (m k) ∧
      (∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        w ∈ P.testSubmodule Ω p ∧ SatisfiesEnergyEquation P Ω hΩb hΩL p a (m k) 0 w) ∧
      (P = .neumann → m k Set.univ = 0))
    (hs : ∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
      IsStrictlyConvergent P Ω hΩb (fun i => m (ks i)) μ) :
    (match P, m, μ with
      | .dirichlet, m, μ =>
          ∀ U : ℕ → SobolevSpace Ω p,
            (∀ j : ℕ, (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              fun x => trunc ((j : ℝ) + 1) (by positivity) (u x)) →
            IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ 0 0
              (fun j => m ((j : ℝ) + 1)) (fun _ => 0) (fun _ => 0) U
      | .neumann, m, μ =>
          ∀ U : ℕ → SobolevSpace Ω p,
            (∀ j : ℕ, (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              fun x => trunc ((j : ℝ) + 1) (by positivity) (u x) -
                ⨍ y in (Ω : Set (Fin n → ℝ)), trunc ((j : ℝ) + 1) (by positivity) (u y)) →
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ 0
              (fun j => m ((j : ℝ) + 1)) (fun _ => 0) U) := by
  have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => (lt_add_one (j : ℝ)).le) tendsto_natCast_atTop_atTop
  cases P with
  | dirichlet =>
    intro U hU
    unfold IsStrictEnergyApproximationDirichlet
    refine ⟨?_, ?_, hs _ ht,
      tendsto_const_nhds, tendsto_const_nhds⟩
    · exact fun j => (he ((j : ℝ) + 1) (by positivity)).1
    intro j
    obtain ⟨hm, heq⟩ := (he ((j : ℝ) + 1) (by positivity)).2.1 (U j) (hU j)
    exact ⟨heq, (Submodule.Quotient.mk_eq_zero _).mpr hm⟩
  | neumann =>
    intro U hU
    unfold IsStrictEnergyApproximationNeumann
    have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
    refine ⟨?_, ?_, hs _ ht,
      tendsto_const_nhds, fun j => ?_, fun j => ?_⟩
    · exact fun j => (he ((j : ℝ) + 1) (by positivity)).1
    · intro j
      obtain ⟨w, hw⟩ := hv ((j : ℝ) + 1) (by positivity)
      refine shifted_solution Ω hΩb hΩL p a _ w _ (⨍ y in (Ω : Set (Fin n → ℝ)),
        trunc ((j : ℝ) + 1) (by positivity) (u y)) ?_ ((he ((j : ℝ) + 1) (by positivity)).2.1 w
            hw).2
      exact (hU j).trans (hw.symm.mono fun _ hx => by simp only [hx])
    · simp [IsNeumannBalanced, (he ((j : ℝ) + 1) (by positivity)).2.2 rfl]
    · rw [integral_congr_ae (hU j)]
      exact integral_sub_average _ _

private theorem component_limit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    (i : X → Y) (hi : MeasurableEmbedding i) (s : ℕ → FiniteMeasure X) (B : FiniteMeasure Y)
    (N : Set X) (hn : (B : Measure Y) (i '' N)ᶜ = 0)
    (hv : ∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ x, φ x ∂(s j : Measure X)) atTop
      (𝓝 (∫ x, φ x ∂(B.comap i : Measure X))))
    (hm : Tendsto (fun j => (s j : Measure X) Set.univ) atTop (𝓝 ((B : Measure Y) Set.univ))) :
    Tendsto s atTop (𝓝 (B.comap i)) := by
  apply Radon.narrow_of_vague_mass hv
  rw [← (recover hi B hn).2.1] at hm
  exact (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hm

private theorem pull_singular {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {i : X → Y} (hi : MeasurableEmbedding i) (B C : FiniteMeasure Y)
    (h : (B : Measure Y) ⟂ₘ (C : Measure Y)) :
    (B.comap i : Measure X) ⟂ₘ (C.comap i : Measure X) := by
  obtain ⟨S, hS, hB, hC⟩ := h
  refine ⟨i ⁻¹' S, hi.measurable hS, ?_, ?_⟩
  · rw [FiniteMeasure.toMeasure_comap, hi.comap_apply]
    exact measure_mono_null (Set.image_preimage_subset _ _) hB
  · rw [FiniteMeasure.toMeasure_comap, hi.comap_apply, ← Set.preimage_compl]
    exact measure_mono_null (Set.image_preimage_subset _ _) hC


private theorem sign_convergence {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    (s : ℝ → FiniteMeasure X) (B : FiniteMeasure X) (u : ℝ → SignedMeasure X)
    (ht : Tendsto s atTop (𝓝 B)) (h : ∀ k, 0 < k → (s k : Measure X).toSignedMeasure = u k)
    (φ : X →ᵇ ℝ) :
    Tendsto (fun k => ∫ᵛ x, φ x ∂<•(u k)) atTop (𝓝 (∫ x, φ x ∂(B : Measure X))) := by
  refine (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht φ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  rw [← h k hk, VectorMeasure.integral_toSignedMeasure]

/-- `no-excessp#limit-closure`. Given (ne-claim)
for each extracted pair, identify all limits and obtain strict convergence, including the
shift by any fixed density and the normalized integer energy approximations. -/
theorem limit_closure {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(P.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k))
    -- `ū̃`
    (ut : (Fin n → ℝ) → ℝ) (_hutm : Measurable ut)
    (_hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    -- `Dū` (lem:trunc, (ts1))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (_hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    -- `m_*` (lem:trunc, (ts2))
    (mstar : SignedMeasure ↥(P.carrier Ω))
    (_hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k})
    -- `μ`, the measure of (eq:T-mu)
    (μ : SignedMeasure ↥(P.carrier Ω))
    (_hμ : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ) :
    let i : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
      cases P
      exacts [subset_closure, Set.Subset.rfl]
    let b : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}), inferInstance⟩
    let c : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}), inferInstance⟩
    (∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
      ∀ B C : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (b (ks j)).map (Set.inclusion i)) atTop (𝓝 B) →
      Tendsto (fun j => (c (ks j)).map (Set.inclusion i)) atTop (𝓝 C) →
      (∃ N : Set ↥(P.carrier Ω), MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        (B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) (Set.inclusion i '' N)ᶜ = 0 ∧
        (C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) (Set.inclusion i '' N)ᶜ = 0) ∧
      (B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) ⟂ₘ
        (C : Measure ↥(closure (Ω : Set (Fin n → ℝ))))) →
    (∀ (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω)),
      IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm →
      ∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
      ∀ B C : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (b (ks j)).map (Set.inclusion i)) atTop (𝓝 B) →
      Tendsto (fun j => (c (ks j)).map (Set.inclusion i)) atTop (𝓝 C) →
      B = μp.map (Set.inclusion i) ∧ C = μm.map (Set.inclusion i)) ∧
    -- `μ_d = m_*`
    (∀ (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω)),
      IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm → μd = mstar) ∧
    -- `m_k → μ` strictly on `𝓜`
    (∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
      IsStrictlyConvergent P Ω hΩb (fun i => m (ks i)) μ) ∧
    -- `β_k^± → μ_c^±` narrowly on `𝓜`
    (∀ (μd : SignedMeasure ↥(P.carrier Ω)) (μp μm : FiniteMeasure ↥(P.carrier Ω)),
      IsCapacitaryDecomposition p P Ω hΩb μ μd μp μm →
      (∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
        Tendsto (fun k : ℝ => ∫ᵛ x, φ x ∂<•((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}))
          atTop (𝓝 (∫ y, φ y ∂(μp : Measure ↥(P.carrier Ω))))) ∧
      (∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
        Tendsto (fun k : ℝ => ∫ᵛ x, φ x ∂<•(-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}))
          atTop (𝓝 (∫ y, φ y ∂(μm : Measure ↥(P.carrier Ω)))))) ∧
    -- (eq:ne-f)
    (∀ f : (Fin n → ℝ) → ℝ, Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) →
      ∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
        IsStrictlyConvergent P Ω hΩb
          (fun i => m (ks i) -
            (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => f x))
          (μ - (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => f x))) ∧
    -- the strict energy approximation of `(μ, 0)` at the heights `k = j + 1`
    (match P, m, μ with
      | .dirichlet, m, μ =>
          ∀ U : ℕ → SobolevSpace Ω p,
            (∀ j : ℕ, (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              fun x => trunc ((j : ℝ) + 1) (by positivity) (u x)) →
            IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ 0 0
              (fun j => m ((j : ℝ) + 1)) (fun _ => 0) (fun _ => 0) U
      | .neumann, m, μ =>
          ∀ U : ℕ → SobolevSpace Ω p,
            (∀ j : ℕ, (U j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              fun x => trunc ((j : ℝ) + 1) (by positivity) (u x) -
                ⨍ y in (Ω : Set (Fin n → ℝ)), trunc ((j : ℝ) + 1) (by positivity) (u y)) →
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ 0
              (fun j => m ((j : ℝ) + 1)) (fun _ => 0) U) := by
  intro i b c hclaim
  have := locallyCompactSpace_problemCarrier P Ω
  have hi : MeasurableEmbedding (Set.inclusion i) := by
    have ho : IsOpenEmbedding (Set.inclusion i) := by
      apply IsOpenEmbedding.inclusion
      cases P with
      | dirichlet => exact Ω.isOpen.preimage continuous_subtype_val
      | neumann =>
        have he : (Subtype.val ⁻¹' Problem.neumann.carrier Ω :
            Set ↥(closure (Ω : Set (Fin n → ℝ)))) = Set.univ :=
          Set.eq_univ_of_forall fun x => x.property
        rw [he]
        exact isOpen_univ
    exact ho.measurableEmbedding
  have hstep := step1 P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0 u _hu
    M₀ _hT m _hm ut _hutm _hut G _hG mstar _hmstar μ _hμ
  obtain ⟨hd, hv, hsplit, ht, -⟩ :=
    hstep (fun j => (j : ℝ)) tendsto_natCast_atTop_atTop
  obtain ⟨⟨d, bp, bm⟩, hdec, huniq⟩ :=
    existsUnique_capacitaryDecomposition P Ω hΩb _hΩc hΩL p hp hpn μ
  have hun (d' : SignedMeasure ↥(P.carrier Ω)) (bp' bm' : FiniteMeasure ↥(P.carrier Ω))
      (h : IsCapacitaryDecomposition p P Ω hΩb μ d' bp' bm') :
      d' = d ∧ bp' = bp ∧ bm' = bm := by
    have he := huniq (d', bp', bm') h
    simpa only [Prod.mk.injEq] using he
  have hx (ks : ℕ → ℝ) (hk : Tendsto ks atTop atTop) :
      mstar = d ∧ ∃ σ : ℕ → ℕ,
        Tendsto (fun j => (b (ks (σ j)), c (ks (σ j)))) atTop (𝓝 (bp, bm)) := by
    obtain ⟨-, -, -, -, σ, B, C, hσ, hB, hC, hvB, hvC, hmB, hmC, heq, -⟩ := hstep ks hk
    obtain ⟨⟨N, hN, hpN, hBN, hCN⟩, hsing⟩ :=
      hclaim (ks ∘ σ) (hk.comp hσ.tendsto_atTop) B C hB hC
    obtain ⟨he, heB, heC⟩ := hun mstar (B.comap (Set.inclusion i)) (C.comap (Set.inclusion i))
      ⟨heq, hd, pull_singular hi B C hsing, ⟨N, hN, hpN, (recover hi B hBN).1⟩,
        ⟨N, hN, hpN, (recover hi C hCN).1⟩⟩
    refine ⟨he, σ, ?_⟩
    rw [← heB, ← heC]
    exact (component_limit _ hi (fun j => b (ks (σ j))) B N hBN hvB hmB).prodMk_nhds
      (component_limit _ hi (fun j => c (ks (σ j))) C N hCN hvC hmC)
  have he := (hx (fun j => (j : ℝ)) tendsto_natCast_atTop_atTop).1
  have hbc : Tendsto (fun k => (b k, c k)) atTop (𝓝 (bp, bm)) :=
    tendsto_of_subseq_tendsto fun ks hk => (hx ks hk).2
  have hb : Tendsto b atTop (𝓝 bp) := hbc.fst_nhds
  have hc : Tendsto c atTop (𝓝 bm) := hbc.snd_nhds
  have hdec' : IsCapacitaryDecomposition p P Ω hΩb μ mstar bp bm := he.symm ▸ hdec
  have shift := shifted_strict P Ω hΩb _hΩc hΩL p hp hpn m
    (fun k => mstar.restrict {x | |ut (x : Fin n → ℝ)| < k}) μ mstar b c bp bm hv
    (fun k hk => (hsplit k hk).2.2) ht hb hc hdec'
  have strict : ∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
      IsStrictlyConvergent P Ω hΩb (fun j => m (ks j)) μ := by
    intro ks hk
    have hzero : ∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
        (0 : SignedMeasure ↥(P.carrier Ω)).totalVariation E = 0 := by
      intro E _ _
      rw [SignedMeasure.totalVariation_zero]
      rfl
    simpa only [sub_zero] using shift 0 hzero ks hk
  refine ⟨?_, fun d' bp' bm' h => (hun d' bp' bm' h).1.trans he.symm, strict, ?_, ?_, ?_⟩
  · intro d' bp' bm' h ks hk B C hB hC
    obtain ⟨-, rfl, rfl⟩ := hun d' bp' bm' h
    exact ⟨tendsto_nhds_unique hB (FiniteMeasure.tendsto_map_of_tendsto_of_continuous
        (b ∘ ks) _ (hb.comp hk) (continuous_inclusion i)),
      tendsto_nhds_unique hC (FiniteMeasure.tendsto_map_of_tendsto_of_continuous
        (c ∘ ks) _ (hc.comp hk) (continuous_inclusion i))⟩
  · intro d' bp' bm' h
    obtain ⟨-, rfl, rfl⟩ := hun d' bp' bm' h
    exact ⟨sign_convergence b _ (fun k => (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)})
      hb (fun k hk => (hsplit k hk).1),
      sign_convergence c _ (fun k => -(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k})
      hc (fun k hk => (hsplit k hk).2.1)⟩
  · intro f _
    exact shift _ (density_diffuse hp _ f)
  · have H := integer_approximation P Ω hΩb hΩL p a u m μ
    refine (fun h => ?_) (H ?_ ?_ strict)
    · cases P <;> exact h
    · intro k hk
      obtain ⟨w, hw, -⟩ := _hT k hk
      exact ⟨w, hw⟩
    · intro k hk
      obtain ⟨-, hem, heq, hz, -⟩ :=
        (eq_T_eq P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0 u _hu
          M₀ _hT).2.1 m _hm k hk
      exact ⟨hem, heq, hz⟩

end PLaplace.Paper.no_excessp

end
