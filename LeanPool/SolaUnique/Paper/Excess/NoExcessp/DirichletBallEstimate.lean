/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.CenteredSplit
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.ExtendedField
public import LeanPool.SolaUnique.Paper.Excess.NoExcessp.Step1
import all LeanPool.SolaUnique.Paper.Excess.NoExcessp.Step1
public import LeanPool.SolaUnique.Paper.Excess.Sosilem
public import LeanPool.SolaUnique.Paper.Excess.Level
public import LeanPool.SolaUnique.Paper.Excess.Sinks
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.WeakGradient
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension

/-! # No Excessp: Dirichlet Ball Estimate -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff CompactlySupported

namespace PLaplace.Paper.no_excessp

variable {n : ℕ}

section Levels

-- Package the standing data to run exactly the same argument for the conjugate pair.
private structure TData (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (hν : 0 < ν) (hνΛ : ν < Λ) where
  hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))
  hΩc : IsConnected (Ω : Set (Fin n → ℝ))
  hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))
  a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)
  ha : IsCaratheodory Ω a
  hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a
  ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0
  u : (Fin n → ℝ) → ℝ
  hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ)))
  M₀ : ℝ
  hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)
  m : ℝ → SignedMeasure ↥(P.carrier Ω)
  hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k)
  ut : (Fin n → ℝ) → ℝ
  hutm : Measurable ut
  hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))
  G : (Fin n → ℝ) → (Fin n → ℝ)
  hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0
  mstar : SignedMeasure ↥(P.carrier Ω)
  hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k}

variable {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}

private def TData.Level (d : TData P Ω p hp hpn ν Λ hν hνΛ) (ℓ : ℕ)
    (ς : Measure ↥(P.carrier Ω)) : Prop :=
    ς Set.univ ≤ ENNReal.ofReal d.M₀ ∧
      (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) → ς E = 0) ∧
      ς {x | d.ut (x : Fin n → ℝ) < ℓ} = 0 ∧
      ∀ k : ℝ, (ℓ : ℝ) < k → ∀ Y : SobolevSpace Ω p,
        Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => max (min (d.u x) k - ℓ) 0) →
        ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x => dot (d.a x (WithLp.ofLp (Y.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (d.a x (WithLp.ofLp (Y.grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(d.mstar.restrict
                {x | (ℓ : ℝ) < d.ut (x : Fin n → ℝ) ∧ d.ut (x : Fin n → ℝ) < k})) +
              (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((d.m k).restrict {x | k ≤ d.ut (x : Fin n → ℝ)})) -
              ∫ x, φ (x : Fin n → ℝ) ∂ς

private theorem TData.conjugation (d : TData P Ω p hp hpn ν Λ hν hνΛ) :
    ∃ d' : TData P Ω p hp hpn ν Λ hν hνΛ, d'.a = conjugateField d.a ∧
      d'.u = (fun x => -d.u x) ∧ d'.ut = (fun x => -d.ut x) ∧ d'.M₀ = d.M₀ ∧
      d'.m = (fun k => -d.m k) ∧ d'.mstar = -d.mstar := by
  obtain ⟨-, _, -, -, -, -, -, t, -, -, ht, _, -, -, -, -, ⟨hu, hT⟩, hm, -, hs⟩ :=
    lem_trunc P Ω d.hΩb d.hΩc d.hΩL p hp hpn ν Λ hν hνΛ d.a d.ha d.hgrowth d.ha0
      d.u d.hu d.M₀ d.hT d.m d.hm
  have he := unique_middle t d.mstar _ (d.hutm.comp measurable_subtype_coe)
    (fun k hk => ((ht d.ut d.hutm d.hut).1 k hk).symm.trans (d.hmstar k hk))
  subst t
  obtain ⟨hut, hstar⟩ := hs d.ut d.hutm d.hut
  refine ⟨⟨d.hΩb, d.hΩc, d.hΩL, conjugateField d.a, ?_, ?_, ?_, fun x => -d.u x, hu, d.M₀, hT,
    fun k => -d.m k, hm, fun x => -d.ut x, d.hutm.neg, hut, fun x => -d.G x, ?_, -d.mstar,
    fun k hk => (hstar k hk).1⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨fun z => (d.ha.1 (-z)).neg, ?_⟩
    filter_upwards [d.ha.2] with x hx
    exact continuous_neg.comp (hx.comp continuous_neg)
  · have hs (u v : Fin n → ℝ) : -u - -v = -(u - v) := by abel
    have hd (u v : Fin n → ℝ) : dot u (-v) = -dot u v := by
      simp [dot, Finset.sum_neg_distrib]
    filter_upwards [d.hgrowth] with x hx z y w
    simpa only [conjugateField, hs, len_neg, dot_neg_left, hd] using hx (-z) (-y) (-w)
  · filter_upwards [d.ha0] with x hx
    simp [conjugateField, hx]
  · intro k hk w hw
    have hv : (-w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => trunc k hk (d.u x) := by
      change ⇑(-w.value) =ᵐ[_] _
      filter_upwards [Lp.coeFn_neg w.value, hw] with x hx hy
      rw [hx, Pi.neg_apply, hy]
      simp only [trunc]
      grind
    have hg := d.hG k hk (-w) hv
    change (fun x => WithLp.ofLp ((-w.grad) x)) =ᵐ[_] _ at hg
    filter_upwards [hg, Lp.coeFn_neg w.grad] with x hx hy
    simp only [hy, Pi.neg_apply, WithLp.ofLp_neg] at hx
    simp only [abs_neg]
    rw [neg_eq_iff_eq_neg] at hx
    by_cases h : |d.u x| < k <;> simpa only [h, ↓reduceIte, neg_zero] using hx

private noncomputable def TData.neg (d : TData P Ω p hp hpn ν Λ hν hνΛ) :
    TData P Ω p hp hpn ν Λ hν hνΛ :=
  let e := d.conjugation.choose
  let h : e.a = conjugateField d.a ∧ e.u = (fun x => -d.u x) ∧ e.ut = (fun x => -d.ut x) ∧
      e.M₀ = d.M₀ ∧ e.m = (fun k => -d.m k) ∧ e.mstar = -d.mstar := d.conjugation.choose_spec
  ⟨d.hΩb, d.hΩc, d.hΩL, conjugateField d.a, h.1 ▸ e.ha, h.1 ▸ e.hgrowth, h.1 ▸ e.ha0,
    fun x => -d.u x, h.2.1 ▸ e.hu, d.M₀,
    by simpa only [h.1, h.2.1, h.2.2.2.1] using e.hT,
    fun k => -d.m k, by simpa only [h.1, h.2.1, h.2.2.2.2.1] using e.hm,
    fun x => -d.ut x, d.hutm.neg, by simpa only [h.2.1, h.2.2.1] using e.hut,
    e.G, by simpa only [h.2.1] using e.hG, -d.mstar,
    by simpa only [h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] using e.hmstar⟩

private noncomputable def TData.beta (d : TData P Ω p hp hpn ν Λ hν hνΛ) (k : ℝ) :
    FiniteMeasure ↥(P.carrier Ω) :=
  ⟨SignedMeasure.totalVariation ((d.m k).restrict {x | k ≤ d.ut (x : Fin n → ℝ)}), inferInstance⟩

private theorem TData.beta_neg (d : TData P Ω p hp hpn ν Λ hν hνΛ) (k : ℝ) :
    d.neg.beta k =
      ⟨SignedMeasure.totalVariation (-(d.m k).restrict {x | d.ut (x : Fin n → ℝ) ≤ -k}),
        inferInstance⟩ := by
  change (⟨SignedMeasure.totalVariation ((-d.m k).restrict {x | k ≤ -d.ut (x : Fin n → ℝ)}),
    inferInstance⟩ : FiniteMeasure _) = _
  simp only [VectorMeasure.restrict_neg, le_neg]

private theorem TData.levels (d : TData P Ω p hp hpn ν Λ hν hνΛ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ ς, IsFiniteMeasure ς ∧ d.Level ℓ ς := by
  obtain ⟨ς, h, h', h'', hY⟩ := lem_level P Ω d.hΩb d.hΩc d.hΩL p hp hpn ν Λ hν hνΛ
    d.a d.ha d.hgrowth d.ha0 d.u d.hu d.M₀ d.hT d.m d.hm d.ut d.hutm d.hut d.G d.hG
    d.mstar d.hmstar ℓ hℓ
  exact ⟨ς, ⟨lt_of_le_of_lt h ENNReal.ofReal_lt_top⟩, h, h', h'',
    fun k hk Y hy => ((hY k hk).2 Y hy).2⟩

private noncomputable def TData.sink (d : TData P Ω p hp hpn ν Λ hν hνΛ) (ℓ : ℕ)
    (ς : Measure ↥(P.carrier Ω)) : Measure ↥(P.carrier Ω) :=
  d.mstar.toJordanDecomposition.negPart.restrict {x | (ℓ : ℝ) < d.ut (x : Fin n → ℝ)} + ς

private def NoCharge (p : ℝ) [Fact (1 ≤ p)] {S : Set (Fin n → ℝ)} (μ : Measure ↥S) : Prop :=
  ∀ E, MeasurableSet E → IsPolar p (Subtype.val '' E) → μ E = 0

private theorem TData.source_data (d : TData P Ω p hp hpn ν Λ hν hνΛ) (k : ℝ) (hk : 0 < k) :
    NoCharge p d.mstar.totalVariation ∧ NoCharge p (d.beta k : Measure ↥(P.carrier Ω)) ∧
    (d.beta k : Measure ↥(P.carrier Ω)).toSignedMeasure =
      (d.m k).restrict {x | k ≤ d.ut (x : Fin n → ℝ)} := by
  obtain ⟨-, _, -, -, -, -, -, t, -, ht, hts, -⟩ :=
    lem_trunc P Ω d.hΩb d.hΩc d.hΩL p hp hpn ν Λ hν hνΛ d.a d.ha d.hgrowth d.ha0
      d.u d.hu d.M₀ d.hT d.m d.hm
  obtain ⟨he, h⟩ := hts d.ut d.hutm d.hut
  have heq := unique_middle t d.mstar _ (d.hutm.comp measurable_subtype_coe)
    (fun j hj => (he j hj).symm.trans (d.hmstar j hj))
  subst t
  exact ⟨ht, fun E hE hp => ((h k hk).2.1 E hE hp).1,
    positive_tv _ (fun E hE => ((h k hk).1 E hE).1)⟩

private structure Sources (d : TData P Ω p hp hpn ν Λ hν hνΛ)
    (ℓ : ℕ) (k : ℝ) (ς : Measure ↥(P.carrier Ω)) where
  Y : ↥(P.testSubmodule Ω p)
  value : (Y : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
    fun x => max (min (d.u x) k - ℓ) 0
  grad : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
    ¬ (ℓ : ℝ) < d.u x → WithLp.ofLp ((Y : SobolevSpace Ω p).grad x) = 0
  pos : Measure ↥(P.carrier Ω)
  neg : Measure ↥(P.carrier Ω)
  posfin : IsFiniteMeasure pos
  negfin : IsFiniteMeasure neg
  posdiff : NoCharge p pos
  negdiff : NoCharge p neg
  source : (d.beta k : Measure ↥(P.carrier Ω)) ≤ pos
  sink : neg ≤ d.sink ℓ ς
  eqn : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => dot (d.a x (WithLp.ofLp ((Y : SobolevSpace Ω p).grad x)))
      (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    ∫ x in (Ω : Set (Fin n → ℝ)), dot (d.a x (WithLp.ofLp ((Y : SobolevSpace Ω p).grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      (∫ x, φ (x : Fin n → ℝ) ∂pos) - ∫ x, φ (x : Fin n → ℝ) ∂neg

private theorem smooth_int {S : Set (Fin n → ℝ)} (μ : Measure ↥S) [IsFiniteMeasure μ]
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x : ↥S => φ (x : Fin n → ℝ)) μ := by
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hc
  exact Integrable.of_bound (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable M
    (.of_forall fun x => hM x)

private theorem restricted_integral {S : Set (Fin n → ℝ)} (s : SignedMeasure ↥S)
    {A : Set ↥S} (hA : MeasurableSet A)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(s.restrict A)) =
      (∫ x, φ (x : Fin n → ℝ) ∂(s.toJordanDecomposition.posPart.restrict A)) -
      ∫ x, φ (x : Fin n → ℝ) ∂(s.toJordanDecomposition.negPart.restrict A) := by
  have hi (t : SignedMeasure ↥S) : t.Integrable (fun x => φ (x : Fin n → ℝ)) := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact smooth_int t.totalVariation hφ hc
  nth_rw 1 [← s.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.restrict_sub,
    VectorMeasure.restrict_toSignedMeasure hA, VectorMeasure.restrict_toSignedMeasure hA,
    VectorMeasure.integral_sub_vectorMeasure (hi _) (hi _),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

private theorem TData.sources (d : TData P Ω p hp hpn ν Λ hν hνΛ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ς : Measure ↥(P.carrier Ω)} [IsFiniteMeasure ς] (hς : d.Level ℓ ς)
    {k : ℝ} (hk : (ℓ : ℝ) < k) : Nonempty (Sources d ℓ k ς) := by
  obtain ⟨_, -, -, -, h⟩ := lem_level P Ω d.hΩb d.hΩc d.hΩL p hp hpn ν Λ hν hνΛ
    d.a d.ha d.hgrowth d.ha0 d.u d.hu d.M₀ d.hT d.m d.hm d.ut d.hutm d.hut d.G d.hG
    d.mstar d.hmstar ℓ hℓ
  obtain ⟨⟨Y, hy⟩, hY⟩ := h k hk
  let A := {x : ↥(P.carrier Ω) | (ℓ : ℝ) < d.ut (x : Fin n → ℝ) ∧ d.ut (x : Fin n → ℝ) < k}
  have hm := d.hutm.comp (measurable_subtype_coe (p := fun x => x ∈ P.carrier Ω))
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  obtain ⟨ht, hb, he⟩ := d.source_data k (lt_of_le_of_lt (by positivity) hk)
  let a := d.mstar.toJordanDecomposition.posPart.restrict A
  let b := d.mstar.toJordanDecomposition.negPart.restrict A
  have ha : a ≤ d.mstar.totalVariation := fun E => (Measure.restrict_le_self E).trans le_self_add
  have hc : b ≤ d.mstar.totalVariation := fun E => (Measure.restrict_le_self E).trans le_add_self
  refine ⟨⟨Y, hy, ?_, a + (d.beta k : Measure _), b + ς, inferInstance, inferInstance,
    ?_, ?_, (fun E => le_add_self), ?_, ?_⟩⟩
  · filter_upwards [(hY _ hy).1] with x hx hle
    rw [hx, ite_eq_right (not_and.mpr fun h => (hle h).elim)]
  · intro E hE hpol
    rw [add_apply, hb E hE hpol, add_zero]
    exact measure_mono_null (Set.Subset.refl E) (nonpos_iff_eq_zero.mp
      ((ha E).trans_eq (ht E hE hpol)))
  · intro E hE hpol
    rw [add_apply, hς.2.1 E hE hpol, add_zero]
    exact nonpos_iff_eq_zero.mp ((hc E).trans_eq (ht E hE hpol))
  · exact add_le_add (Measure.restrict_mono
      (show A ⊆ {x : ↥(P.carrier Ω) | (ℓ : ℝ) < d.ut (x : Fin n → ℝ)} from fun _ hx => hx.1)
        le_rfl) le_rfl
  · intro φ hφ hφc
    obtain ⟨hi, hI⟩ := hς.2.2.2 k hk _ hy φ hφ hφc
    refine ⟨hi, hI.trans ?_⟩
    rw [restricted_integral _ hA hφ hφc, ← he, VectorMeasure.integral_toSignedMeasure,
      integral_add_measure (smooth_int a hφ hφc) (smooth_int (d.beta k : Measure _) hφ hφc),
      integral_add_measure (smooth_int b hφ hφc) (smooth_int ς hφ hφc)]
    dsimp only [a, b, A]
    ring

end Levels

-- Restriction to balls and control of the bounded remainder in the conjugate norm.
private theorem jet_restrict {U V : TopologicalSpace.Opens (Fin n → ℝ)}
    (hVU : (V : Set (Fin n → ℝ)) ⊆ U) {p : ℝ} {hp : 1 ≤ p}
    {f : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolev U p hp f G) : MemSobolev V p hp f G :=
  ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    hasWeakGradient_restrict hVU h.2.2 EventuallyEq.rfl (.of_forall fun _ _ => rfl)⟩

private theorem centered_restrict {U V : TopologicalSpace.Opens (Fin n → ℝ)}
    (hVU : (V : Set (Fin n → ℝ)) ⊆ U) {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (h : SatisfiesCenteredStructure U p hp hpn ν Λ b) :
    SatisfiesCenteredStructure V p hp hpn ν Λ b :=
  ⟨⟨fun z => (h.1.1 z).mono_measure (Measure.restrict_mono hVU le_rfl),
    ae_restrict_of_ae_restrict_of_subset hVU h.1.2⟩, h.2.1, h.2.2.1, h.2.2.2.1,
    ae_restrict_of_ae_restrict_of_subset hVU h.2.2.2.2⟩

private theorem load_norm (B A : Set (Fin n → ℝ)) (hB : MeasurableSet B) (hfin : volume B ≠ ⊤)
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (C q : ℝ) (hC : 0 ≤ C) (hq : 0 < q)
    (h : ∀ᵐ x ∂volume.restrict B, len (F x) ≤ C ∧ (x ∉ A → F x = 0)) :
    (∫ x in B, len (F x) ^ q) ^ (1 / q) ≤ C * volume.real (A ∩ B) ^ (1 / q) := by
  let T := toMeasurable volume (A ∩ B)
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hfin
  have H : (∫ x in B, len (F x) ^ q) ≤ volume.real (A ∩ B) * C ^ q := by
    calc
      _ ≤ ∫ x in B, T.indicator (fun _ => C ^ q) x := by
        apply integral_mono_of_nonneg (.of_forall fun x => Real.rpow_nonneg (len_nonneg _) _)
          ((integrable_const _).indicator ht)
        filter_upwards [h, ae_restrict_mem hB] with x hx hxb
        by_cases hxt : x ∈ T
        · rw [Set.indicator_of_mem hxt]
          exact Real.rpow_le_rpow (len_nonneg _) hx.1 hq.le
        · have hxa : x ∉ A := fun ha => hxt (subset_toMeasurable volume (A ∩ B) ⟨ha, hxb⟩)
          rw [Set.indicator_of_notMem hxt, hx.2 hxa, len_zero, Real.zero_rpow hq.ne']
      _ ≤ _ := by
        rw [integral_indicator_const _ ht, smul_eq_mul, measureReal_def, Measure.restrict_apply ht]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hC _)
        have htf : volume T = volume (A ∩ B) := measure_toMeasurable _
        exact ENNReal.toReal_mono (ne_of_lt ((measure_mono Set.inter_subset_right).trans_lt
          (lt_top_iff_ne_top.mpr hfin))) ((measure_mono Set.inter_subset_left).trans_eq htf)
  refine (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (len_nonneg _) _)
    H (by positivity : 0 ≤ 1 / q)).trans_eq ?_
  rw [Real.mul_rpow measureReal_nonneg (Real.rpow_nonneg hC _), ← Real.rpow_mul hC,
    one_div, mul_inv_cancel₀ hq.ne', Real.rpow_one, mul_comm]

private theorem grad_supported {φ : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    (hs : tsupport φ ⊆ S) {x : Fin n → ℝ} (hx : x ∉ S) :
    (fun i => fderiv ℝ φ x (Pi.single i 1)) = (0 : Fin n → ℝ) := by
  funext i
  exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (Pi.single i 1))
    (fun h => hx (hs (tsupport_fderiv_apply_subset ℝ _ h)))

private theorem load_pairing (B : Set (Fin n → ℝ)) (hB : volume B ≠ ⊤)
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (C : ℝ)
    (hm : AEStronglyMeasurable F (volume.restrict B))
    (h : ∀ᵐ x ∂volume.restrict B, len (F x) ≤ C)
    (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict B) := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB
  obtain ⟨M, hM⟩ := (continuous_smoothGradient hφ).bounded_above_of_compact_support
    (hasCompactSupport_smoothGradient hc)
  have hD : Continuous (fun x i => fderiv ℝ φ x (Pi.single i 1)) :=
    continuous_pi fun _ => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  refine Integrable.of_bound (continuous_dot.comp_aestronglyMeasurable
    (hm.prodMk hD.aestronglyMeasurable)) (C * M) ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_dot_le _ _).trans (mul_le_mul hx
    (by rw [← ofLp_smoothGradient, ← norm_ofLp_eq_len]; exact hM x)
    (len_nonneg _) ((len_nonneg _).trans hx))

private theorem comap_test {B : Set (Fin n → ℝ)} (hB : MeasurableSet B)
    (μ : Measure (Fin n → ℝ)) {φ : (Fin n → ℝ) → ℝ} (hs : tsupport φ ⊆ B) :
    (∫ x, φ (x : Fin n → ℝ) ∂(μ.comap (Subtype.val : ↥B → (Fin n → ℝ)))) = ∫ x, φ x ∂μ := by
  rw [integral_subtype_comap hB, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))]

private theorem comap_ball {B D : Set (Fin n → ℝ)} (hB : MeasurableSet B)
    (μ : Measure (Fin n → ℝ)) (hd : D ⊆ B) :
    (μ.comap (Subtype.val : ↥B → (Fin n → ℝ))).real {x | (x : Fin n → ℝ) ∈ D} = μ.real D := by
  rw [measureReal_def, (MeasurableEmbedding.subtype_coe hB).comap_apply]
  have he : Subtype.val '' {x : ↥B | (x : Fin n → ℝ) ∈ D} = D :=
    Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx) fun x hx => ⟨⟨x, hd hx⟩, hx, rfl⟩
  rw [he]
  rfl

private def diffuse (p : ℝ) [Fact (1 ≤ p)] (μ : Measure (Fin n → ℝ)) : Prop :=
  ∀ E, MeasurableSet E → IsPolar p E → μ E = 0

/-- Data for applying the source and sink estimate, in ambient coordinates. -/
private structure BallInput (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν Λ D : ℝ)
    (A : Set (Fin n → ℝ)) (β s : Measure (Fin n → ℝ)) where
  Y : (Fin n → ℝ) → ℝ
  G : (Fin n → ℝ) → (Fin n → ℝ)
  F : (Fin n → ℝ) → (Fin n → ℝ)
  b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)
  pos : Measure (Fin n → ℝ)
  neg : Measure (Fin n → ℝ)
  posfin : IsFiniteMeasure pos
  negfin : IsFiniteMeasure neg
  posdiff : diffuse p pos
  negdiff : diffuse p neg
  source : β ≤ pos
  sink : neg ≤ s
  jet : MemSobolev Q p Fact.out Y G
  sign : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), 0 ≤ Y x ∧ (x ∉ A → Y x = 0)
  field : SatisfiesCenteredStructure Q p hp hpn ν Λ b
  meas : AEStronglyMeasurable F (volume.restrict (Q : Set (Fin n → ℝ)))
  bound : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), len (F x) ≤ D ∧ (x ∉ A → F x = 0)
  eqn : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ (Q : Set (Fin n → ℝ)) →
    Integrable (fun x => dot (b x (G x) + F x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) ∧
    ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (G x) + F x) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      (∫ x, φ x ∂pos) - ∫ x, φ x ∂neg

private theorem local_eqn {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n} {ν Λ D : ℝ}
    {A : Set (Fin n → ℝ)} {β s : Measure (Fin n → ℝ)}
    (d : BallInput Q p hp hpn ν Λ D A β s) {B : TopologicalSpace.Opens (Fin n → ℝ)}
    (hB : (B : Set (Fin n → ℝ)) ⊆ Q) (hfin : volume (B : Set (Fin n → ℝ)) ≠ ⊤)
    (Z : SobolevSpace B p)
    (hZ : (fun x => WithLp.ofLp (Z.grad x)) =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] d.G)
    (φ : (Fin n → ℝ) → ℝ) (hφ : Problem.dirichlet.IsSmoothTest B φ) :
    ∫ x in (B : Set (Fin n → ℝ)), dot (d.b x (WithLp.ofLp (Z.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      (∫ x, φ (x : Fin n → ℝ) ∂(d.pos.comap (Subtype.val : ↥B → (Fin n → ℝ)))) -
      (∫ x, φ (x : Fin n → ℝ) ∂(d.neg.comap (Subtype.val : ↥B → (Fin n → ℝ)))) -
      ∫ x in (B : Set (Fin n → ℝ)), dot (d.F x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  obtain ⟨hφ, hc, hs⟩ := hφ
  obtain ⟨hi, he⟩ := d.eqn φ hφ hc (hs.trans hB)
  have he' : ∫ x in (B : Set (Fin n → ℝ)), dot (d.b x (d.G x) + d.F x)
      (fun i => fderiv ℝ φ x (Pi.single i 1)) = (∫ x, φ x ∂d.pos) - ∫ x, φ x ∂d.neg := by
    rw [← he, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hx => by rw [grad_supported hs hx, dot_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun _ hx => by rw [grad_supported (hs.trans hB) hx, dot_zero])]
  have hf := load_pairing _ hfin d.F D (d.meas.mono_measure (Measure.restrict_mono hB le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hB (d.bound.mono fun _ hx => hx.1)) φ hφ hc
  erw [comap_test B.isOpen.measurableSet _ hs, comap_test B.isOpen.measurableSet _ hs,
    ← he', ← integral_sub (hi.mono_measure (Measure.restrict_mono hB le_rfl)) hf]
  apply integral_congr_ae
  filter_upwards [hZ] with x hx
  rw [hx, ← dot_sub_left, add_sub_cancel_right]

private theorem zero_volume {B : Set (Fin n → ℝ)} {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hsub : (euclidBall x (r / 16) : Set (Fin n → ℝ)) ⊆ B)
    {A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (h : ∀ᵐ y ∂volume.restrict B, y ∉ A → f y = 0)
    (t : ℝ) (ht : t ≤ volume.real ((euclidBall x (r / 16) : Set (Fin n → ℝ)) \ A)) :
    ENNReal.ofReal t ≤ volume ({y | f y = 0} ∩ (euclidBall x (r / 16) : Set (Fin n → ℝ))) := by
  refine (ENNReal.ofReal_le_of_le_toReal ht).trans (measure_mono_ae ?_)
  have _ := hr
  have H := ae_restrict_of_ae_restrict_of_subset hsub h
  filter_upwards [(ae_restrict_iff' (euclidBall x (r / 16)).isOpen.measurableSet).mp H] with y
      hy hmem
  exact ⟨hy hmem.1 hmem.2, hmem.1⟩

private def BallBound (n : ℕ) (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ D cstar C : ℝ) : Prop :=
  ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (A : Set (Fin n → ℝ))
    (β s : Measure (Fin n → ℝ)), IsFiniteMeasure s →
    BallInput Q p hp hpn ν Λ D A β s →
    ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
      (euclidBall x r : Set (Fin n → ℝ)) ⊆ Q →
      cstar * r ^ n ≤ volume.real ((euclidBall x (r / 16) : Set (Fin n → ℝ)) \ A) →
      β.real (euclidBall x (r / 16) : Set (Fin n → ℝ)) ≤
        C * (s.real (euclidBall x r : Set (Fin n → ℝ)) + r ^ (((n : ℝ) - p) / p) *
          volume.real (A ∩ (euclidBall x r : Set (Fin n → ℝ))) ^ (1 / conjExponent n p hp hpn))

private theorem exists_ball_bound (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ D cstar : ℝ) (hD : 1 ≤ D) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ BallBound n p hp hpn ν Λ D cstar C := by
  obtain ⟨c, h⟩ := sosilem p hp hpn ν Λ cstar hcstar
  have hD0 := zero_lt_one.trans_le hD
  have hcc : 0 < max c 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max c 1 * D, mul_pos hcc hD0, ?_⟩
  intro Q A β s hs d x r hr hB hd
  let B := euclidBall x r
  let U := euclidBall x (r / 16)
  have hu : (U : Set (Fin n → ℝ)) ⊆ B := euclidBall_mono x (by linarith)
  have hm := B.isOpen.measurableSet
  have hf := volume_euclidBall_ne_top x r
  have : IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.mpr hf
  have := d.posfin
  have := d.negfin
  obtain ⟨Z, hz, hg⟩ := exists_sobolev_of_memSobolev_fact (jet_restrict hB d.jet)
  have hz' : ∀ᵐ y ∂volume.restrict (B : Set (Fin n → ℝ)),
      0 ≤ Z.value y ∧ (y ∉ A → Z.value y = 0) := by
    filter_upwards [hz, ae_restrict_of_ae_restrict_of_subset hB d.sign] with y hy hsign
    rwa [hy]
  have hb := ae_restrict_of_ae_restrict_of_subset hB d.bound
  have hF : MemLp d.F (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    MemLp.of_bound (d.meas.mono_measure (Measure.restrict_mono hB le_rfl)) D
      (hb.mono fun _ hy => (norm_le_len _).trans hy.1)
  have hpol (μ : Measure (Fin n → ℝ)) (hμ : diffuse p μ) (E : Set ↥B)
      (hE : MeasurableSet E) (he : IsPolar p (Subtype.val '' E)) :
      μ.comap (Subtype.val : ↥B → (Fin n → ℝ)) E = 0 := by
    erw [(MeasurableEmbedding.subtype_coe hm).comap_apply]
    exact hμ _ ((MeasurableEmbedding.subtype_coe hm).measurableSet_image' hE) he
  have H := h x r hr d.b (centered_restrict hB d.field) Z (hz'.mono fun _ hy => hy.1) d.F hF
    (d.pos.comap Subtype.val) (d.neg.comap Subtype.val) inferInstance inferInstance
    (local_eqn d hB hf Z hg) (hpol _ d.posdiff) (hpol _ d.negdiff)
    (zero_volume hr hu (hz'.mono fun _ hy => hy.2) _ hd)
  erw [comap_ball hm _ hu, measureReal_def (μ := d.neg.comap _),
    (MeasurableEmbedding.subtype_coe hm).comap_apply, Set.image_univ, Subtype.range_val] at H
  have hq : 0 < conjExponent n p hp hpn := by
    unfold conjExponent
    exact div_pos (by linarith) (by linarith)
  have hL := load_norm _ A hm hf d.F D _ hD0.le hq hb
  have hN : (d.neg (B : Set (Fin n → ℝ))).toReal ≤ s.real B :=
    ENNReal.toReal_mono (measure_ne_top _ _) (d.sink _)
  have hP : β.real U ≤ d.pos.real U := ENNReal.toReal_mono (measure_ne_top _ _) (d.source _)
  refine (hP.trans H).trans ?_
  rw [mul_assoc (max c 1) D, mul_add D, ← mul_assoc D, mul_comm D (r ^ _), mul_assoc]
  apply mul_le_mul (le_max_left _ _) _ (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by
      positivity) (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (len_nonneg _) _)
      _))) hcc.le
  exact add_le_add (hN.trans (le_mul_of_one_le_left measureReal_nonneg hD))
    (mul_le_mul_of_nonneg_left hL (by positivity))

variable {P : Problem} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}

private theorem jet_congr {f f' : (Fin n → ℝ) → ℝ} {g g' : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolev Q p Fact.out f g)
    (hf : f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] f')
    (hg : g =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] g') :
    MemSobolev Q p Fact.out f' g' :=
  ⟨h.1.ae_eq hf, h.2.1.ae_eq hg, hasWeakGradient_congr_ae h.2.2 hf hg⟩

private theorem extended_jet (hP : P = Problem.dirichlet ∨ Q = Ω)
    (v : ↥(P.testSubmodule Ω p)) :
    MemSobolev Q p Fact.out
      ((Ω : Set (Fin n → ℝ)).indicator ⇑(v : SobolevSpace Ω p).value)
      ((Ω : Set (Fin n → ℝ)).indicator (fun x => WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) := by
  rcases hP with rfl | rfl
  · obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
    obtain ⟨hv, hg⟩ := hZ v
    refine jet_congr (jet_restrict (Set.subset_univ (Q : Set (Fin n → ℝ)))
      (memSobolev_of_sobolevSpace (Z v))) (ae_restrict_of_ae hv) (ae_restrict_of_ae ?_)
    filter_upwards [hg] with x hx
    rw [hx]
    by_cases h : x ∈ (Ω : Set (Fin n → ℝ))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      rfl
  · refine jet_congr (memSobolev_of_sobolevSpace (v : SobolevSpace Q p)) ?_ ?_ <;>
      filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx <;>
      rw [Set.indicator_of_mem hx]

private theorem map_diffuse {S : Set (Fin n → ℝ)} (_hS : MeasurableSet S)
    {μ : Measure ↥S} (h : NoCharge p μ) : diffuse p (μ.map Subtype.val) := by
  intro E hE he
  rw [Measure.map_apply measurable_subtype_coe hE]
  apply h _ (hE.preimage measurable_subtype_coe)
  exact isPolar_mono (Set.image_preimage_subset _ _) he

private theorem map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} (h : μ ≤ ν) {f : X → Y} (hf : Measurable f) :
    μ.map f ≤ ν.map f := by
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.map_apply hf hE, Measure.map_apply hf hE]
  exact h _

private theorem carrier_meas (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ)) :
    MeasurableSet (P.carrier Ω) := by
  cases P
  exacts [Ω.isOpen.measurableSet, isClosed_closure.measurableSet]

private def SplitBound (p : ℝ) (hp : 2 < p) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (v L D : ℝ) : Prop :=
  ∀ {n : ℕ} (hpn : p < n) (Ω : TopologicalSpace.Opens (Fin n → ℝ)),
    Bornology.IsBounded (Ω : Set (Fin n → ℝ)) → IsConnected (Ω : Set (Fin n → ℝ)) →
    IsLipschitzDomain (Ω : Set (Fin n → ℝ)) →
  ∀ a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
    IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
    (∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0) →
  ∃ b R : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ),
    SatisfiesCenteredStructure Ω p hp hpn v L b ∧ IsCaratheodory Ω R ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      (∀ z, a x z = b x z + R x z ∧ len (R x z) ≤ D) ∧ R x 0 = 0

-- Use the extended field in both branches. In the interior case Q = Ω,
-- so the values assigned outside Ω never enter a test integral.
private theorem TData.ball_input (d : TData P Ω p hp hpn ν Λ hν hνΛ)
    (hΩQ : (Ω : Set (Fin n → ℝ)) ⊆ Q) (hP : P = Problem.dirichlet ∨ Q = Ω)
    (w : (Fin n → ℝ) → ℝ) (hw : Set.EqOn w d.u (Ω : Set (Fin n → ℝ)))
    {v L D : ℝ} (hD : 1 ≤ D) (hs : SplitBound p hp ν Λ hν hνΛ v L D)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ς : Measure ↥(P.carrier Ω)} [IsFiniteMeasure ς] (hς : d.Level ℓ ς)
    {k : ℝ} (hk : (ℓ : ℝ) < k) :
    Nonempty (BallInput Q p hp hpn (min v (2 ^ (2 - p))) L D {x | (ℓ : ℝ) < w x}
      ((d.beta k : Measure ↥(P.carrier Ω)).map Subtype.val) ((d.sink ℓ ς).map Subtype.val)) := by
  classical
  obtain ⟨z⟩ := d.sources hℓ hς hk
  obtain ⟨b, R, hb, hR, he⟩ := hs hpn Ω d.hΩb d.hΩc d.hΩL d.a d.ha d.hgrowth d.ha0
  let g := fun x => WithLp.ofLp ((z.Y : SobolevSpace Ω p).grad x)
  let F := (Ω : Set (Fin n → ℝ)).indicator (fun x => R x (g x))
  let G := (Ω : Set (Fin n → ℝ)).indicator g
  let b' := fun x y => if x ∈ (Ω : Set (Fin n → ℝ)) then b x y else len y ^ (p - 2) • y
  have ho := Ω.isOpen.measurableSet
  have H := (ae_restrict_iff' ho).mp he
  have := z.posfin
  have := z.negfin
  refine ⟨⟨_, G, F, b', z.pos.map Subtype.val, z.neg.map Subtype.val, inferInstance, inferInstance,
    map_diffuse (carrier_meas P Ω) z.posdiff, map_diffuse (carrier_meas P Ω) z.negdiff,
    map_le z.source measurable_subtype_coe, map_le z.sink measurable_subtype_coe,
    extended_jet hP z.Y, ?_, centered_restrict (Set.subset_univ _)
      (extended_field Ω p hp hpn v L b hb), ?_, ?_, ?_⟩⟩
  · filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' ho).mp z.value)] with x hx
    by_cases h : x ∈ (Ω : Set (Fin n → ℝ))
    · rw [Set.indicator_of_mem h, hx h]
      refine ⟨le_max_right _ _, fun ha => max_eq_right (sub_nonpos.mpr ?_)⟩
      exact (min_le_left _ _).trans ((hw h) ▸ le_of_not_gt ha)
    · rw [Set.indicator_of_notMem h]
      exact ⟨le_rfl, fun _ => rfl⟩
  · exact ((aestronglyMeasurable_indicator_iff ho).mpr
      (aestronglyMeasurable_caratheodory_comp hR
        (memSobolev_of_sobolevSpace (z.Y : SobolevSpace Ω p)).2.1.aestronglyMeasurable)).restrict
  · filter_upwards [ae_restrict_of_ae H, ae_restrict_of_ae ((ae_restrict_iff' ho).mp z.grad)]
      with x hx hg
    by_cases h : x ∈ (Ω : Set (Fin n → ℝ))
    · unfold F
      rw [Set.indicator_of_mem h]
      refine ⟨((hx h).1 _).2, fun ha => ?_⟩
      have hz : g x = 0 := hg h (by rw [← hw h]; exact ha)
      rw [hz, (hx h).2]
    · simp [F, h, len_zero, zero_le_one.trans hD]
  · intro φ hφ hc _
    obtain ⟨hi, hI⟩ := z.eqn φ hφ hc
    let f := fun x => dot (d.a x (g x)) (fun i => fderiv ℝ φ x (Pi.single i 1))
    have hfg : (fun x => dot (b' x (G x) + F x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator f := by
      filter_upwards [H] with x hx
      by_cases h : x ∈ (Ω : Set (Fin n → ℝ))
      · simp only [G, F, f, b', Set.indicator_of_mem h, ite_eq_left h, ((hx h).1 _).1]
      · simp only [G, F, b', Set.indicator_of_notMem h, ite_eq_right h, smul_zero, zero_add,
          dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    refine ⟨((integrable_indicator_iff ho).mpr hi).integrableOn.congr (ae_restrict_of_ae hfg.symm),
      (integral_congr_ae (ae_restrict_of_ae hfg)).trans ?_⟩
    rw [setIntegral_indicator ho, Set.inter_eq_self_of_subset_right hΩQ,
      integral_map measurable_subtype_coe.aemeasurable hφ.continuous.aestronglyMeasurable,
      integral_map measurable_subtype_coe.aemeasurable hφ.continuous.aestronglyMeasurable]
    exact hI

private def Estimate (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (c C : ℝ) (A : Set (Fin n → ℝ))
    (β s : Measure (Fin n → ℝ)) : Prop :=
  ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → (euclidBall x r : Set (Fin n → ℝ)) ⊆ Q →
    c * r ^ n ≤ volume.real ((euclidBall x (r / 16) : Set (Fin n → ℝ)) \ A) →
    β.real (euclidBall x (r / 16) : Set (Fin n → ℝ)) ≤
      C * (s.real (euclidBall x r : Set (Fin n → ℝ)) + r ^ (((n : ℝ) - p) / p) *
        volume.real (A ∩ (euclidBall x r : Set (Fin n → ℝ))) ^ (1 / conjExponent n p hp hpn))

omit [Fact (1 ≤ p)] in
-- The volume error and the sink are independent of the height.
private theorem estimate_limit {c C : ℝ} {A : Set (Fin n → ℝ)} {β s : Measure (Fin n → ℝ)}
    {b : ℕ → Measure (Fin n → ℝ)} [∀ j, IsFiniteMeasure (b j)]
    (ho : ∀ U, IsOpen U → β U ≤ atTop.liminf (fun j => b j U))
    (h : ∀ᶠ j in atTop, Estimate Q p hp hpn c C A (b j) s) :
    Estimate Q p hp hpn c C A β s := by
  intro x r hr hB hd
  let U := (euclidBall x (r / 16) : Set (Fin n → ℝ))
  have hi := h.mono fun _ hj => hj x r hr hB hd
  obtain ⟨j, hj⟩ := hi.exists
  have ht := measureReal_nonneg.trans hj
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((ho U (euclidBall _ _).isOpen).trans
    ((liminf_le_limsup (u := fun i => b i U) (f := atTop)).trans (limsup_le_of_le (h :=
        ?_))))).trans_eq (ENNReal.toReal_ofReal ht)
  filter_upwards [hi] with i hi'
  exact (ENNReal.ofReal_toReal (measure_ne_top (b i) U)).symm.le.trans
    (ENNReal.ofReal_le_ofReal hi')

private theorem open_mass {S : Set (Fin n → ℝ)} (hS : IsClosed S)
    {b : ℕ → FiniteMeasure ↥S} {B : FiniteMeasure ↥S} (hb : Tendsto b atTop (𝓝 B))
    {U : Set ↥S} (hU : IsOpen U) :
    (B : Measure ↥S) U ≤ atTop.liminf (fun j => (b j : Measure ↥S) U) := by
  have : LocallyCompactSpace ↥S := hS.locallyCompactSpace
  apply Radon.open_le_liminf_of_vague (m := fun j => (b j : Measure ↥S)) _ hU
  intro f
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hb (Radon.R3_incl f).toBCF

private theorem open_map_mass {S T : Set (Fin n → ℝ)} (hT : IsClosed T) (i : S ⊆ T)
    {b : ℕ → FiniteMeasure ↥S} {B : FiniteMeasure ↥T}
    (hb : Tendsto (fun j => (b j).map (Set.inclusion i)) atTop (𝓝 B))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) :
    (B : Measure ↥T).map Subtype.val U ≤
      atTop.liminf (fun j => (b j : Measure ↥S).map Subtype.val U) := by
  have H := open_mass hT hb (hU.preimage continuous_subtype_val)
  simp only [FiniteMeasure.toMeasure_map, Measure.map_apply (measurable_inclusion i)
    (hU.preimage continuous_subtype_val).measurableSet] at H
  simp only [Measure.map_apply measurable_subtype_coe hU.measurableSet]
  exact H

private theorem flat_bound (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : Problem} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
      (d : TData P Ω p hp hpn ν Λ hν hνΛ),
      (Ω : Set (Fin n → ℝ)) ⊆ Q → (P = Problem.dirichlet ∨ Q = Ω) →
      ∀ w : (Fin n → ℝ) → ℝ, Set.EqOn w d.u (Ω : Set (Fin n → ℝ)) →
      ∀ (i : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ))) (ks : ℕ → ℝ),
      Tendsto ks atTop atTop → ∀ B : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (d.beta (ks j)).map (Set.inclusion i)) atTop (𝓝 B) →
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ ς, IsFiniteMeasure ς → d.Level ℓ ς →
      Estimate Q p hp hpn c C {x | (ℓ : ℝ) < w x}
        ((B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))).map Subtype.val) ((d.sink ℓ ς).map
            Subtype.val) := by
  obtain ⟨v, L, D, -, -, -, hD, hs⟩ := centered_split p hp ν Λ hν hνΛ
  obtain ⟨C, hC, h⟩ := exists_ball_bound p hp hpn (min v (2 ^ (2 - p))) L D c hD hc
  refine ⟨C, hC, ?_⟩
  intro P Ω Q d hΩQ hP w hw i ks hks B hb ℓ hℓ ς hfin hς
  have : IsFiniteMeasure (d.sink ℓ ς) := by unfold TData.sink; infer_instance
  refine estimate_limit (open_map_mass isClosed_closure i (b := fun j => d.beta (ks j)) hb) ?_
  filter_upwards [hks.eventually (eventually_gt_atTop (ℓ : ℝ))] with j hj
  obtain ⟨z⟩ := d.ball_input hΩQ hP w hw hD hs hℓ hς hj
  exact h _ _ _ _ inferInstance z

private theorem cstar_pos (n : ℕ) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    0 < min (volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) / 2) Γ⁻¹ / 16 ^ n := by
  have hv := ENNReal.toReal_pos (volume_euclidBall_ne_zero (0 : Fin n → ℝ) zero_lt_one)
    (volume_euclidBall_ne_top _ _)
  exact div_pos (lt_min (div_pos hv (by norm_num)) (inv_pos.mpr (zero_lt_one.trans_le hΓ)))
    (by positivity)

/-- `no-excessp#dirichlet-ball-estimate`.
Both sign estimates (eq:ne-basic) for the zero extensions. They hold on every
ambient ball, in particular on every ball contained in the unit neighborhood of the closure. -/
theorem dirichlet_ball_estimate {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (CΓ : ℝ) (hΓ : 1 ≤ CΓ) :
    let P := Problem.dirichlet
    let cstar := min (volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) / 2) CΓ⁻¹ /
        16 ^ n
    ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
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
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k}),
    let i : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := subset_closure
    let b : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}), inferInstance⟩
    let c : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}), inferInstance⟩
    let w := (Ω : Set (Fin n → ℝ)).indicator u
    ∀ ks : ℕ → ℝ, Tendsto ks atTop atTop →
    ∀ B C : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ))),
    Tendsto (fun j => (b (ks j)).map (Set.inclusion i)) atTop (𝓝 B) →
    Tendsto (fun j => (c (ks j)).map (Set.inclusion i)) atTop (𝓝 C) →
    ∀ (ℓ : ℕ) (_hℓ : 1 ≤ ℓ)
    -- `ς_ℓ^+`: the measure of `lem_level` for `(a, ū)`
    (ςp : Measure ↥(P.carrier Ω)) [IsFiniteMeasure ςp]
    (_hςp : ςp Set.univ ≤ ENNReal.ofReal M₀ ∧
      (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) → ςp E = 0) ∧
      ςp {x | ut (x : Fin n → ℝ) < ℓ} = 0 ∧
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
              ∫ x, φ (x : Fin n → ℝ) ∂ςp)
    -- `ς_ℓ^-`: the measure of `lem_level` for `(a⁻, -ū)`, with `-m_k`, `-ū̃`, `-m_*`
    (ςm : Measure ↥(P.carrier Ω)) [IsFiniteMeasure ςm]
    (_hςm : ςm Set.univ ≤ ENNReal.ofReal M₀ ∧
      (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) → ςm E = 0) ∧
      ςm {x | -ut (x : Fin n → ℝ) < ℓ} = 0 ∧
      ∀ k : ℝ, (ℓ : ℝ) < k → ∀ Y : SobolevSpace Ω p,
        Y.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => max (min (-u x) k - ℓ) 0) →
        ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x => dot (conjugateField a x (WithLp.ofLp (Y.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (conjugateField a x (WithLp.ofLp (Y.grad x)))
              (fun i => fderiv ℝ φ x (Pi.single i 1)) =
            (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((-mstar).restrict
                {x | (ℓ : ℝ) < -ut (x : Fin n → ℝ) ∧ -ut (x : Fin n → ℝ) < k})) +
              (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•((-(m k)).restrict {x | k ≤ -ut (x : Fin n → ℝ)})) -
              ∫ x, φ (x : Fin n → ℝ) ∂ςm),
    -- (eq:sinks)
    let sp : Measure ↥(P.carrier Ω) :=
      mstar.toJordanDecomposition.negPart.restrict {x | (ℓ : ℝ) < ut (x : Fin n → ℝ)} + ςp
    let sm : Measure ↥(P.carrier Ω) :=
      mstar.toJordanDecomposition.posPart.restrict {x | ut (x : Fin n → ℝ) < -(ℓ : ℝ)} + ςm
    ∀ (x₀ : Fin n → ℝ) (r : ℝ), 0 < r →
      -- (a)
      (cstar * r ^ n ≤ volume.real ((euclidBall x₀ (r / 16) : Set (Fin n → ℝ)) \
          {x | (ℓ : ℝ) < w x}) →
        ((B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))).map Subtype.val).real (euclidBall x₀ (r
            / 16) : Set (Fin n → ℝ)) ≤
          C₁ * ((sp.map Subtype.val).real (euclidBall x₀ r : Set (Fin n → ℝ)) +
            r ^ (((n : ℝ) - p) / p) *
              volume.real ({x | (ℓ : ℝ) < w x} ∩ (euclidBall x₀ r : Set (Fin n → ℝ))) ^
                (1 / conjExponent n p hp hpn))) ∧
      -- (b)
      (cstar * r ^ n ≤ volume.real ((euclidBall x₀ (r / 16) : Set (Fin n → ℝ)) \
          {x | w x < -(ℓ : ℝ)}) →
        ((C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))).map Subtype.val).real (euclidBall x₀ (r
            / 16) : Set (Fin n → ℝ)) ≤
          C₁ * ((sm.map Subtype.val).real (euclidBall x₀ r : Set (Fin n → ℝ)) +
            r ^ (((n : ℝ) - p) / p) *
              volume.real ({x | w x < -(ℓ : ℝ)} ∩ (euclidBall x₀ r : Set (Fin n → ℝ))) ^
                (1 / conjExponent n p hp hpn))) := by
  intro P cstar
  obtain ⟨C₁, hC₁, h⟩ := flat_bound p hp hpn ν Λ hν hνΛ cstar (cstar_pos n hΓ)
  refine ⟨C₁, hC₁, ?_⟩
  intro a ha hg h0 u hu M hT m hm ut ht hrep G hG ms hms i b c w ks hks B C hb hc
    ℓ hℓ ςp fp hp' ςm fm hm' sp sm x r hr
  let d : TData P Ω p hp hpn ν Λ hν hνΛ :=
    ⟨hΩb, _hΩc, hΩL, a, ha, hg, h0, u, hu, M, hT, m, hm, ut, ht, hrep, G, hG, ms, hms⟩
  have hw : Set.EqOn w d.u (Ω : Set (Fin n → ℝ)) := fun _ hx => Set.indicator_of_mem hx _
  have hn : Tendsto (fun j => (d.neg.beta (ks j)).map (Set.inclusion i)) atTop (𝓝 C) := by
    simp only [TData.beta_neg]
    exact hc
  have he : sm = d.neg.sink ℓ ςm :=
    (eq_sinks P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hg h0 u hu M hT m hm ut ht hrep
      G hG ms hms ℓ hℓ ςp hp' ςm hm').2.2.2.1
  refine ⟨h (Q := ⊤) d (Set.subset_univ _) (.inl rfl) w hw i ks hks B hb ℓ hℓ ςp fp hp'
    x r hr (Set.subset_univ _), ?_⟩
  have H := h (Q := ⊤) d.neg (Set.subset_univ _) (.inl rfl) (fun x => -w x)
    (fun _ hx => congrArg Neg.neg (hw hx)) i ks hks C hn ℓ hℓ ςm fm hm' x r hr (Set.subset_univ _)
  rw [he]
  simpa only [lt_neg] using H

end PLaplace.Paper.no_excessp

end
