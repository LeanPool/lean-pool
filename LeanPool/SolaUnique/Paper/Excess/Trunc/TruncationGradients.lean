/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Paper.Excess.A0.Calculus
public import LeanPool.SolaUnique.Paper.Prelim.Weak
public import LeanPool.SolaUnique.Paper.Prelim.Sobolev
public import LeanPool.SolaUnique.Paper.Prelim.Qc.Identities
public import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Trunc: Truncation Gradients -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal ContDiff

namespace PLaplace.Paper

private theorem truncInside {k t : ℝ} (hk : 0 < k) (h : |t| < k) :
    trunc k hk t = t := by
  obtain ⟨hl, hu⟩ := abs_lt.1 h
  simp [trunc, min_eq_left hu.le, max_eq_right hl.le]

private theorem truncNested {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (hkl : k ≤ l) (t : ℝ) :
    trunc k hk (trunc l hl t) = trunc k hk t := by
  unfold trunc
  rcases le_total t (-l) with ht | ht
  · rw [min_eq_left (by linarith : t ≤ l), max_eq_left ht,
      min_eq_left (by linarith : -l ≤ k), max_eq_left (by linarith : -l ≤ -k),
      min_eq_left (by linarith : t ≤ k), max_eq_left (by linarith : t ≤ -k)]
  · rcases le_total t l with htl | htl
    · rw [min_eq_left htl, max_eq_right ht]
    · rw [min_eq_right htl, max_eq_right (by linarith : -l ≤ l), min_eq_right hkl,
        min_eq_right (hkl.trans htl)]

private theorem truncInnerLevel {k l : ℝ} (_hk : 0 < k) (hl : 0 < l) (hkl : k < l)
    (t : ℝ) : |trunc l hl t| < k ↔ |t| < k := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 h
    apply abs_lt.2
    unfold trunc at h₁ h₂
    exact ⟨lt_of_lt_of_le ((lt_max_iff.1 h₁).resolve_left (by linarith)) (min_le_left _ _),
      (min_lt_iff.1 (lt_of_le_of_lt (le_max_right _ _) h₂)).resolve_right (by linarith)⟩
  · intro h
    rwa [truncInside hl (h.trans hkl)]

private theorem truncMedian {X : Type*} [MeasurableSpace X] (dx : Measure X) [IsFiniteMeasure dx]
    (hdx : dx Set.univ ≠ 0) {f : X → ℝ} (hf : AEMeasurable f dx) {K : ℝ}
    (hK : ∀ᵐ x ∂dx, |f x| ≤ K) :
    ∃ c : ℝ, dx {x | c < f x} ≤ dx Set.univ / 2 ∧ dx {x | f x < c} ≤ dx Set.univ / 2 := by
  let H := dx Set.univ / 2
  have hH : 0 < H := ENNReal.div_pos hdx (by simp)
  let A := {t : ℝ | H ≤ dx {x | f x ≤ t}}
  have hA : A.Nonempty := ⟨K, by
    change H ≤ dx {x | f x ≤ K}
    have hfull : ({x | f x ≤ K} : Set X) =ᵐ[dx] Set.univ := by
      filter_upwards [hK] with x hx
      exact iff_true_intro (abs_le.1 hx).2
    rw [measure_congr hfull]
    exact ENNReal.half_le_self⟩
  have hB : BddBelow A := ⟨-K, by
    intro t ht
    by_contra! h
    have hz : dx {x | f x ≤ t} = 0 := by
      have hae : ∀ᵐ x ∂dx, ¬ f x ≤ t := by
        filter_upwards [hK] with x hx
        exact fun he => (not_le_of_gt (h.trans_le (abs_le.1 hx).1)) he
      simpa only [not_not] using ae_iff.1 hae
    exact hH.not_ge (hz ▸ ht)⟩
  let c := sInf A
  refine ⟨c, ?_, ?_⟩
  · let S := fun r : {r : ℚ // c < (r : ℝ)} => {x | (r.val : ℝ) < f x}
    have hS : ⋃ r, S r = {x | c < f x} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S]
      exact ⟨fun ⟨r, hr⟩ => r.property.trans hr, fun hx =>
        let ⟨r, hl, hr⟩ := exists_rat_btwn hx
        ⟨⟨r, hl⟩, hr⟩⟩
    have hd : Directed (· ⊆ ·) S := by
      intro r s
      rcases le_total (r.val : ℝ) (s.val : ℝ) with h | h
      · exact ⟨r, le_rfl, fun _ hx => h.trans_lt hx⟩
      · exact ⟨s, fun _ hx => h.trans_lt hx, le_rfl⟩
    rw [← hS, hd.measure_iUnion]
    refine iSup_le fun r => ?_
    obtain ⟨t, hta, htr⟩ := exists_lt_of_csInf_lt hA r.property
    have hm : NullMeasurableSet {x | f x ≤ t} dx := nullMeasurableSet_le hf aemeasurable_const
    have ht : dx {x | t < f x} ≤ H := by
      have ha := measure_add_measure_compl₀ hm
      have hc : {x | f x ≤ t}ᶜ = {x | t < f x} := by ext x; simp
      rw [hc] at ha
      have hsum : H + dx {x | t < f x} ≤ H + H := by
        calc
          _ ≤ dx {x | f x ≤ t} + dx {x | t < f x} := add_le_add_left (show H ≤ dx {x | f x ≤ t}
              from hta) _
          _ = H + H := ha.trans (ENNReal.add_halves _).symm
      exact (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top (measure_ne_top dx _)
        ENNReal.half_le_self)).1 hsum
    exact (measure_mono (fun _ hx => htr.le.trans_lt hx)).trans ht
  · let S := fun r : {r : ℚ // (r : ℝ) < c} => {x | f x ≤ (r.val : ℝ)}
    have hS : ⋃ r, S r = {x | f x < c} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S]
      exact ⟨fun ⟨r, hr⟩ => hr.trans_lt r.property, fun hx =>
        let ⟨r, hl, hr⟩ := exists_rat_btwn hx
        ⟨⟨r, hr⟩, hl.le⟩⟩
    have hd : Directed (· ⊆ ·) S := by
      intro r s
      rcases le_total (r.val : ℝ) (s.val : ℝ) with h | h
      · exact ⟨s, fun _ hx => hx.trans h, le_rfl⟩
      · exact ⟨r, le_rfl, fun _ hx => hx.trans h⟩
    rw [← hS, hd.measure_iUnion]
    refine iSup_le fun r => le_of_lt (lt_of_not_ge ?_)
    exact fun hr => (not_le_of_gt r.property) (csInf_le hB hr)

private theorem truncTestBound {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hc : IsConnected (Ω : Set (Fin n → ℝ))) (hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (w : SobolevSpace Ω p)
    {t : ℝ} (ht : 0 ≤ t) (hwt : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |w.value x| ≤ t) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiRepOn p P Ω hb hL w f ∧
      ∀ σ : SignedMeasure ↥(P.carrier Ω),
        (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
          σ.totalVariation E = 0) →
        |∫ᵛ x, f (x : Fin n → ℝ) ∂<•σ| ≤ t * σ.totalVariation.real Set.univ := by
  have htop : MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) t (by simpa only [Real.norm_eq_abs] using hwt)
  obtain ⟨f, hf, _⟩ := (lem_qc.closure_representative p hp hpn).1 Ω hb hc hL |>.1 w
  have hsub : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
    cases P
    · exact subset_closure
    · exact le_rfl
  have hqe := ((lem_qc.identities p hp hpn).1 Ω hb hc hL w w f f hf hf).2.2.2.1 htop
  have hnorm : (eLpNorm w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal ≤ t := by
    rw [← ENNReal.toReal_ofReal ht]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (by rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
          exact eLpNormEssSup_le_of_ae_bound (by simpa only [Real.norm_eq_abs] using hwt))
  refine ⟨f, ⟨?_, hf.2.1, ?_⟩, ?_⟩
  · intro ε hε
    obtain ⟨O, hO, hcap, hcont⟩ := hf.1 ε hε
    exact ⟨O, hO, hcap, hcont.mono (Set.sdiff_subset_sdiff_left hsub)⟩
  · intro W F hW hF
    have hh := hf.2.2 W F hW hF
    unfold QuasiEverywhereOn at hh ⊢
    refine isPolar_mono ?_ hh
    rintro x ⟨hx, hne⟩
    exact ⟨hsub hx, hne⟩
  · intro σ hdiff
    have hSm : MeasurableSet (P.carrier Ω) := by
      cases P
      · exact Ω.isOpen.measurableSet
      · exact isClosed_closure.measurableSet
    have hae : ∀ᵐ x : P.carrier Ω ∂σ.totalVariation, |f x| ≤ t :=
      Capacity.ae_of_qe_of_diffuse (by linarith : 1 < p) _ hSm hdiff
        (isPolar_mono (by
          rintro y ⟨x, hx, rfl⟩
          exact ⟨hsub x.property, fun h => hx (h.trans hnorm)⟩) hqe)
    have h := ENNReal.toReal_mono (by finiteness :
        ENNReal.ofReal t * σ.totalVariation Set.univ ≠ ⊤) (calc
      ‖∫ᵛ x, f (x : Fin n → ℝ) ∂<•σ‖ₑ ≤
          ∫⁻ x, ‖f (x : Fin n → ℝ)‖ₑ ∂σ.totalVariation := Radon.R2_enorm_integral_le σ _
      _ ≤ ∫⁻ _ : P.carrier Ω, ENNReal.ofReal t ∂σ.totalVariation :=
        lintegral_mono_ae (hae.mono fun x hx => by
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal t * σ.totalVariation Set.univ := lintegral_const _)
    simpa only [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht,
      measureReal_def] using h

private theorem uniform_truncation_gradient_bound {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    {ν M₀ : ℝ} (hν : 0 < ν) (hM : 0 ≤ M₀)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hC : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (a x ξ) ξ)
    (W : ℝ → ↥(P.testSubmodule Ω p)) :
    let dx := volume.restrict (Ω : Set (Fin n → ℝ))
    let wk := fun k => (W k : SobolevSpace Ω p)
    dx Set.univ ≠ 0 →
    (∀ (k : ℝ), 0 < k → ∀ᵐ x ∂dx, |(wk k).value x| ≤ k) →
    (∀ (k : ℝ), 0 < k → ∀ (w : ↥(P.testSubmodule Ω p)) (t : ℝ),
      0 < t → (∀ᵐ x ∂dx, |(w : SobolevSpace Ω p).value x| ≤ t) →
      Integrable (fun x => dot (a x (WithLp.ofLp ((wk k).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) dx ∧
      |∫ x, dot (a x (WithLp.ofLp ((wk k).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) ∂dx| ≤ t * max M₀ 0) →
    (∀ (s : ℝ), 1 ≤ s → s < sStar n p hp hpn → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 < k →
        eLpNorm (wk k).grad (ENNReal.ofReal s) dx ≤ ENNReal.ofReal C) := by
  intro dx wk hdx hwB test
  classical
  have : IsFiniteMeasure dx := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := Fact.out
  have hpLp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  obtain ⟨Cs, hCs, hDir, hNeu⟩ := eq_sobolev Ω hΩb hΩc hΩL p hp hpn
  let Cₛ := max Cs 1
  obtain ⟨_, _, c, hc, hweak⟩ := lem_weak n p hp hpn Cₛ (le_max_right _ _)
  have hmoment (k : ℝ) (hk : 0 < k) : ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      MemLp (fun x => WithLp.ofLp ((wk k).grad x)) (ENNReal.ofReal s) dx ∧
      (⨍ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp ((wk k).grad x)) ^ s) ^ (1 / s) ≤
        c s * (volume (Ω : Set (Fin n → ℝ))).toReal ^ (-(1 / sStar n p hp hpn)) *
          (M₀ / ν) ^ (1 / (p - 1)) := by
    let w := wk k
    let G := fun x => WithLp.ofLp (w.grad x)
    have hw := memSobolev_of_sobolevSpace w
    have hw₁ : MemSobolev Ω 1 le_rfl w.value G :=
      ⟨by simpa using hw.1.mono_exponent hpLp, by simpa using hw.2.1.mono_exponent hpLp, hw.2.2⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, P = Problem.dirichlet ∧ b = 0 ∨
        P = Problem.neumann ∧ dx {x | b < w.value x} ≤ dx Set.univ / 2 ∧
          dx {x | w.value x < b} ≤ dx Set.univ / 2 := by
      cases P with
      | dirichlet => exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      | neumann =>
        obtain ⟨b, hb₁, hb₂⟩ := truncMedian dx hdx (Lp.aestronglyMeasurable
            w.value).aemeasurable (hwB k hk)
        exact ⟨b, Or.inr ⟨rfl, hb₁, hb₂⟩⟩
    refine (hweak Ω hΩb w.value G hw₁ b (M₀ / ν) (div_nonneg hM hν.le) ?_).2
    intro t ht
    obtain ⟨const, hcv, hcg⟩ := exists_sobolev_of_memSobolev hp1 (memSobolev_const Ω hΩb hp1 b)
    obtain ⟨y, hy, _⟩ := exists_truncation t ht (w - const)
    have hyv : y.value =ᵐ[dx] fun x => trunc t ht (w.value x - b) := by
      filter_upwards [hy.1, hcv, Lp.coeFn_sub w.value const.value] with x hx hcx hsub
      rw [hx]
      change trunc t ht ((w.value - const.value) x) = _
      rw [hsub, Pi.sub_apply, hcx]
    have hyg : y.grad =ᵐ[dx] fun x => if |w.value x - b| < t then w.grad x else 0 := by
      filter_upwards [hy.2, hcv, hcg, Lp.coeFn_sub w.value const.value, Lp.coeFn_sub w.grad
          const.grad]
        with x hx hcx hcg' hvs hgs
      change ((w - const).value x : ℝ) = _ at hvs
      change (w - const).grad x = _ at hgs
      rw [hx, hvs, Pi.sub_apply, hcx, hgs, Pi.sub_apply,
        show const.grad x = 0 from WithLp.ofLp_injective _ hcg', sub_zero]
    have hyV : y ∈ P.testSubmodule Ω p := by
      rcases hb with ⟨hP, rfl⟩ | ⟨hP, _, _⟩
      · have hc0 : const = 0 := by
          apply Subtype.ext
          apply WithLp.ofLp_injective
          apply Prod.ext
          · apply Lp.ext
            exact hcv.trans (Lp.coeFn_zero _ _ _).symm
          · apply Lp.ext
            have hh : const.grad =ᵐ[dx] (fun _ => (0 : EuclideanSpace ℝ (Fin n))) :=
              hcg.mono fun _ hx => WithLp.ofLp_injective _ hx
            exact hh.trans (Lp.coeFn_zero _ _ _).symm
        rw [hP]
        exact truncW_mem_zero t ht (by simpa [hc0, hP,
                                         Problem.testSubmodule] using (W k).property) hy
      · rw [hP, Problem.testSubmodule]
        exact Submodule.mem_top
    have hyB : ∀ᵐ x ∂dx, |y.value x| ≤ t := by
      filter_upwards [hyv] with x hx
      rw [hx]
      exact abs_trunc_le_height t ht _
    obtain ⟨hi, htest⟩ := test k hk ⟨y, hyV⟩ t ht hyB
    have hye : ν * (∫ x, ‖y.grad x‖ ^ p ∂dx) ≤ t * M₀ := by
      rw [← integral_const_mul]
      refine (integral_mono_ae ((integrable_norm_rpow y.grad).const_mul ν) hi ?_).trans
        ((le_abs_self _).trans (by simpa only [max_eq_left hM] using htest))
      filter_upwards [hyg, hC] with x hx hcoer
      change ν * ‖y.grad x‖ ^ p ≤ dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (y.grad x))
      rw [hx]
      split
      · simpa only [norm_ofLp_eq_len] using hcoer (WithLp.ofLp (w.grad x))
      · simp [Real.zero_rpow hp0.ne', dot]
    let H := fun x => WithLp.ofLp (y.grad x)
    have hH : MemSobolev Ω p hp1 (fun x => trunc t ht (w.value x - b)) H := by
      have hh := memSobolev_of_sobolevSpace y
      exact ⟨hh.1.ae_eq hyv, hh.2.1, hasWeakGradient_congr_ae hh.2.2 hyv (EventuallyEq.rfl)⟩
    refine ⟨H, hH, ?_, ?_⟩
    · change (∫ x, len (WithLp.ofLp (y.grad x)) ^ p ∂dx) ≤ _
      simp_rw [← norm_ofLp_eq_len]
      rw [← mul_div_assoc, le_div_iff₀ hν, mul_comm]
      exact hye
    · have hcrit : eLpNorm (fun x => trunc t ht (w.value x - b))
          (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) dx ≤
            ENNReal.ofReal Cs * eLpNorm y.grad (ENNReal.ofReal p) dx := by
        rcases hb with ⟨hP, _⟩ | ⟨hP, hb₁, hb₂⟩
        · exact hDir y (by simpa only [hP, Problem.testSubmodule] using hyV) _ hyv.symm
        · refine hNeu y _ hyv.symm ?_ ?_
          · refine (measure_mono (t := {x | b < w.value x}) ?_).trans (by simpa [dx] using hb₁)
            intro x hx
            change 0 < trunc t ht (w.value x - b) at hx
            unfold trunc at hx
            exact sub_pos.1 (((lt_max_iff.1 hx).resolve_left (by linarith)).trans_le
                (min_le_left _ _))
          · refine (measure_mono (t := {x | w.value x < b}) ?_).trans (by simpa [dx] using hb₂)
            intro x hx
            change trunc t ht (w.value x - b) < 0 at hx
            unfold trunc at hx
            exact sub_neg.1 ((min_lt_iff.1 ((max_lt_iff.1 hx).2)).resolve_right ht.not_gt)
      change eLpNorm _ _ dx ≤ ENNReal.ofReal Cₛ *
        eLpNorm (fun x => len (WithLp.ofLp (y.grad x))) _ dx
      simp_rw [← norm_ofLp_eq_len]
      rw [eLpNorm_norm _ (Lp.aestronglyMeasurable y.grad)]
      exact hcrit.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        zero_le)
  have heLp (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 < k →
        eLpNorm (wk k).grad (ENNReal.ofReal s) dx ≤ ENNReal.ofReal C := by
    let v := (dx Set.univ).toReal
    let C := (c s * v ^ (-(1 / sStar n p hp hpn)) * (M₀ / ν) ^ (1 / (p - 1))) * v ^ (1 / s)
    refine ⟨C, by have := hc s; dsimp [C]; positivity, fun k hk => ?_⟩
    obtain ⟨_, hMoment⟩ := hmoment k hk s hs hss
    have hs0 : 0 < s := by linarith
    have hFin := (Lp.memLp (wk k).grad).mono_exponent
      (ENNReal.ofReal_le_ofReal ((hss.trans (sStar_spec n p hp hpn).2).le))
    rw [← ofReal_lpNorm hFin]
    apply ENNReal.ofReal_le_ofReal
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hs0).ne'
      ENNReal.ofReal_ne_top hFin.aestronglyMeasurable, ENNReal.toReal_ofReal hs0.le]
    have hv : 0 < v := ENNReal.toReal_pos hdx (measure_ne_top dx _)
    have hm : (⨍ x in (Ω : Set (Fin n → ℝ)), len (WithLp.ofLp ((wk k).grad x)) ^ s) =
        v⁻¹ * (∫ x, ‖(wk k).grad x‖ ^ s ∂dx) := by
      rw [average_eq]
      simp only [measureReal_def, smul_eq_mul, norm_ofLp_eq_len]
      rfl
    rw [hm, Real.mul_rpow (by positivity) (integral_nonneg (fun _ => by positivity)),
      Real.inv_rpow hv.le] at hMoment
    change _ ≤ C
    dsimp only [C]
    simp only [v, dx, Measure.restrict_apply_univ] at hMoment ⊢
    rw [← one_div s]
    exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos
      (show 0 < (volume (Ω : Set (Fin n → ℝ))).toReal by simpa [v, dx] using hv) _)).1 hMoment
      |>.trans_eq (mul_comm _ _)
  exact heLp

/-- A bound for the smooth tests by their supremum has a nonnegative constant: use a nonzero
nonnegative test. -/
private theorem nonneg_of_smoothTest_bound {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (hΩ : (Ω : Set (Fin n → ℝ)).Nonempty) {M₀ : ℝ}
    {I : ((Fin n → ℝ) → ℝ) → ℝ}
    (hI : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      |I φ| ≤ M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|)) : 0 ≤ M₀ := by
  by_contra! hneg
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨φ, hφ, hφc, hφs, _, U, _, hU, _, hφx⟩ :=
    exists_smooth_cutoff_eq_one Ω.isOpen (isCompact_singleton (x := x₀))
      (Set.singleton_subset_iff.2 hx₀)
  have htest : P.IsSmoothTest Ω φ := by
    cases P
    · exact ⟨hφ, hφc, hφs⟩
    · exact hφ
  have hpos : 0 < ⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x| := by
    have hsub : (Set.range fun x : ↥(Ω : Set (Fin n → ℝ)) => |φ x|) ⊆
        Set.range (fun x => |φ x|) := by
      rintro r ⟨x, rfl⟩
      exact ⟨x.val, rfl⟩
    have hb : BddAbove (Set.range fun x : ↥(Ω : Set (Fin n → ℝ)) => |φ x|) :=
      (hφ.continuous.abs.bddAbove_range_of_hasCompactSupport hφc.abs).mono hsub
    have h1 := le_ciSup hb (⟨x₀, hx₀⟩ : ↥(Ω : Set (Fin n → ℝ)))
    exact zero_lt_one.trans_le (by simpa [hφx x₀ (hU (Set.mem_singleton _))] using h1)
  exact (not_le_of_gt (mul_neg_of_neg_of_pos hneg hpos)) ((abs_nonneg _).trans (hI φ htest))

/-- The part of an `Lˢ` function where `|u|` is large tends to zero in norm. -/
private theorem tendsto_eLpNorm_tail {n : ℕ} {μ : Measure (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    (hu : AEMeasurable u μ) {Z : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} {s : ℝ} (hs0 : 0 < s)
    (hZ : MemLp Z (ENNReal.ofReal s) μ) :
    Tendsto (fun k : ℝ => eLpNorm
      (fun x => if |u x| < k then (0 : EuclideanSpace ℝ (Fin n)) else -Z x)
        (ENNReal.ofReal s) μ) atTop (𝓝 0) := by
  let F := fun (k : ℝ) (x : Fin n → ℝ) => if |u x| < k then (0 : EuclideanSpace ℝ (Fin n))
      else -Z x
  have hFa (k : ℝ) : AEStronglyMeasurable (F k) μ := by
    have hF : F k = {x | ¬ (|u x| < k)}.indicator (-Z) := by
      funext x
      by_cases h : |u x| < k <;> simp [F, Set.indicator, h]
    rw [hF]
    exact hZ.aestronglyMeasurable.neg.indicator₀
      (nullMeasurableSet_lt (continuous_abs.measurable.comp_aemeasurable hu)
        aemeasurable_const).compl
  have hF0 : Tendsto (fun k : ℝ => ∫⁻ x, ‖F k x‖ₑ ^ s ∂μ) atTop (𝓝 0) := by
    have hFin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.2 hs0).ne' ENNReal.ofReal_ne_top hZ.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hs0.le] at hFin
    have hlim := tendsto_lintegral_filter_of_dominated_convergence' (l := (atTop : Filter ℝ))
      (fun x => ‖Z x‖ₑ ^ s) (Eventually.of_forall fun k => (hFa k).eNorm.pow_const s)
      (Eventually.of_forall fun k => Eventually.of_forall fun x => ?_)
      hFin.ne (f := fun _ => 0) ?_
    · simpa only [lintegral_zero] using hlim
    · dsimp [F]
      split <;> simp [ENNReal.zero_rpow_of_pos hs0]
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr'
        (by filter_upwards [eventually_gt_atTop |u x|] with k hk
            simp [F, hk, ENNReal.zero_rpow_of_pos hs0])
  have hnorm := ((ENNReal.continuous_rpow_const (y := 1 / s)).tendsto 0).comp hF0
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hnorm
  refine hnorm.congr fun k => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hs0).ne'
    ENNReal.ofReal_ne_top (hFa k), ENNReal.toReal_ofReal hs0.le]
  rfl

/-- `lem:trunc#truncation-gradients`: linear energy, compatibility, a uniform subcritical gradient
bound and strong convergence. -/
theorem lem_trunc.truncation_gradients {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n
    → ℝ))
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
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k)) :
    (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      Integrable (fun x => ‖w.grad x‖ ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ν * ∫ x in (Ω : Set (Fin n → ℝ)), ‖w.grad x‖ ^ p ≤ k * M₀) ∧
    ∃ Z : (Fin n → ℝ) → (Fin n → ℝ), Measurable Z ∧
      (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => if |u x| < k then Z x else 0) ∧
      (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          eLpNorm w.grad (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
              ENNReal.ofReal C) ∧
      ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
        MemLp (fun x => (WithLp.toLp 2 (Z x) : EuclideanSpace ℝ (Fin n)))
          (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∀ W : ℝ → SobolevSpace Ω p,
          (∀ (k : ℝ) (hk : 0 < k),
            (W k).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              fun x => trunc k hk (u x)) →
          Tendsto (fun k : ℝ => eLpNorm
            (fun x => (W k).grad x - WithLp.toLp 2 (Z x))
            (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
  classical
  let dx := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure dx := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hdx : dx Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact (Ω.isOpen.measure_pos volume _hΩc.nonempty).ne'
  choose v hv _ using fun k hk => _hT k hk
  let W : ℝ → ↥(P.testSubmodule Ω p) := fun k => if hk : 0 < k then v k hk else 0
  let wk := fun k => (W k : SobolevSpace Ω p)
  have hW (k : ℝ) (hk : 0 < k) :
      (wk k).value =ᵐ[dx] fun x => trunc k hk (u x) := by
    simpa only [wk, W, dite_eq_left hk] using hv k hk
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := Fact.out
  have hpLp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hC := (eq_a0.calculus Ω p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0).1
  have hEq := (eq_T_eq P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
    u _hu M₀ _hT).2.1 m _hm
  have mass (k : ℝ) (hk : 0 < k) : (m k).totalVariation.real Set.univ ≤ max M₀ 0 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hEq k hk).1).trans_eq ENNReal.toReal_ofReal'
  have test (k : ℝ) (hk : 0 < k) (w : ↥(P.testSubmodule Ω p))
      (t : ℝ) (ht : 0 < t) (hwt : ∀ᵐ x ∂dx, |(w : SobolevSpace Ω p).value x| ≤ t) :
      Integrable (fun x => dot (a x (WithLp.ofLp ((wk k).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) dx ∧
      |∫ x, dot (a x (WithLp.ofLp ((wk k).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) ∂dx| ≤ t * max M₀ 0 := by
    have htop : MemLp (w : SobolevSpace Ω p).value ⊤ dx :=
      memLp_top_of_bound (Lp.aestronglyMeasurable _) t (by simpa only [Real.norm_eq_abs] using hwt)
    obtain ⟨f, hf, hfB⟩ := truncTestBound P Ω hΩb _hΩc hΩL hp hpn w ht.le hwt
    obtain ⟨hi, _, he⟩ :=
      (hEq k hk).2.2.2.2.2 (wk k) (hW k hk) w htop f hf
    exact ⟨hi, he ▸ (hfB (m k) (hEq k hk).2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_left (mass k hk) ht.le)⟩
  have hwB (k : ℝ) (hk : 0 < k) : ∀ᵐ x ∂dx, |(wk k).value x| ≤ k := by
    filter_upwards [hW k hk] with x hx
    rw [hx]
    exact abs_trunc_le_height k hk _
  have energy (k : ℝ) (hk : 0 < k) :
      ν * (∫ x, ‖(wk k).grad x‖ ^ p ∂dx) ≤ k * max M₀ 0 := by
    obtain ⟨hi, hbound⟩ := test k hk (W k) k hk (hwB k hk)
    rw [← integral_const_mul]
    refine (integral_mono_ae ((integrable_norm_rpow (wk k).grad).const_mul ν) hi ?_).trans
      ((le_abs_self _).trans hbound)
    filter_upwards [hC] with x hx
    simpa only [norm_ofLp_eq_len] using hx (WithLp.ofLp ((wk k).grad x))
  have hM : 0 ≤ M₀ := by
    obtain ⟨w, _, hw⟩ := _hT 1 zero_lt_one
    exact nonneg_of_smoothTest_bound _hΩc.nonempty fun φ hφ => (hw φ hφ).2
  have hpair (k l : ℝ) (hk : 0 < k) (hkl : k < l) :
      (wk k).grad =ᵐ[dx] fun x => if |u x| < k then (wk l).grad x else 0 := by
    have hl := hk.trans hkl
    obtain ⟨z, hz, _⟩ := exists_truncation k hk (wk l)
    have hzk : z.value =ᵐ[dx] (wk k).value := by
      filter_upwards [hz.1, hW k hk, hW l hl] with x hx hkx hlx
      rw [hx, hkx, hlx, truncNested hk hl hkl.le]
    filter_upwards [sobolev_grad_ae_eq hzk, hz.2, hW l hl] with x hh hz' hx
    rw [← hh, hz', hx]
    simp only [truncInnerLevel hk hl hkl]
  have hpair' (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
      ∀ᵐ x ∂dx, |u x| < k → |u x| < l → (wk k).grad x = (wk l).grad x := by
    rcases lt_trichotomy k l with h | rfl | h
    · filter_upwards [hpair k l hk h] with x hx h1 _
      simpa only [ite_eq_left h1] using hx
    · simp
    · filter_upwards [hpair l k hl h] with x hx _ h2
      simpa only [ite_eq_left h2] using hx.symm
  let levels := fun j : ℕ => (j : ℝ) + 1
  have hlevels (j : ℕ) : 0 < levels j := by dsimp [levels]; positivity
  let u₀ := _hu.aemeasurable.mk u
  let index := fun x => ⌈|u₀ x|⌉₊
  let g₀ := fun j => (Lp.aestronglyMeasurable (wk (levels j)).grad).mk (⇑(wk (levels j)).grad)
  let ZE := fun x => g₀ (index x) x
  let Z := fun x => WithLp.ofLp (ZE x)
  have hindex : Measurable index :=
    (continuous_abs.measurable.comp _hu.aemeasurable.measurable_mk).nat_ceil
  have hmE : Measurable ZE := by
    intro S hS
    have heq : ZE ⁻¹' S = ⋃ j, (index ⁻¹' {j}) ∩ (g₀ j ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, ZE]
      exact ⟨fun hx => ⟨index x, rfl, hx⟩, fun ⟨j, hj, hx⟩ => hj ▸ hx⟩
    rw [heq]
    exact MeasurableSet.iUnion fun j => (hindex (measurableSet_singleton j)).inter
      ((Lp.aestronglyMeasurable (wk (levels j)).grad).stronglyMeasurable_mk.measurable hS)
  have hZE (k : ℝ) (hk : 0 < k) :
      (wk k).grad =ᵐ[dx] fun x => if |u x| < k then ZE x else 0 := by
    have hcount := ae_all_iff.2 fun j => hpair' k (levels j) hk (hlevels j)
    have hgj := ae_all_iff.2 fun j : ℕ =>
      (Lp.aestronglyMeasurable (wk (levels j)).grad).ae_eq_mk
    filter_upwards [hcount, hgj, _hu.aemeasurable.ae_eq_mk, hpair k (k + 1) hk (by linarith)]
      with x hx hg hu' hvan
    by_cases h : |u x| < k
    · have hJ : |u x| < levels (index x) := by
        rw [hu']
        exact (Nat.le_ceil _).trans_lt (by dsimp [levels, index]; linarith)
      rw [ite_eq_left h, hx (index x) h hJ, hg (index x)]
    · simpa only [ite_eq_right h] using hvan
  have hZ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p)
      (hw : w.value =ᵐ[dx] fun x => trunc k hk (u x)) :
      w.grad =ᵐ[dx] fun x => if |u x| < k then ZE x else 0 :=
    (sobolev_grad_ae_eq (hw.trans (hW k hk).symm)).trans (hZE k hk)
  have heLp := uniform_truncation_gradient_bound P Ω hΩb _hΩc hΩL p hp hpn hν hM hC W
    hdx hwB test
  refine ⟨?_, Z, (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable.comp hmE, ?_, ?_, ?_⟩
  · intro k hk w hw
    refine ⟨integrable_norm_rpow w.grad, ?_⟩
    have heq : (fun x => ‖w.grad x‖ ^ p) =ᵐ[dx] fun x => ‖(wk k).grad x‖ ^ p :=
      (sobolev_grad_ae_eq (hw.trans (hW k hk).symm)).fun_comp (fun z => ‖z‖ ^ p)
    rw [integral_congr_ae heq]
    simpa only [max_eq_left hM] using energy k hk
  · intro k hk w hw
    filter_upwards [hZ k hk w hw] with x hx
    rw [hx]
    by_cases h : |u x| < k <;> simp [h, Z]
  · intro s hs hss
    obtain ⟨C, hC', h⟩ := heLp s hs hss
    refine ⟨C, hC', fun k hk w hw => ?_⟩
    rw [eLpNorm_congr_ae (sobolev_grad_ae_eq (hw.trans (hW k hk).symm))]
    exact h k hk
  · intro s hs hss
    obtain ⟨C, _, hC'⟩ := heLp s hs hss
    have hseq : ∀ᵐ x ∂dx, Tendsto (fun j : ℕ => (wk (levels j)).grad x) atTop (𝓝 (ZE x)) := by
      filter_upwards [ae_all_iff.2 fun j => hZE (levels j) (hlevels j)] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop |u x|)] with j hj
      exact ((hx j).trans (ite_eq_left hj)).symm
    have hMeasE : AEStronglyMeasurable ZE dx := hmE.aestronglyMeasurable
    have hEnorm : eLpNorm ZE (ENNReal.ofReal s) dx ≤ ENNReal.ofReal C :=
      Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun j => hC' (levels j) (hlevels j))
        (fun j => Lp.aestronglyMeasurable (wk (levels j)).grad) hMeasE hseq
    have hMemE : MemLp ZE (ENNReal.ofReal s) dx := by
      exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hs))).2
        (hEnorm.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨hMemE, fun V hV => ?_⟩
    refine (tendsto_eLpNorm_tail _hu.aemeasurable (by linarith) hMemE).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    refine eLpNorm_congr_ae ?_
    filter_upwards [hZ k hk (V k) (hV k hk)] with x hx
    change _ = (V k).grad x - ZE x
    rw [hx]
    by_cases h : |u x| < k <;> simp [h]

end PLaplace.Paper

end
