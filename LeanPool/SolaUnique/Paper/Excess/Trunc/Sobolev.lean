/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Trunc.TruncationGradients
public import LeanPool.SolaUnique.Paper.Excess.Trunc.SobolevValueLimit
public import LeanPool.SolaUnique.Paper.Prelim.Finite.Consistent
public import LeanPool.SolaUnique.Paper.Prelim.Finite.Vanishing
public import LeanPool.SolaUnique.Paper.Prelim.Qc.BorelVersion
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Limit
public import LeanPool.SolaUnique.Library.Common.Flux
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Trunc: Sobolev -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ENNReal ContDiff

namespace PLaplace.Paper

private theorem truncRepOn_mono {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    (P : Problem) {w : SobolevSpace Ω p} {f : (Fin n → ℝ) → ℝ}
    (h : IsQuasiRepOn p Problem.neumann Ω hb hL w f) : IsQuasiRepOn p P Ω hb hL w f := by
  have hsub : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
    cases P
    · exact subset_closure
    · exact le_rfl
  refine ⟨?_, h.2.1, ?_⟩
  · intro ε hε
    obtain ⟨O, hO, hcap, hcont⟩ := h.1 ε hε
    exact ⟨O, hO, hcap, hcont.mono (Set.sdiff_subset_sdiff_left hsub)⟩
  · intro W F hW hF
    have hh := h.2.2 W F hW hF
    unfold QuasiEverywhereOn at hh ⊢
    refine isPolar_mono ?_ hh
    rintro x ⟨hx, hne⟩
    exact ⟨hsub hx, hne⟩

private theorem truncRepOn_congr {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {P : Problem}
    {hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {w : SobolevSpace Ω p} {f g : (Fin n → ℝ) → ℝ} (h : IsQuasiRepOn p P Ω hb hL w f)
    (heq : QuasiEverywhereOn p (P.carrier Ω) (fun x => f x = g x)) :
    IsQuasiRepOn p P Ω hb hL w g := by
  let E := {x | x ∈ P.carrier Ω ∧ f x ≠ g x}
  have hE : IsPolar p E := heq
  have hΩ : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
    cases P
    · exact le_rfl
    · exact subset_closure
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨O, hO, hOc, hcont⟩ := h.1 (ε / 2) (half_pos hε)
    have hε' : capacity p E < ENNReal.ofReal (ε / 2) := by
      rw [show capacity p E = 0 from hE]
      exact ENNReal.ofReal_pos.2 (half_pos hε)
    rw [Capacity.wholeCap_eq_iInf_open hp E] at hε'
    obtain ⟨U, hU⟩ := iInf_lt_iff.1 hε'
    obtain ⟨hUo, hU⟩ := iInf_lt_iff.1 hU
    obtain ⟨hEU, hUc⟩ := iInf_lt_iff.1 hU
    refine ⟨O ∪ U, hO.union hUo, ?_, ?_⟩
    · apply (capacity_union_le hp O U).trans_lt
      have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
      exact (ENNReal.add_lt_add hOc hUc).trans_eq hsum
    · apply (hcont.mono (show P.carrier Ω \ (O ∪ U) ⊆ P.carrier Ω \ O from
      fun _ hx => ⟨hx.1, fun hO' => hx.2 (Or.inl hO')⟩)).congr
      intro x hx
      by_contra hne
      exact hx.2 (Or.inr (hEU ⟨hx.1, Ne.symm hne⟩))
  · have hnull : volume E = 0 := le_antisymm
      ((Capacity.volume_le_wholeCap hp E).trans_eq hE) zero_le
    have hnull' : (volume.restrict (Ω : Set (Fin n → ℝ))) E = 0 :=
      le_antisymm ((Measure.le_iff'.1 Measure.restrict_le_self E).trans_eq hnull) zero_le
    have hae : g =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
        (ae_iff (p := fun x => x ∉ E)).2 (by simpa only [not_not, Set.ofPred_mem_eq] using
            hnull')] with x hx hx'
      by_contra hne
      exact hx' ⟨hΩ hx, Ne.symm hne⟩
    exact hae.trans h.2.1
  · intro W F hW hF
    have hh := h.2.2 W F hW hF
    unfold QuasiEverywhereOn at hh ⊢
    refine isPolar_mono ?_ (isPolar_union hp hE hh)
    rintro x ⟨hx, hne⟩
    by_cases hfg : f x = g x
    · exact Or.inr ⟨hx, fun he => hne (hfg.symm.trans he)⟩
    · exact Or.inl ⟨hx, hfg⟩

private theorem truncValueRealLimit {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {u : (Fin n → ℝ) → ℝ}
    (hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ)))) (W : ℝ → ↥(P.testSubmodule Ω p))
    (hW : ∀ (k : ℝ) (hk : 0 < k),
      (W k : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => trunc k hk (u x)) :
    Tendsto (fun k : ℝ => eLpNorm (fun x => (W k : SobolevSpace Ω p).value x - u x)
      1 (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
  let dx := volume.restrict (Ω : Set (Fin n → ℝ))
  let F := fun (k : ℝ) x => if hk : 0 < k then trunc k hk (u x) - u x else 0
  have hFm (k : ℝ) : AEStronglyMeasurable (F k) dx := by
    by_cases hk : 0 < k
    · have heq : F k = (trunc k hk ∘ u) - u := funext fun x => dite_eq_left hk
      rw [heq]
      exact ((continuous_trunc k hk).comp_aestronglyMeasurable
        hu.aestronglyMeasurable).sub hu.aestronglyMeasurable
    · simpa [F, hk] using (aestronglyMeasurable_const (b := (0 : ℝ)) (μ := dx))
  have hlim : Tendsto (fun k : ℝ => ∫⁻ x, ‖F k x‖ₑ ∂dx) atTop (𝓝 0) := by
    have hI := tendsto_lintegral_filter_of_dominated_convergence' (l := (atTop : Filter ℝ))
      (fun x => ‖u x‖ₑ)
      (Eventually.of_forall fun k => (hFm k).eNorm) ?_
      (show (∫⁻ x, ‖u x‖ₑ ∂dx) ≠ ⊤ from hu.hasFiniteIntegral.ne) (f := fun _ => 0) ?_
    · simpa only [lintegral_zero] using hI
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      exact Eventually.of_forall fun x => by
        simp only [F, dite_eq_left hk, ← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (T6_abs_trunc_sub_le k hk (u x))
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop |u x|] with k hk
        have hk' := (abs_nonneg _).trans_lt hk
        simp [F, hk', T6_trunc_eq_self k hk' hk.le])
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  have heq : F k =ᵐ[dx] (fun x => (W k : SobolevSpace Ω p).value x - u x) := by
    filter_upwards [hW k hk] with x hx
    simp only [F, dite_eq_left hk, hx]
  rw [← eLpNorm_congr_ae heq, eLpNorm_one_eq_lintegral_eNorm (hFm k)]

private theorem truncFluxLp {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p ν Λ : ℝ}
    (hp : 2 < p) (hpn : p < n) (hν : 0 < ν) (hνΛ : ν < Λ)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} (ha : IsCaratheodory Ω a)
    (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a) {G : (Fin n → ℝ) → Fin n → ℝ}
    (hG : ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      MemLp (fun x => (WithLp.toLp 2 (G x) : EuclideanSpace ℝ (Fin n)))
        (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (q : ℝ) (hq : 1 ≤ q) (hqn : q < (n : ℝ) / ((n : ℝ) - 1)) :
    MemLp (fun x => a x (G x)) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 1 ≤ (p - 1) * q := by nlinarith
  have hsq : (p - 1) * q < sStar n p hp hpn := by
    unfold sStar
    calc
      _ < (p - 1) * ((n : ℝ) / ((n : ℝ) - 1)) := mul_lt_mul_of_pos_left hqn hp1
      _ = _ := by ring
  have hMG := hG ((p - 1) * q) hq1 hsq
  have hm := aestronglyMeasurable_comp_of_caratheodory ha.1 ha.2
    ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable hMG.aestronglyMeasurable)
  have he : ENNReal.ofReal ((p - 1) * q) / ENNReal.ofReal (p - 1) = ENNReal.ofReal q := by
    rw [mul_comm, ENNReal.ofReal_mul (by linarith : 0 ≤ q),
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hp1).ne' ENNReal.ofReal_ne_top]
  have hpow := hMG.norm_rpow_div (q := ENNReal.ofReal (p - 1))
    (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp1.le, he] at hpow
  refine (((memLp_const (1 : ℝ)).add hpow).const_mul Λ).mono' hm ?_
  filter_upwards [hg] with x hx
  have h := (hx (G x) 0 0).1
  calc
    ‖a x (G x)‖ ≤ len (a x (G x)) := norm_le_len _
    _ ≤ Λ * (1 + len (G x) ^ (p - 1)) := h
    _ = _ := by rw [Pi.add_apply, norm_toLp_eq_len]

/-- `lem:trunc#sobolev`: energy, Sobolev reconstruction, subcritical flux integrability, and
quasi-everywhere finiteness. -/
theorem lem_trunc.sobolev {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    -- (ts1), first sentence
    (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      ν * ∫ x in (Ω : Set (Fin n → ℝ)), ‖w.grad x‖ ^ p ≤ k * M₀) ∧
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      -- (ts1): `ū ∈ W^{1,s}(Ω)` with gradient `G`, `1 ≤ s < s*`
      (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G) ∧
      -- (ts1): `ū ∈ W₀^{1,s}(Ω)` in the Dirichlet problem
      (P = Problem.dirichlet → ∀ (s : ℝ) [Fact (1 ≤ s)], s < sStar n p hp hpn →
        ∃ v ∈ zeroTraceSubspace Ω s,
          v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      -- (ts1): `DT_k ū = 1_{|ū| < k} Dū`
      (∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => if |u x| < k then G x else 0) ∧
      -- (ts1): `a(·, Dū) ∈ L^q`, `1 ≤ q < n/(n-1)`
      (∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
        MemLp (fun x => a x (G x)) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      -- (ts1): `ū~` is finite q.e. on `𝓜`
      (∃ ut : (Fin n → ℝ) → ℝ, Measurable ut ∧
        ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
          w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
          IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x))) := by
  classical
  choose v hv _ using fun k hk => _hT k hk
  let W : ℝ → ↥(P.testSubmodule Ω p) := fun k => if hk : 0 < k then v k hk else 0
  have hW (k : ℝ) (hk : 0 < k) : (W k : SobolevSpace Ω p).value =ᵐ[
      volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x) := by
    simpa only [W, dite_eq_left hk] using hv k hk
  obtain ⟨henergy, G, _, hgrad, _, hconv⟩ :=
    lem_trunc.truncation_gradients P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
      u _hu M₀ _hT m _hm
  obtain ⟨hSob, hZero⟩ := lem_trunc.sobolev_value_limit P Ω hΩb _hΩc hΩL p hp hpn
    u _hu W hW (truncValueRealLimit _hu W hW) G (fun s hs hss =>
      ⟨(hconv s hs hss).1, (hconv s hs hss).2 (fun k => W k) hW⟩)
  refine ⟨fun k hk w hw => (henergy k hk w hw).2, G, hSob, hZero, hgrad,
    truncFluxLp Ω hΩb hp hpn hν hνΛ _ha _hgrowth (fun s hs hss => (hconv s hs hss).1), ?_⟩
  obtain ⟨b, hb, hB⟩ :=
    (eq_T_eq P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0
      u _hu M₀ _hT).2.2
  have hExists (k : ℝ) (hk : 0 < k) : ∃ w : SobolevSpace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x) :=
    ⟨W k, hW k hk⟩
  obtain ⟨vE, hVE⟩ := lem_finite.consistent p hp hpn Ω hΩb _hΩc hΩL u _hu hExists
  have hVfin := (lem_finite.vanishing p hp hpn Ω hΩb _hΩc hΩL u _hu hExists vE hVE
    ⟨M₀ / ν, fun k hk hk₁ w hw => ?_⟩).2
  · have hBv (j : ℕ) :
        QuasiEverywhereOn p (P.carrier Ω) fun x =>
          (max ((-((j : ℝ) + 1) : ℝ) : EReal) (min (((j : ℝ) + 1 : ℝ) : EReal) (b x))).toReal =
          (max ((-((j : ℝ) + 1) : ℝ) : EReal) (min (((j : ℝ) + 1 : ℝ) : EReal) (vE x))).toReal := by
      let k : ℝ := (j : ℝ) + 1
      have hk : 0 < k := by dsimp [k]; positivity
      have hwB : MemLp (W k : SobolevSpace Ω p).value ⊤
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
        refine memLp_top_of_bound (Lp.aestronglyMeasurable _) k ?_
        filter_upwards [hW k hk] with x hx
        rw [hx, Real.norm_eq_abs]
        exact abs_trunc_le_height k hk _
      obtain ⟨f, _, _, _, huniq⟩ :=
        lem_qc.borel_version p hp hpn P Ω hΩb _hΩc hΩL (W k) hwB
      have hbf := huniq _ (hB k hk (W k) (hW k hk))
      have hvf := huniq _ (truncRepOn_mono P (hVE k hk (W k) (hW k hk)))
      unfold QuasiEverywhereOn at hbf hvf ⊢
      refine isPolar_mono ?_ (isPolar_union (by linarith) hbf hvf)
      rintro x ⟨hx, hne⟩
      by_cases he : f x =
          (max ((-k : ℝ) : EReal) (min (k : EReal) (b x))).toReal
      · exact Or.inr ⟨hx, fun hf => hne (he.symm.trans hf)⟩
      · exact Or.inl ⟨hx, he⟩
    have hbv : QuasiEverywhereOn p (P.carrier Ω) (fun x => b x = vE x) := by
      unfold QuasiEverywhereOn at hBv ⊢
      refine isPolar_mono ?_ (isPolar_iUnion (by linarith) hBv)
      rintro x ⟨hx, hne⟩
      by_contra hx'
      apply hne
      exact DMOP.DP1_eq_of_clip fun j => by
        by_contra hj
        exact hx' (Set.mem_iUnion.2 ⟨j, hx, hj⟩)
    let ut := fun x => (b x).toReal
    refine ⟨ut, measurable_ereal_toReal.comp hb, ?_⟩
    intro k hk w hw
    refine truncRepOn_congr (by linarith) (hB k hk w hw) ?_
    have hsub : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
      cases P
      · exact subset_closure
      · exact le_rfl
    unfold QuasiEverywhereOn at hbv hVfin ⊢
    refine isPolar_mono ?_ (isPolar_union (by linarith) hbv hVfin)
    rintro x ⟨hx, hne⟩
    by_cases he : b x = vE x
    · right
      refine ⟨hsub hx, fun ht => hne ?_⟩
      have hbReal : (ut x : EReal) = b x :=
        EReal.coe_toReal (he ▸ ht.1) (he ▸ ht.2)
      change (max ((-k : ℝ) : EReal) (min (k : EReal) (b x))).toReal = trunc k hk (ut x)
      rw [← hbReal, DMOP.DP1_clip_coe hk, EReal.toReal_coe]
    · exact Or.inl ⟨hx, he⟩
  · have hEn := (henergy k hk w hw).2
    have hM : 0 ≤ M₀ := by
      have hnon : 0 ≤ ν * ∫ x in (Ω : Set (Fin n → ℝ)), ‖w.grad x‖ ^ p := by
        exact mul_nonneg hν.le (integral_nonneg fun _ => by positivity)
      exact nonneg_of_mul_nonneg_right (hnon.trans hEn) hk
    calc
      _ ≤ (k * M₀) / ν := (le_div_iff₀ hν).2 (by simpa only [mul_comm ν] using hEn)
      _ ≤ M₀ / ν * (1 + k) := by
        have : 0 ≤ M₀ / ν := div_nonneg hM hν.le
        rw [mul_div_assoc]
        nlinarith

end PLaplace.Paper

end
