/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.CvLocal
import LeanPool.SolaUnique.Paper.Ratio.Setup.Test
import LeanPool.SolaUnique.Paper.Flux.Super.LinearEnergy
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Paper.Prelim.Finite.Local
import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension

/-!
# The band test against the two polar-data equations (`lem:setup#polar-test`)

The last sentence of clause (iii) of Lemma `lem:setup`, from its
proof: "Moreover, if `m` is carried by a polar set, then `∫_{Q'} b(ξ)·Dψ dx = 0` and
`∫_{Q'} b(ζ)·Dψ dx = 0`", for the tests `ψ = η χ_N(S) ℓ(t) Θ(U - V)` of (iii) with gradient
`(eq:Dpsi)`.

The identities `(eq:test-UV)` of the clause (iii) of `lem_setup`, word for word, in the setting
`IsRatioSetting` (`eq:UVS`), for every `N, η, ℓ, Θ` as in (iii); `ψ` and `Dψ` are written as
in `lem_setup` and `lem_setup.test`. `m` is the measure of (L2) (`IsLocalFluxLimitMeasure`); "`m`
carried by a polar set" is that `|m|` vanishes off a polar Borel set. The two identities include
the integrability of their integrands.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace

namespace PLaplace.Paper

private theorem supported_test_extension {n : ℕ} {Q Ω : Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hn : 0 < n) (hp : 1 < p)
    {ψ : (Fin n → ℝ) → ℝ} {Dψ : (Fin n → ℝ) → Fin n → ℝ}
    (hψ : MemSobolev Ω p Fact.out ψ Dψ)
    (hb : MemLp ψ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hc : HasCompactSupport ψ) (hK : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) :
    MemSobolev Q p Fact.out ψ ((Ω : Set (Fin n → ℝ)).indicator Dψ) ∧
      MemLp ψ ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        ∃ ψt, IsLocalQuasiContinuousRep Q p ψ ψt := by
  let Ωs : Set (Fin n → ℝ) := Ω
  have hψ0 (x : Fin n → ℝ) (hx : x ∉ Ωs) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (hK hs))
  -- Compact support gives zero trace and hence a Sobolev extension by zero.
  obtain ⟨w, hw, hwg⟩ := exists_sobolev_of_memSobolev Fact.out hψ
  have hw0 : w ∈ zeroTraceSubspace Ω p := by
    refine mem_zeroTraceSubspace_of_isCompact w hc hK ?_
    filter_upwards [hw] with x hx hxs
    exact hx.trans (image_eq_zero_of_notMem_tsupport hxs)
  obtain ⟨ext, hext⟩ := exists_zeroExtension Ω p
  let W := ext ⟨w, hw0⟩
  obtain ⟨hWv, hWg⟩ := hext ⟨w, hw0⟩
  change ⇑W.value =ᵐ[volume] Ωs.indicator ⇑w.value at hWv
  change ⇑W.grad =ᵐ[volume] Ωs.indicator ⇑w.grad at hWg
  have hav : ⇑W.value =ᵐ[volume] ψ := by
    refine hWv.trans ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hw] with x hx
    by_cases h : x ∈ Ωs
    · exact (indicator_of_mem h _).trans (hx h)
    · rw [indicator_of_notMem h, hψ0 x h]
  have hag : (fun x => WithLp.ofLp (W.grad x)) =ᵐ[volume] Ωs.indicator Dψ := by
    filter_upwards [hWg, (ae_restrict_iff' Ω.isOpen.measurableSet).1 hwg] with x hx hg
    rw [hx]
    by_cases h : x ∈ Ωs
    · rw [indicator_of_mem h, indicator_of_mem h]
      exact hg h
    · simp [indicator_of_notMem h]
  have hμ : volume.restrict (Q : Set (Fin n → ℝ)) ≤
      volume.restrict ((⊤ : Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have hW := memSobolev_of_sobolevSpace W
  have hvQ : ⇑W.value =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] ψ :=
    ae_mono Measure.restrict_le_self hav
  have hgQ : (fun x => WithLp.ofLp (W.grad x)) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
      Ωs.indicator Dψ := ae_mono Measure.restrict_le_self hag
  have hwQ := (P1_locJet_restrict (P4_memSobolevLoc Fact.out hW.1 hW.2.1 hW.2.2)
    (subset_univ (Q : Set (Fin n → ℝ)))).2.2
  have hψQ : MemSobolev Q p Fact.out ψ (Ωs.indicator Dψ) :=
    ⟨(hW.1.mono_measure hμ).ae_eq hvQ, (hW.2.1.mono_measure hμ).ae_eq hgQ,
      hasWeakGradient_congr_ae hwQ hvQ hgQ⟩
  have hbW : MemLp (Ωs.indicator ψ) ⊤ volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 hb
  have hbeq : Ωs.indicator ψ = ψ := by
    funext x
    by_cases h : x ∈ Ωs
    · exact indicator_of_mem h ψ
    · rw [indicator_of_notMem h, hψ0 x h]
  rw [hbeq] at hbW
  obtain ⟨f, _, hf, _⟩ := Capacity.exists_preciseRep hn hp W
  refine ⟨hψQ, hbW.mono_measure Measure.restrict_le_self, f, ?_, ae_mono Measure.restrict_le_self
    (hf.2.trans hav)⟩
  intro ε hε
  obtain ⟨G, ho, hcG, hcont⟩ := hf.1 ε hε
  exact ⟨G, ho, hcG, hcont.mono (fun x hx => ⟨mem_univ x, hx.2⟩)⟩

private theorem local_real_truncation_rep {n : ℕ} {Q : Opens (Fin n → ℝ)}
    {p : ℝ} (hp : 2 < p) (hpn : p < n) [Fact (1 ≤ p)]
    {v : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → Fin n → ℝ}
    (hv : MemSobolevLoc Q 1 le_rfl v H)
    (henergy : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ Q → ∃ C : ℝ,
      ∀ k : ℝ, ∀ hk : 0 < k, ∀ G : (Fin n → ℝ) → Fin n → ℝ,
        MemSobolevLoc Q 1 le_rfl (fun x => trunc k hk (v x)) G →
        IntegrableOn (fun x => len (G x) ^ p) K ∧ ∫ x in K, len (G x) ^ p ≤ C * k) :
    ∃ vt, IsLocalTruncationRep Q p v vt := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : 0 < p := by linarith
  have htrunc (k : ℝ) (hk : 0 < k) :
      ∃ G, MemSobolevLoc Q p hp1 (fun x => trunc k hk (v x)) G := by
    let G := fun x => if |v x| < k then H x else 0
    have h := trunc_locJet le_rfl k hk hv
    refine ⟨G, ?_, ?_, h.2.2⟩
    · intro V hVc hVQ
      let _ : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
        P4_isFiniteMeasure_restrict hVc
      refine MemLp.of_bound (h.1 V hVc hVQ).aestronglyMeasurable k (Eventually.of_forall fun x
          => ?_)
      exact (Real.norm_eq_abs _).le.trans (abs_trunc_le_height k hk (v x))
    · intro V hVc hVQ
      change MemLp G (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ)))
      have hm : AEStronglyMeasurable G (volume.restrict (V : Set (Fin n → ℝ))) :=
        (h.2.1 V hVc hVQ).aestronglyMeasurable
      obtain ⟨C, hC⟩ := henergy (closure (V : Set (Fin n → ℝ))) hVc hVQ
      have hI := (hC k hk G h).1.mono_set (subset_closure (s := (V : Set (Fin n → ℝ))))
      have hI' : Integrable (fun x => ‖G x‖ ^ p) (volume.restrict (V : Set (Fin n → ℝ))) :=
        hI.mono' (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_len _) hp0.le)
      exact (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top).1
        (by simpa only [ENNReal.toReal_ofReal hp0.le] using hI')
  obtain ⟨ut, hu, hfin⟩ := lem_finite.local p hp hpn Q v hv.1 htrunc
  have hlin : ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ Q → ∃ C : ℝ,
      ∀ (k : ℝ) (hk : 0 < k), 1 ≤ k → ∀ G : (Fin n → ℝ) → Fin n → ℝ,
        MemSobolevLoc Q p hp1 (fun x => trunc k hk (v x)) G →
        ∫ x in K, len (G x) ^ p ≤ C * (1 + k) := by
    intro K hK hKQ
    obtain ⟨C, hC⟩ := henergy K hK hKQ
    refine ⟨max C 0, fun k hk _ G hG => ?_⟩
    have hG₁ : MemSobolevLoc Q 1 le_rfl (fun x => trunc k hk (v x)) G := by
      refine ⟨?_, ?_, hG.2.2⟩
      · intro V hVc hVQ
        let _ : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
          P4_isFiniteMeasure_restrict hVc
        exact (hG.1 V hVc hVQ).mono_exponent (ENNReal.ofReal_le_ofReal hp1)
      · intro V hVc hVQ
        let _ : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
          P4_isFiniteMeasure_restrict hVc
        exact (hG.2.1 V hVc hVQ).mono_exponent (ENNReal.ofReal_le_ofReal hp1)
    have hw := (hC k hk G hG₁).2
    exact hw.trans (mul_le_mul (le_max_left _ _) (by linarith) hk.le (le_max_right _ _))
  -- The extended-real representative can be made real-valued off its polar exceptional set.
  have hfinite := (hfin hlin).2
  refine ⟨fun x => (ut x).toReal, fun k hk f hf => ?_⟩
  have hqe := Capacity.qe_eq_of_ae_eq (by linarith : 1 < p) Q (hu k hk).1 hf.1
    ((hu k hk).2.trans hf.2.symm)
  unfold QuasiEverywhereOn at hqe hfinite ⊢
  refine isPolar_mono ?_ (isPolar_union (by linarith : 1 < p) hqe hfinite)
  rintro x ⟨hx, hfail⟩
  by_cases hfx : ut x ≠ ⊤ ∧ ut x ≠ ⊥
  · left
    refine ⟨hx, fun he => hfail ?_⟩
    have heq : (((ut x).toReal : ℝ) : EReal) = ut x := EReal.coe_toReal hfx.1 hfx.2
    change (max ((-k : ℝ) : EReal) (min (k : EReal) (ut x))).toReal = f x at he
    rw [← heq] at he
    rw [← EReal.coe_strictMono.monotone.map_min, ← EReal.coe_strictMono.monotone.map_max,
      EReal.toReal_coe, min_comm k] at he
    exact he
  · exact Or.inr ⟨hx, hfx⟩

private theorem compact_plateau (M : ℝ) :
    ∃ f : ℝ → ℝ, IsLipc f ∧ ∀ s : ℝ, |s| < M → f s = 1 ∧ deriv f s = 0 := by
  let f : ℝ → ℝ := fun s => min (max (M + 1 - |s|) 0) 1
  have hL : LipschitzWith 1 (fun s : ℝ => M + 1 - |s|) := by
    refine lipschitzWith_iff_dist_le_mul.2 fun x y => ?_
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show (M + 1 - |x|) - (M + 1 - |y|) = |y| - |x| by ring]
    exact (abs_abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm _ _)
  have heq (s : ℝ) (hs : |s| < M) : f s = 1 :=
    min_eq_right ((show 1 ≤ M + 1 - |s| by linarith).trans (le_max_left _ _))
  refine ⟨f, ⟨⟨1, (hL.max_const 0).min_const 1⟩, ?_⟩, fun s hs => ⟨heq s hs, ?_⟩⟩
  · refine HasCompactSupport.intro (K := Icc (-(M + 1)) (M + 1)) isCompact_Icc fun s hs => ?_
    have h : M + 1 ≤ |s| := by
      by_contra! h
      exact hs (abs_le.mp h.le)
    change min (max (M + 1 - |s|) 0) 1 = 0
    rw [max_eq_right (by linarith), min_eq_left zero_le_one]
  · refine ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
    have hmem : {x : ℝ | |x| < M} ∈ 𝓝 s :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hs
    exact eventuallyEq_of_mem hmem heq

/-- `lem:setup#polar-test`: in the setting `eq:UVS`, if `m` is carried by a
polar set, then `∫_{Q'} b(ξ)·Dψ dx = 0` and `∫_{Q'} b(ζ)·Dψ dx = 0` for every test `ψ` of
`lem:setup` (iii). -/
theorem lem_setup.polar_test {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ)
    (hI : 2 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ)
    (v₁ v₂ : (Fin n → ℝ) → ℝ) (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ))
    (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (u₁ u₂ : (Fin n → ℝ) → EReal) (cStar : ℝ)
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ (N : ℝ) (hN : 1 ≤ N) (η : (Fin n → ℝ) → ℝ), (∃ K : NNReal, LipschitzWith K η) →
      HasCompactSupport η → tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
      ∀ ℓ : ℝ → ℝ, (∃ K : NNReal, LipschitzOnWith K ℓ (Set.Icc 0 1)) →
      ∀ Θ : ℝ → ℝ, (∃ K : NNReal, LipschitzWith K Θ) →
        let χ : ℝ → ℝ := evenCutoffN N (zero_lt_one.trans_le hN)
        let Dψ : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
          (χ (ratioS v₁ v₂ cStar x) * ℓ (ratioT v₁ v₂ cStar x) *
              Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) • WithLp.ofLp (smoothGradient η x) -
            ((1 / N) * (ratioBand Q' v₁ v₂ cStar N hN).indicator (fun _ => (1 : ℝ)) x * η x *
              ℓ (ratioT v₁ v₂ cStar x) * Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) •
              (ratioXi H₁ x + ratioZeta H₂ x) +
            (η x * χ (ratioS v₁ v₂ cStar x)) •
              ((deriv ℓ (ratioT v₁ v₂ cStar x) * Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) •
                  ((ratioS v₁ v₂ cStar x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x) +
                (ℓ (ratioT v₁ v₂ cStar x) * deriv Θ (ratioU v₁ cStar x - ratioV v₂ cStar x)) •
                  (ratioXi H₁ x - ratioZeta H₂ x))
        ∀ m : Radon.LocalSigned Q, IsLocalFluxLimitMeasure Q mSeq m →
          (∃ E : Set Q, MeasurableSet E ∧ IsPolar p (Subtype.val '' E) ∧
            m.pos Eᶜ = 0 ∧ m.neg Eᶜ = 0) →
          (IntegrableOn (fun x => dot (b x (ratioXi H₁ x)) (Dψ x)) (Q' : Set (Fin n → ℝ)) ∧
            ∫ x in (Q' : Set (Fin n → ℝ)), dot (b x (ratioXi H₁ x)) (Dψ x) = 0) ∧
          (IntegrableOn (fun x => dot (b x (ratioZeta H₂ x)) (Dψ x)) (Q' : Set (Fin n → ℝ)) ∧
            ∫ x in (Q' : Set (Fin n → ℝ)), dot (b x (ratioZeta H₂ x)) (Dψ x) = 0) := by
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  dsimp only
  intro N hN η hη hηc hηQ ℓ hℓ Θ hΘ m hm hpolar
  have hp1 : 1 ≤ p := Fact.out
  have hn : 0 < n := by
    have hn' : 0 < (n : ℝ) := by linarith
    exact_mod_cast hn'
  have hQ'Q : (Q' : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hset.closure_subset
  have hN0 : 0 < N := by linarith
  let U := ratioU v₁ cStar
  let V := ratioV v₂ cStar
  let S := ratioS v₁ v₂ cStar
  let t := ratioT v₁ v₂ cStar
  let χ := evenCutoffN N hN0
  let ψ := fun x => η x * χ (S x) * ℓ (t x) * Θ (U x - V x)
  let Dψ := fun x =>
    (χ (S x) * ℓ (t x) * Θ (U x - V x)) • WithLp.ofLp (smoothGradient η x) -
      ((1 / N) * (ratioBand Q' v₁ v₂ cStar N hN).indicator (fun _ => (1 : ℝ)) x *
        η x * ℓ (t x) * Θ (U x - V x)) • (H₁ x + H₂ x) +
      (η x * χ (S x)) •
        ((deriv ℓ (t x) * Θ (U x - V x)) • ((S x)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ x) +
          (ℓ (t x) * deriv Θ (U x - V x)) • (H₁ x - H₂ x))
  let DψQ := (Q' : Set (Fin n → ℝ)).indicator Dψ
  obtain ⟨hψ, hψTop, hψc, hψQ'⟩ :=
    lem_setup.test Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar hset
      N hN η hη hηc hηQ ℓ hℓ Θ hΘ
  change MemSobolev Q' p hp1 ψ Dψ at hψ
  obtain ⟨hw, hwTop, ψt, hψt⟩ :=
    supported_test_extension (Q := Q) hn (by linarith : 1 < p) hψ hψTop hψc hψQ'
  have hsupp : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (Q : Set (Fin n → ℝ)) ∧
      ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → ψ x = 0 :=
    ⟨tsupport ψ, hψc, hψQ'.trans hQ'Q, Eventually.of_forall
      fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
  have hdec : IsLocalCapacitaryDecomposition p m.pos 0 m.pos := by
    obtain ⟨E, hE, hEp, hpos, _⟩ := hpolar
    exact ⟨by simp, by simp, E, hE, hEp, hpos⟩
  -- The plateau contains the values of either solution wherever the sum cutoff contributes.
  let M := 2 * N + |cStar| + 1
  obtain ⟨f, hf, hfEq⟩ := compact_plateau M
  have hvanish (x : Fin n → ℝ) (hx : 2 * N ≤ S x) : ψ x = 0 ∧ Dψ x = 0 := by
    have hχ : χ (S x) = 0 :=
      (evenCutoff_spec N N hN0 hN0).2.2.1 (S x) (by linarith [le_abs_self (S x)])
    have hxBand : x ∉ ratioBand Q' v₁ v₂ cStar N hN := fun h => not_lt_of_ge hx h.2.2
    simp only [ψ, Dψ, hχ, indicator_of_notMem hxBand, mul_zero, zero_mul, zero_smul, sub_zero,
        add_zero,
      and_self]
  have hflux (i : Fin I) (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → Fin n → ℝ)
      (hv : IsLocalFluxLimit Q p hp hpn (vSeq i) v H)
      (hrange : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)), S x < 2 * N → |v x| < M) :
      IntegrableOn (fun x => dot (b x (H x)) (Dψ x)) (Q' : Set (Fin n → ℝ)) ∧
        ∫ x in (Q' : Set (Fin n → ℝ)), dot (b x (H x)) (Dψ x) = 0 := by
    have hV : MemSobolevLoc Q 1 le_rfl v H := by
      obtain ⟨_, _, h, _⟩ := hv
      exact (h 1 le_rfl (by linarith [(sStar_spec n p hp hpn).1])).1
    have henergy (K : Set (Fin n → ℝ)) (hK : IsCompact K) (hKQ : K ⊆ Q) :
        ∃ C : ℝ, ∀ k : ℝ, ∀ hk : 0 < k, ∀ G : (Fin n → ℝ) → Fin n → ℝ,
          MemSobolevLoc Q 1 le_rfl (fun x => trunc k hk (v x)) G →
          IntegrableOn (fun x => len (G x) ^ p) K ∧ ∫ x in K, len (G x) ^ p ≤ C * k := by
      obtain ⟨C, _, hC⟩ := lem_super.linear_energy Q p hp hpn b I (by omega) mSeq vSeq
        hset.localFlux hset.nonneg i v H hv K hK hKQ
      exact ⟨C, hC⟩
    obtain ⟨vt, hvt⟩ := local_real_truncation_rep hp hpn hV henergy
    obtain ⟨hi, _, hzero⟩ :=
      (lem_cv_local Q p hp hpn b I (by omega) mSeq vSeq hset.localFlux hset.nonneg hset.recession
        m hm i v H hv).2.2 0 m.pos hdec vt hvt f hf ψ DψQ hw hwTop hsupp ψt hψt
    rw [integral_zero_measure] at hzero
    have hrangeQ : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)),
        x ∈ (Q' : Set (Fin n → ℝ)) → S x < 2 * N → |v x| < M := by
      rw [← Measure.restrict_restrict_of_subset hQ'Q] at hrange
      exact (ae_restrict_iff' Q'.isOpen.measurableSet).1 hrange
    have hD : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)),
        (deriv f (v x) * ψ x) • H x + f (v x) • DψQ x = DψQ x := by
      filter_upwards [hrangeQ] with x hx
      by_cases hxQ' : x ∈ (Q' : Set (Fin n → ℝ))
      · by_cases hxS : S x < 2 * N
        · obtain ⟨hfv, hfd⟩ := hfEq (v x) (hx hxQ' hxS)
          simp only [hfv, hfd, zero_mul, zero_smul, one_smul, zero_add]
        · obtain ⟨hψx, hDx⟩ := hvanish x (le_of_not_gt hxS)
          have hψQx : DψQ x = 0 := (indicator_of_mem hxQ' Dψ).trans hDx
          simp only [hψx, hψQx, mul_zero, zero_smul, smul_zero, add_zero]
      · have hvx : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxQ' (hψQ' h)
        have hψQx : DψQ x = 0 := indicator_of_notMem hxQ' Dψ
        simp only [hvx, hψQx, mul_zero, zero_smul, smul_zero, add_zero]
    have hpair := hD.mono (fun x hx => congrArg (dot (b x (H x))) hx)
    have hiQ : IntegrableOn (fun x => dot (b x (H x)) (DψQ x)) (Q : Set (Fin n → ℝ)) :=
      hi.congr hpair
    have hzeroQ : ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (H x)) (DψQ x) = 0 :=
      (integral_congr_ae hpair).symm.trans hzero
    have hcongr : (fun x => dot (b x (H x)) (DψQ x)) =ᵐ[
        volume.restrict (Q' : Set (Fin n → ℝ))] (fun x => dot (b x (H x)) (Dψ x)) := by
      filter_upwards [ae_restrict_mem Q'.isOpen.measurableSet] with x hx
      dsimp only [DψQ]
      rw [indicator_of_mem hx]
    refine ⟨(hiQ.mono_set hQ'Q).congr hcongr, (integral_congr_ae hcongr).symm.trans ?_⟩
    have hvanishes (x : Fin n → ℝ) (hx : x ∈ (Q : Set (Fin n → ℝ)) \ (Q' : Set (Fin n → ℝ))) :
        dot (b x (H x)) (DψQ x) = 0 := by
      dsimp only [DψQ]
      rw [indicator_of_notMem hx.2]
      simp [dot]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hQ'Q
      hvanishes).symm.trans hzeroQ
  have hleft : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)), S x < 2 * N → |v₁ x| < M := by
    filter_upwards [hset.ae_bounds] with x hx hs
    have hu : 1 ≤ v₁ x + cStar := hx.1
    have hv : 1 ≤ v₂ x + cStar := hx.2.1
    change v₁ x + cStar + (v₂ x + cStar) < 2 * N at hs
    apply abs_lt.mpr
    dsimp [M]
    constructor <;> linarith [le_abs_self cStar, neg_abs_le cStar]
  have hright : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)), S x < 2 * N → |v₂ x| < M := by
    filter_upwards [hset.ae_bounds] with x hx hs
    have hu : 1 ≤ v₁ x + cStar := hx.1
    have hv : 1 ≤ v₂ x + cStar := hx.2.1
    change v₁ x + cStar + (v₂ x + cStar) < 2 * N at hs
    apply abs_lt.mpr
    dsimp [M]
    constructor <;> linarith [le_abs_self cStar, neg_abs_le cStar]
  exact ⟨hflux ⟨0, by omega⟩ v₁ H₁ hset.limit₁ hleft,
    hflux ⟨1, by omega⟩ v₂ H₂ hset.limit₂ hright⟩

end PLaplace.Paper

end
