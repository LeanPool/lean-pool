/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.ExitTightness
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.SupConvMeasurable
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetQuadrangleLimit

/-! # Limit-side localization and convergence of the prelimit (memo SH12, SH13)

Setting: on one probability space, `R` is Brownian with diffusion coefficient `2` and drift `a`,
`W n` is a family of `n + 1` independent standard rows with preliminary Airy sheet `S_n`, and
`S_n → S` uniformly on compacts in probability.

* `farBelow_prob` (SH12): the bound of `exit_tightness` passes to the limit `S`.
* `ae_mem_goodPair`: hence `(R, S) ∈ GoodPair` almost surely.
* `prelimHorizon_tendsto` (SH13): for each `y`, the prelimit composition
  `sup {R x + S_n (x, y) : x in the physical range}` tends to `(R ◇ S)(y)` in probability. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace KPZIdentification.StationaryHorizon

open PathLaws PathLaws.DL

universe u

/-- The physical range of starts for the end `y`, with `n + 1` rows. -/
@[expose] def sheetDomain (n : ℕ) (y : ℝ) : Set ℝ :=
  {x | airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
    rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y}

/-- The prelimit composition of a path with the preliminary Airy sheet of the rows `W`. -/
@[expose] noncomputable def prelimHorizon (n : ℕ) (f : C(ℝ, ℝ)) (W : RowProfiles n) (y : ℝ) : ℝ :=
  sSup (convIntegrand f (preliminaryAirySheet W) y '' sheetDomain n y)

theorem eventually_sheetDomain (M y : ℝ) :
    ∀ᶠ n in atTop, ∀ x ≤ M, x ∈ sheetDomain n y := by
  obtain ⟨N₀, hN₀⟩ := eventually_scale_ge (1 + 2 * (|M| + |y|))
  filter_upwards [eventually_ge_atTop N₀] with n hn x hx
  have hs := hN₀ n hn
  have h1 := abs_nonneg M
  have h2 := abs_nonneg y
  simp only [sheetDomain, mem_ofPred_eq, airySheetPhysicalStart_eq_scale,
    rescaledMelonTime_eq_scale]
  set s := rescaledMelonScale ⟨n + 1, Nat.succ_pos n⟩
  have hs2 : 2 * (|M| + |y|) ≤ s ^ 2 := by nlinarith
  have hpos : 0 < s ^ 2 := by nlinarith
  rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  linarith [le_abs_self M, neg_abs_le y]

/-- Deterministic comparison of the prelimit composition and `f ◇ S` at `y`. -/
theorem prelimHorizon_close {n : ℕ} {f : C(ℝ, ℝ)} {W : RowProfiles n} {S : C(ℝ × ℝ, ℝ)}
    {y M δ : ℝ} (hM : 0 ≤ M) (hdom : ∀ x ≤ M, x ∈ sheetDomain n y)
    (hfar : ∀ x, M < |x| → x ∈ sheetDomain n y →
      convIntegrand f (preliminaryAirySheet W) y x ≤
        convIntegrand f (preliminaryAirySheet W) y 0)
    (hfarS : FarBelow f S y M)
    (hclose : ∀ x ∈ Icc (-M) M, |preliminaryAirySheet W (x, y) - S (x, y)| ≤ δ) :
    |prelimHorizon n f W y - supConv f S y| ≤ δ := by
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, hM⟩
  obtain ⟨x₁, hx₁, hm₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩
    (f := convIntegrand f (preliminaryAirySheet W) y)
    (by unfold convIntegrand; fun_prop)
  obtain ⟨x₂, hx₂, hm₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩
    (f := convIntegrand f S y) (by unfold convIntegrand; fun_prop)
  have e₁ : prelimHorizon n f W y = convIntegrand f (preliminaryAirySheet W) y x₁ := by
    refine IsGreatest.csSup_eq ⟨⟨x₁, hdom _ hx₁.2, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : M < |x|
    · exact (hfar x h hx).trans (hm₁ h0)
    · exact hm₁ (abs_le.1 (not_lt.1 h))
  have e₂ : supConv f S y = convIntegrand f S y x₂ := by
    refine IsGreatest.csSup_eq ⟨⟨x₂, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases h : M < |x|
    · exact (hfarS x h).trans (hm₂ h0)
    · exact hm₂ (abs_le.1 (not_lt.1 h))
  have i₁ := hm₁ hx₂
  have i₂ := hm₂ hx₁
  have j₁ := abs_le.1 (hclose x₁ hx₁)
  have j₂ := abs_le.1 (hclose x₂ hx₂)
  simp only [mem_ofPred_eq, convIntegrand] at i₁ i₂ e₁ e₂
  rw [e₁, e₂, abs_le]
  constructor <;> linarith [j₁.1, j₁.2, j₂.1, j₂.2]

theorem FarBelow.mono {f : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} {y M M' : ℝ} (h : FarBelow f S y M)
    (hM : M ≤ M') : FarBelow f S y M' := fun x hx => h x (hM.trans_lt hx)

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : Ω → C(ℝ, ℝ)} {S : Ω → C(ℝ × ℝ, ℝ)} {W : (n : ℕ) → Fin (n + 1) → Ω → C(ℝ, ℝ)} {a : ℝ}

/-- **Node SH12**: limit-side localization. -/
theorem farBelow_prob (hR : AEMeasurable R μ) (hlaw : μ.map R = bmLaw 2 a)
    (hW : ∀ n i, IsTwoSidedBrownianReal (W n i) μ) (hind : ∀ n, iIndepFun (W n) μ)
    (hsmall : ∀ K : Set (ℝ × ℝ), IsCompact K → ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      μ {ω | ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => W n i ω) p - S ω p|} ≤
        ENNReal.ofReal ε)
    (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ μ {ω | ¬ FarBelow (R ω) (S ω) y M} ≤ ENNReal.ofReal ε := by
  obtain ⟨M₀, N₀, hex⟩ := exit_tightness.{u} a y (half_pos hε)
  refine ⟨max M₀ 0, le_max_right _ _, ?_⟩
  set M := max M₀ 0
  let E : ℕ → Set Ω := fun j => {ω | ∃ x : ℝ, M < |x| ∧ |x| ≤ j ∧
    convIntegrand (R ω) (S ω) y 0 < convIntegrand (R ω) (S ω) y x}
  have hmono : Monotone E := fun j l hjl ω ⟨x, h1, h2, h3⟩ =>
    ⟨x, h1, h2.trans (by exact_mod_cast hjl), h3⟩
  have hU : {ω | ¬ FarBelow (R ω) (S ω) y M} ⊆ ⋃ j, E j := by
    intro ω hω
    simp only [mem_ofPred_eq, FarBelow, not_forall, not_le] at hω
    obtain ⟨x, h1, h2⟩ := hω
    obtain ⟨j, hj⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨j, x, h1, hj, h2⟩
  refine (measure_mono hU).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun j => ?_
  have hK : IsCompact (Icc (-(j : ℝ)) j ×ˢ ({y} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  obtain ⟨n, hn1, hn2, hn3⟩ := ((hsmall _ hK (1 / 2) (by norm_num) _ (half_pos hε)).and
    ((eventually_ge_atTop N₀).and (eventually_sheetDomain j y))).exists
  have hsub : E j ⊆ {ω | ∃ x : ℝ, M₀ < |x| ∧
      airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
        rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y ∧
      R ω 0 + preliminaryAirySheet (fun i => W n i ω) (0, y) - 1 ≤
        R ω x + preliminaryAirySheet (fun i => W n i ω) (x, y)} ∪
      {ω | ∃ p ∈ Icc (-(j : ℝ)) j ×ˢ ({y} : Set ℝ),
        1 / 2 ≤ |preliminaryAirySheet (fun i => W n i ω) p - S ω p|} := by
    rintro ω ⟨x, h1, h2, h3⟩
    by_cases hc : ∃ p ∈ Icc (-(j : ℝ)) j ×ˢ ({y} : Set ℝ),
        1 / 2 ≤ |preliminaryAirySheet (fun i => W n i ω) p - S ω p|
    · exact Or.inr hc
    · left
      push Not at hc
      have c1 := abs_lt.1 (hc (x, y) ⟨abs_le.1 h2, rfl⟩)
      have c0 := abs_lt.1 (hc (0, y) ⟨⟨by simp, by simp⟩, rfl⟩)
      refine ⟨x, (le_max_left _ _).trans_lt h1, hn3 x ((le_abs_self x).trans h2), ?_⟩
      simp only [convIntegrand] at h3
      linarith [c1.1, c0.2]
  calc μ (E j) ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add (hex n hn2 μ R (W n) hR hlaw (hW n) (hind n)) hn1
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- **Node SH13** (pointwise in `y`): convergence of the prelimit composition in probability. -/
theorem prelimHorizon_tendsto (hR : AEMeasurable R μ) (hlaw : μ.map R = bmLaw 2 a)
    (hW : ∀ n i, IsTwoSidedBrownianReal (W n i) μ) (hind : ∀ n, iIndepFun (W n) μ)
    (hsmall : ∀ K : Set (ℝ × ℝ), IsCompact K → ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      μ {ω | ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => W n i ω) p - S ω p|} ≤
        ENNReal.ofReal ε)
    (y : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, μ {ω | δ < |prelimHorizon n (R ω) (fun i => W n i ω) y -
      supConv (R ω) (S ω) y|} ≤ ENNReal.ofReal ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨M₀, N₀, hex⟩ := exit_tightness.{u} a y hε3
  obtain ⟨M₁, hM₁, hfar⟩ := farBelow_prob hR hlaw hW hind hsmall y hε3
  set M := max M₀ M₁
  have hM : 0 ≤ M := hM₁.trans (le_max_right _ _)
  have hK : IsCompact (Icc (-M) M ×ˢ ({y} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  filter_upwards [hsmall _ hK δ hδ _ hε3, eventually_ge_atTop N₀, eventually_sheetDomain M y]
    with n h1 h2 h3
  have hsub : {ω | δ < |prelimHorizon n (R ω) (fun i => W n i ω) y - supConv (R ω) (S ω) y|} ⊆
      ({ω | ∃ x : ℝ, M₀ < |x| ∧ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x ≤
          rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y ∧
        R ω 0 + preliminaryAirySheet (fun i => W n i ω) (0, y) - 1 ≤
          R ω x + preliminaryAirySheet (fun i => W n i ω) (x, y)} ∪
      {ω | ¬ FarBelow (R ω) (S ω) y M₁}) ∪
      {ω | ∃ p ∈ Icc (-M) M ×ˢ ({y} : Set ℝ),
        δ ≤ |preliminaryAirySheet (fun i => W n i ω) p - S ω p|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, not_or, mem_ofPred_eq, not_not, not_exists, not_and, not_le] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    refine absurd (prelimHorizon_close hM h3 (fun x hx hd => ?_) (c2.mono (le_max_right _ _))
      fun x hx => (c3 (x, y) ⟨hx, rfl⟩).le) (not_le.2 hω)
    have := c1 x ((le_max_left _ _).trans_lt hx) hd
    simp only [convIntegrand]
    linarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
        add_le_add (add_le_add (hex n h2 μ R (W n) hR hlaw (hW n) (hind n)) hfar) h1
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
        ring_nf

omit [IsProbabilityMeasure μ] in
private theorem null_of_le {E : Set Ω} (h : ∀ ε : ℝ, 0 < ε → μ E ≤ ENNReal.ofReal ε) :
    μ E = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  exact h ε (by exact_mod_cast hε)

omit [IsProbabilityMeasure μ] in
private theorem ae_quadrangle
    (hsmall : ∀ K : Set (ℝ × ℝ), IsCompact K → ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      μ {ω | ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => W n i ω) p - S ω p|} ≤
        ENNReal.ofReal ε)
    {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    ∀ᵐ ω ∂μ, S ω (x, y') + S ω (x', y) ≤ S ω (x, y) + S ω (x', y') := by
  have hj : ∀ j : ℕ, ∀ᵐ ω ∂μ, S ω (x, y') + S ω (x', y) ≤
      S ω (x, y) + S ω (x', y') + 4 * (1 / ((j : ℝ) + 1)) := by
    intro j
    rw [ae_iff]
    refine null_of_le fun ε hε => ?_
    have hK : IsCompact ({(x, y'), (x', y), (x, y), (x', y')} : Set (ℝ × ℝ)) :=
      (Set.toFinite _).isCompact
    obtain ⟨n, hn, hd⟩ := ((hsmall _ hK (1 / ((j : ℝ) + 1)) (by positivity) ε hε).and
      (eventually_sheetDomain x' y)).exists
    refine (measure_mono fun ω hω => ?_).trans hn
    by_contra hc
    simp only [mem_ofPred_eq, not_exists, not_and, not_le, mem_insert_iff, mem_singleton_iff,
      forall_eq_or_imp, forall_eq] at hc hω
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have hq := preliminaryAirySheet_quadrangle (fun i => W n i ω) x x' y y' hx hy (hd x' le_rfl)
    linarith [(abs_lt.1 c1).1, (abs_lt.1 c2).1, (abs_lt.1 c3).2, (abs_lt.1 c4).2]
  filter_upwards [ae_all_iff.2 hj] with ω hω
  have ht : Tendsto (fun j : ℕ => S ω (x, y) + S ω (x', y') + 4 * (1 / ((j : ℝ) + 1))) atTop
      (𝓝 (S ω (x, y) + S ω (x', y') + 4 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 4).const_add _
  rw [mul_zero, add_zero] at ht
  exact ge_of_tendsto' ht hω

/-- The pair `(R, S)` is almost surely good. -/
theorem ae_mem_goodPair (hR : AEMeasurable R μ) (hlaw : μ.map R = bmLaw 2 a)
    (hW : ∀ n i, IsTwoSidedBrownianReal (W n i) μ) (hind : ∀ n, iIndepFun (W n) μ)
    (hsmall : ∀ K : Set (ℝ × ℝ), IsCompact K → ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      μ {ω | ∃ p ∈ K, δ ≤ |preliminaryAirySheet (fun i => W n i ω) p - S ω p|} ≤
        ENNReal.ofReal ε) :
    ∀ᵐ ω ∂μ, (R ω, S ω) ∈ GoodPair := by
  have hq : ∀ᵐ ω ∂μ, ∀ a b c d : ℚ, a ≤ b → c ≤ d →
      S ω ((a : ℝ), (d : ℝ)) + S ω ((b : ℝ), (c : ℝ)) ≤
        S ω ((a : ℝ), (c : ℝ)) + S ω ((b : ℝ), (d : ℝ)) := by
    simp only [ae_all_iff]
    intro a b c d hab hcd
    exact ae_quadrangle hsmall (by exact_mod_cast hab) (by exact_mod_cast hcd)
  have hl (y : ℝ) : ∀ᵐ ω ∂μ, ∃ M : ℕ, FarBelow (R ω) (S ω) y M := by
    rw [ae_iff]
    refine null_of_le fun ε hε => ?_
    obtain ⟨M, -, hM⟩ := farBelow_prob hR hlaw hW hind hsmall y hε
    refine (measure_mono fun ω hω => ?_).trans hM
    obtain ⟨j, hj⟩ := exists_nat_ge M
    exact fun hc => hω ⟨j, hc.mono hj⟩
  filter_upwards [hq, ae_all_iff.2 fun b : ℕ => hl b, ae_all_iff.2 fun b : ℕ => hl (-b)]
    with ω h1 h2 h3
  refine ⟨h1, fun b => ?_⟩
  obtain ⟨M, hM⟩ := h2 b
  obtain ⟨M', hM'⟩ := h3 b
  refine ⟨max M M', fun q hq => ⟨hM q (lt_of_le_of_lt ?_ hq), hM' q (lt_of_le_of_lt ?_ hq)⟩⟩
  · exact_mod_cast le_max_left M M'
  · exact_mod_cast le_max_right M M'

end KPZIdentification.StationaryHorizon
