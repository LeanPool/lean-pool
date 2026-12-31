/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppingDomainChoice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeNormalizedLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelonDyadicStoppingGibbs

/-! Moving normalized windows for stopping-domain resampling. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PathLaws.DL

/-- Affine readout of a continuous outer-window path on a subwindow, as in
Corwin–Hammond, Section 6, equation (58). -/
def rescaledMelonAffineReadout {A B : ℝ} (X : C(Set.Icc A B, ℝ))
    (p : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B}) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun u => X ⟨p.val.1 + (p.val.2 - p.val.1) * u.val, by
    constructor <;> nlinarith [u.property.1, u.property.2, p.property.1, p.property.2.1,
        p.property.2.2]⟩,
    by fun_prop⟩

/-- Normalized readouts vary uniformly with the two endpoints. Source:
Corwin–Hammond, Section 6, equation (58), and `rescaledMelonAffineReadout`. -/
theorem continuous_rescaledMelonAffineReadout {A B : ℝ} (X : C(Set.Icc A B, ℝ)) :
    Continuous (rescaledMelonAffineReadout X) := by
  -- Joint evaluation is continuous; compactness upgrades it to uniform convergence.
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B} ×
    Set.Icc (0 : ℝ) 1 => rescaledMelonAffineReadout X z.1 z.2)
  apply X.continuous.comp
  apply Continuous.subtype_mk
  fun_prop

/-- A family of curve and boundary readouts converges jointly as
its window endpoints converge. Source: `continuous_rescaledMelonAffineReadout`,
Corwin–Hammond, Section 6, equation (58). -/
theorem tendsto_rescaledMelonAffineReadout {A B : ℝ} {ι : Type*}
    (X : ι → C(Set.Icc A B, ℝ))
    (p : ℕ → {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B})
    (q : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B})
    (hp : Filter.Tendsto p Filter.atTop (nhds q)) :
    Filter.Tendsto (fun k i => rescaledMelonAffineReadout (X i) (p k))
      Filter.atTop (nhds (fun i => rescaledMelonAffineReadout (X i) q)) := by
  -- Apply the path continuity coordinatewise to the collection.
  apply tendsto_pi_nhds.mpr
  intro i
  exact (continuous_rescaledMelonAffineReadout (X i)).continuousAt.tendsto.comp hp

/-- Strict inward rounding includes grid points: the upper integer is one past
the floor and the lower integer is one before the ceiling. Source:
Corwin–Hammond, Section 6, equation (57). -/
theorem rescaledMelon_strict_grid_rounding (δ l r : ℝ) (hδ : 0 < δ) :
    δ * ((⌊l / δ⌋ : ℤ) + 1 : ℝ) - δ ≤ l ∧
    l < δ * ((⌊l / δ⌋ : ℤ) + 1 : ℝ) ∧
    δ * ((⌈r / δ⌉ : ℤ) - 1 : ℝ) < r ∧
    r ≤ δ * ((⌈r / δ⌉ : ℤ) - 1 : ℝ) + δ := by
  -- Floor and ceiling give strict inward endpoints even at grid points.
  have hl₁ := Int.floor_le (l / δ)
  have hl₂ := Int.lt_floor_add_one (l / δ)
  have hr₁ := Int.le_ceil (r / δ)
  have hr₂ := Int.ceil_lt_add_one (r / δ)
  have hl₃ := (le_div_iff₀ hδ).mp hl₁
  have hl₄ := (div_lt_iff₀ hδ).mp hl₂
  have hr₃ := (div_le_iff₀ hδ).mp hr₁
  have hr₄ := (lt_div_iff₀ hδ).mp (show (⌈r / δ⌉ : ℝ) - 1 < r / δ by linarith)
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The strict dyadic grid endpoints converge to the original endpoints and
are eventually ordered for every strict interior pair. Source:
`rescaledMelon_strict_grid_rounding`, Corwin–Hammond, Section 6, (57)–(58). -/
theorem tendsto_rescaledMelon_strict_dyadic_rounding (l r : ℝ) (hlr : l < r) :
    let L : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k *
      ((⌊l / ((2 : ℝ)⁻¹ ^ k)⌋ : ℤ) + 1 : ℝ)
    let R : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k *
      ((⌈r / ((2 : ℝ)⁻¹ ^ k)⌉ : ℤ) - 1 : ℝ)
    Filter.Tendsto L Filter.atTop (nhds l) ∧
    Filter.Tendsto R Filter.atTop (nhds r) ∧
    (∀ᶠ k in Filter.atTop, l < L k ∧ L k < R k ∧ R k < r) := by
  intro L R
  -- The mesh vanishes and the floor/ceiling errors are bounded by one mesh.
  have hmesh : Filter.Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hround (k : ℕ) := rescaledMelon_strict_grid_rounding
    ((2 : ℝ)⁻¹ ^ k) l r (by positivity)
  have hL : Filter.Tendsto L Filter.atTop (nhds l) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Filter.Tendsto (fun k : ℕ => l + (2 : ℝ)⁻¹ ^ k) Filter.atTop (nhds l) by
        simpa using tendsto_const_nhds.add hmesh)
    · intro k
      exact (hround k).2.1.le
    · intro k
      dsimp [L]
      linarith [(hround k).1]
  have hR : Filter.Tendsto R Filter.atTop (nhds r) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Filter.Tendsto (fun k : ℕ => r - (2 : ℝ)⁻¹ ^ k) Filter.atTop (nhds r) by
        simpa using tendsto_const_nhds.sub hmesh) tendsto_const_nhds
    · intro k
      dsimp [R]
      linarith [(hround k).2.2.2]
    · intro k
      exact (hround k).2.2.1.le
  -- Strictness of the limit gap makes the selected interval valid eventually.
  refine ⟨hL, hR, ?_⟩
  filter_upwards [Filter.Eventually.of_forall (fun k => (hround k).2.1),
    Filter.Eventually.of_forall (fun k => (hround k).2.2.1), hL.eventually_lt hR hlr] with _ hleft
      hright horder
  exact ⟨hleft, horder, hright⟩

/-- Moving normalized readouts converge along any valid window sequence that
eventually agrees with the strict dyadic selection. Source:
`tendsto_rescaledMelon_strict_dyadic_rounding` and
`tendsto_rescaledMelonAffineReadout`, Corwin–Hammond, Section 6, (58). -/
theorem tendsto_rescaledMelon_strict_dyadic_readout {A B l r : ℝ}
    (hl : A ≤ l) (hlr : l < r) (hr : r ≤ B)
    {ι : Type*} (X : ι → C(Set.Icc A B, ℝ))
    (p : ℕ → {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B})
    (hp : ∀ᶠ k in Filter.atTop,
      (p k).val = ((2 : ℝ)⁻¹ ^ k * ((⌊l / ((2 : ℝ)⁻¹ ^ k)⌋ : ℤ) + 1 : ℝ),
        (2 : ℝ)⁻¹ ^ k * ((⌈r / ((2 : ℝ)⁻¹ ^ k)⌉ : ℤ) - 1 : ℝ))) :
    Filter.Tendsto (fun k i => rescaledMelonAffineReadout (X i) (p k)) Filter.atTop
      (nhds (fun i => rescaledMelonAffineReadout (X i) ⟨(l, r), hl, hlr.le, hr⟩)) := by
  -- Convergence of both physical endpoints gives convergence in the window subtype.
  obtain ⟨hL, hR, _⟩ := tendsto_rescaledMelon_strict_dyadic_rounding l r hlr
  have hp' : Filter.Tendsto p Filter.atTop (nhds ⟨(l, r), hl, hlr.le, hr⟩) := by
    apply tendsto_subtype_rng.mpr
    apply Filter.Tendsto.congr' _ (hL.prodMk_nhds hR)
    filter_upwards [hp] with _ hk
    exact hk.symm
  -- Compactness of the normalized interval gives joint uniform convergence.
  exact tendsto_rescaledMelonAffineReadout X p ⟨(l, r), hl, hlr.le, hr⟩ hp'

/-- The integer endpoint pairs for the admissible dyadic windows in
Corwin–Hammond, Section 6, equation (57). -/
noncomputable def rescaledMelonDyadicPairs (A B : ℝ) (k : ℕ) : Finset (ℤ × ℤ) :=
  let δ := (2 : ℝ)⁻¹ ^ k
  ((Finset.Icc ⌊A / δ⌋ ⌈B / δ⌉).product (Finset.Icc ⌊A / δ⌋ ⌈B / δ⌉)).filter
    fun i => A ≤ δ * (i.1 : ℝ) ∧ i.1 < i.2 ∧ δ * (i.2 : ℝ) ≤ B

/-- The admissible pairs are precisely the ordered grid windows contained in the
outer window. Source: Corwin–Hammond, Section 6, equation (57). -/
theorem mem_rescaledMelonDyadicPairs {A B : ℝ} {k : ℕ} {i : ℤ × ℤ} :
    i ∈ rescaledMelonDyadicPairs A B k ↔
      A ≤ (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) ∧ i.1 < i.2 ∧ (2 : ℝ)⁻¹ ^ k * (i.2 : ℝ) ≤ B := by
  classical
  let δ := (2 : ℝ)⁻¹ ^ k
  have hδ : 0 < δ := by dsimp [δ]; positivity
  rw [rescaledMelonDyadicPairs, Finset.mem_filter]
  change _ ∧ (A ≤ δ * (i.1 : ℝ) ∧ i.1 < i.2 ∧ δ * (i.2 : ℝ) ≤ B) ↔ _
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  -- Containment gives the integer bounds used to enumerate the grid.
  have hlo : ⌊A / δ⌋ ≤ i.1 := by
    have hlow : A / δ ≤ (i.1 : ℝ) := (div_le_iff₀ hδ).2 (by rw [mul_comm]; exact h.1)
    exact_mod_cast (Int.floor_le (A / δ)).trans hlow
  have hhi : i.2 ≤ ⌈B / δ⌉ := by
    have hupp : (i.2 : ℝ) ≤ B / δ := (le_div_iff₀ hδ).2 (by rw [mul_comm]; exact h.2.2)
    exact_mod_cast hupp.trans (Int.le_ceil (B / δ))
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, h.2.1.le.trans hhi⟩,
    Finset.mem_Icc.mpr ⟨hlo.trans h.2.1.le, hhi⟩⟩

/-- For a strict interior pair, the strict rounded numerators eventually belong
to the finite family. Source: tendsto_rescaledMelon_strict_dyadic_rounding,
Corwin–Hammond, Section 6, equations (57)–(58). -/
theorem eventually_mem_rescaledMelonDyadicPairs {A B l r : ℝ}
    (hl : A ≤ l) (hlr : l < r) (hr : r ≤ B) :
    ∀ᶠ k in Filter.atTop,
      (⌊l / ((2 : ℝ)⁻¹ ^ k)⌋ + 1, ⌈r / ((2 : ℝ)⁻¹ ^ k)⌉ - 1) ∈
        rescaledMelonDyadicPairs A B k := by
  -- Once the rounded gap is positive, both endpoints lie in the outer window.
  obtain ⟨_, _, hvalid⟩ := tendsto_rescaledMelon_strict_dyadic_rounding l r hlr
  filter_upwards [hvalid] with k hk
  have hd : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  apply mem_rescaledMelonDyadicPairs.mpr
  push_cast
  refine ⟨hl.trans hk.1.le, ?_, hk.2.2.le.trans hr⟩
  exact_mod_cast (lt_of_mul_lt_mul_left hk.2.1 hd.le)

/-- Signed finite mesh resampling for the actual melon, with each summand
supported on its inward selection cell. The bound holds for every kernel
expectation on the grid. Source: Corwin–Hammond, Section 6, equation (57),
 `rescaledMelon_stopping_cell`, and
`rescaledBrownianMelon_finite_stopping_gibbs_integral`. -/
theorem rescaledMelon_dyadic_gibbs_integral {N : ℕ}
    (I : Finset (Fin (N + 1))) {A B : ℝ} (k : ℕ)
    (hA : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ A)
    (left right : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hguard : ∀ X, A < left X ∧ right X < B)
    (hstop : ∀ l r, A < l → l < r → r < B →
      MeasurableSet[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] {X | left X ≤ l ∧ r ≤ right X})
    (H : (Fin (N + 1) → C(Set.Icc A B, ℝ)) → ℝ)
    (hH : ∀ l r, A ≤ l → l < r → r ≤ B →
      Measurable[MeasurableSpace.comap (rescaledMelonSubwindowObserve I A B l r)
        inferInstance] ({X | left X ≤ l ∧ r ≤ right X}.indicator H))
    (F : ({j // j ∈ I} → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ) (hF : Continuous F)
    {M C : ℝ} (hM : 0 ≤ M)
    (bH : ∀ X, ‖H X‖ ≤ M) (bF : ∀ z, ‖F z‖ ≤ C) :
    let δ := (2 : ℝ)⁻¹ ^ k
    let J := ↥(rescaledMelonDyadicPairs A B k)
    let L : J → ℝ := fun i => δ * (i.val.1 : ℝ)
    let R : J → ℝ := fun i => δ * (i.val.2 : ℝ)
    let hAL : ∀ i, A ≤ L i := fun i => (mem_rescaledMelonDyadicPairs.mp i.property).1
    let hLR : ∀ i, L i < R i := fun i =>
      mul_lt_mul_of_pos_left (by exact_mod_cast (mem_rescaledMelonDyadicPairs.mp i.property).2.1)
        (by dsimp [δ]; positivity)
    let hRB : ∀ i, R i ≤ B := fun i => (mem_rescaledMelonDyadicPairs.mp i.property).2.2
    let O := fun i => rescaledMelonSubwindowObserve I A B (L i) (R i)
    let U := fun i => rescaledMelonSubwindowSegment I (hAL i) (hRB i)
    let cell : J → Set (Fin (N + 1) → C(Set.Icc A B, ℝ)) := fun i =>
      {X | L i - δ ≤ left X ∧ left X < L i ∧ R i < right X ∧ right X ≤ R i + δ}
    let f : ∀ i, ({j // j ∈ I} → C(Set.Icc (L i) (R i), ℝ)) → ℝ := fun i z =>
      F (fun j => rescaledMelonAffineReadout (z j) ⟨(L i, R i), le_rfl, (hLR i).le, le_rfl⟩)
    let P : Measure (Fin (N + 1) → C(Set.Icc A B, ℝ)) := (rescaledBrownianMelonLaw ⟨N + 1,
      by omega⟩).toMeasure.map
      (rescaledMelonNormalizedWindow A B)
    ∃ K : ∀ i, Kernel (RescaledMelonSubwindowObservation I A B (L i) (R i))
        ({j // j ∈ I} → C(Set.Icc (L i) (R i), ℝ)),
      (∀ i, IsMarkovKernel (K i)) ∧
      (∀ i, ∀ᵐ X ∂P.restrict (cell i),
        let o := O i X
        let G := Measure.pi fun j =>
          (brownianBridgeLaw (hLR i)
            (o.1 j ⟨L i, Or.inl le_rfl, hAL i, (hLR i).le.trans (hRB i)⟩)
            (o.1 j ⟨R i, Or.inr le_rfl, (hAL i).trans (hLR i).le, hRB i⟩)
            standardWienerPathLaw : Measure C(Set.Icc (L i) (R i), ℝ))
        let E := {z | rescaledMelonSubwindowBoundaryOrder (hAL i) (hRB i) o z}
        0 < G E ∧ K i o = (G E)⁻¹ • G.restrict E) ∧
      (∀ i o, Integrable (f i) (K i o) ∧ ‖∫ z, f i z ∂K i o‖ ≤ C) ∧
      Integrable (fun X => ∑ i, (cell i).indicator (fun Y => H Y * f i (U i Y)) X) P ∧
      Integrable (fun X => ∑ i, (cell i).indicator
        (fun Y => H Y * ∫ z, f i z ∂K i (O i Y)) X) P ∧
      (∫ X, ∑ i, (cell i).indicator (fun Y => H Y * f i (U i Y)) X ∂P) =
        ∫ X, ∑ i, (cell i).indicator (fun Y => H Y * ∫ z, f i z ∂K i (O i Y)) X ∂P := by
  classical
  intro δ J L R hAL hLR hRB O U cell f P
  have hδ : 0 < δ := by dsimp [δ]; positivity
  -- Specialize the signed Gibbs identity to each deterministic window.
  have hsingleton (i : J) := rescaledBrownianMelon_finite_stopping_gibbs_integral N I
    (fun _ : Unit => L i) (fun _ => R i) (fun _ => hAL i) (fun _ => hLR i)
    (fun _ => hRB i) hA (fun _ => ()) (fun _ => univ) (fun _ => MeasurableSet.univ)
    (by intro u; cases u; simp)
  choose K₀ hK₀ hmass _ hsigned using hsingleton
  let K := fun i => K₀ i ()
  have hK (i : J) : IsMarkovKernel (K i) := hK₀ i ()
  -- Realize the inward cell as a pullback from the deterministic exterior.
  choose D hD hcell using fun i : J =>
    rescaledMelon_stopping_cell I A B (L i) (R i) δ (hLR i) hδ left right hguard hstop
  change (∀ i, cell i = O i ⁻¹' D i) at hcell
  have hO (i : J) : Measurable (O i) := measurable_rescaledMelonSubwindowObserve I A B _ _
  have hc (i : J) : MeasurableSet (cell i) := by
    rw [hcell i]
    exact hO i (hD i)
  have hmap (i : J) : (P.restrict (cell i)).map (O i) = (P.map (O i)).restrict (D i) := by
    rw [hcell i]
    exact (Measure.restrict_map (hO i) (hD i)).symm
  have hf (i : J) : Measurable (f i) := by
    apply hF.measurable.comp
    apply Measurable.of_eval
    intro j
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun z : {j // j ∈ I} → C(Set.Icc (L i) (R i), ℝ) => z j ⟨L i + (R i - L i) *
      u.val, _⟩)
    exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply j)
  have bf (i : J) (z) : ‖f i z‖ ≤ C := bF _
  -- Markov normalization supplies a bound independently of the grid size.
  have hbound (i : J) (o) : Integrable (f i) (K i o) ∧ ‖∫ z, f i z ∂K i o‖ ≤ C := by
    let := hK i
    refine ⟨(integrable_const C).mono' (hf i).aestronglyMeasurable
      (ae_of_all _ (bf i)), ?_⟩
    simpa [measure_univ] using
      (norm_integral_le_of_norm_le_const (μ := K i o) (ae_of_all _ (bf i)))
  refine ⟨K, hK, ?_, hbound, ?_⟩
  · intro i
    -- Restrict the full observation law, then pull the kernel identity back to paths.
    have hi := ae_restrict_of_ae (s := D i)
      (by simpa only [Measure.restrict_univ] using hmass i ())
    rw [← hmap i] at hi
    exact ae_of_ae_map (hO i).aemeasurable hi
  -- Factor the stopping-exterior test through the deterministic observation.
  choose G hG hfactor using fun i : J =>
    (hH (L i) (R i) (hAL i) (hLR i) (hRB i)).exists_eq_measurable_comp
  let W := fun i o => max (-M) (min M (G i o))
  have hW (i : J) : Measurable (W i) :=
    measurable_const.max (measurable_const.min (hG i))
  have bW (i : J) (o) : ‖W i o‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  have hWX (i : J) (X) (hX : X ∈ cell i) : W i (O i X) = H X := by
    have hh : G i (O i X) = H X := by
      have he := congrFun (hfactor i) X
      have hm : X ∈ {Y | left Y ≤ L i ∧ R i ≤ right Y} := ⟨hX.2.1.le, hX.2.2.1.le⟩
      rw [Set.indicator_of_mem hm] at he
      exact he.symm
    have hb := abs_le.mp (by simpa [Real.norm_eq_abs] using bH X)
    dsimp [W]
    rw [hh, min_eq_right hb.2, max_eq_right hb.1]
  let g := fun i o => ∫ z, f i z ∂K i o
  have hg (i : J) : StronglyMeasurable (g i) := (hf i).stronglyMeasurable.integral_kernel
  let a := fun i => (cell i).indicator (fun X => H X * f i (U i X))
  let b := fun i => (cell i).indicator (fun X => H X * g i (O i X))
  have hcellIntegral (i : J) :
      Integrable (a i) P ∧ Integrable (b i) P ∧
        (∫ X, a i X ∂P) = ∫ X, b i X ∂P := by
    -- Insert the exterior cell indicator into the signed deterministic test.
    let test := fun p : RescaledMelonSubwindowObservation I A B (L i) (R i) ×
        ({j // j ∈ I} → C(Set.Icc (L i) (R i), ℝ)) => (D i).indicator (W i) p.1 * f i p.2
    have ht : Measurable test :=
      (((hW i).indicator (hD i)).comp measurable_fst).mul ((hf i).comp measurable_snd)
    have hC : 0 ≤ C := (norm_nonneg _).trans (bf i 0)
    have bt (p) : ‖test p‖ ≤ M * C := by
      by_cases hp : p.1 ∈ D i
      · change ‖(D i).indicator (W i) p.1 * f i p.2‖ ≤ M * C
        rw [indicator_of_mem hp, norm_mul]
        exact mul_le_mul (bW i _) (bf i _) (norm_nonneg _) hM
      · simp [test, indicator_of_notMem hp, mul_nonneg hM hC]
    obtain ⟨hleft, _, _, hright, heq⟩ :=
      hsigned i (fun _ => test) (fun _ => ht) (M * C) (mul_nonneg hM hC) (fun _ => bt)
    -- On the cell the exterior factor agrees with H. Elsewhere it vanishes.
    have hmask (X) : (D i).indicator (W i) (O i X) = (cell i).indicator H X := by
      by_cases hX : X ∈ cell i
      · have hDX : O i X ∈ D i := by simpa only [hcell i, mem_preimage] using hX
        rw [indicator_of_mem hDX, indicator_of_mem hX, hWX i X hX]
      · have hDX : O i X ∉ D i := by simpa only [hcell i, mem_preimage] using hX
        rw [indicator_of_notMem hDX, indicator_of_notMem hX]
    have hleftEq : (fun X => test (O i X, U i X)) = a i := by
      funext X
      dsimp [test, a]
      rw [hmask, indicator_mul_left]
    let v := fun o => W i o * g i o
    have hv : Measurable v := (hW i).mul (hg i).measurable
    have hrightEq (o) : (∫ z, test (o, z) ∂K i o) = (D i).indicator v o := by
      simp only [test, integral_const_mul, v, g, indicator_mul_left]
    have hpull : (fun X => (D i).indicator v (O i X)) = b i := by
      funext X
      change (D i).indicator (fun o => W i o * g i o) (O i X) =
        (cell i).indicator (fun Y => H Y * g i (O i Y)) X
      rw [indicator_mul_left, indicator_mul_left, hmask]
    -- The singleton formula gives integrability on the full laws.
    have ha : Integrable (a i) P := by
      have hl := hleft ()
      change Integrable (fun X => test (O i X, U i X)) (P.restrict {X | () = ()}) at hl
      simpa only [Set.ofPred_true, Measure.restrict_univ, hleftEq] using hl
    have hb : Integrable (b i) P := by
      rw [← hpull]
      apply (integrable_map_measure ((hv.indicator (hD i)).aestronglyMeasurable)
        (hO i).aemeasurable).1
      have hr := hright ()
      change Integrable (fun o => ∫ z, test (o, z) ∂K i o) ((P.map (O i)).restrict univ) at hr
      simpa only [Measure.restrict_univ, hrightEq] using hr
    refine ⟨ha, hb, ?_⟩
    -- Undo the exterior indicator by restriction and return to path integrals.
    have he : (∫ X, a i X ∂P) = ∫ o, (D i).indicator v o ∂P.map (O i) := by
      simp only [Finset.univ_unique, Finset.sum_singleton] at heq
      change (∫ X in univ, test (O i X, U i X) ∂P) =
        ∫ o in univ, (∫ z, test (o, z) ∂K i o) ∂P.map (O i) at heq
      simpa only [Measure.restrict_univ, hleftEq, hrightEq] using heq
    calc
      (∫ X, a i X ∂P) = ∫ o in D i, v o ∂P.map (O i) := by
        rw [← integral_indicator (hD i)]
        exact he
      _ = ∫ X in cell i, v (O i X) ∂P := by
        rw [← hmap i, integral_map (hO i).aemeasurable hv.aestronglyMeasurable]
      _ = ∫ X, b i X ∂P := by
        rw [show b i = (cell i).indicator (fun Y => H Y * g i (O i Y)) from rfl,
          integral_indicator (hc i)]
        exact setIntegral_congr_fun (hc i) (fun X hX => by dsimp [v]; rw [hWX i X hX])
  -- Sum only the admissible atoms, so an invalid rounded pair contributes zero.
  have ha (i : J) := (hcellIntegral i).1
  have hb (i : J) := (hcellIntegral i).2.1
  refine ⟨integrable_finsetSum _ (fun i _ => ha i), integrable_finsetSum _ (fun i _ => hb i), ?_⟩
  change (∫ X, ∑ i, a i X ∂P) = ∫ X, ∑ i, b i X ∂P
  rw [integral_finsetSum (Finset.univ : Finset J) (fun i _ => ha i),
    integral_finsetSum (Finset.univ : Finset J) (fun i _ => hb i)]
  exact Finset.sum_congr rfl (fun i _ => (hcellIntegral i).2.2)

/-- The half-open mesh inequalities select exactly the strict rounded pair.
Source: rescaledMelon_strict_grid_rounding and Corwin–Hammond, Section 6,
equation (57). -/
theorem rescaledMelon_dyadic_cell_iff {δ l r : ℝ} (hδ : 0 < δ) (i : ℤ × ℤ) :
    (δ * (i.1 : ℝ) - δ ≤ l ∧ l < δ * (i.1 : ℝ) ∧
      δ * (i.2 : ℝ) < r ∧ r ≤ δ * (i.2 : ℝ) + δ) ↔
      i = (⌊l / δ⌋ + 1, ⌈r / δ⌉ - 1) := by
  constructor
  · intro h
    -- The half-open inequalities characterize the floor and ceiling uniquely.
    have hl : ⌊l / δ⌋ = i.1 - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor
      · apply (le_div_iff₀ hδ).2
        linarith [h.1]
      · apply (div_lt_iff₀ hδ).2
        linarith [h.2.1]
    have hr : ⌈r / δ⌉ = i.2 + 1 := by
      apply Int.ceil_eq_iff.mpr
      push_cast
      constructor
      · apply (lt_div_iff₀ hδ).2
        linarith [h.2.2.1]
      · apply (div_le_iff₀ hδ).2
        linarith [h.2.2.2]
    apply Prod.ext <;> simp [hl, hr]
  · rintro rfl
    -- Strict rounding also gives the four inequalities at grid points.
    push_cast
    exact rescaledMelon_strict_grid_rounding δ l r hδ

/-- The masked dyadic sum evaluates the selected term when the rounded window
is admissible, and vanishes on invalid grids. Source: rescaledMelon_dyadic_cell_iff,
Corwin–Hammond, Section 6, equation (57). -/
theorem rescaledMelon_dyadic_sum_eq {A B : ℝ} (k : ℕ) (l r : ℝ)
    (v : ↥(rescaledMelonDyadicPairs A B k) → ℝ) :
    let δ := (2 : ℝ)⁻¹ ^ k
    let p := (⌊l / δ⌋ + 1, ⌈r / δ⌉ - 1)
    (∑ i : ↥(rescaledMelonDyadicPairs A B k),
      if δ * (i.val.1 : ℝ) - δ ≤ l ∧ l < δ * (i.val.1 : ℝ) ∧
        δ * (i.val.2 : ℝ) < r ∧ r ≤ δ * (i.val.2 : ℝ) + δ then v i else 0) =
      if h : p ∈ rescaledMelonDyadicPairs A B k then v ⟨p, h⟩ else 0 := by
  classical
  intro δ p
  have hd : 0 < δ := by dsimp [δ]; positivity
  -- Only the strict rounded pair can contribute.
  simp only [rescaledMelon_dyadic_cell_iff hd]
  by_cases hp : p ∈ rescaledMelonDyadicPairs A B k
  · rw [dite_eq_left hp]
    rw [Finset.sum_eq_single (⟨p, hp⟩ : ↥(rescaledMelonDyadicPairs A B k))]
    · simp [p]
    · intro i _ hi
      exact ite_eq_right (fun h => hi (Subtype.ext h))
    · simp
  · rw [dite_eq_right hp]
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun h : i.val = p => hp (h ▸ i.property))

/-- The bound on the individual terms also bounds the masked sum, uniformly
in the grid. Source: rescaledMelon_dyadic_sum_eq and Corwin–Hammond,
Section 6, equation (57). -/
theorem norm_rescaledMelon_dyadic_sum_le {A B C : ℝ} (hC : 0 ≤ C) (k : ℕ) (l r : ℝ)
    (v : ↥(rescaledMelonDyadicPairs A B k) → ℝ) (hv : ∀ i, ‖v i‖ ≤ C) :
    let δ := (2 : ℝ)⁻¹ ^ k
    ‖∑ i : ↥(rescaledMelonDyadicPairs A B k),
      if δ * (i.val.1 : ℝ) - δ ≤ l ∧ l < δ * (i.val.1 : ℝ) ∧
        δ * (i.val.2 : ℝ) < r ∧ r ≤ δ * (i.val.2 : ℝ) + δ then v i else 0‖ ≤ C := by
  intro δ
  -- There is one bounded term on a valid grid and a zero sum otherwise.
  rw [rescaledMelon_dyadic_sum_eq k l r v]
  split
  · exact hv _
  · simpa using hC

/-- On each continuous sample with a strict interior stopping pair, the
masked dyadic test converges to the test on the stopping window. Source:
tendsto_rescaledMelon_strict_dyadic_readout and rescaledMelon_dyadic_sum_eq,
Corwin–Hammond, Section 6, equations (57)–(58). -/
theorem tendsto_rescaledMelon_dyadic_readout_sum {A B l r : ℝ}
    (hl : A ≤ l) (hlr : l < r) (hr : r ≤ B) {ι : Type*}
    (X : ι → C(Set.Icc A B, ℝ))
    (F : (ι → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ) (hF : Continuous F) (H : ℝ) :
    let δ := fun k : ℕ => (2 : ℝ)⁻¹ ^ k
    let w := fun (k : ℕ) (i : ↥(rescaledMelonDyadicPairs A B k)) =>
      let h := mem_rescaledMelonDyadicPairs.mp i.property
      (⟨(δ k * (i.val.1 : ℝ), δ k * (i.val.2 : ℝ)), h.1,
        mul_le_mul_of_nonneg_left (by exact_mod_cast h.2.1.le) (by dsimp [δ]; positivity),
        h.2.2⟩ : {p : ℝ × ℝ // A ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B})
    Filter.Tendsto (fun k =>
      ∑ i : ↥(rescaledMelonDyadicPairs A B k),
        if (w k i).val.1 - δ k ≤ l ∧ l < (w k i).val.1 ∧
          (w k i).val.2 < r ∧ r ≤ (w k i).val.2 + δ k then
          H * F (fun j => rescaledMelonAffineReadout (X j) (w k i)) else 0)
      Filter.atTop (nhds (H * F (fun j =>
        rescaledMelonAffineReadout (X j) ⟨(l, r), hl, hlr.le, hr⟩))) := by
  classical
  intro δ w
  let p := fun k => (⌊l / δ k⌋ + 1, ⌈r / δ k⌉ - 1)
  -- Extend the pathwise readout sequence at invalid levels by its limiting window.
  let q := fun k => if h : p k ∈ rescaledMelonDyadicPairs A B k then w k ⟨p k, h⟩
    else ⟨(l, r), hl, hlr.le, hr⟩
  have hvalid := eventually_mem_rescaledMelonDyadicPairs hl hlr hr
  have hread := tendsto_rescaledMelon_strict_dyadic_readout hl hlr hr X q (by
    filter_upwards [hvalid] with k hk
    have hk' : p k ∈ rescaledMelonDyadicPairs A B k := hk
    dsimp [q]
    rw [dite_eq_left hk']
    dsimp [w, p, δ]
    push_cast
    rfl)
  -- On the eventual valid levels the sum equals the test on this readout.
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul (hF.continuousAt.tendsto.comp hread))
  filter_upwards [hvalid] with k hk
  have hk' : p k ∈ rescaledMelonDyadicPairs A B k := hk
  dsimp [q]
  rw [dite_eq_left hk']
  have he := rescaledMelon_dyadic_sum_eq k l r
    (fun i => H * F (fun j => rescaledMelonAffineReadout (X j) (w k i)))
  dsimp only at he
  rw [dite_eq_left hk'] at he
  exact he.symm
end PathLaws.DL
