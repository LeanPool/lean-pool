/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeSurvivalContinuity

/-! # Finite-family Brownian bridge no-touch -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- All ordered coordinate pairs avoid weakly ordered contact almost surely,
by `brownianBridge_pair_no_touch` and `wiener_product_pair_law`. -/
theorem ae_brownianBridge_product_no_touch {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) (hx : StrictMono x)
    (hy : StrictMono y) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ i j : Fin n, i < j → ¬
        ((∀ u, brownianBridgePath hT (x i) (y i) (w i) u ≤
          brownianBridgePath hT (x j) (y j) (w j) u) ∧
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ),
          brownianBridgePath hT (x i) (y i) (w i) u =
            brownianBridgePath hT (x j) (y j) (w j) u) := by
  -- Transfer each two-coordinate null event along its product-law projection.
  have hp (i j : Fin n) (hij : i < j) :
      ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
        (standardWienerPathLaw : Measure NonnegativePath)), ¬
        ((∀ u, brownianBridgePath hT (x i) (y i) (w i) u ≤
          brownianBridgePath hT (x j) (y j) (w j) u) ∧
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ),
          brownianBridgePath hT (x i) (y i) (w i) u =
            brownianBridgePath hT (x j) (y j) (w j) u) := by
    have hpair : ∀ᵐ w ∂(standardWienerPathLaw : Measure NonnegativePath).prod
        standardWienerPathLaw, ¬
        ((∀ u, brownianBridgePath hT (x i) (y i) w.1 u ≤
          brownianBridgePath hT (x j) (y j) w.2 u) ∧
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ),
          brownianBridgePath hT (x i) (y i) w.1 u =
            brownianBridgePath hT (x j) (y j) w.2 u) := by
      apply ae_iff.mpr
      simpa only [not_not] using
        brownianBridge_pair_no_touch T hT (x i) (x j) (y i) (y j) (hx hij) (hy hij)
    have hm : MeasurePreserving (fun w : Fin n → NonnegativePath => (w i, w j))
        (Measure.pi fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath))
        ((standardWienerPathLaw : Measure NonnegativePath).prod standardWienerPathLaw) :=
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),
        wiener_product_pair_law i j (ne_of_lt hij)⟩
    exact hm.quasiMeasurePreserving.ae hpair
  -- Intersect the finitely many full-measure coordinate-pair events.
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i < j
  · exact (hp i j hij).mono fun _ h _ => h
  · exact Filter.Eventually.of_forall fun _ h => (hij h).elim

/-- For every pair, the no-touch event gives strict order throughout or a
strictly reversed value, by `ae_brownianBridge_product_no_touch`. -/
theorem ae_brownianBridge_product_pair_dichotomy {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) (hx : StrictMono x)
    (hy : StrictMono y) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n =>
      (standardWienerPathLaw : Measure NonnegativePath)),
      ∀ i j : Fin n, i < j →
        (∀ u, brownianBridgePath hT (x i) (y i) (w i) u <
          brownianBridgePath hT (x j) (y j) (w j) u) ∨
        ∃ u : Set.Icc (0 : ℝ) (T : ℝ),
          brownianBridgePath hT (x j) (y j) (w j) u <
            brownianBridgePath hT (x i) (y i) (w i) u := by
  classical
  filter_upwards [ae_brownianBridge_product_no_touch T hT x y hx hy] with w hw
  intro i j hij
  -- A weakly ordered pair cannot have an equality at any time.
  by_cases h : ∀ u, brownianBridgePath hT (x i) (y i) (w i) u ≤
      brownianBridgePath hT (x j) (y j) (w j) u
  · left
    intro u
    exact lt_of_le_of_ne (h u) (fun he => hw i j hij ⟨h, u, he⟩)
  · -- Failure of weak order supplies a strict negative gap.
    push Not at h
    exact Or.inr h

/-- A strictly positive compact-time bridge gap has a positive uniform margin,
by the compact extreme-value theorem, as used in
`ae_brownianBridge_product_pair_dichotomy`. -/
theorem brownianBridge_pair_positive_margin (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b A B : ℝ) (w v : NonnegativePath)
    (h : ∀ u, brownianBridgePath hT a A w u < brownianBridgePath hT b B v u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u, ε ≤
      brownianBridgePath hT b B v u - brownianBridgePath hT a A w u := by
  let g : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgePath hT b B v - brownianBridgePath hT a A w
  -- The gap attains its minimum on the nonempty compact interval.
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn
    (⟨⟨0, le_rfl, hT.le⟩, Set.mem_univ _⟩)
    g.continuous.continuousOn
  refine ⟨g u, sub_pos.mpr (h u), ?_⟩
  intro v
  exact hu (Set.mem_univ v)

/-- Changing only the terminal value changes the bridge by its affine terminal
weight, by the defining formula for `brownianBridgePath`. -/
theorem brownianBridge_terminal_difference (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y z : ℝ) (w : NonnegativePath) (u : Set.Icc (0 : ℝ) (T : ℝ)) :
    brownianBridgePath hT x z w u - brownianBridgePath hT x y w u =
      ((u : ℝ) / T) * (z - y) := by
  -- Subtract the common Wiener and initial-endpoint terms.
  dsimp [brownianBridgePath]
  ring

/-- The terminal interpolation has weight between zero and one; consequently
`brownianBridge_terminal_difference` is bounded by the endpoint displacement. -/
theorem brownianBridge_terminal_difference_bound (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y z : ℝ) (w : NonnegativePath) (u : Set.Icc (0 : ℝ) (T : ℝ)) :
    |brownianBridgePath hT x z w u - brownianBridgePath hT x y w u| ≤ |z - y| := by
  -- Bound the interpolation coefficient on the compact time interval.
  have h0 : 0 ≤ (u : ℝ) / T := div_nonneg u.property.1 hT.le
  have h1 : (u : ℝ) / T ≤ 1 := (div_le_one hT).2 u.property.2
  rw [brownianBridge_terminal_difference, abs_mul, abs_of_nonneg h0]
  calc
    (u : ℝ) / T * |z - y| ≤ 1 * |z - y| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |z - y| := one_mul _

/-- A pair with no contact has stable strict ordering under convergent endpoint
perturbations, by `brownianBridge_pair_positive_margin` and
`brownianBridge_terminal_difference_bound`. -/
theorem brownianBridge_pair_order_eventually {ι : Type*} (l : Filter ι)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (a b A B : ℝ)
    (w v : NonnegativePath) (A' B' : ι → ℝ)
    (hA : Filter.Tendsto A' l (nhds A)) (hB : Filter.Tendsto B' l (nhds B))
    (hgood : (∀ u, brownianBridgePath hT a A w u < brownianBridgePath hT b B v u) ∨
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ),
        brownianBridgePath hT b B v u < brownianBridgePath hT a A w u) :
    ∀ᶠ k in l,
      (∀ u, brownianBridgePath hT a (A' k) w u < brownianBridgePath hT b (B' k) v u) ↔
      (∀ u, brownianBridgePath hT a A w u < brownianBridgePath hT b B v u) := by
  classical
  -- The two coordinate errors are uniformly smaller than half a chosen margin.
  have herr (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in l,
      ∀ u, |brownianBridgePath hT a (A' k) w u - brownianBridgePath hT a A w u| < ε ∧
        |brownianBridgePath hT b (B' k) v u - brownianBridgePath hT b B v u| < ε := by
    have ha : ∀ᶠ k in l, |A' k - A| < ε := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hA.eventually (Metric.ball_mem_nhds A hε)
    have hb : ∀ᶠ k in l, |B' k - B| < ε := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hB.eventually (Metric.ball_mem_nhds B hε)
    filter_upwards [ha, hb] with k ha hb u
    exact ⟨lt_of_le_of_lt (brownianBridge_terminal_difference_bound T hT a A (A' k) w u) ha,
      lt_of_le_of_lt (brownianBridge_terminal_difference_bound T hT b B (B' k) v u) hb⟩
  rcases hgood with hpos | ⟨u, hneg⟩
  · -- A compact positive gap survives a sufficiently small perturbation.
    obtain ⟨ε, hε, hmargin⟩ := brownianBridge_pair_positive_margin T hT a b A B w v hpos
    filter_upwards [herr (ε / 3) (by linarith)] with k hk
    constructor
    · intro _; exact hpos
    · intro _ t
      have h1 := (abs_lt.mp (hk t).1)
      have h2 := (abs_lt.mp (hk t).2)
      have hm := hmargin t
      linarith
  · -- A strictly reversed value persists at its fixed witness time.
    let ε := (brownianBridgePath hT a A w u - brownianBridgePath hT b B v u) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [herr ε hε] with k hk
    have hrev : brownianBridgePath hT b (B' k) v u <
        brownianBridgePath hT a (A' k) w u := by
      have h1 := (abs_lt.mp (hk u).1)
      have h2 := (abs_lt.mp (hk u).2)
      dsimp [ε] at h1 h2
      linarith
    constructor
    · intro hh; exact (not_lt_of_ge (le_of_lt (hh u)) hrev).elim
    · intro hh; exact (not_lt_of_ge (le_of_lt (hh u)) hneg).elim

/-- For a good Wiener sample, finite pairwise stability gives eventual equality
of the full strict-order event, by `brownianBridge_pair_order_eventually`. -/
theorem brownianBridge_product_order_eventually {n : ℕ} {ι : Type*} (l : Filter ι)
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : Fin n → ℝ)
    (w : Fin n → NonnegativePath) (z : ι → Fin n → ℝ)
    (hz : Filter.Tendsto z l (nhds y))
    (hgood : ∀ i j : Fin n, i < j →
      (∀ u, brownianBridgePath hT (x i) (y i) (w i) u <
        brownianBridgePath hT (x j) (y j) (w j) u) ∨
      ∃ u : Set.Icc (0 : ℝ) (T : ℝ),
        brownianBridgePath hT (x j) (y j) (w j) u <
          brownianBridgePath hT (x i) (y i) (w i) u) :
    ∀ᶠ k in l,
      (∀ u, StrictMono (fun i => brownianBridgePath hT (x i) (z k i) (w i) u)) ↔
      (∀ u, StrictMono (fun i => brownianBridgePath hT (x i) (y i) (w i) u)) := by
  -- Coordinate convergence and finite intersection give stability for all pairs.
  have hp : ∀ᶠ k in l, ∀ i j : Fin n, i < j →
      ((∀ u, brownianBridgePath hT (x i) (z k i) (w i) u <
        brownianBridgePath hT (x j) (z k j) (w j) u) ↔
      (∀ u, brownianBridgePath hT (x i) (y i) (w i) u <
        brownianBridgePath hT (x j) (y j) (w j) u)) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i < j
    · exact (brownianBridge_pair_order_eventually l T hT (x i) (x j) (y i) (y j)
        (w i) (w j) (fun k => z k i) (fun k => z k j)
        ((continuous_apply i).continuousAt.tendsto.comp hz)
        ((continuous_apply j).continuousAt.tendsto.comp hz) (hgood i j hij)).mono
          (fun _ h _ => h)
    · exact Filter.Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [hp] with k hk
  -- Exchange the time and pair quantifiers to recover strict monotonicity.
  constructor <;> intro h u i j hij
  · exact (hk i j hij).mp (fun t => h t hij) u
  · exact (hk i j hij).mpr (fun t => h t hij) u

/-- At every ascending endpoint, the product bridge survival mass is continuous,
by `ae_brownianBridge_product_pair_dichotomy` and bounded convergence. -/
theorem continuousAt_brownianBridge_product_survival {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) (hx : StrictMono x)
    (hy : StrictMono y) :
    ContinuousAt (fun z : Fin n → ℝ => (Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (z i) standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ u : Set.Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}) y := by
  classical
  let μ : Measure (Fin n → NonnegativePath) :=
    Measure.pi fun _ => standardWienerPathLaw
  let A : Set (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {X | ∀ u, StrictMono (fun i => X i u)}
  let S := fun z : Fin n → ℝ => fun w : Fin n → NonnegativePath =>
    (fun i => brownianBridgePath hT (x i) (z i) (w i))
  let F := fun z : Fin n → ℝ => fun w => A.indicator (fun _ => (1 : ℝ≥0∞)) (S z w)
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have hS (z : Fin n → ℝ) : Measurable (S z) :=
    (measurable_brownianBridge_product T hT x).comp (measurable_const.prodMk measurable_id)
  -- The product bridge law is the image of the common product Wiener law.
  have hrep (z : Fin n → ℝ) : (∫⁻ w, F z w ∂μ) =
      (Measure.pi fun i => (brownianBridgeLaw hT (x i) (z i) standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) A := by
    change (∫⁻ w, A.indicator (fun _ => (1 : ℝ≥0∞)) (S z w) ∂μ) = _
    rw [← lintegral_map (measurable_const.indicator hA) (hS z)]
    change (∫⁻ a, A.indicator (1 : (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) → ℝ≥0∞) a ∂Measure.map (S
      z) μ) = _
    rw [lintegral_indicator_one hA]
    congr 1
    dsimp [μ, S]
    rw [Measure.pi_map_pi (fun i => (measurable_brownianBridgePath hT (x i) (z i)).aemeasurable)]
    rfl
  -- Almost every sample has an eventually unchanged order indicator.
  have hlim : ∀ᵐ w ∂μ, Filter.Tendsto (fun z => F z w) (nhds y) (nhds (F y w)) := by
    filter_upwards [ae_brownianBridge_product_pair_dichotomy T hT x y hx hy] with w hw
    have he := brownianBridge_product_order_eventually (nhds y) T hT x y w id
      Filter.tendsto_id hw
    have heq : ∀ᶠ z in nhds y, F z w = F y w := by
      filter_upwards [he] with z hz
      dsimp [F, S, A]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> tauto
    exact tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)
  -- The indicators are bounded by one under the probability measure.
  have hd := tendsto_lintegral_filter_of_dominated_convergence
    (μ := μ) (l := nhds y) (F := F) (f := F y) (fun _ => 1)
    (Filter.Eventually.of_forall fun z => (measurable_const.indicator hA).comp (hS z))
    (Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall fun w => by
      dsimp [F]; by_cases h : S z w ∈ A <;> simp [h])
    (by simp) hlim
  simpa only [hrep, A, ContinuousAt] using hd

/-- The product bridge survival mass equals the determinant divided by the
Gaussian product at every ascending endpoint, by
`brownian_chamber_bridge_ae_ratio` and `continuousAt_brownianBridge_product_survival`. -/
theorem brownian_chamber_bridge_ratio {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
        {X | ∀ u : Set.Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)} =
    ENNReal.ofReal (Matrix.det (fun i j => gaussianPDFReal (x i) T (y j))) /
      ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (y i)) := by
  classical
  let C : Set (Fin n → ℝ) := {z | StrictMono z}
  let p := fun z : Fin n → ℝ => (Measure.pi fun i =>
    (brownianBridgeLaw hT (x i) (z i) standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ u : Set.Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
  let g := fun z : Fin n → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal (x i) T (z i))
  let d := fun z : Fin n → ℝ => ENNReal.ofReal
    (Matrix.det (fun i j => gaussianPDFReal (x i) T (z j)))
  have hT0 : T ≠ 0 := by exact_mod_cast (ne_of_gt hT)
  have hgpos (z : Fin n → ℝ) : g z ≠ 0 := by
    apply (ENNReal.ofReal_pos.mpr ?_).ne'
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos (x i) T (z i) hT0
  -- The ascending chamber is a finite intersection of open coordinate inequalities.
  have hC : IsOpen C := by
    change IsOpen {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
  have hg : Continuous g := by
    apply ENNReal.continuous_ofReal.comp
    unfold gaussianPDFReal
    fun_prop
  have hd : Continuous d := ENNReal.continuous_ofReal.comp (continuous_brownian_chamber_det T x)
  have hp : ContinuousOn p C := fun z hz =>
    (continuousAt_brownianBridge_product_survival T hT x z hx hz).continuousWithinAt
  have hgp : ContinuousOn (fun z => g z * p z) C :=
    hg.continuousOn.ennreal_mul hp (fun z _ => Or.inl (hgpos z))
      (fun _ _ => Or.inr ENNReal.ofReal_ne_top)
  -- The almost-everywhere ratio gives the product identity on the chamber.
  have hae : (fun z => g z * p z) =ᵐ[(volume : Measure (Fin n → ℝ)).restrict C] d := by
    filter_upwards [ae_restrict_of_ae (brownian_chamber_bridge_ae_ratio T hT x hx),
      ae_restrict_mem hC.measurableSet] with z hz hzC
    have hr : p z = d z / g z := hz hzC
    have hm := (ENNReal.eq_div_iff (hgpos z) ENNReal.ofReal_ne_top).mp hr
    simpa only [mul_comm] using hm
  have heq := Measure.eqOn_open_of_ae_eq hae hC hgp hd.continuousOn
  -- Full support promotes the identity to y; cancel its positive finite factor.
  have hyEq : g y * p y = d y := heq hy
  apply (ENNReal.eq_div_iff (hgpos y) ENNReal.ofReal_ne_top).2
  simpa only [mul_comm] using hyEq

end PathLaws.DL
