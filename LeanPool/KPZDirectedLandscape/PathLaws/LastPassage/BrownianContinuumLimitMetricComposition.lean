/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitMetricUpperLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitDistantSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLimitSlabIndependence

/-! # Brownian continuum limit metric composition -/

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- The dependent slab finite laws yield the ordinary finite-dimensional law on
 the same subsequence, by `slabFiniteContinuumEvaluation` (DOV §11). -/
theorem brownian_slab_fdd_to_fdd {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ)
    (hlim : ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun i j => g (z i j))
        (fun _ => μ.completion) P.toMeasure) :
    ∀ (m : ℕ) (q : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W q (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (q j))
      (fun _ => μ.completion) P.toMeasure := by
  intro m q
  -- Project the unique block, then cancel the flattening equivalence pointwise.
  have h := (hlim Unit (fun _ => m) (fun _ => q)).continuous_comp
    (continuous_apply ())
  convert h using 1
  · funext n ω j
    simp only [Function.comp_def, slabFiniteContinuumEvaluation]
    have hp : slabEvaluationPoints (fun _ : Unit => m) (fun _ => q)
        (Fintype.equivFin (Σ _ : Unit, Fin m) ⟨(), j⟩) = q j := by
      unfold slabEvaluationPoints
      rw [Equiv.symm_apply_apply]
    let F : X → ℝ := fun p => brownianFiniteContinuumEvaluation W (fun _ : Fin 1 => p) (φ n) ω 0
    change F (q j) = F (slabEvaluationPoints (fun _ : Unit => m) (fun _ => q)
      (Fintype.equivFin (Σ _ : Unit, Fin m) ⟨(), j⟩))
    exact congrArg F hp.symm
  · rfl

/-- The fixed-endpoint upper inequality holds simultaneously at every rational
quintuple, by `brownian_limit_metric_composition_upper` (DOV L:metric-strong). -/
theorem brownian_limit_rational_metric_upper {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : ProbabilityTheory.iIndepFun W μ)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (q : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W q (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (q j)) (fun _ => μ.completion) P.toMeasure) :
    ∀ᵐ g ∂P.toMeasure, ∀ (x y t r s : ℚ) (htr : (t : ℝ) < r) (hrs : (r : ℝ) < s),
      ∃ z : ℝ, g ⟨![(x : ℝ), (y : ℝ), (t : ℝ), (s : ℝ)], htr.trans hrs⟩ ≤
        g ⟨![(x : ℝ), z, (t : ℝ), (r : ℝ)], htr⟩ +
        g ⟨![z, (y : ℝ), (r : ℝ), (s : ℝ)], hrs⟩ := by
  -- Countably intersect the fixed-quintuple events, ignoring unordered times.
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro y
  apply ae_all_iff.mpr
  intro t
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro s
  by_cases htr : (t : ℝ) < r
  · by_cases hrs : (r : ℝ) < s
    · filter_upwards [brownian_limit_metric_composition_upper μ W hW hind P φ hφ hlim
        x y t r s htr hrs] with g hg
      intro _ _
      exact hg
    · exact Filter.Eventually.of_forall (fun _ _ h => (hrs h).elim)
  · exact Filter.Eventually.of_forall (fun _ h _ => (htr h).elim)


private theorem tendsto_strict_point' (u v a b : ℕ → ℝ) (x y t s : ℝ)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (ha : Tendsto a atTop (𝓝 t)) (hb : Tendsto b atTop (𝓝 s))
    (hab : ∀ n, a n < b n) (hts : t < s) :
    Tendsto (fun n => (⟨![u n, v n, a n, b n], hab n⟩ : X)) atTop
      (𝓝 ⟨![x, y, t, s], hts⟩) := by
  -- Convergence in the strict-time subtype is coordinatewise.
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact ha
  · exact hb

/-- Rational upper witnesses extend to real endpoints by compactness and the
uniform distant-seam estimate, as in DOV L:metric-strong. -/
theorem brownian_metric_upper_of_rational
    (g : C(X, ℝ))
    (hlower : ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      ∀ z : ℝ, g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ ≤
        g ⟨![x, y, t, s], htr.trans hrs⟩)
    (hrat : ∀ (x y t r s : ℚ) (htr : (t : ℝ) < r) (hrs : (r : ℝ) < s),
      ∃ z : ℝ, g ⟨![(x : ℝ), (y : ℝ), (t : ℝ), (s : ℝ)], htr.trans hrs⟩ ≤
        g ⟨![(x : ℝ), z, (t : ℝ), (r : ℝ)], htr⟩ +
        g ⟨![z, (y : ℝ), (r : ℝ), (s : ℝ)], hrs⟩)
    (hdecay : ∀ (R a b A : ℝ), ∃ Z : ℝ, ∀ (x z t u : ℝ),
      |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b → ∀ htu : t < u,
      g ⟨![x, z, t, u], htu⟩ ≤ A ∧ g ⟨![z, x, t, u], htu⟩ ≤ A)
    (x y t r s : ℝ) (htr : t < r) (hrs : r < s) :
    ∃ z : ℝ, g ⟨![x, y, t, s], htr.trans hrs⟩ =
      g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ := by
  -- Approximate all five coordinates by rational sequences with ordered times.
  obtain ⟨Xq, _, _, hX⟩ := Real.exists_seq_rat_strictMono_tendsto x
  obtain ⟨Yq, _, _, hY⟩ := Real.exists_seq_rat_strictMono_tendsto y
  obtain ⟨Tq, _, _, hT⟩ := Real.exists_seq_rat_strictMono_tendsto t
  obtain ⟨Rq, _, _, hR⟩ := Real.exists_seq_rat_strictMono_tendsto r
  obtain ⟨Sq, _, _, hS⟩ := Real.exists_seq_rat_strictMono_tendsto s
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hT.eventually_lt hR htr).and (hR.eventually_lt hS hrs))
  have hn : Tendsto (fun n : ℕ => N + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  have hx := hX.comp hn
  have hy := hY.comp hn
  have ht := hT.comp hn
  have hr := hR.comp hn
  have hs := hS.comp hn
  have htr' (n : ℕ) : (Tq (N+n) : ℝ) < Rq (N+n) := (hN (N+n) (Nat.le_add_right N n)).1
  have hrs' (n : ℕ) : (Rq (N+n) : ℝ) < Sq (N+n) := (hN (N+n) (Nat.le_add_right N n)).2
  let parent (n : ℕ) : X := ⟨![(Xq (N+n) : ℝ), (Yq (N+n) : ℝ),
    (Tq (N+n) : ℝ), (Sq (N+n) : ℝ)], (htr' n).trans (hrs' n)⟩
  have hp : Tendsto parent atTop (𝓝 ⟨![x, y, t, s], htr.trans hrs⟩) :=
    tendsto_strict_point' _ _ _ _ x y t s hx hy ht hs
      (fun n => (htr' n).trans (hrs' n)) (htr.trans hrs)
  have hgp := (g.continuous.tendsto _).comp hp
  -- The accepted rational upper witness is an equality by the lower inequality.
  choose Z hZ using fun n => hrat (Xq (N+n)) (Yq (N+n)) (Tq (N+n))
    (Rq (N+n)) (Sq (N+n)) (htr' n) (hrs' n)
  have heq (n : ℕ) : g (parent n) =
      g ⟨![(Xq (N+n) : ℝ), Z n, (Tq (N+n) : ℝ), (Rq (N+n) : ℝ)], htr' n⟩ +
      g ⟨![Z n, (Yq (N+n) : ℝ), (Rq (N+n) : ℝ), (Sq (N+n) : ℝ)], hrs' n⟩ :=
    le_antisymm (hZ n) (hlower _ _ _ _ _ (htr' n) (hrs' n) (Z n))
  -- One compact endpoint box and time band control both child values.
  let B : ℝ := g ⟨![x, y, t, s], htr.trans hrs⟩ - 1
  let R : ℝ := max |x| |y| + 1
  obtain ⟨D, hD⟩ := hdecay R (t-1) (s+1) (B/2-1)
  have hboxx : ∀ᶠ n in atTop, |(Xq (N+n) : ℝ)| ≤ R := by
    have h := hx.abs.eventually_lt_const (show |x| < R by dsimp [R]; linarith [le_max_left |x| |y|])
    exact h.mono fun _ hn => hn.le
  have hboxy : ∀ᶠ n in atTop, |(Yq (N+n) : ℝ)| ≤ R := by
    have hyR : |y| < R := by
      dsimp [R]
      linarith only [le_max_right |x| |y|]
    exact (hy.abs.eventually_lt_const hyR).mono fun _ hn => hn.le
  have htime₁ : ∀ᶠ n in atTop, t-1 ≤ (Tq (N+n) : ℝ) :=
    (ht.eventually_const_lt (by linarith : t-1 < t)).mono fun _ h => h.le
  have htime₂ : ∀ᶠ n in atTop, (Sq (N+n) : ℝ) ≤ s+1 :=
    (hs.eventually_lt_const (by linarith : s < s+1)).mono fun _ h => h.le
  have hparent : ∀ᶠ n in atTop, B < g (parent n) :=
    hgp.eventually_const_lt (by dsimp [B]; linarith)
  have hbounded : ∀ᶠ n in atTop, Z n ∈ Set.Icc (-(max D 0)) (max D 0) := by
    filter_upwards [hboxx, hboxy, htime₁, htime₂, hparent] with n hxn hyn htn hsn hpn
    have hz : |Z n| < max D 0 := by
      by_contra hnot
      have hz' : D ≤ |Z n| := (le_max_left D 0).trans (le_of_not_gt hnot)
      have hleft := (hD (Xq (N+n)) (Z n) (Tq (N+n)) (Rq (N+n)) hxn hz' htn ((hrs' n).le.trans hsn)
        (htr' n)).1
      have hright := (hD _ _ _ _ hyn hz' (htn.trans (htr' n).le) hsn (hrs' n)).2
      rw [heq n] at hpn
      linarith
    exact ⟨by linarith [neg_abs_le (Z n)], by linarith [le_abs_self (Z n)]⟩
  -- A compact seam subsequence converges; continuity passes the equality to the limit.
  obtain ⟨z, _, ψ, hψ, hz⟩ := isCompact_Icc.tendsto_subseq' hbounded.frequently
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hl := tendsto_strict_point' _ _ _ _ x z t r (hx.comp hψt) hz
    (ht.comp hψt) (hr.comp hψt) (fun n => htr' (ψ n)) htr
  have hright := tendsto_strict_point' _ _ _ _ z y r s hz (hy.comp hψt)
    (hr.comp hψt) (hs.comp hψt) (fun n => hrs' (ψ n)) hrs
  have hp' := hgp.comp hψt
  have hc := ((g.continuous.tendsto _).comp hl).add ((g.continuous.tendsto _).comp hright)
  refine ⟨z, tendsto_nhds_unique hp' ?_⟩
  apply hc.congr'
  filter_upwards with n
  exact (heq (ψ n)).symm


/-- The supplied global FDD law satisfies simultaneous attained metric
composition, by `brownian_metric_upper_of_rational` (DOV L:metric-strong). -/
theorem brownian_limit_metric_composition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : ProbabilityTheory.iIndepFun W μ)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (q : Fin m → X), TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W q (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (q j)) (fun _ => μ.completion) P.toMeasure) :
    ∀ᵐ g ∂P.toMeasure, ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
      ∃ z : ℝ, (∀ w : ℝ, g ⟨![x, w, t, r], htr⟩ + g ⟨![w, y, r, s], hrs⟩ ≤
        g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩) ∧
        g ⟨![x, y, t, s], htr.trans hrs⟩ =
          g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩ := by
  -- Intersect the lower, rational upper, and uniform decay events on this law.
  filter_upwards [brownian_limit_metric_composition_lower μ W P φ hφ hlim,
    brownian_limit_rational_metric_upper μ W hW hind P φ hφ hlim,
    brownian_limit_distant_seam_decay μ W hW hind P φ hφ hlim] with g hl hr hd
  intro x y t r s htr hrs
  -- Equality supplies an attained global maximum by the all-real lower bound.
  obtain ⟨z, hz⟩ := brownian_metric_upper_of_rational g
    (fun x y t r s htr hrs => (hl x y t r s htr hrs).1) hr hd x y t r s htr hrs
  exact ⟨z, fun w => (hl x y t r s htr hrs).1 w |>.trans_eq hz, hz⟩

/-- The actual Brownian limit law has both independent slab fields and the
simultaneous attained composition law, by `brownian_limit_slab_fields_independent`
and `brownian_limit_metric_composition` (DOV L:metric-strong). -/
theorem brownian_limit_slab_independence_and_metric_composition
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ℤ → Ω → C(ℝ, ℝ)) (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ)
    (hind : ProbabilityTheory.iIndepFun W μ) :
    ∃ P : ProbabilityMeasure C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω)
          atTop (fun g : C(X, ℝ) => fun i j => g (z i j))
          (fun _ => μ.completion) P.toMeasure) ∧
      (∀ (ι : Type) (Y : ι → Type) [∀ i, TopologicalSpace (Y i)]
        [∀ i, SecondCountableTopology (Y i)] [∀ i, LocallyCompactSpace (Y i)]
        (c : ∀ i, C(Y i, X)) (a b : ι → ℝ),
        (∀ i y, a i ≤ (c i y).val 2) → (∀ i y, (c i y).val 3 ≤ b i) →
        (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        ProbabilityTheory.iIndepFun (fun i (g : C(X, ℝ)) => g.comp (c i)) P.toMeasure) ∧
      (∀ᵐ g ∂P.toMeasure, ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
        ∃ z : ℝ, (∀ w : ℝ, g ⟨![x, w, t, r], htr⟩ + g ⟨![w, y, r, s], hrs⟩ ≤
          g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩) ∧
          g ⟨![x, y, t, s], htr.trans hrs⟩ =
            g ⟨![x, z, t, r], htr⟩ + g ⟨![z, y, r, s], hrs⟩) := by
  -- Preserve the law, original-index subsequence and all slab certificates.
  obtain ⟨P, φ, hφ, hslab, hindep⟩ := brownian_limit_slab_fields_independent μ W hW hind
  refine ⟨P, φ, hφ, hslab, hindep, ?_⟩
  -- The Unit block supplies the FDD certificate required by composition.
  exact brownian_limit_metric_composition μ W hW hind P φ hφ
    (brownian_slab_fdd_to_fdd μ W P φ hslab)

end PathLaws.DL
