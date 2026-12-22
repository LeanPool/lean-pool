/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weak.Regularity
public import LeanPool.LiYau.ThmCScale

/-!
# (PHI) for weak solutions (Definition `hub`(a)) and Theorem D(a) in the paper's form

The paper's parabolic Harnack inequality (PHI) is stated for nonnegative weak solutions, with
essential supremum and infimum. `SolClass.PHI` is the same inequality for regular solutions,
pointwise. Here:

* `WeakSolData.PHIw`: (PHI) for positive weak solutions `u` on `Qbar_{2r}(s,z)`, in the form
  `u(q) ≤ C_PH u(q')` for `ds dμ`-a.e. `q` in the lower and a.e. `q'` in the upper box, which is
  `ess sup ≤ C_PH ess inf`;
* `PHIw_of_PHI`: (PHI) for regular solutions implies (PHI) for weak solutions, with the same
  constant: apply (PHI) to the time mollifications on slightly smaller cylinders and pass to the
  limit (local uniform convergence to the continuous version);
* `PHI_of_PHIw`: conversely, (PHI) for weak solutions gives (PHI) for regular solutions
  (`v + c` is a positive weak solution; an a.e. inequality between continuous functions holds
  pointwise on open sets, `le_of_ae_ae`, and extends to the closed time intervals by continuity;
  then `c ↓ 0`);
* `PHIwn`, `PHIwn_of_PHIw`, `PHIw_of_PHIwn`: the same for nonnegative weak solutions (the
  paper's class), via `u + 1/(n+1)`;
* `LinkKernel.localChar_i_iff_a_weak`, `localChar_a_scale_invariant_weak`: Theorem D(a) with
  (PHI) for weak solutions.
-/

@[expose] public section

open Set Metric Filter Topology MeasureTheory

namespace LiYau


/-- Boundary times are `ds dμ`-null: a.e. point of `[a,b] × T` lies in `(a,b) × T`. -/
lemma ae_Ioo_prod_of_Icc {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {a b : ℝ} {T : Set X} (hT : MeasurableSet T) :
    ∀ᵐ q ∂((volume : Measure ℝ).prod μ).restrict (Icc a b ×ˢ T), q ∈ Ioo a b ×ˢ T := by
  rw [ae_restrict_iff' (measurableSet_Icc.prod hT), ae_iff]
  have hnull : (volume : Measure ℝ).prod μ (({a, b} : Set ℝ) ×ˢ (univ : Set X)) = 0 := by
    rw [Measure.prod_prod, ((Set.finite_singleton b).insert a).measure_zero (volume : Measure ℝ),
      zero_mul]
  refine measure_mono_null (fun q hq => ?_) hnull
  have hq' : ¬(q ∈ Icc a b ×ˢ T → q ∈ Ioo a b ×ˢ T) := hq
  obtain ⟨h1, h2⟩ := not_imp.1 hq'
  obtain ⟨⟨ha, hb⟩, hs⟩ := h1
  refine ⟨?_, mem_univ _⟩
  by_contra hne
  apply h2
  refine ⟨⟨lt_of_le_of_ne ha ?_, lt_of_le_of_ne hb ?_⟩, hs⟩
  · intro h; exact hne (Or.inl h.symm)
  · intro h; exact hne (Or.inr h)

/-- An inequality `f(q) ≤ C g(q')` for a.e. `q ∈ U` and a.e. `q' ∈ V` between functions
continuous on the open sets `U`, `V` holds at every point, when `ν` charges open sets. -/
lemma le_of_ae_ae {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (ν : Measure α) [ν.IsOpenPosMeasure] {U V : Set α} (hU : IsOpen U) (hV : IsOpen V)
    {f g : α → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V) {C : ℝ}
    (h : ∀ᵐ q ∂ν.restrict U, ∀ᵐ q' ∂ν.restrict V, f q ≤ C * g q') :
    ∀ q ∈ U, ∀ q' ∈ V, f q ≤ C * g q' := by
  intro q hq q' hq'
  by_contra hlt
  have hlt' : C * g q' < f q := not_le.1 hlt
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (f q + C * g q') / 2 := ⟨_, rfl⟩
  have hU' : IsOpen (U ∩ f ⁻¹' Ioi m) := hf.isOpen_inter_preimage hU isOpen_Ioi
  have hV' : IsOpen (V ∩ (fun y => C * g y) ⁻¹' Iio m) :=
    (continuousOn_const.mul hg).isOpen_inter_preimage hV isOpen_Iio
  have hqm : q ∈ U ∩ f ⁻¹' Ioi m := ⟨hq, show m < f q by rw [hm]; linarith⟩
  have hqm' : q' ∈ V ∩ (fun y => C * g y) ⁻¹' Iio m := ⟨hq', show C * g q' < m by rw [hm]; linarith⟩
  have hpos := hU'.measure_pos ν ⟨q, hqm⟩
  have hpos' := hV'.measure_pos ν ⟨q', hqm'⟩
  have h1 : ∀ᵐ x ∂ν.restrict (U ∩ f ⁻¹' Ioi m), ∀ᵐ y ∂ν.restrict V, f x ≤ C * g y :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left h
  have : (ae (ν.restrict (U ∩ f ⁻¹' Ioi m))).NeBot := ae_restrict_neBot.2 hpos.ne'
  obtain ⟨x, hx, hxU⟩ := (h1.and (ae_restrict_mem hU'.measurableSet)).exists
  have h2 : ∀ᵐ y ∂ν.restrict (V ∩ (fun y => C * g y) ⁻¹' Iio m), f x ≤ C * g y :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hx
  have : (ae (ν.restrict (V ∩ (fun y => C * g y) ⁻¹' Iio m))).NeBot :=
    ae_restrict_neBot.2 hpos'.ne'
  obtain ⟨y, hy, hyV⟩ := (h2.and (ae_restrict_mem hV'.measurableSet)).exists
  have e1 : m < f x := hxU.2
  have e2 : C * g y < m := hyV.2
  linarith

/-- Extension of `f(x) ≤ g(y)` from `U × V` to `A × B`, `A ⊆ closure U`, `B ⊆ closure V`. -/
lemma le_extend_closure {α : Type*} [TopologicalSpace α] {f g : α → ℝ} {U V A B : Set α}
    (hA : A ⊆ closure U) (hB : B ⊆ closure V) (hf : ∀ x ∈ A, ContinuousWithinAt f U x)
    (hg : ∀ y ∈ B, ContinuousWithinAt g V y) (h : ∀ x ∈ U, ∀ y ∈ V, f x ≤ g y) :
    ∀ x ∈ A, ∀ y ∈ B, f x ≤ g y := by
  intro x hx y hy
  have h1 : ∀ y' ∈ V, f x ≤ g y' := fun y' hy' =>
    ContinuousWithinAt.closure_le (hA hx) (hf x hx) continuousWithinAt_const
      (fun x' hx' => h x' hx' y' hy')
  exact ContinuousWithinAt.closure_le (hB hy) continuousWithinAt_const (hg y hy) h1

lemma Icc_prod_subset_closure {X : Type*} [TopologicalSpace X] {a b : ℝ} (hab : a < b)
    (T : Set X) : Icc a b ×ˢ T ⊆ closure (Ioo a b ×ˢ T) := by
  rw [closure_prod_eq, closure_Ioo hab.ne]
  exact prod_mono Subset.rfl subset_closure

namespace SolClass

namespace WeakSolData

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {S : SolClass X} (W : WeakSolData S)

/-- Definition `hub`(a), (PHI) for positive weak solutions up to the radius `r₀`, with
essential supremum and infimum: for `0 < r ≤ r₀` and every positive weak solution `u` on
`Qbar_{2r}(s,z) = [s-4r², s] × Bbar(z,2r)`, `u(q) ≤ C_PH u(q')` for `ds dμ`-a.e.
`q ∈ [s-3r², s-2r²] × B(z,r)` and a.e. `q' ∈ [s-r², s] × B(z,r)`. -/
def PHIw (r0 CPH : ℝ) : Prop :=
  ∀ (s : ℝ) (z : X) (r : ℝ), 0 < r → r ≤ r0 → ∀ u, W.Weak s z (2 * r) u →
    ∀ᵐ q ∂((volume : Measure ℝ).prod S.μ).restrict
        (Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r),
      ∀ᵐ q' ∂((volume : Measure ℝ).prod S.μ).restrict (Icc (s - r ^ 2) s ×ˢ ball z r),
        u q.1 q.2 ≤ CPH * u q'.1 q'.2

/-- Definition `hub`(a), (PHI) for nonnegative weak solutions up to the radius `r₀`, with
essential supremum and infimum (the paper's form). -/
def PHIwn (r0 CPH : ℝ) : Prop :=
  ∀ (s : ℝ) (z : X) (r : ℝ), 0 < r → r ≤ r0 → ∀ u, W.NonnegWeak s z (2 * r) u →
    ∀ᵐ q ∂((volume : Measure ℝ).prod S.μ).restrict
        (Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r),
      ∀ᵐ q' ∂((volume : Measure ℝ).prod S.μ).restrict (Icc (s - r ^ 2) s ×ˢ ball z r),
        u q.1 q.2 ≤ CPH * u q'.1 q'.2

/-- (PHI) for positive weak solutions gives (PHI) for nonnegative weak solutions: apply it to
`u + 1/(n+1)` and let `n → ∞`. -/
theorem PHIwn_of_PHIw {r0 CPH : ℝ} (h : W.PHIw r0 CPH) : W.PHIwn r0 CPH := by
  intro s z r hr hrr u hu
  have hn : ∀ n : ℕ, ∀ᵐ q ∂((volume : Measure ℝ).prod S.μ).restrict
      (Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r),
      ∀ᵐ q' ∂((volume : Measure ℝ).prod S.μ).restrict (Icc (s - r ^ 2) s ×ˢ ball z r),
        u q.1 q.2 + 1 / ((n : ℝ) + 1) ≤ CPH * (u q'.1 q'.2 + 1 / ((n : ℝ) + 1)) :=
    fun n => h s z r hr hrr _ (W.nonneg_add hu (by positivity))
  filter_upwards [ae_all_iff.2 hn] with q hq
  filter_upwards [ae_all_iff.2 hq] with q' hq'
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := le_of_tendsto_of_tendsto (ht.const_add (u q.1 q.2))
    ((ht.const_add (u q'.1 q'.2)).const_mul CPH) (Eventually.of_forall hq')
  simpa only [add_zero] using this

theorem PHIw_of_PHIwn {r0 CPH : ℝ} (h : W.PHIwn r0 CPH) : W.PHIw r0 CPH :=
  fun s z r hr hrr u hu => h s z r hr hrr u (W.weak_nonneg hu)

omit [MeasurableSpace X] in
lemma mem_ocyl_iff {s : ℝ} {z : X} {R : ℝ} (p : ℝ × X) :
    p ∈ ocyl s z R ↔ (s - R ^ 2 < p.1 ∧ p.1 < s) ∧ dist p.2 z < R := Iff.rfl

/-- **(PHI) for regular solutions implies (PHI) for weak solutions**, with the same constant. -/
theorem PHIw_of_PHI [ProperSpace X] [OpensMeasurableSpace X]
    [SFinite S.μ] {r0 CPH : ℝ} (hPHI : S.PHI r0 CPH) (hr0 : 0 < r0) : W.PHIw r0 CPH := by
  intro s z r hr hrr u hu
  have h2r : 0 < 2 * r := by positivity
  obtain ⟨v, hvae, hvc, hvpos⟩ := W.version hPHI hr0 h2r hu
  obtain ⟨un, utn, hreg, hconv, -⟩ := W.mollify hu hvae hvc
  have hO : IsOpen (ocyl s z (2 * r)) := isOpen_Ioo.prod isOpen_ball
  -- the pointwise inequality for the continuous version
  have key : ∀ q ∈ Ioo (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r,
      ∀ q' ∈ Ioo (s - r ^ 2) s ×ˢ ball z r, v q.1 q.2 ≤ CPH * v q'.1 q'.2 := by
    intro q hq q' hq'
    obtain ⟨⟨hτ1, hτ2⟩, hy⟩ := hq
    obtain ⟨⟨hτ1', hτ2'⟩, hy'⟩ := hq'
    rw [mem_ball] at hy hy'
    have hd : dist q.2 z ^ 2 < r ^ 2 := by nlinarith [dist_nonneg (x := q.2) (y := z)]
    have hd' : dist q'.2 z ^ 2 < r ^ 2 := by nlinarith [dist_nonneg (x := q'.2) (y := z)]
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min (q.1 - (s - 3 * r ^ 2)) (s - q'.1))
        (min (r ^ 2 - dist q.2 z ^ 2) (r ^ 2 - dist q'.2 z ^ 2)) := ⟨_, rfl⟩
    have hε1 : ε ≤ q.1 - (s - 3 * r ^ 2) := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ s - q'.1 := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
    have hε3 : ε ≤ r ^ 2 - dist q.2 z ^ 2 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hε4 : ε ≤ r ^ 2 - dist q'.2 z ^ 2 := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hε0 : 0 < ε := by
      rw [hε]; refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (r ^ 2 - ε / 2) := ⟨_, rfl⟩
    have hρ2 : ρ ^ 2 = r ^ 2 - ε / 2 := by rw [hρ]; exact Real.sq_sqrt (by nlinarith)
    have hρ0 : 0 < ρ := by rw [hρ]; exact Real.sqrt_pos.2 (by nlinarith)
    have hρr : ρ < r := by nlinarith
    have hyρ : dist q.2 z < ρ := by nlinarith [dist_nonneg (x := q.2) (y := z)]
    have hyρ' : dist q'.2 z < ρ := by nlinarith [dist_nonneg (x := q'.2) (y := z)]
    have hKsub : Icc (s - ε - 4 * ρ ^ 2) (s - ε) ×ˢ closedBall z (2 * ρ) ⊆ ocyl s z (2 * r) := by
      intro p hp
      obtain ⟨⟨ht1, ht2⟩, hw⟩ := hp
      rw [mem_closedBall] at hw
      exact (mem_ocyl_iff p).2 ⟨⟨by nlinarith, by linarith⟩, by linarith⟩
    have hK : Icc (s - ε - 4 * ρ ^ 2) (s - ε) ×ˢ closedBall z (2 * ρ) = cyl (s - ε) z (2 * ρ) := by
      rw [cyl, mul_pow]; norm_num
    have hKc : IsCompact (Icc (s - ε - 4 * ρ ^ 2) (s - ε) ×ˢ closedBall z (2 * ρ)) :=
      isCompact_Icc.prod (isCompact_closedBall z _)
    have hKne : (Icc (s - ε - 4 * ρ ^ 2) (s - ε) ×ˢ closedBall z (2 * ρ)).Nonempty :=
      ⟨(s - ε, z), Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨by nlinarith [sq_nonneg ρ], le_rfl⟩,
        mem_closedBall_self (by linarith)⟩⟩
    obtain ⟨q0, hq0K, hq0⟩ := hKc.exists_isMinOn hKne (hvc.mono hKsub)
    have hm : 0 < v q0.1 q0.2 := hvpos q0 (hKsub hq0K)
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).1 hconv _ hKsub hKc
    have hev := (Metric.tendstoUniformlyOn_iff.1 hunif) _ hm
    have hsolev := hreg (s - ε) z (2 * ρ) (by positivity) (by rw [← hK]; exact hKsub)
    have hqmem : q ∈ ocyl s z (2 * r) :=
      (mem_ocyl_iff q).2 ⟨⟨by nlinarith, by nlinarith⟩, by linarith⟩
    have hqmem' : q' ∈ ocyl s z (2 * r) :=
      (mem_ocyl_iff q').2 ⟨⟨by nlinarith, by linarith⟩, by linarith⟩
    refine le_of_tendsto_of_tendsto (hconv.tendsto_at hqmem)
      ((hconv.tendsto_at hqmem').const_mul CPH) ?_
    filter_upwards [hev, hsolev] with n hn hsol
    have hsol' : S.Sol (Icc (s - ε - 4 * ρ ^ 2) (s - ε) ×ˢ closedBall z (2 * ρ)) (un n)
      (utn n) := by
      rw [hK]; exact hsol
    refine hPHI (s - ε) z ρ hρ0 (hρr.le.trans hrr) (un n) (utn n) hsol' (fun p hp => ?_) q ?_ q' ?_
    · have h1 : dist (v p.1 p.2) (un n p.1 p.2) < v q0.1 q0.2 := hn p hp
      have h2 : v q0.1 q0.2 ≤ v p.1 p.2 := isMinOn_iff.1 hq0 p hp
      rw [Real.dist_eq, abs_lt] at h1
      linarith [h1.2]
    · exact Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨by nlinarith, by nlinarith⟩, mem_ball.2 hyρ⟩
    · exact Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨by nlinarith, by linarith⟩, mem_ball.2 hyρ'⟩
  -- from the version to `u`, almost everywhere
  have hvae0 : ∀ᵐ p ∂((volume : Measure ℝ).prod S.μ), p ∈ ocyl s z (2 * r) →
      v p.1 p.2 = u p.1 p.2 :=
    (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_ball)).1 hvae
  have hA : ∀ᵐ q ∂((volume : Measure ℝ).prod S.μ).restrict
      (Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r),
      q ∈ Ioo (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r ∧ u q.1 q.2 = v q.1 q.2 := by
    filter_upwards [ae_Ioo_prod_of_Icc S.μ measurableSet_ball, ae_restrict_of_ae hvae0]
      with q hq hq2
    refine ⟨hq, (hq2 ?_).symm⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    rw [mem_ball] at h3
    exact (mem_ocyl_iff q).2 ⟨⟨by nlinarith, by nlinarith⟩, by linarith⟩
  have hB : ∀ᵐ q ∂((volume : Measure ℝ).prod S.μ).restrict (Icc (s - r ^ 2) s ×ˢ ball z r),
      q ∈ Ioo (s - r ^ 2) s ×ˢ ball z r ∧ u q.1 q.2 = v q.1 q.2 := by
    filter_upwards [ae_Ioo_prod_of_Icc S.μ measurableSet_ball, ae_restrict_of_ae hvae0]
      with q hq hq2
    refine ⟨hq, (hq2 ?_).symm⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    rw [mem_ball] at h3
    exact (mem_ocyl_iff q).2 ⟨⟨by nlinarith, h2⟩, by linarith⟩
  filter_upwards [hA] with q hq
  filter_upwards [hB] with q' hq'
  rw [hq.2, hq'.2]
  exact key q hq.1 q' hq'.1

/-- **(PHI) for weak solutions implies (PHI) for regular solutions**, with the same constant
(`C_PH ≥ 1`). -/
theorem PHI_of_PHIw [OpensMeasurableSpace X] [SecondCountableTopology X] [SFinite S.μ]
    [S.μ.IsOpenPosMeasure] {r0 CPH : ℝ} (h : W.PHIw r0 CPH) (hCPH : 1 ≤ CPH) :
    S.PHI r0 CPH := by
  intro s z r hr hrr v vt hv hv0 q hq q' hq'
  have hcyl : cyl s z (2 * r) = Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r) := by
    rw [cyl, mul_pow]; norm_num
  obtain ⟨hvc, -, -⟩ := S.sol_cont hv
  have hAK : Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r ⊆
      Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    exact Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨by nlinarith, by nlinarith⟩,
      ball_subset_closedBall (ball_subset_ball (by linarith) h3)⟩
  have hBK : Icc (s - r ^ 2) s ×ˢ ball z r ⊆ Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    exact Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨by nlinarith, h2⟩,
      ball_subset_closedBall (ball_subset_ball (by linarith) h3)⟩
  have key : ∀ c : ℝ, 0 < c → v q.1 q.2 + c ≤ CPH * (v q'.1 q'.2 + c) := by
    intro c hc
    have hsol : S.Sol (cyl s z (2 * r)) (fun t y => 1 * v t y + c) (fun t y => 1 * vt t y) := by
      rw [hcyl]; exact S.sol_affine hv 1 c
    have hw := W.sol_weak (by positivity) hsol (fun p hp => by
      have := hv0 p (hcyl ▸ hp); simp only [one_mul]; linarith)
    have hae := h s z r hr hrr _ hw
    have hU : IsOpen (Ioo (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r) :=
      isOpen_Ioo.prod isOpen_ball
    have hV : IsOpen (Ioo (s - r ^ 2) s ×ˢ ball z r) := isOpen_Ioo.prod isOpen_ball
    have hUA : Ioo (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r ⊆
        Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r := prod_mono Ioo_subset_Icc_self Subset.rfl
    have hVB : Ioo (s - r ^ 2) s ×ˢ ball z r ⊆ Icc (s - r ^ 2) s ×ˢ ball z r :=
      prod_mono Ioo_subset_Icc_self Subset.rfl
    have hf : ContinuousOn (fun p : ℝ × X => 1 * v p.1 p.2 + c)
        (Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r)) :=
      (continuousOn_const.mul hvc).add continuousOn_const
    have hpt := le_of_ae_ae ((volume : Measure ℝ).prod S.μ) hU hV
      (hf.mono (hUA.trans hAK)) (hf.mono (hVB.trans hBK))
      (ae_restrict_of_ae_restrict_of_subset hUA
        (hae.mono fun x hx => ae_restrict_of_ae_restrict_of_subset hVB hx))
    have hext := le_extend_closure (f := fun p : ℝ × X => 1 * v p.1 p.2 + c)
      (g := fun p : ℝ × X => CPH * (1 * v p.1 p.2 + c))
      (Icc_prod_subset_closure (by nlinarith) (ball z r))
      (Icc_prod_subset_closure (by nlinarith) (ball z r))
      (fun x hx => ((hf x (hAK hx)).mono (hUA.trans hAK)))
      (fun y hy => ((continuousOn_const.mul hf) y (hBK hy)).mono (hVB.trans hBK)) hpt q hq q' hq'
    simpa only [one_mul] using hext
  by_contra hlt
  have hd : 0 < v q.1 q.2 - CPH * v q'.1 q'.2 := by linarith [not_le.1 hlt]
  have hC0 : 0 < CPH := by linarith
  have hC0' := hC0.ne'
  have hk := key ((v q.1 q.2 - CPH * v q'.1 q'.2) / (2 * CPH)) (by positivity)
  have hdiv : CPH * ((v q.1 q.2 - CPH * v q'.1 q'.2) / (2 * CPH)) =
      (v q.1 q.2 - CPH * v q'.1 q'.2) / 2 := by
    field_simp
  have hnn : 0 ≤ (v q.1 q.2 - CPH * v q'.1 q'.2) / (2 * CPH) := by positivity
  rw [mul_add, hdiv] at hk
  linarith

end WeakSolData

end SolClass

namespace LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] (G : LinkKernel X)

instance isOpenPosMeasure_S : G.S.μ.IsOpenPosMeasure := by
  rw [G.S_μ]; exact G.isOpenPosMeasure

/-- **Theorem `local-characterizations`(a) with (PHI) for weak solutions** (Definition `hub`):
(i) ⇔ (PHI) for nonnegative weak solutions (essential sup and inf) and (PE) up to some radius
`r₀ ∈ (0, R₀]`. -/
theorem localChar_i_iff_a_weak (W : SolClass.WeakSolData G.S) {R0 : ℝ} (hR0 : 0 < R0) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R0 ^ 2) δ) ↔
    (∃ r0 CPH CPE : ℝ, 0 < r0 ∧ r0 ≤ R0 ∧ 1 ≤ CPH ∧ 1 ≤ CPE ∧
      W.PHIwn r0 CPH ∧ G.S.PE r0 CPE) := by
  rw [G.localChar_i_iff_a hR0]
  constructor
  · rintro ⟨r0, CPH, CPE, hr0, hrR, hCPH, hCPE, hPHI, hPE⟩
    exact ⟨r0, CPH, CPE, hr0, hrR, hCPH, hCPE,
      W.PHIwn_of_PHIw (W.PHIw_of_PHI hPHI hr0), hPE⟩
  · rintro ⟨r0, CPH, CPE, hr0, hrR, hCPH, hCPE, hPHI, hPE⟩
    exact ⟨r0, CPH, CPE, hr0, hrR, hCPH, hCPE,
      W.PHI_of_PHIw (W.PHIw_of_PHIwn hPHI) hCPH, hPE⟩

/-- **Theorem `local-characterizations`(a), scale-invariant form, with (PHI) for weak
solutions**. -/
theorem localChar_a_scale_invariant_weak (W : SolClass.WeakSolData G.S) :
    (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A 0 δ) ↔
    (∃ CPH CPE : ℝ, 1 ≤ CPH ∧ 1 ≤ CPE ∧ ∀ r0 : ℝ, 0 < r0 →
      W.PHIwn r0 CPH ∧ G.S.PE r0 CPE) := by
  rw [G.localChar_a_scale_invariant]
  constructor
  · rintro ⟨CPH, CPE, hCPH, hCPE, h⟩
    exact ⟨CPH, CPE, hCPH, hCPE, fun r0 hr0 =>
      ⟨W.PHIwn_of_PHIw (W.PHIw_of_PHI (h r0 hr0).1 hr0), (h r0 hr0).2⟩⟩
  · rintro ⟨CPH, CPE, hCPH, hCPE, h⟩
    exact ⟨CPH, CPE, hCPH, hCPE, fun r0 hr0 =>
      ⟨W.PHI_of_PHIw (W.PHIw_of_PHIwn (h r0 hr0).1) hCPH, (h r0 hr0).2⟩⟩

end LinkKernel

end LiYau
