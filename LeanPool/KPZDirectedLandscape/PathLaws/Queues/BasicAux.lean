/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Basic aux -/

@[expose] public section

/-! # Half-line integral facts for exponential queues

Routine analytic ingredients for H, `Q400` and `QPDpRp`.
-/

open MeasureTheory Filter Topology Set

namespace PathLaws.Queues

/-- H, `Q400`: exponential domination on a left tail and continuity give
integrability on every left half-line. -/
theorem integrableOn_Iic_of_exponential_tail {f : ℝ → ℝ} (hf : Continuous f)
    {c : ℝ} (hc : 0 < c)
    (htail : ∀ᶠ x in atBot, ‖f x‖ ≤ Real.exp (c * x)) (y : ℝ) :
    IntegrableOn f (Iic y) := by
  -- Integrate the exponential majorant on a sufficiently far left tail.
  obtain ⟨a, ha⟩ := eventually_atBot.mp htail
  have hleft : IntegrableOn f (Iic a) :=
    (integrableOn_exp_mul_Iic hc a).mono' hf.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iic (fun x hx => ha x hx))
  -- The remaining part lies in a compact interval.
  have hcompact : IntegrableOn f (Icc a (max a y)) := hf.integrableOn_Icc
  exact (hleft.union hcompact).mono_set (by
    intro x hx
    by_cases hxa : x ≤ a
    · exact Or.inl hxa
    · exact Or.inr ⟨le_of_not_ge hxa, hx.trans (le_max_right a y)⟩)

/-- H, `Iyp`: a continuous left-integrable integrand differentiates its cumulative integral. -/
theorem hasDerivAt_integral_Iic {f : ℝ → ℝ} (hf : Continuous f)
    (hi : ∀ y, IntegrableOn f (Iic y)) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in Iic y, f t) (f x) x := by
  have heq : (fun y => ∫ t in Iic y, f t) =
      fun y => (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..y, f t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi y)]
    ring
  rw [heq]
  exact (hf.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

/-- H, `QPDpRp`: the indefinite half-line integral of a continuous, locally
left-integrable function is continuous. -/
theorem continuous_integral_Iic {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ y : ℝ, IntegrableOn f (Iic y)) :
    Continuous (fun y : ℝ => ∫ x in Iic y, f x) := by
  exact continuous_iff_continuousAt.mpr fun y =>
    (hasDerivAt_integral_Iic hf hint y).continuousAt

/-- H, `Andef`: countably many closed tail tests express convergence to zero. -/
theorem measurableSet_tendsto_zero_atBot {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (F : X → ℝ → ℝ)
    (hF : ∀ x, Continuous (fun p => F p x)) :
    MeasurableSet {p : X | Tendsto (F p) atBot (𝓝 0)} := by
  have heq : {p : X | Tendsto (F p) atBot (𝓝 0)} =
      ⋂ ε : ℚ, ⋂ (_ : 0 < ε), ⋃ n : ℕ,
        ⋂ x : ℝ, ⋂ (_ : x ≤ -(n : ℝ)), {p : X | |F p x| ≤ (ε : ℝ)} := by
    ext p
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hp ε hε
      obtain ⟨a, ha⟩ := eventually_atBot.mp
        ((Metric.tendsto_nhds.mp hp) ε (Rat.cast_pos.mpr hε))
      obtain ⟨n, hn⟩ := exists_nat_ge (-a)
      refine ⟨n, fun x hx => ?_⟩
      have hxa : x ≤ a := by linarith only [hx, hn]
      simpa only [Real.dist_eq, sub_zero] using (ha x hxa).le
    · intro hp
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
      obtain ⟨n, hn⟩ := hp q (Rat.cast_pos.mp hq0)
      filter_upwards [eventually_le_atBot (-(n : ℝ))] with x hx
      simpa only [Real.dist_eq, sub_zero] using (hn x hx).trans_lt hqε
  rw [heq]
  refine .iInter (fun ε => .iInter (fun _ => .iUnion (fun n => ?_)))
  exact (isClosed_iInter (fun x => isClosed_iInter (fun _ =>
    isClosed_le (hF x).abs continuous_const))).measurableSet

/-- H, `Q400`: a positive extended-real liminf is equivalent to a positive
rational linear bound on a sufficiently far left tail. -/
theorem positive_liminf_iff_linear_tail (f : ℝ → ℝ) :
    (0 : EReal) < liminf (fun x : ℝ => ((f x / x : ℝ) : EReal)) atBot ↔
      ∃ q : ℚ, 0 < q ∧ ∃ n : ℕ, ∀ x : ℝ,
        x ≤ -((n : ℝ) + 1) → f x ≤ (q : ℝ) * x := by
  constructor
  · intro h
    obtain ⟨c, hc0, hclim⟩ := EReal.exists_between_coe_real h
    obtain ⟨q, hq0, hqc⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hc0)
    obtain ⟨a, ha⟩ := eventually_atBot.mp (eventually_lt_of_lt_liminf hclim)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    refine ⟨q, Rat.cast_pos.mp hq0, n, fun x hx => ?_⟩
    have hx0 : x < 0 := by linarith only [hx, Nat.cast_nonneg (α := ℝ) n]
    have hxa : x ≤ a := by linarith only [hx, hn]
    have hratio : (q : ℝ) < f x / x := hqc.trans (EReal.coe_lt_coe_iff.mp (ha x hxa))
    exact ((lt_div_iff_of_neg hx0).mp hratio).le
  · rintro ⟨q, hq, n, hn⟩
    have htail : ∀ᶠ x in atBot, ((q : ℝ) : EReal) ≤ ((f x / x : ℝ) : EReal) := by
      filter_upwards [eventually_le_atBot (-((n : ℝ) + 1))] with x hx
      have hx0 : x < 0 := by linarith only [hx, Nat.cast_nonneg (α := ℝ) n]
      exact EReal.coe_le_coe_iff.mpr ((le_div_iff_of_neg hx0).mpr (hn x hx))
    have hbound := le_liminf_of_le (h := htail)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (Rat.cast_pos.mpr hq)) hbound

/-- H, `Q400`: the positive-liminf domain is Borel for a family with continuous evaluations. -/
theorem measurableSet_positive_liminf {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (F : X → ℝ → ℝ)
    (hF : ∀ x, Continuous (fun p => F p x)) :
    MeasurableSet {p : X |
      (0 : EReal) < liminf (fun x : ℝ => ((F p x / x : ℝ) : EReal)) atBot} := by
  simp only [positive_liminf_iff_linear_tail, ofPred_exists, ofPred_and]
  refine .iUnion (fun q => (by
    by_cases hq : 0 < q
    · simp only [hq, ofPred_true, univ_inter]
      refine .iUnion (fun n => ?_)
      simp only [ofPred_forall]
      exact (isClosed_iInter (fun x => isClosed_iInter (fun _ =>
        isClosed_le (hF x) continuous_const))).measurableSet
    · simp only [hq, ofPred_false, empty_inter]
      exact MeasurableSet.empty))

/-- H, `lem:OCYlim`: exponential comparison bounds the logarithmic half-line
integral between two nearby linear slopes, with constant logarithmic errors. -/
theorem log_integral_Iic_div_bounds {f : ℝ → ℝ} {c a b : ℝ}
    (hf : Tendsto (fun x : ℝ => f x / x) atBot (𝓝 c))
    (hI : ∀ y : ℝ, IntegrableOn (fun x => Real.exp (f x)) (Iic y))
    (ha : 0 < a) (hac : a < c) (hcb : c < b) :
    ∀ᶠ y in atBot,
      a - Real.log a / y ≤ Real.log (∫ x in Iic y, Real.exp (f x)) / y ∧
      Real.log (∫ x in Iic y, Real.exp (f x)) / y ≤ b - Real.log b / y := by
  have hb : 0 < b := ha.trans (hac.trans hcb)
  -- On a sufficiently negative tail, the slope ratio lies strictly between a and b.
  obtain ⟨t, ht⟩ := eventually_atBot.mp
    (((hf.eventually (lt_mem_nhds hac)).and (hf.eventually (gt_mem_nhds hcb))).and
      (eventually_lt_atBot (0 : ℝ)))
  filter_upwards [eventually_le_atBot t, eventually_lt_atBot (0 : ℝ)] with y hy hy0
  have hlo : (∫ x in Iic y, Real.exp (b * x)) ≤ ∫ x in Iic y, Real.exp (f x) :=
    setIntegral_mono_on (integrableOn_exp_mul_Iic hb y) (hI y) measurableSet_Iic (by
      intro x hx
      obtain ⟨⟨_, hxb⟩, hx0⟩ := ht x (hx.trans hy)
      exact Real.exp_le_exp.mpr ((div_lt_iff_of_neg hx0).mp hxb).le)
  have hhi : (∫ x in Iic y, Real.exp (f x)) ≤ ∫ x in Iic y, Real.exp (a * x) :=
    setIntegral_mono_on (hI y) (integrableOn_exp_mul_Iic ha y) measurableSet_Iic (by
      intro x hx
      obtain ⟨⟨hax, _⟩, hx0⟩ := ht x (hx.trans hy)
      exact Real.exp_le_exp.mpr ((lt_div_iff_of_neg hx0).mp hax).le)
  rw [integral_exp_mul_Iic hb] at hlo
  rw [integral_exp_mul_Iic ha] at hhi
  -- Take logarithms, then reverse both inequalities when dividing by y < 0.
  have hpos : 0 < ∫ x in Iic y, Real.exp (f x) := (div_pos (Real.exp_pos _) hb).trans_le hlo
  have hloglo := Real.log_le_log (div_pos (Real.exp_pos _) hb) hlo
  have hloghi := Real.log_le_log hpos hhi
  rw [Real.log_div (Real.exp_ne_zero _) hb.ne', Real.log_exp] at hloglo
  rw [Real.log_div (Real.exp_ne_zero _) ha.ne', Real.log_exp] at hloghi
  have hnormalize (v : ℝ) : (v * y - Real.log v) / y = v - Real.log v / y := by
    field_simp [hy0.ne]
  constructor
  · rw [← hnormalize]
    exact (div_le_div_right_of_neg hy0).mpr hloghi
  · rw [← hnormalize]
    exact (div_le_div_right_of_neg hy0).mpr hloglo

/-- H, `lem:OCYlim`: the exponential squeeze gives the slope of the logarithmic integral. -/
theorem tendsto_log_integral_Iic_div {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun x : ℝ => f x / x) atBot (𝓝 c))
    (hI : ∀ y : ℝ, IntegrableOn (fun x => Real.exp (f x)) (Iic y)) :
    Tendsto (fun y : ℝ => Real.log (∫ x in Iic y, Real.exp (f x)) / y) atBot (𝓝 c) := by
  have hlinear (v : ℝ) : Tendsto (fun y : ℝ => v - Real.log v / y) atBot (𝓝 v) := by
    simpa only [sub_zero, id_eq] using tendsto_const_nhds.sub (tendsto_id.const_div_atBot (Real.log
      v))
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨a, ha, hac⟩ := exists_between (max_lt hc hl)
    have hbounds := log_integral_Iic_div_bounds hf hI (lt_of_le_of_lt (le_max_left 0 l) ha)
      hac (lt_add_one c)
    filter_upwards [hbounds, (hlinear a).eventually (lt_mem_nhds
      (lt_of_le_of_lt (le_max_right 0 l) ha))] with y hy hy'
    exact hy'.trans_le hy.1
  · intro u hu
    obtain ⟨b, hcb, hbu⟩ := exists_between hu
    have hbounds := log_integral_Iic_div_bounds hf hI (half_pos hc) (half_lt_self hc) hcb
    filter_upwards [hbounds, (hlinear b).eventually (gt_mem_nhds hbu)] with y hy hy'
    exact hy.2.trans_lt hy'

/-- H, `Did`: the finite-dimensional strict ordered simplex is open and nonempty. -/
theorem ordered_simplex_open_nonempty (n : ℕ) (y : ℝ) :
    IsOpen {x : Fin n → ℝ | (∀ i, x i < y) ∧ StrictAnti x} ∧
      {x : Fin n → ℝ | (∀ i, x i < y) ∧ StrictAnti x}.Nonempty := by
  constructor
  · simp only [StrictAnti, ofPred_and, ofPred_forall]
    refine (isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i)
      continuous_const)).inter ?_
    exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j =>
      isOpen_iInter_of_finite (fun _ => isOpen_lt (continuous_apply j) (continuous_apply i))))
  · refine ⟨fun i => y - ((i.val : ℝ) + 1), fun i => ?_, fun i j hij => ?_⟩
    · linarith only [Nat.cast_nonneg (α := ℝ) i.val]
    · have hcast : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      linarith only [hcast]

/-- H, `Did`: positive coordinate weights integrable on left half-lines
give a finite positive integral on the ordered simplex. -/
theorem integrable_pos_ordered_simplex (n : ℕ) (f : Fin n → ℝ → ℝ)
    (hp : ∀ i x, 0 < f i x)
    (hi : ∀ i y, IntegrableOn (f i) (Iic y)) (y : ℝ) :
    IntegrableOn (fun x : Fin n → ℝ => ∏ i, f i (x i))
      {x | (∀ i, x i < y) ∧ StrictAnti x} ∧
      0 < ∫ x in {x : Fin n → ℝ | (∀ i, x i < y) ∧ StrictAnti x}, ∏ i, f i (x i) := by
  -- The containing product of half-lines has an integrable product weight.
  have hprod := Integrable.fintype_prod (fun i : Fin n => hi i y)
  rw [← Measure.restrict_pi_pi] at hprod
  have hbox : IntegrableOn (fun x : Fin n → ℝ => ∏ i, f i (x i))
      (univ.pi (fun _ : Fin n => Iic y)) := hprod
  have hint := hbox.mono_set (show {x : Fin n → ℝ | (∀ i, x i < y) ∧ StrictAnti x} ⊆
      univ.pi (fun _ : Fin n => Iic y) from fun x hx i _ => (hx.1 i).le)
  refine ⟨hint, ?_⟩
  -- The simplex is nonempty and open, and the product weight is positive everywhere.
  have hsupport : Function.support (fun x : Fin n → ℝ => ∏ i, f i (x i)) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (Finset.prod_pos (fun i _ => hp i (x i))).ne'
  rw [integral_pos_iff_support_of_nonneg (fun x => (Finset.prod_pos (fun i _ => hp i (x i))).le)
    hint, hsupport, Measure.restrict_apply_univ]
  exact (ordered_simplex_open_nonempty n y).1.measure_pos volume
    (ordered_simplex_open_nonempty n y).2

/-- H, `lem:OCYmont`: split a cumulative integral at the left endpoint and
normalize both pieces by the endpoint weight. -/
theorem cumulative_ratio_split {f : ℝ → ℝ} (hf : ∀ t, IntegrableOn f (Iic t))
    {x y : ℝ} (hfx : f x ≠ 0) (hIx : (∫ z in Iic x, f z) ≠ 0) :
    (∫ z in Iic y, f z) / (∫ z in Iic x, f z) =
      1 + ((∫ z in x..y, f z / f x) / (∫ z in Iic x, f z / f x)) := by
  rw [intervalIntegral.integral_div, integral_div,
    ← intervalIntegral.integral_Iic_sub_Iic (hf x) (hf y)]
  field_simp [hfx, hIx]
  ring

/-- H, `lem:OCYmont`: comparison of normalized weights before and after the
left endpoint gives weak and strict comparison of cumulative integral ratios. -/
theorem cumulative_ratio_order {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfp : ∀ x, 0 < f x) (hgp : ∀ x, 0 < g x)
    (hfI : ∀ x, IntegrableOn f (Iic x)) (hgI : ∀ x, IntegrableOn g (Iic x))
    (hfpos : ∀ x, 0 < ∫ z in Iic x, f z) (hgpos : ∀ x, 0 < ∫ z in Iic x, g z)
    (horder : ∀ u v, u < v → f v / f u ≤ g v / g u)
    {x y : ℝ} (hxy : x < y) :
    1 < (∫ z in Iic y, f z) / (∫ z in Iic x, f z) ∧
      (∫ z in Iic y, f z) / (∫ z in Iic x, f z) ≤
        (∫ z in Iic y, g z) / (∫ z in Iic x, g z) ∧
      ((∀ u v, u < v → f v / f u < g v / g u) →
        (∫ z in Iic y, f z) / (∫ z in Iic x, f z) <
          (∫ z in Iic y, g z) / (∫ z in Iic x, g z)) := by
  have htail : (∫ z in Iic x, g z / g x) ≤ ∫ z in Iic x, f z / f x := by
    apply setIntegral_mono_on ((hgI x).div_const _) ((hfI x).div_const _) measurableSet_Iic
    intro z hz
    rcases hz.eq_or_lt with rfl | hzx
    · simp only [div_self (hfp z).ne', div_self (hgp z).ne', le_refl]
    · apply (div_le_div_iff₀ (hgp x) (hfp x)).mpr
      have h := (div_le_div_iff₀ (hfp z) (hgp z)).mp (horder z x hzx)
      nlinarith only [h]
  have hpoint (z : ℝ) (hz : x ≤ z) : f z / f x ≤ g z / g x := by
    rcases hz.eq_or_lt with rfl | hxz
    · simp only [div_self (hfp x).ne', div_self (hgp x).ne', le_refl]
    · exact horder x z hxz
  have hinterval : (∫ z in x..y, f z / f x) ≤ ∫ z in x..y, g z / g x :=
    intervalIntegral.integral_mono_on hxy.le
      ((hf.div_const _).intervalIntegrable _ _) ((hg.div_const _).intervalIntegrable _ _)
      (fun z hz => hpoint z hz.1)
  have hA : 0 < ∫ z in Iic x, f z / f x := by
    rw [integral_div]
    exact div_pos (hfpos x) (hfp x)
  have hB : 0 < ∫ z in Iic x, g z / g x := by
    rw [integral_div]
    exact div_pos (hgpos x) (hgp x)
  have hC : 0 < ∫ z in x..y, f z / f x :=
    intervalIntegral.integral_pos hxy (hf.div_const _).continuousOn
      (fun z _ => (div_pos (hfp z) (hfp x)).le)
      ⟨x, ⟨le_rfl, hxy.le⟩, div_pos (hfp x) (hfp x)⟩
  have hD : 0 ≤ ∫ z in x..y, g z / g x := hC.le.trans hinterval
  have hden := div_le_div_of_nonneg_left hD hB htail
  rw [cumulative_ratio_split hfI (hfp x).ne' (hfpos x).ne',
    cumulative_ratio_split hgI (hgp x).ne' (hgpos x).ne']
  refine ⟨lt_add_of_pos_right 1 (div_pos hC hA),
    add_le_add_right ((div_le_div_of_nonneg_right hinterval hA.le).trans hden) 1, ?_⟩
  intro hstrict
  -- Strict arrival order gives a strict comparison on the nonempty interval.
  have hstrictint : (∫ z in x..y, f z / f x) < ∫ z in x..y, g z / g x :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hxy
      (hf.div_const _).continuousOn (hg.div_const _).continuousOn
      (fun z hz => hpoint z hz.1.le) ⟨y, ⟨hxy.le, le_rfl⟩, hstrict x y hxy⟩
  exact add_lt_add_right ((div_lt_div_of_pos_right hstrictint hA).trans_le hden) 1

/-- H, `sec:queue`: continuity extends weak increment comparisons from rational endpoints. -/
theorem continuous_increment_le_iff_rational {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∀ x y : ℝ, x < y → f y - f x ≤ g y - g x) ↔
      ∀ u v : ℚ, u < v → f v - f u ≤ g v - g u := by
  constructor
  · exact fun h u v huv => h u v (Rat.cast_lt.mpr huv)
  · intro h x y hxy
    obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto x
    obtain ⟨v, _, _, hv⟩ := Real.exists_seq_rat_strictMono_tendsto y
    -- Compare rational approximations and pass to their real endpoint limits.
    apply le_of_tendsto_of_tendsto ((hf.tendsto y).comp hv |>.sub ((hf.tendsto x).comp hu))
      ((hg.tendsto y).comp hv |>.sub ((hg.tendsto x).comp hu))
    filter_upwards [hu.eventually_lt hv hxy] with n hn
    exact h (u n) (v n) (Rat.cast_lt.mp hn)

/-- H, `Xndef` and `mubetamont`: continuous paths are strictly ordered in
increments exactly when their increments on rational intervals are strictly ordered. -/
theorem continuous_increment_lt_iff_rational {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∀ x y : ℝ, x < y → f y - f x < g y - g x) ↔
      ∀ u v : ℚ, u < v → f v - f u < g v - g u := by
  constructor
  · exact fun h u v huv => h u v (Rat.cast_lt.mpr huv)
  · intro h x y hxy
    -- Continuity supplies weak comparison on the exterior margins.
    have hweak := (continuous_increment_le_iff_rational hf hg).mpr
      (fun u v huv => (h u v huv).le)
    -- A strict rational interval inside (x,y) makes the whole comparison strict.
    obtain ⟨u, hxu, huy⟩ := exists_rat_btwn hxy
    obtain ⟨v, huv, hvy⟩ := exists_rat_btwn huy
    have hleft := hweak x u hxu
    have hmiddle := h u v (Rat.cast_lt.mp huv)
    have hright := hweak v y hvy
    linarith only [hleft, hmiddle, hright]

end PathLaws.Queues
