/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnNA
public import LeanPool.MandelbrotLocalConnectivity.Contain
public import LeanPool.MandelbrotLocalConnectivity.McLC

/-! # Package N, II: rays that land at a cut point of the filled Julia set

Paper proof: `notes-review/SepFact-proof.md`, N1, Steps 2 and 3.
* `short`: length and area for the half circles around the end of a ray;
* **`exists_ray`**: if the rays `a < b` land in different pieces of `K ∖ {v}`, a ray between them
  lands at `v`. No dynamics at `v` is used.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

noncomputable section
namespace MLC.TnN
open MLC.RayL MLC.McL MLC.ArcOrder MLC.StarRot
open MLC.FinOrb (Gr)

variable {c v : ℂ} {Φ : ℂ → ℂ}

/-- the area outside the filled Julia set at small potential -/
lemma area_small (c : ℂ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ S : ℝ, volume {z : ℂ | 0 < Gr c z ∧ Gr c z < Real.exp S} < δ :=
  by
  have hc := Delay.Gr_continuous c
  let D : ℕ → Set ℂ := fun n => {z | 0 < Gr c z ∧ Gr c z < Real.exp (-n)}
  have h1 : Tendsto (fun n => volume (D n)) atTop (𝓝 (volume (⋂ n, D n))) :=
    by
    refine
      tendsto_measure_iInter_atTop
        (fun n =>
          (IsOpen.inter (s := {z | 0 < Gr c z}) (t := {z | Gr c z < Real.exp (-n)})
              (isOpen_lt continuous_const hc)
              (isOpen_lt hc continuous_const)).measurableSet.nullMeasurableSet)
        (fun n m h z hz => ⟨hz.1, hz.2.trans_le (Real.exp_le_exp.2 (by simpa using h))⟩)
        ⟨0, ?_⟩
    exact
      ((measure_mono fun z hz =>
              (show Gr c z ≤ 1 by have := hz.2; simp at this; exact this.le)).trans_lt
          (le_cpt c 1).measure_lt_top).ne
  have h2 : ⋂ n, D n = ∅ := by
    ext z; simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro h
    have h3 := (h 0).1
    obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log (Gr c z))
    have h4 := (h n).2
    rw [← Real.log_lt_iff_lt_exp h3] at h4; linarith
  rw [h2, measure_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hδ)).exists
  exact ⟨-n, hn⟩

/-- **length and area**: near each small half circle around the end of a ray there is one with a
short image -/
theorem short (hΦ : Boettcher c Φ) {ε : ℝ} (hε : 0 < ε) : ∃ S ≤ (-1 : ℝ), ∀ θ : ℝ, ∀ s ≤ S,
    ∃ s' ∈ Ioo s (s + 1), ∀ y y' : ℝ, |y| < π / 2 → |y'| < π / 2 → ‖psi Φ θ ⟨s', y⟩ - psi Φ θ ⟨s',
    y'⟩‖ ≤ ε := by
  have hpos : 0 < (ENNReal.ofReal (2 * π))⁻¹ * ENNReal.ofReal ε ^ 2 := ENNReal.mul_pos
      (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (pow_ne_zero _ (ENNReal.ofReal_pos.2 hε).ne')
  obtain ⟨S, hS⟩ := area_small c hpos
  refine ⟨min (S - 1) (-1), min_le_right _ _, fun θ s hs => ?_⟩
  have hs1 : s ≤ S - 1 := hs.trans (min_le_left _ _)
  have hs2 : s ≤ -1 := hs.trans (min_le_right _ _)
  set ψ := psi Φ θ with hψ
  set R : Set ℂ := {w | w.re ∈ Ioo s (s + 1)} ∩ Str with hR
  have hRo : IsOpen R := (isOpen_Ioo.preimage continuous_re).inter str_open
  have hd : DifferentiableOn ℂ ψ R := (psi_diff hΦ θ).mono inter_subset_right
  have hen : ∀ w ∈ R, ‖exp w‖ < 1 := fun w hw => by
    rw [norm_exp]; exact Real.exp_lt_one_iff.2 (by have := hw.1.2; linarith)
  have hi : InjOn ψ R := fun w hw w' hw' e => by
    obtain ⟨m, hm⟩ := psi_eq hΦ hw.2 hw'.2 e
    have h1 : exp w - exp w' = m * (2 * π * I) := by linear_combination hm
    have h2 : ‖exp w - exp w'‖ < 2 := (norm_sub_le _ _).trans_lt (by
      linarith [hen w hw, hen w' hw'])
    have h3 : m = 0 := by
      by_contra h
      rw [h1, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg
          Real.pi_pos.le, Complex.norm_ofNat, norm_intCast] at h2
      have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h
      nlinarith [Real.pi_gt_three]
    rw [h3, Int.cast_zero, zero_mul, sub_eq_zero] at h1
    exact exp_inj_str hw.2 hw'.2 h1
  have harea : ∫⁻ w in R, ENNReal.ofReal (‖deriv ψ w‖ ^ 2) < (ENNReal.ofReal (2 * π))⁻¹ *
      ENNReal.ofReal ε ^ 2 := by
    rw [← MLC.Cyl.volume_image hRo hd hi]
    refine (measure_mono ?_).trans_lt hS
    rintro _ ⟨w, hw, rfl⟩
    change 0 < Gr c (psi Φ θ w) ∧ Gr c (psi Φ θ w) < _
    rw [psi_Gr hΦ θ hw.2]
    refine ⟨re_exp_pos hw.2, ((re_le_norm _).trans_eq (norm_exp w)).trans_lt (Real.exp_lt_exp.2
        (by have := hw.1.2; linarith))⟩
  by_contra! hcon
  refine absurd harea (not_lt.2 ?_)
  have hm : Measurable fun w : ℂ => ENNReal.ofReal ‖deriv ψ w‖ := ENNReal.measurable_ofReal.comp
      (measurable_deriv ψ).norm
  set g : ℂ → ℝ≥0∞ := R.indicator fun w => ENNReal.ofReal (‖deriv ψ w‖ ^ 2) with hg
  have hgm : Measurable g := (ENNReal.measurable_ofReal.comp ((measurable_deriv ψ).norm.pow_const
      2)).indicator hRo.measurableSet
  have e1 : ∫⁻ w in R, ENNReal.ofReal (‖deriv ψ w‖ ^ 2) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, g ⟨x, y⟩ := by
    rw [← lintegral_indicator hRo.measurableSet, ← hg, ←
        Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hgm, Measure.volume_eq_prod,
      lintegral_prod (fun q : ℝ × ℝ => g (Complex.measurableEquivRealProd.symm q))
          (hgm.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
    rfl
  have hmk : ∀ x : ℝ, Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) := fun x => by
    have : (fun y : ℝ => (⟨x, y⟩ : ℂ)) = fun y : ℝ => (x : ℂ) + y * I := funext fun y =>
        Complex.mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  rw [e1]
  have e2 : (ENNReal.ofReal (2 * π))⁻¹ * ENNReal.ofReal ε ^ 2 = ∫⁻ x in Ioo s (s + 1),
      (ENNReal.ofReal (2 * π))⁻¹ * ENNReal.ofReal ε ^ 2 := by
    rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
  rw [e2]
  refine (setLIntegral_mono' measurableSet_Ioo fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
  obtain ⟨y, y', hy, hy', hlt⟩ := hcon x hx
  have hmR : ∀ t ∈ Ioo (-(π / 2)) (π / 2), (⟨x, t⟩ : ℂ) ∈ R := fun t ht => ⟨hx, abs_lt.2 ht⟩
  -- the length is at least `ε`
  have hlen : ENNReal.ofReal ε ≤ ∫⁻ t in Ioo (-(π / 2)) (π / 2), ENNReal.ofReal ‖deriv ψ ⟨x,
      t⟩‖ := by
    have hsub : uIcc y' y ⊆ Ioo (-(π / 2)) (π / 2) := ordConnected_Ioo.uIcc_subset (abs_lt.1 hy')
        (abs_lt.1 hy)
    have hda : ∀ t ∈ Ioo (-(π / 2)) (π / 2), HasDerivAt (fun t : ℝ => ψ ⟨x, t⟩) (deriv ψ ⟨x, t⟩
        * I) t := fun t ht => by
      have k1 : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) I t := by
        have k2 := ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x : ℂ)
        rw [show ofRealCLM (1 : ℝ) = (1 : ℂ) by simp, one_mul] at k2
        exact k2.congr_of_eventuallyEq (Eventually.of_forall fun y => Complex.mk_eq_add_mul_I _ _)
      exact HasDerivAt.comp (h₂ := ψ) t (hd.differentiableAt (hRo.mem_nhds (hmR t ht))).hasDerivAt
          k1
    have hdc : ContinuousOn (fun t : ℝ => deriv ψ ⟨x, t⟩ * I) (Ioo (-(π / 2)) (π / 2)) :=
        ((hd.deriv hRo).continuousOn.comp (hmk x).continuousOn hmR).mul continuousOn_const
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y') (b := y) (fun t ht => hda
        t (hsub ht)) (hdc.mono hsub).intervalIntegrable
    have h2 := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (uIoc y' y))
        fun t : ℝ => deriv ψ ⟨x, t⟩ * I
    have h3 : ENNReal.ofReal ‖ψ ⟨x, y⟩ - ψ ⟨x, y'⟩‖ ≤ ∫⁻ t in uIoc y' y, ‖deriv ψ ⟨x, t⟩ * I‖ₑ := by
      rw [← h1, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]; exact h2
    refine (ENNReal.ofReal_le_ofReal hlt.le).trans (h3.trans ?_)
    refine le_trans (le_of_eq (lintegral_congr fun t => ?_)) (lintegral_mono_set
        (uIoc_subset_uIcc.trans hsub))
    rw [← ofReal_norm, norm_mul, norm_I, mul_one]
  have h4 := MLC.Contain.cs (f := fun t : ℝ => ENNReal.ofReal ‖deriv ψ ⟨x, t⟩‖) (hm.comp (hmk
      x).measurable) (S := Ioo (-(π / 2)) (π / 2)) (Ioo_subset_Ioo (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])) hlen
  have e3 : ENNReal.ofReal (2 * π) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc (ENNReal.ofReal (2 * π))⁻¹ * ENNReal.ofReal ε ^ 2 ≤ (ENNReal.ofReal (2 * π))⁻¹ *
      (ENNReal.ofReal (2 * π) * ∫⁻ t in Ioo (-(π / 2)) (π / 2), ENNReal.ofReal ‖deriv ψ ⟨x,
      t⟩‖ ^ 2) := by gcongr
    _ = ∫⁻ t in Ioo (-(π / 2)) (π / 2), ENNReal.ofReal ‖deriv ψ ⟨x, t⟩‖ ^ 2 := by rw [← mul_assoc,
        ENNReal.inv_mul_cancel e3 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ∫⁻ t in Ioo (-(π / 2)) (π / 2), g ⟨x, t⟩ := setLIntegral_mono' measurableSet_Ioo fun t ht
        => by
        rw [hg, indicator_of_mem (hmR t ht), ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- a point of a half circle in the coordinate of the ray -/
lemma sc_coord {θ ρ : ℝ} (hρ : 0 < ρ) {ζ : ℂ} (h : ζ ∈ SC (2 * π * θ) ρ) :
    ∃ y : ℝ, |y| < π / 2 ∧ ζ = exp ⟨Real.log ρ, y⟩ + 2 * π * I * θ :=
  by
  set η := ζ - 2 * π * I * θ with hη
  have h1 : η.re = ζ.re := by simp [hη]
  have h2 : η.im = ζ.im - 2 * π * θ := by simp [hη]
  have h3 : ‖η‖ = ρ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le, ← normSq_eq_norm_sq, normSq_apply, h1, h2, ←
      h.2];
    ring
  have h4 : η ≠ 0 := norm_pos_iff.1 (by rw [h3]; exact hρ)
  refine ⟨arg η, abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [h1]; exact h.1)), ?_⟩
  have h5 : (⟨Real.log ρ, arg η⟩ : ℂ) = log η :=
    Complex.ext (by rw [log_re, h3]) (by rw [log_im])
  rw [h5, exp_log h4, hη]; ring

/-- **A ray that lands at the cut point.** -/
theorem exists_ray (hΦ : Boettcher c Φ) {E : Set ℂ} (hv : v ∈ KJ c) (hE : Pc (KJ c) v E)
    {a b : ℝ} (hab : a < b) {y y' : ℂ} (ha : Ld (Crossing.rayG Φ) a y)
    (hb : Ld (Crossing.rayG Φ) b y') (hy : y ∈ E) (hy' : y' ∉ E) (hy'v : y' ≠ v) :
    ∃ θ ∈ Ioo a b, Ld (Crossing.rayG Φ) θ v :=
  by
  set A := E ∪ { v } with hA
  set B := KJ c \ E with hB
  have hAc : IsClosed A := hE.cl
  have hBc : IsClosed B := hE.op
  have hAn : A.Nonempty := ⟨v, Or.inr rfl⟩
  have hBn : B.Nonempty := ⟨v, hv, hE.nb⟩
  have hyB : y ∉ B := fun h => h.2 hy
  have hy'A : y' ∉ A := fun h => h.elim hy' hy'v
  have hy'B : y' ∈ B := ⟨ld_mem hΦ hb, hy'⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℝ, u = fun z => infDist z A - infDist z B := ⟨_, rfl⟩
  have huc : Continuous u := by
    rw [hu]
    exact (continuous_infDist_pt _).sub (continuous_infDist_pt _)
          -- the zeros of `u` at small potential are near `v`
  have hzero : ∀ z ∈ KJ c, u z = 0 → z = v := fun z hz h =>
    by
    rw [hu] at h; beta_reduce  at h
    by_cases h1 : z ∈ E
    · rw [infDist_zero_of_mem (show z ∈ A from Or.inl h1), zero_sub, neg_eq_zero, ←
        hBc.mem_iff_infDist_zero hBn] at h
      exact absurd h1 h.2
    · rw [infDist_zero_of_mem (show z ∈ B from ⟨hz, h1⟩), sub_zero, ←
        hAc.mem_iff_infDist_zero hAn] at h
      exact h.resolve_left h1
  have hnear : ∀ ε > 0, ∃ τ > 0, ∀ z, Gr c z < τ → u z = 0 → ‖z - v‖ < ε := fun ε hε =>
    by
    have hC : IsCompact ({z | Gr c z ≤ 1} ∩ {z | u z = 0 ∧ ε ≤ ‖z - v‖}) :=
      (le_cpt c 1).inter_right
        (show IsClosed {z | u z = 0 ∧ ε ≤ ‖z - v‖} from
          (isClosed_eq huc continuous_const).inter
            (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
    rcases eq_empty_or_nonempty ({z | Gr c z ≤ 1} ∩ {z | u z = 0 ∧ ε ≤ ‖z - v‖}) with h | h
    · refine ⟨1, one_pos, fun z h1 h2 => ?_⟩
      by_contra! h3
      have : z ∈ ({z | Gr c z ≤ 1} ∩ {z | u z = 0 ∧ ε ≤ ‖z - v‖}) := ⟨h1.le, h2, h3⟩
      rw [h] at this; exact this
    · obtain ⟨z₀, hz₀, hmin⟩ := hC.exists_isMinOn h (Delay.Gr_continuous c).continuousOn
      have h0 : 0 < Gr c z₀ :=
        lt_of_le_of_ne (FinOrb.Gr_nonneg c z₀) fun h =>
          by
          have := hzero z₀ h.symm hz₀.2.1
          have h1 := hz₀.2.2
          rw [this, sub_self, norm_zero] at h1; linarith
      refine ⟨min (Gr c z₀) 1, lt_min h0 one_pos, fun z h1 h2 => ?_⟩
      by_contra! h3
      exact
        absurd (hmin (show z ∈ _ from ⟨(h1.trans_le (min_le_right _ _)).le, h2, h3⟩))
          (not_le.2 (h1.trans_le (min_le_left _ _)))
            -- the sign near the ends of the rays `a` and `b`
  have hra : ∀ (θ s : ℝ), Φ (exp ⟨s, 2 * π * θ⟩) = Crossing.rayG Φ θ s := fun θ s => by
    rw [Crossing.rayG]; congr 2; rw [Complex.mk_eq_add_mul_I]; push_cast; ring
  have hsa : ∃ ρ > 0, ∀ s, 0 < s → s < ρ → u (Φ (exp ⟨s, 2 * π * a⟩)) < 0 :=
    by
    have h1 : u y < 0 := by
      rw [hu]; beta_reduce
      rw [infDist_zero_of_mem (show y ∈ A from Or.inl hy), zero_sub, neg_lt_zero]
      exact (hBc.notMem_iff_infDist_pos hBn).1 hyB
    have h2 := ((huc.tendsto y).comp ha).eventually (gt_mem_nhds h1)
    obtain ⟨ρ, hρ, h3⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h2
    exact ⟨ρ, hρ, fun s h4 h5 => by rw [hra]; exact h3 ⟨h4, h5⟩⟩
  have hsb : ∃ ρ > 0, ∀ s, 0 < s → s < ρ → 0 < u (Φ (exp ⟨s, 2 * π * b⟩)) :=
    by
    have h1 : 0 < u y' := by
      rw [hu]; beta_reduce
      rw [infDist_zero_of_mem hy'B, sub_zero]
      exact (hAc.notMem_iff_infDist_pos hAn).1 hy'A
    have h2 := ((huc.tendsto y').comp hb).eventually (lt_mem_nhds h1)
    obtain ⟨ρ, hρ, h3⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h2
    exact ⟨ρ, hρ, fun s h4 h5 => by rw [hra]; exact h3 ⟨h4, h5⟩⟩
  obtain ⟨ρa, ha0, ha1⟩ := hsa
  obtain ⟨ρb, hb0, hb1⟩ := hsb
  have h2π : 0 < 2 * π := by positivity
  have hΨ : ContinuousOn (fun ζ => u (Φ (exp ζ))) {ζ | 0 < ζ.re} :=
    huc.comp_continuousOn
      (hΦ.diff.continuousOn.comp continuous_exp.continuousOn fun ζ hζ => by
        change 1 < ‖exp ζ‖
        rw [norm_exp]
        exact Real.one_lt_exp_iff.2 hζ)
  obtain ⟨x, hx, ρ₁, hρ₁, hz⟩ :=
    exists_circ hΨ (mul_lt_mul_of_pos_left hab h2π) (lt_min ha0 hb0)
      (fun s h1 h2 => ha1 s h1 (h2.trans_le (min_le_left _ _)))
      (fun s h1 h2 => hb1 s h1 (h2.trans_le (min_le_right _ _)))
  obtain ⟨θ, rfl⟩ : ∃ θ, x = 2 * π * θ := ⟨x / (2 * π), by field_simp⟩
  have hθ : θ ∈ Icc a b :=
    ⟨le_of_mul_le_mul_left hx.1 h2π, le_of_mul_le_mul_left hx.2 h2π⟩
      -- the ray lands at `v`
  have hl : Ld (Crossing.rayG Φ) θ v :=
    by
    rw [ld_iff, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨τ, hτ, k1⟩ := hnear (ε / 3) (by positivity)
    obtain ⟨S₁, hS₁, k2⟩ := short hΦ (ε := ε / 3) (by positivity)
    obtain ⟨S₂, hS₂, k3⟩ :=
      small_step hΦ (KJ_nonempty c) (α := 0) (by positivity) (ε := ε / 3) (by positivity)
    filter_upwards [Iic_mem_atBot
        (min (min S₁ (S₂ - 1)) (min (Real.log τ - 1) (Real.log ρ₁ - 1)))] with
      s hs
    have s1 : s ≤ S₁ := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
    have s2 : s ≤ S₂ - 1 := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
    have s3 : s ≤ Real.log τ - 1 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
    have s4 : s ≤ Real.log ρ₁ - 1 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨s', hs', k4⟩ := k2 θ s s1
    obtain ⟨ζ, hζ, hζ0⟩ :=
      hz (Real.exp s') (Real.exp_pos _)
        (by rw [← Real.lt_log_iff_exp_lt hρ₁]; linarith [hs'.2])
    obtain ⟨y₀, hy₀, e⟩ := sc_coord (Real.exp_pos _) hζ
    rw [Real.log_exp] at e
    have e' : Φ (exp ζ) = psi Φ θ ⟨s', y₀⟩ := by rw [e, psi]
    have hstr : (⟨s', y₀⟩ : ℂ) ∈ Str := hy₀
    have m1 : ‖psi Φ θ ⟨s', y₀⟩ - v‖ < ε / 3 :=
      by
      refine k1 _ ?_ (by rw [← e']; exact hζ0)
      rw [psi_Gr hΦ θ hstr]
      refine ((re_le_norm _).trans_eq (norm_exp _)).trans_lt ?_
      rw [← Real.lt_log_iff_exp_lt hτ]
      linarith [hs'.2]
    have m2 := k4 0 y₀ (by rw [abs_zero]; positivity) hy₀
    have m3 :=
      k3 θ (s : ℂ) (s' : ℂ) (by simp) (by simp) (by simp; linarith)
        (by simp; linarith [hs'.2])
    have m4 : ‖(s : ℂ) - s'‖ ≤ 1 := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le];
      constructor <;> linarith [hs'.1, hs'.2]
    have m5 : ε / 3 * ‖(s : ℂ) - s'‖ ≤ ε / 3 := mul_le_of_le_one_right (by positivity) m4
    have e0 : (⟨s', 0⟩ : ℂ) = (s' : ℂ) := rfl
    rw [e0] at m2
    rw [dist_eq_norm]
    calc
      ‖psi Φ θ s - v‖ =
          ‖(psi Φ θ s - psi Φ θ s') + (psi Φ θ s' - psi Φ θ ⟨s', y₀⟩) +
              (psi Φ θ ⟨s', y₀⟩ - v)‖ :=
        by congr 1; ring
      _ ≤
          ‖psi Φ θ s - psi Φ θ s'‖ + ‖psi Φ θ s' - psi Φ θ ⟨s', y₀⟩‖ +
            ‖psi Φ θ ⟨s', y₀⟩ - v‖ :=
        norm_add₃_le
      _ < ε := by linarith
  refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 fun e => ?_, lt_of_le_of_ne hθ.2 fun e => ?_⟩, hl⟩
  · subst e; exact hE.nb (tendsto_nhds_unique hl ha ▸ hy)
  · subst e; exact hy'v (tendsto_nhds_unique hb hl)

end MLC.TnN
