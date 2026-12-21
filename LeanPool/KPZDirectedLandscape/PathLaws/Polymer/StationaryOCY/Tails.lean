/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.TailsAux

/-! # Tails -/

@[expose] public section

/-!
# Quenched switching at every level

Z: `eq:first-jump-tail`, `eq:mixed-sign-identification`.
R: `quen_c`. Restriction past a later starting point gives exactly the
translated quenched law there, with the entrance probability as its mass.
-/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY

/-- On the event that the first remaining jump lies past a later start,
the remaining polymer has the later-start quenched law, at every level;
R, `quen_c`, Z, `eq:mixed-sign-identification`. -/
theorem quenched_first_jump_switch {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x y : ℝ) (hxy : x < y) (k : Fin (n + 1)) (hm : 0 < n - k.val) :
    (Q M x k).restrict {γ | y - x < γ ⟨0, hm⟩} =
      (Q M x k) {γ | y - x < γ ⟨0, hm⟩} •
        (Q M y k).map (fun η i => η i + y - x) := by
  let d := y - x
  let e : JumpTimes (n - k.val) ≃ᵐ JumpTimes (n - k.val) :=
    MeasurableEquiv.addRight (fun _ => d)
  let E : Set (JumpTimes (n - k.val)) := {γ | d < γ ⟨0, hm⟩}
  let f (a : ℝ) (γ : JumpTimes (n - k.val)) := ENNReal.ofReal
    (Real.exp (β.val * (H M.val a k γ - jump γ (Fin.last (n - k.val)))) / Z M a k)
  let A := Real.exp (β.val * (M.val k y - M.val k x - d)) * Z M y k / Z M x k
  have hz (a : ℝ) : 0 < Z M a k := (M.property a k).2
  have hA : 0 < A := div_pos (mul_pos (Real.exp_pos _) (hz y)) (hz x)
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_pi_apply _)
  have hfm (a : ℝ) : Measurable (f a) := by
    have hc := continuous_H M.val a k
    dsimp only [f]
    unfold jump
    split <;> fun_prop
  -- Memorylessness is translation of Lebesgue measure on the ordered simplex.
  have hpre : e ⁻¹' (E ∩ simplex (n - k.val)) = simplex (n - k.val) :=
    simplex_add_preimage _ hm d (sub_pos.mpr hxy).le
  have hev : (volume.restrict (simplex (n - k.val))).map e =
      volume.restrict (E ∩ simplex (n - k.val)) := by
    conv_lhs => rw [← hpre]
    rw [← e.restrict_map]
    exact congrArg (fun μ : Measure (JumpTimes (n - k.val)) =>
      μ.restrict (E ∩ simplex (n - k.val))) (map_add_right_eq_self volume (fun _ => d))
  -- The Gibbs weight splits into the later-start weight and a constant.
  have hfac' (η : JumpTimes (n - k.val)) : f x (e η) = ENNReal.ofReal A * f y η := by
    have hh : H M.val x k (e η) - jump (e η) (Fin.last (n - k.val)) =
        H M.val y k η - jump η (Fin.last (n - k.val)) + (M.val k y - M.val k x - d) := by
      change H M.val x k (fun i => η i + d) - jump (fun i => η i + d) _ = _
      rw [H_translate M.val x d k hm η,
        jump_add η d (Fin.last (n - k.val)) (Nat.ne_of_gt hm),
        show x + d = y by dsimp only [d]; ring]
      ring
    dsimp only [f]
    rw [← ENNReal.ofReal_mul hA.le, hh, mul_add, Real.exp_add]
    congr 1
    dsimp only [A]
    field_simp [(hz y).ne']
  have hfac (γ : JumpTimes (n - k.val)) : f x γ = ENNReal.ofReal A * f y (e.symm γ) := by
    simpa only [e.apply_symm_apply] using hfac' (e.symm γ)
  have heq : (Q M x k).restrict E = ENNReal.ofReal A • (Q M y k).map e := by
    rw [Q_eq_withDensity M x k hm, restrict_withDensity hE,
      Measure.restrict_restrict hE, Q_eq_withDensity M y k hm,
      PathLaws.map_withDensity_equiv _ e _ (hfm y), hev,
      ← withDensity_smul' (ENNReal.ofReal A) _ ENNReal.ofReal_ne_top]
    exact withDensity_congr_ae (Eventually.of_forall hfac)
  -- Total mass identifies the constant as the entrance probability.
  have hp : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have hmass : (Q M x k) E = ENNReal.ofReal A := by
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_apply, smul_eq_mul, measure_univ, mul_one] using
        congrArg (fun μ : Measure (JumpTimes (n - k.val)) => μ univ) heq
  rw [← hmass] at heq
  convert heq using 1
  congr 2
  funext η i
  change η i + y - x = η i + (y - x)
  ring

/-- Conditioning on the first jump leaves precisely the rebased upper
quenched law. This identity holds for every measurable joint event, with
finite mass; Z, prefix conditioning in `eq:mixed-sign-identification`,
R, `sw_prime`, `sw_postp`. The polynomial domain is the common event `D_grow`. -/
theorem first_jump_disintegration {β : PositiveReal} {n : ℕ}
    (M : Model β (n + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ)
    (s : Set (ℝ × JumpTimes n)) (hs : MeasurableSet s) :
    (∫⁻ t, ENNReal.ofReal (β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + t) - M.val 0 x)) *
        Z (upperModel M A hA hb) (x + t) 0 / Z M x 0) *
      (Q (upperModel M A hA hb) (x + t) 0) {η | (t, η) ∈ s}
      ∂StationaryOneLevel.reference β 0) < ∞ ∧
    (Q M x 0) ((firstJumpEquiv n).symm ⁻¹' s) =
      ∫⁻ t, ENNReal.ofReal (β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + t) - M.val 0 x)) *
          Z (upperModel M A hA hb) (x + t) 0 / Z M x 0) *
        (Q (upperModel M A hA hb) (x + t) 0) {η | (t, η) ∈ s}
        ∂StationaryOneLevel.reference β 0 := by
  let U := upperModel M A hA hb
  let a := fun t => ENNReal.ofReal (β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + t) - M.val 0 x)) *
    Z U (x + t) 0 / Z M x 0)
  let d := fun t (η : JumpTimes n) => ENNReal.ofReal
    (normalization β n * weight β U.val (x + t) 0 η / Z U (x + t) 0)
  have hsf : SigmaFinite (StationaryOneLevel.reference β 0) := by
    change SigmaFinite (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun t => ENNReal.ofReal (β.val * Real.exp (-β.val * t))))
    infer_instance
  have hz : Measurable (fun t : ℝ => Z U (x + t) 0) :=
    (measurable_Z_F (0 : Fin (n + 1))).1.comp (measurable_const.prodMk (measurable_const.add
      measurable_id))
  have ha : Measurable a := by
    have hc := (M.val 0).continuous.measurable
    dsimp only [a]
    fun_prop
  have hh : Continuous (fun z : ℝ × JumpTimes n => H U.val (x + z.1) 0 z.2) :=
    (continuous_H_joint (0 : Fin (n + 1))).comp
      (show Continuous (fun z : ℝ × JumpTimes n => ((U.val, x + z.1), z.2)) by fun_prop)
  have hd : Measurable (Function.uncurry d) := by
    change Measurable (fun z : ℝ × JumpTimes n => ENNReal.ofReal
      (normalization β n * Real.exp (β.val * H U.val (x + z.1) 0 z.2) / Z U (x + z.1) 0))
    exact (measurable_const.mul ((hh.measurable.const_mul β.val).exp) |>.div (hz.comp
      measurable_fst)).ennreal_ofReal
  have heq : (Q M x 0) ((firstJumpEquiv n).symm ⁻¹' s) =
      ∫⁻ t, a t * (Q U (x + t) 0) {η | (t, η) ∈ s} ∂StationaryOneLevel.reference β 0 := by
    calc
      _ = ((Q M x 0).map (firstJumpEquiv n).symm) s :=
        (Measure.map_apply (firstJumpEquiv n).symm.measurable hs).symm
      _ = _ := congrArg (fun μ : Measure (ℝ × JumpTimes n) => μ s)
        (Q_first_jump_density M A hA hb x)
      _ = _ := withDensity_prod_disintegration _ _ a d ha hd s hs
  have hp : IsProbabilityMeasure (Q M x 0) := (Q_probability M x 0).2
  exact ⟨heq.symm ▸ measure_lt_top _ _, heq⟩

/-- At a meeting level, shifting the earlier tail to the later entrance
leaves two identical quenched tail laws. Their joint law is invariant
under exchanging the replicas; R, `sw_postp`, `sw_kmem`. -/
theorem first_meeting_tail_exchange {β : PositiveReal} {n : ℕ} (M : Model β n)
    (y x : ℝ) (hyx : y < x) (k : Fin (n + 1)) (hm : 0 < n - k.val) :
    ((((Q M y k).restrict {η | x - y < η ⟨0, hm⟩}).prod (Q M x k)).map
      (fun z => ((fun i => z.1 i - (x - y)), z.2))).map Prod.swap =
    (((Q M y k).restrict {η | x - y < η ⟨0, hm⟩}).prod (Q M x k)).map
      (fun z => ((fun i => z.1 i - (x - y)), z.2)) := by
  have hp : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have hp' : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  let e : JumpTimes (n - k.val) ≃ᵐ JumpTimes (n - k.val) :=
    MeasurableEquiv.addRight (fun _ => x - y)
  let E : Set (JumpTimes (n - k.val)) := {η | x - y < η ⟨0, hm⟩}
  let p := (Q M y k) E
  have hs : (Q M y k).restrict E = p • (Q M x k).map e := by
    have hh := quenched_first_jump_switch M y x hyx k hm
    convert hh using 1
    congr 2
    funext η i
    change η i + (x - y) = η i + x - y
    ring
  have he : ((Q M y k).restrict E).map e.symm = p • Q M x k := by
    rw [hs, Measure.map_smul _ e.symm.measurable.aemeasurable, Measure.map_map e.symm.measurable
      e.measurable]
    simp only [Function.comp_def, e.symm_apply_apply, Measure.map_id']
  let μ := ((Q M y k).restrict E).prod (Q M x k)
  let f : JumpTimes (n - k.val) × JumpTimes (n - k.val) → JumpTimes (n - k.val) × JumpTimes (n -
    k.val) :=
    Prod.map e.symm id
  have hf : μ.map f = p • (Q M x k).prod (Q M x k) := by
    rw [← Measure.map_prod_map _ _ e.symm.measurable measurable_id, Measure.map_id, he,
      Measure.prod_smul_left]
  change (μ.map f).map Prod.swap = μ.map f
  rw [hf, Measure.map_smul _ measurable_swap.aemeasurable, Measure.prod_swap]

/-- Antisymmetric tail observables cancel after the first-meeting switch;
R, `sw_post0`. Integrability is the ordinary test-function condition. -/
theorem first_meeting_antisymmetric_integral {β : PositiveReal} {n : ℕ}
    (M : Model β n) (y x : ℝ) (hyx : y < x) (k : Fin (n + 1)) (hm : 0 < n - k.val)
    (f : JumpTimes (n - k.val) × JumpTimes (n - k.val) → ℝ)
    (hf : Integrable f ((((Q M y k).restrict {η | x - y < η ⟨0, hm⟩}).prod (Q M x k)).map
      (fun z => ((fun i => z.1 i - (x - y)), z.2))))
    (hanti : ∀ z, f z.swap = -f z) :
    (∫ z, f z ∂(((Q M y k).restrict {η | x - y < η ⟨0, hm⟩}).prod (Q M x k)).map
      (fun z => ((fun i => z.1 i - (x - y)), z.2))) = 0 := by
  let μ := (((Q M y k).restrict {η | x - y < η ⟨0, hm⟩}).prod (Q M x k)).map
    (fun z => ((fun i => z.1 i - (x - y)), z.2))
  have he : μ.map Prod.swap = μ := first_meeting_tail_exchange M y x hyx k hm
  have hi : (∫ z, f z ∂μ) = -(∫ z, f z ∂μ) := by
    calc
      _ = ∫ z, f z ∂μ.map Prod.swap := congrArg (fun ν => ∫ z, f z ∂ν) he.symm
      _ = ∫ z, f z.swap ∂μ := integral_map measurable_swap.aemeasurable (he.symm ▸
        hf.aestronglyMeasurable)
      _ = -(∫ z, f z ∂μ) := by simp only [hanti, integral_neg]
  linarith only [hi]

/-- Brownian inputs have finite annealed endpoint moments of every natural
order, uniformly over bounded starts and at every level; R, `expec_Q`.
Both quenched and annealed integrability are conclusions. -/
theorem annealed_terminal_moments {β : PositiveReal} {n : ℕ}
    (P : Measure (Model β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (k : Fin (n + 1)) (K : ℝ) (hK : 0 ≤ K) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |x| ≤ K →
      (∀ᵐ M ∂P, Integrable (fun γ => jump γ (Fin.last (n - k.val)) ^ p) (Q M x k)) ∧
      Integrable (fun M => ∫ γ, jump γ (Fin.last (n - k.val)) ^ p ∂Q M x k) P ∧
      (∫ M, ∫ γ, jump γ (Fin.last (n - k.val)) ^ p ∂Q M x k ∂P) ≤ C := by
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  let E := fun M : Model β n => (polynomialBrownianEnvelope θ M.val).toReal
  obtain ⟨D, hD, hbound⟩ := Q_terminal_moment_bound β k K hK p
  obtain ⟨hfin, hmom⟩ := polynomial_brownian_envelope_moments_provider θ P (fun i M => M.val i) hB
  have hiE : Integrable (fun M => E M ^ (4 * p)) P := by
    simpa only [Real.rpow_natCast] using hmom (4 * p : ℕ) (Nat.cast_nonneg _)
  let g := fun M => D * (1 + E M ^ (4 * p))
  have hg : Integrable g P := ((integrable_const 1).add hiE).const_mul D
  refine ⟨∫ M, g M ∂P, integral_nonneg (fun M => by dsimp only [g]; positivity), fun x hx => ?_⟩
  have hq := (ae_integrable_Q_terminal_pow P hB).mono fun M hM => hM x k p
  have hc : Continuous (fun z : Model β n × JumpTimes (n - k.val) => H z.1.val x k z.2) :=
    (continuous_H_joint k).comp (show Continuous (fun z : Model β n × JumpTimes (n - k.val) =>
      ((z.1.val, x), z.2)) by fun_prop)
  have ht : Continuous (fun z : Model β n × JumpTimes (n - k.val) => jump z.2 (Fin.last (n -
    k.val))) := by
    unfold jump
    split <;> fun_prop
  have hw := ((Real.continuous_exp.comp (hc.const_mul β.val)).mul (ht.pow p)).stronglyMeasurable
  have hz : Measurable (fun M : Model β n => Z M x k) :=
    (measurable_Z_F k).1.comp (measurable_id.prodMk measurable_const)
  have hraw : Measurable (fun M : Model β n => normalization β (n - k.val) *
      (∫ γ, weight β M.val x k γ * jump γ (Fin.last (n - k.val)) ^ p ∂reference β (n - k.val)) / Z M
        x k) :=
    ((hw.integral_prod_right' (ν := reference β (n - k.val))).measurable.const_mul _).div hz
  have hmeas : AEStronglyMeasurable (fun M : Model β n =>
      ∫ γ, jump γ (Fin.last (n - k.val)) ^ p ∂Q M x k) P :=
    hraw.aestronglyMeasurable.congr (hq.mono fun M hM => (integral_Q M x k _ hM).2.symm)
  have hdom : ∀ᵐ M ∂P, ‖∫ γ, jump γ (Fin.last (n - k.val)) ^ p ∂Q M x k‖ ≤ g M := by
    filter_upwards [hfin] with M hM
    obtain ⟨hE, hb⟩ := polynomialBrownianEnvelope_bound_provider θ M.val hM
    have hs : ∀ᵐ γ ∂Q M x k, γ ∈ closedSimplex (n - k.val) :=
      (withDensity_absolutelyContinuous _ _).ae_le (reference_ae_closedSimplex β (n - k.val))
    have hT : ∀ᵐ γ ∂Q M x k, 0 ≤ jump γ (Fin.last (n - k.val)) :=
      hs.mono fun γ hγ => (jump_bounds hγ (Fin.last (n - k.val))).1
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg_of_ae (hT.mono fun γ hγ => pow_nonneg hγ
      p))]
    exact (hbound M (E M) hE hb x hx).2
  have hi := hg.mono' hmeas hdom
  refine ⟨hq, hi, integral_mono_ae hi hg ?_⟩
  exact hdom.mono fun M hM => (le_abs_self _).trans hM

/-- Terminal cutoffs can be removed in every positive natural Lp moment
of the log partition function; R, `LPcvg_ZR`. Positivity of every cutoff
and all integrability assertions are conclusions. -/
theorem annealed_log_Z_cutoff_convergence {β : PositiveReal} {n : ℕ}
    (P : Measure (Model β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (x : ℝ) (k : Fin (n + 1)) (p : ℕ) (hp : 0 < p) :
    (∀ R : ℕ, ∀ᵐ M ∂P, 0 < normalization β (n - k.val) *
      ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ ((R + 1 : ℕ) : ℝ)}, weight β M.val x k γ
        ∂reference β (n - k.val)) ∧
    (∀ R : ℕ, Integrable (fun M => |Real.log (normalization β (n - k.val) *
      ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ ((R + 1 : ℕ) : ℝ)},
        weight β M.val x k γ ∂reference β (n - k.val)) - Real.log (Z M x k)| ^ p) P) ∧
    Filter.Tendsto (fun R : ℕ => ∫ M, |Real.log (normalization β (n - k.val) *
      ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ ((R + 1 : ℕ) : ℝ)},
        weight β M.val x k γ ∂reference β (n - k.val)) - Real.log (Z M x k)| ^ p ∂P)
      Filter.atTop (𝓝 0) := by
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  let E := fun M : Model β n => (polynomialBrownianEnvelope θ M.val).toReal
  obtain ⟨D, hD, hclip⟩ := uniform_log_Z_cutoff_bound β k |x| (abs_nonneg x)
  obtain ⟨C, hC, hfull⟩ := uniform_log_Z_bound β k |x| (abs_nonneg x)
  obtain ⟨hfin, hmom⟩ := polynomial_brownian_envelope_moments_provider θ P (fun i M => M.val i) hB
  let f := fun R : ℕ => fun M : Model β n => |Real.log (normalization β (n - k.val) *
    ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ ((R + 1 : ℕ) : ℝ)},
      weight β M.val x k γ ∂reference β (n - k.val)) - Real.log (Z M x k)| ^ p
  let g := fun M => ((D + C) ^ p * 2 ^ (p - 1)) * (1 + E M ^ (4 * p))
  have hiE : Integrable (fun M => E M ^ (4 * p)) P := by
    simpa only [Real.rpow_natCast] using hmom (4 * p : ℕ) (Nat.cast_nonneg _)
  have hg : Integrable g P := ((integrable_const 1).add hiE).const_mul _
  have hR (R : ℕ) : (1 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le
    R)
  have hc : Continuous (fun z : Model β n × JumpTimes (n - k.val) => H z.1.val x k z.2) :=
    (continuous_H_joint k).comp (show Continuous (fun z : Model β n × JumpTimes (n - k.val) =>
      ((z.1.val, x), z.2)) by fun_prop)
  have hmeas (R : ℕ) : AEStronglyMeasurable (f R) P := by
    have hw := (Real.continuous_exp.comp (hc.const_mul β.val)).stronglyMeasurable
    have hzR : Measurable (fun M : Model β n => normalization β (n - k.val) *
        ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ ((R + 1 : ℕ) : ℝ)},
          weight β M.val x k γ ∂reference β (n - k.val))
            := (hw.integral_prod_right').measurable.const_mul _
    have hz : Measurable (fun M : Model β n => Z M x k) :=
      (measurable_Z_F k).1.comp (measurable_id.prodMk measurable_const)
    exact ((hzR.log.sub hz.log).norm.pow_const p).aestronglyMeasurable
  have hdom (R : ℕ) : ∀ᵐ M ∂P, ‖f R M‖ ≤ g M := by
    filter_upwards [hfin] with M hM
    obtain ⟨hE, hb⟩ := polynomialBrownianEnvelope_bound_provider θ M.val hM
    have h1 := (hclip M (E M) hE hb x le_rfl _ (hR R)).2.2
    have h0 := hfull M (E M) hE hb x le_rfl
    have hh := (abs_sub _ _).trans (add_le_add h1 h0)
    change |Real.log _ - Real.log (Z M x k)| ≤ _ at hh
    rw [show D * (1 + E M ^ 4) + C * (1 + E M ^ 4) = (D + C) * (1 + E M ^ 4) by ring] at hh
    change ‖|Real.log _ - Real.log (Z M x k)| ^ p‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    have hsum : (1 + E M ^ 4) ^ p ≤ 2 ^ (p - 1) * (1 + E M ^ (4 * p)) := by
      simpa only [one_pow, ← pow_mul] using add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (pow_nonneg
        ENNReal.toReal_nonneg 4) p
    calc
      _ ≤ ((D + C) * (1 + E M ^ 4)) ^ p := pow_le_pow_left₀ (abs_nonneg _) hh p
      _ = (D + C) ^ p * (1 + E M ^ 4) ^ p := mul_pow _ _ _
      _ ≤ (D + C) ^ p * (2 ^ (p - 1) * (1 + E M ^ (4 * p))) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (add_pos hD hC).le p)
      _ = g M := by dsimp only [g]; ring
  refine ⟨fun R => ?_, fun R => hg.mono' (hmeas R) (hdom R), ?_⟩
  · filter_upwards [hfin] with M hM
    obtain ⟨hE, hb⟩ := polynomialBrownianEnvelope_bound_provider θ M.val hM
    exact (hclip M (E M) hE hb x le_rfl _ (hR R)).2.1
  · have ht : Filter.Tendsto (fun R => ∫ M, f R M ∂P) Filter.atTop (𝓝 (∫ _M : Model β n,
    (0 : ℝ) ∂P)) := by
      apply tendsto_integral_of_dominated_convergence g hmeas hg hdom
      exact Filter.Eventually.of_forall fun M => by
        have hz : 0 < Z M x k := (M.property x k).2
        have hzR := (tendsto_Z_truncation M x k).2.comp (tendsto_add_atTop_nat 1)
        have hl := (Real.continuousAt_log hz.ne').tendsto.comp hzR
        have hdiff := hl.sub (tendsto_const_nhds (x := Real.log (Z M x k)))
        simpa only [sub_self, abs_zero, zero_pow (Nat.ne_of_gt hp), f, Function.comp_apply] using
          hdiff.abs.pow p
    simpa only [integral_zero] using ht

/-- The pinned convolution converges in the continuous-function norm on
every compact spatial set, at every environment level; R, `Beps_path`,
`D_Hloc`. The unscaled kernel is the change of variable r = epsilon u. -/
theorem compact_uniform_mollification {n : ℕ} (B : Environment n)
    (hpin : ∀ i, B i 0 = 0) (φ : ℝ → ℝ) (hφ : StationaryOneLevel.is_mollifier φ)
    (K : Compacts ℝ) (i : Fin (n + 1)) :
    ∃ f : ℝ≥0 → C(K, ℝ),
      (∀ ε t, Integrable (fun r => φ r * (B i (t.val - ε.val * r) - B i (-(ε.val * r)))) ∧
        f ε t = ∫ r, φ r * (B i (t.val - ε.val * r) - B i (-(ε.val * r)))) ∧
      Continuous f ∧ f 0 = ⟨fun t => B i t.val, (B i).continuous.comp continuous_subtype_val⟩ := by
  have hφc : Continuous φ := hφ.1.continuous
  let H : ℝ≥0 × ℝ → C(K, ℝ) := fun z =>
    ⟨fun t => B i (t.val - z.1.val * z.2) - B i (-(z.1.val * z.2)), by fun_prop⟩
  have hH : Continuous H := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (ℝ≥0 × ℝ) × K =>
      B i (z.2.val - z.1.1.val * z.1.2) - B i (-(z.1.1.val * z.1.2)))
    fun_prop
  let V := fun ε : ℝ≥0 => fun r : ℝ => φ r • H (ε, r)
  have hV : Continuous (Function.uncurry V) :=
    (hφc.comp continuous_snd).smul hH
  have hi (ε : ℝ≥0) : Integrable (V ε) :=
    (hV.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      hφ.2.2.1.smul_right
  let f := fun ε : ℝ≥0 => ∫ r, V ε r
  refine ⟨f, ?_, ?_, ?_⟩
  · intro ε t
    constructor
    · have hc : Continuous (fun r : ℝ => φ r * (B i (t.val - ε.val * r) - B i (-(ε.val * r)))) := by
        fun_prop
      exact hc.integrable_of_hasCompactSupport hφ.2.2.1.mul_right
    · exact ContinuousMap.integral_apply (hi ε) t
  · apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support hφ.2.2.1 hV.continuousOn
    intro ε r _ hr
    change φ r • H (ε, r) = 0
    rw [image_eq_zero_of_notMem_tsupport hr, zero_smul]
  · ext t
    rw [ContinuousMap.integral_apply (hi 0) t]
    change (∫ r, φ r * (B i (t.val - (0 : ℝ≥0).val * r) - B i (-((0 : ℝ≥0).val * r)))) = B i t.val
    have hzero : (0 : ℝ≥0).val = 0 := rfl
    simp only [hzero, zero_mul, sub_zero, neg_zero, hpin, integral_mul_const,
      hφ.2.2.2.2.2, one_mul]

/-- Mollification preserves a common polynomial envelope uniformly over
scales at most one and over all levels; R, `B_poly`, `H_grow`, `D_grow`. -/
theorem mollification_polynomial_bound {n : ℕ} (φ : ℝ → ℝ)
    (hφ : StationaryOneLevel.is_mollifier φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Environment n) (A : ℝ), 0 ≤ A →
      (∀ i t, |B i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ ε : ℝ≥0, ε ≤ 1 → ∀ (i : Fin (n + 1)) (t : ℝ),
        Integrable (fun r => φ r * (B i (t - ε.val * r) - B i (-(ε.val * r)))) ∧
        |∫ r, φ r * (B i (t - ε.val * r) - B i (-(ε.val * r)))| ≤
          C * A * (1 + |t| ^ (3 / 4 : ℝ)) := by
  obtain ⟨R, hR, hs⟩ := hφ.2.2.1.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let C := 2 + 2 * R ^ (3 / 4 : ℝ)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun B A hA hb ε hε i t => ?_⟩
  -- R `Beps_grow`: the same increment estimate works in fixed-kernel coordinates.
  apply mollified_increment_polynomial_bound (B i) φ (fun r => ε.val * r)
    (by fun_prop) hφ.2.2.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2.2 A R hA hR.le (hb i)
  intro r hr
  have hrR : |r| ≤ R := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hs (subset_tsupport φ hr)
  rw [abs_mul, abs_of_nonneg ε.property]
  exact (mul_le_mul_of_nonneg_right (show ε.val ≤ 1 from hε) (abs_nonneg r)).trans
    (by simpa only [one_mul] using hrR)

/-- Disintegration through an arbitrary finite prefix is obtained by
peeling its first jump. The residual factor is the actual upper quenched
law in prefix coordinates, and iteration terminates at `prefixQuenchedLaw_zero`;
R, `sw_prime`, `sw_postp`. Every displayed nonnegative integral is finite. -/
theorem prefix_quenched_disintegration {β : PositiveReal} (n r : ℕ)
    (M : Model β (n + r + 1)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ)
    (s : Set (PrefixTail n (r + 1))) (hs : MeasurableSet s) :
    (∫⁻ t, ENNReal.ofReal (β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + t) - M.val 0 x)) *
        Z (upperModel M A hA hb) (x + t) 0 / Z M x 0) *
      prefixQuenchedLaw n r (upperModel M A hA hb) (x + t) {η | (t, η) ∈ s}
        ∂StationaryOneLevel.reference β 0) < ∞ ∧
    prefixQuenchedLaw n (r + 1) M x s =
      ∫⁻ t, ENNReal.ofReal (β.val⁻¹ * Real.exp (β.val * (M.val 0 (x + t) - M.val 0 x)) *
          Z (upperModel M A hA hb) (x + t) 0 / Z M x 0) *
        prefixQuenchedLaw n r (upperModel M A hA hb) (x + t) {η | (t, η) ∈ s}
          ∂StationaryOneLevel.reference β 0 := by
  let e := prefixTailEquiv n r
  let f : ℝ × JumpTimes (n + r) → ℝ × PrefixTail n r := Prod.map id e.symm
  have hfm : Measurable f := measurable_id.prodMap e.symm.measurable
  have hsf : MeasurableSet (f ⁻¹' s) := hfm hs
  obtain ⟨hfinite, heq⟩ := first_jump_disintegration M A hA hb x (f ⁻¹' s) hsf
  have hsection (t : ℝ) : MeasurableSet {η : PrefixTail n r | (t, η) ∈ s} :=
    hs.preimage (measurable_const.prodMk measurable_id)
  have htail (t : ℝ) :
      (Q (upperModel M A hA hb) (x + t) 0) {η | (t, η) ∈ f ⁻¹' s} =
        prefixQuenchedLaw n r (upperModel M A hA hb) (x + t) {η | (t, η) ∈ s} := by
    exact (Measure.map_apply e.symm.measurable (hsection t)).symm
  simp_rw [htail] at hfinite heq
  refine ⟨hfinite, ?_⟩
  calc
    _ = (Q M x 0) ((prefixTailEquiv n (r + 1)).symm ⁻¹' s) :=
      Measure.map_apply (prefixTailEquiv n (r + 1)).symm.measurable hs
    _ = _ := heq

/-- Conditioning on every jump of any finite prefix leaves exactly the
quenched law of the upper environment at the prefix endpoint. The full
joint law is its iterated disintegration and all masses are finite;
R, `sw_prime`, `sw_postp`. -/
theorem prefix_conditioned_quenched_disintegration {β : PositiveReal} (n r : ℕ)
    (M : Model β (n + r)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) (x : ℝ)
    (s : Set (PrefixTail n r)) (hs : MeasurableSet s) :
    prefixDisintegratedMass n r M A hA hb x s < ∞ ∧
      prefixQuenchedLaw n r M x s = prefixDisintegratedMass n r M A hA hb x s := by
  induction r generalizing x with
  | zero =>
      have hp : IsProbabilityMeasure (Q M x 0) := (Q_probability M x 0).2
      exact ⟨measure_lt_top _ _, congrArg (fun μ => μ s) (prefixQuenchedLaw_zero M x)⟩
  | succ r ih =>
      obtain ⟨hfinite, heq⟩ := prefix_quenched_disintegration n r M A hA hb x s hs
      have ht (t : ℝ) : prefixQuenchedLaw n r (upperModel M A hA hb) (x + t) {η | (t, η) ∈ s} =
          prefixDisintegratedMass n r (upperModel M A hA hb) A hA
            (fun i u => hb i.succ u) (x + t) {η | (t, η) ∈ s} :=
        (ih _ (fun i u => hb i.succ u) (x + t) {η | (t, η) ∈ s}
          (hs.preimage (measurable_const.prodMk measurable_id))).2
      simp_rw [ht] at hfinite heq
      exact ⟨hfinite, heq⟩

/-- The pinned convolution environment, on its continuous compact-kernel
domain; R, `Beps_path`. Integrability is proved in `mollification_change_variable`
and `compact_uniform_mollification`. -/
noncomputable def mollifiedEnvironment {n : ℕ} (B : Environment n) (φ : ℝ → ℝ)
    (hφ : StationaryOneLevel.is_mollifier φ) (ε : ℝ≥0) : Environment n :=
  fun i => ⟨fun t => ∫ r, φ r * (B i (t - ε.val * r) - B i (-(ε.val * r))), by
    have hφc := hφ.1.continuous
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support hφ.2.2.1 (by fun_prop)
    intro t r _ hr
    rw [image_eq_zero_of_notMem_tsupport hr, zero_mul]⟩

/-- The pinned convolution depends continuously on its scale in the
compact-open environment topology; R, `Beps_path`, `D_Hloc`. -/
theorem continuous_mollifiedEnvironment {n : ℕ} (B : Environment n) (φ : ℝ → ℝ)
    (hφ : StationaryOneLevel.is_mollifier φ) : Continuous (mollifiedEnvironment B φ hφ) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ℝ≥0 × ℝ => ∫ r, φ r * (B i (z.2 - z.1.val * r) - B i (-(z.1.val * r))))
  have hφc := hφ.1.continuous
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support hφ.2.2.1 (by fun_prop)
  intro z r _ hr
  rw [image_eq_zero_of_notMem_tsupport hr, zero_mul]

/-- Removing the mollifier recovers the original pinned environment in
the compact-open topology; R, `Beps_path`, `D_Hloc`. -/
theorem tendsto_mollifiedEnvironment {n : ℕ} (B : Environment n)
    (hpin : ∀ i, B i 0 = 0) (φ : ℝ → ℝ) (hφ : StationaryOneLevel.is_mollifier φ) :
    Tendsto (mollifiedEnvironment B φ hφ) (𝓝 0) (𝓝 B) := by
  have he : mollifiedEnvironment B φ hφ 0 = B := by
    funext i
    ext t
    change (∫ r, φ r * (B i (t - (0 : ℝ≥0).val * r) - B i (-((0 : ℝ≥0).val * r)))) = B i t
    have hzero : (0 : ℝ≥0).val = 0 := rfl
    simp only [hzero, zero_mul, sub_zero, neg_zero, hpin, integral_mul_const,
      hφ.2.2.2.2.2, one_mul]
  simpa only [he] using (continuous_mollifiedEnvironment B φ hφ).tendsto (0 : ℝ≥0)

/-- Actual mollified Hamiltonian weights converge in compact-uniform L1,
with integrability at every scale; R, `int_uc`, `wt_L1`. -/
theorem compact_uniform_mollifier_weight_convergence (β : PositiveReal) {n : ℕ}
    (B : Environment n) (hpin : ∀ i, B i 0 = 0) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |B i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (φ : ℝ → ℝ) (hφ : StationaryOneLevel.is_mollifier φ)
    (ε : ℕ → ℝ≥0) (hε : Tendsto ε atTop (𝓝 0)) (hsmall : ∀ r, ε r ≤ 1)
    (K : Compacts ℝ) (k : Fin (n + 1)) (q : ℝ) (hq : 0 ≤ q) :
    (∀ r, Integrable (fun γ => ‖expHOn K q (mollifiedEnvironment B φ hφ (ε r)) k γ -
        expHOn K q B k γ‖) (reference β (n - k.val))) ∧
      Tendsto (fun r => ∫ γ, ‖expHOn K q (mollifiedEnvironment B φ hφ (ε r)) k γ -
        expHOn K q B k γ‖ ∂reference β (n - k.val)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := mollification_polynomial_bound (n := n) φ hφ
  let D := (1 + C) * A
  have hD : 0 ≤ D := mul_nonneg (by positivity) hA
  have hbd : ∀ r i t, |mollifiedEnvironment B φ hφ (ε r) i t| ≤ D * (1 + |t| ^ (3 / 4 : ℝ)) := by
    intro r i t
    exact ((hc B A hA hb (ε r) (hsmall r) i t).2).trans (by
      dsimp only [D]
      nlinarith only [mul_nonneg hA (show 0 ≤ 1 + |t| ^ (3 / 4 : ℝ) by positivity)])
  have hb0 : ∀ i t, |B i t| ≤ D * (1 + |t| ^ (3 / 4 : ℝ)) := by
    intro i t
    apply (hb i t).trans
    dsimp only [D]
    nlinarith only [mul_nonneg hC.le (mul_nonneg hA (show 0 ≤ 1 + |t| ^ (3 / 4 : ℝ) by positivity))]
  exact compact_uniform_weight_convergence β _ B ((tendsto_mollifiedEnvironment B hpin φ hφ).comp
    hε)
    D hD hbd hb0 K k q hq

/-- After the first meeting, the source's four-sign tail terms are
integrable and cancel under the two-replica exchange at every remaining
level; R, `sw_postp`, `sw_post0`. -/
theorem first_meeting_fourSign_integral {β : PositiveReal} {n : ℕ}
    (M : Model β n) (y x : ℝ) (hyx : y < x) (k : Fin (n + 1)) (hm : 0 < n - k.val)
    (j : Fin (n - k.val)) :
    let μ := (((Q M y k).restrict {η | x - y < η ⟨0, hm⟩}).prod (Q M x k)).map
      (fun z => ((fun i => z.1 i - (x - y)), z.2))
    Integrable (fun z => fourSign (jump z.1 j.castSucc) (jump z.1 j.succ)
      (jump z.2 j.castSucc) (jump z.2 j.succ)) μ ∧
    (∫ z, fourSign (jump z.1 j.castSucc) (jump z.1 j.succ)
      (jump z.2 j.castSucc) (jump z.2 j.succ) ∂μ) = 0 := by
  let μ := (((Q M y k).restrict {η | x - y < η ⟨0, hm⟩}).prod (Q M x k)).map
    (fun z => ((fun i => z.1 i - (x - y)), z.2))
  have hp : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have hp' : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  let f := fun z : JumpTimes (n - k.val) × JumpTimes (n - k.val) =>
    fourSign (jump z.1 j.castSucc) (jump z.1 j.succ) (jump z.2 j.castSucc) (jump z.2 j.succ)
  have hj (a b : Fin (n - k.val + 1)) :
      Measurable (fun z : JumpTimes (n - k.val) × JumpTimes (n - k.val) => jump z.1 a - jump z.2 b)
        := by
    unfold jump
    split <;> split <;> fun_prop
  have hfmeas : Measurable f :=
    (((measurable_real_sign.comp (hj j.succ j.succ)).sub
      (measurable_real_sign.comp (hj j.castSucc j.succ))).sub
      (measurable_real_sign.comp (hj j.succ j.castSucc))).add
      (measurable_real_sign.comp (hj j.castSucc j.castSucc))
  have hf : Integrable f μ := (integrable_const (4 : ℝ)).mono' hfmeas.aestronglyMeasurable
    (Eventually.of_forall fun z => abs_fourSign_le_four _ _ _ _)
  exact ⟨hf, first_meeting_antisymmetric_integral M y x hyx k hm f hf
    (fun z => fourSign_antisymm _ _ _ _)⟩

/-- At the meeting level the remaining sign has mean zero, so subtracting
one contributes minus the entrance mass; R, `sw_kmem`. -/
theorem first_meeting_sign_correction {β : PositiveReal} {n : ℕ}
    (M : Model β n) (y x : ℝ) (hyx : y < x) (k : Fin (n + 1)) (hm : 0 < n - k.val) :
    let μ := (((Q M y k).restrict {η | x - y < η ⟨0, hm⟩}).prod (Q M x k)).map
      (fun z => ((fun i => z.1 i - (x - y)), z.2))
    Integrable (fun z => Real.sign (z.1 ⟨0, hm⟩ - z.2 ⟨0, hm⟩) - 1) μ ∧
    (∫ z, Real.sign (z.1 ⟨0, hm⟩ - z.2 ⟨0, hm⟩) - 1 ∂μ) =
      -((Q M y k) {η | x - y < η ⟨0, hm⟩}).toReal := by
  let μ := (((Q M y k).restrict {η | x - y < η ⟨0, hm⟩}).prod (Q M x k)).map
    (fun z => ((fun i => z.1 i - (x - y)), z.2))
  have hp : IsProbabilityMeasure (Q M x k) := (Q_probability M x k).2
  have hp' : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  let f := fun z : JumpTimes (n - k.val) × JumpTimes (n - k.val) =>
    Real.sign (z.1 ⟨0, hm⟩ - z.2 ⟨0, hm⟩)
  have hmeas : Measurable f := measurable_real_sign.comp (by fun_prop)
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun z => abs_real_sign_le_one _)
  have hz : (∫ z, f z ∂μ) = 0 := first_meeting_antisymmetric_integral M y x hyx k hm f hf
    (fun z => by change Real.sign (z.2 ⟨0, hm⟩ - z.1 ⟨0, hm⟩) = -f z; rw [show z.2 ⟨0, hm⟩ - z.1 ⟨0,
      hm⟩ =
      -(z.1 ⟨0, hm⟩ - z.2 ⟨0, hm⟩) by ring, Real.sign_neg])
  have hmass : μ univ = (Q M y k) {η | x - y < η ⟨0, hm⟩} := by
    dsimp only [μ]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, measure_univ, mul_one]
  refine ⟨hf.sub (integrable_const 1), ?_⟩
  rw [integral_sub hf (integrable_const 1), hz, integral_const, smul_eq_mul,
    mul_one, measureReal_def, hmass, zero_sub]

end PathLaws.StationaryOCY
