/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Compact.Decay

/-!
# A positive rate for Proposition `compact-abstract`

A uniform lower bound for the kernel gives strict contraction on mean-zero L².
Symmetry lets us halve the time without losing a constant. This argument gives
a rate sufficient for part (a), without identifying the first eigenvalue.
-/

@[expose] public section

open MeasureTheory Filter Set Metric Topology

namespace LiYau.GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [CompactSpace X] (G : GradientKernel X)

/-- The positive-time heat-kernel integral of the input function. -/
noncomputable def heat (t : ℝ) (g : X → ℝ) (x : X) :=
  ∫ y, G.p t x y * g y ∂G.μ

/-- Squared L² norm of a real function. -/
noncomputable def l2Sq (g : X → ℝ) := ∫ x, g x ^ 2 ∂G.μ

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- On a compact space, the constant one is an admissible test function.
Integration by parts makes its heat evolution constant in time. -/
theorem compact_mass (t : ℝ) (ht : 0 < t) (x : X) : ∫ y, G.p t x y ∂G.μ = 1 := by
  let f : X → ℝ := fun _ => 1
  have hf : LipschitzWith 0 f := LipschitzWith.const _
  have hs := HasCompactSupport.of_compactSpace f
  have hΓ := (G.lipschitz isOpen_univ hf.lipschitzOnWith).2
  simp only [Measure.restrict_univ, NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hΓ
  have hd (z : X) (s : ℝ) (hp : 0 < s) :
      HasDerivAt (fun r => G.heat r f z) 0 s := by
    refine (G.ibp f ⟨0,hf⟩ hs z s hp).congr_deriv ?_
    have he : G.Γb (G.p s z) f =ᵐ[G.μ] 0 := by
      filter_upwards [hΓ, G.cs (G.p s z) f] with y hy hcs
      rw [le_antisymm hy (G.Γ_nonneg _ _), Real.sqrt_zero, mul_zero] at hcs
      exact abs_nonpos_iff.mp hcs
    rw [integral_congr_ae he]
    simp
  have same (s : ℝ) (hp : 0 < s) (z : X) : G.heat t f z = G.heat s f z :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (f := fun r => G.heat r f z) (fun r hr => (hd z r hr).differentiableAt.differentiableWithinAt)
      (fun {r} hr => (hd z r hr).deriv) ht hp
  obtain ⟨hint, hlim⟩ := G.l2_strong f ⟨0,hf⟩ hs
  have hzero : ∫ z, (G.heat t f z - f z)^2 ∂G.μ = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hp
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [same s hp z]; rfl)
  have he := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) (hint t ht)).mp hzero
  have hae : G.heat t f =ᵐ[G.μ] f := by
    filter_upwards [he] with z hz
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have := G.isOpenPosMeasure
  have eq := Measure.eq_of_ae_eq hae (G.Ph_continuous f ⟨0,hf⟩ hs t ht) (continuous_const)
  simpa [heat, f] using congrFun eq x

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X] in
lemma heat_joint {t : ℝ} (ht : 0 < t) : Continuous fun q : X × X => G.p t q.1 q.2 :=
  G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((t, q.1, q.2) : ℝ × X × X))
    (fun _ => ⟨ht, mem_univ _⟩)

omit [SecondCountableTopology X] in
lemma heat_row_integrable {t : ℝ} (ht : 0 < t) {g : X → ℝ} (hg : Integrable g G.μ) (x : X) :
    Integrable (fun y => G.p t x y * g y) G.μ := by
  obtain ⟨B,hB⟩ := G.p_bound ht
  exact hg.bdd_mul (G.p_cont ht x).aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB x y)

section
variable [IsFiniteMeasure G.μ]

lemma heat_pairing {t : ℝ} (ht : 0 < t) {f g : X → ℝ}
    (hf : Integrable f G.μ) (hg : Integrable g G.μ) :
    Integrable (fun x => f x * G.heat t g x) G.μ ∧
    ∫ x, f x * G.heat t g x ∂G.μ = ∫ y, G.heat t f y * g y ∂G.μ := by
  obtain ⟨B,hB⟩ := G.p_bound ht
  have hi : Integrable (fun q : X × X => G.p t q.1 q.2 * (f q.1 * g q.2)) (G.μ.prod G.μ) :=
    (hf.mul_prod hg).bdd_mul (G.heat_joint ht).aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB q.1 q.2)
  have he : (fun x => f x * G.heat t g x) =
      fun x => ∫ y, G.p t x y * (f x * g y) ∂G.μ := by
    funext x
    rw [heat, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [he]
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [heat, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp; rw [G.symm t x y]; ring)

lemma heat_preserve (hm : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1)
    {t : ℝ} (ht : 0 < t) {g : X → ℝ} (hg : Integrable g G.μ) :
    Integrable (G.heat t g) G.μ ∧ ∫ x, G.heat t g x ∂G.μ = ∫ x, g x ∂G.μ := by
  have h : ∀ x, G.heat t (fun _ => 1) x = 1 := fun x => by simp [heat, hm t ht x]
  simpa only [one_mul, h] using G.heat_pairing ht (integrable_const (1 : ℝ)) hg

private lemma twice {t : ℝ} (ht : 0 < t) {g : X → ℝ} (hg : Integrable g G.μ) :
    G.heat t (G.heat t g) = G.heat (t + t) g := by
  funext x
  refine (G.heat_pairing ht (G.integrable t ht x) hg).2.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h : G.heat t (G.p t x) y = G.p (t + t) x y := by
    rw [heat, G.semigroup t ht t ht x y]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [G.symm t y z,
      mul_comm])
  dsimp only
  rw [h]

lemma heat_square (hm : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1)
    {t : ℝ} (ht : 0 < t) {g : X → ℝ} (hg : Integrable g G.μ) :
    Integrable (fun x => G.heat t g x ^ 2) G.μ ∧
    G.l2Sq (G.heat t g) = ∫ x, g x * G.heat (t + t) g x ∂G.μ := by
  have h := G.heat_pairing ht (G.heat_preserve hm ht hg).1 hg
  rw [G.twice ht hg] at h
  simpa only [l2Sq, sq, mul_comm] using h

omit [SecondCountableTopology X] in
/-- Integrate the inequality `m (a-g)² ≤ p (a-g)²` along one row. -/
private lemma row_gap {s m : ℝ} (hs : 0 < s) (x : X)
    (hl : ∀ y, m ≤ G.p s x y) (hm : ∫ y, G.p s x y ∂G.μ = 1)
    {g : X → ℝ} (hg : Integrable g G.μ) (h2 : Integrable (fun y => g y ^ 2) G.μ)
    (hz : ∫ y, g y ∂G.μ = 0) (a : ℝ) :
    2 * a * G.heat s g x ≤ (1 - m * G.μ.real univ) * a ^ 2 +
      G.heat s (fun y => g y ^ 2) x - m * G.l2Sq g := by
  have hi := G.integrable s hs x
  have h1 := G.heat_row_integrable hs hg x
  have hq := G.heat_row_integrable hs h2 x
  have h := integral_mono
    ((((integrable_const (a ^ 2)).sub (hg.const_mul (2*a))).add h2).const_mul m)
    (((hi.mul_const (a ^ 2)).sub (h1.const_mul (2*a))).add hq)
    (fun y => by
      dsimp
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hl y)) (sq_nonneg (a - g y))])
  have hc : Integrable (fun _ : X => a ^ 2) G.μ := integrable_const _
  rw [integral_const_mul, integral_add' (hc.sub (hg.const_mul (2*a))) h2,
    integral_sub' hc (hg.const_mul (2*a)), integral_const, smul_eq_mul, integral_const_mul, hz,
    integral_add' ((hi.mul_const (a^2)).sub (h1.const_mul (2*a))) hq,
    integral_sub' (hi.mul_const (a^2)) (h1.const_mul (2*a)), integral_mul_const, hm,
    integral_const_mul] at h
  unfold heat l2Sq
  linarith

lemma heat_contract (hm : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1)
    {t m : ℝ} (ht : 0 < t) (hl : ∀ x y, m ≤ G.p (t + t) x y)
    {g : X → ℝ} (hg : Integrable g G.μ) (h2 : Integrable (fun y => g y ^ 2) G.μ)
    (hz : ∫ y, g y ∂G.μ = 0) :
    G.l2Sq (G.heat t g) ≤ (1 - m * G.μ.real univ) * G.l2Sq g := by
  have hs := add_pos ht ht
  have hp := G.heat_preserve hm hs h2
  have hi := (G.heat_pairing hs hg hg).1
  have ha := h2.const_mul (1 - m * G.μ.real univ)
  have hc : Integrable (fun _ : X => m * G.l2Sq g) G.μ := integrable_const _
  have h := integral_mono (hi.const_mul 2) ((ha.add hp.1).sub hc) (fun x => by
    dsimp
    rw [← mul_assoc]
    exact G.row_gap hs x (hl x) (hm _ hs x) hg h2 hz (g x))
  rw [integral_const_mul, integral_sub' (ha.add hp.1) hc, integral_add' ha hp.1,
    integral_const_mul, hp.2, integral_const, smul_eq_mul, ← (G.heat_square hm ht hg).2] at h
  unfold l2Sq at *
  linarith

/-- The squared L² decay estimate on integrable, square-integrable functions of mean zero. -/
def decay (lam t : ℝ) : Prop :=
  ∀ g : X → ℝ, Integrable g G.μ → Integrable (fun x => g x ^ 2) G.μ →
    ∫ x, g x ∂G.μ = 0 →
    G.l2Sq (G.heat t g) ≤ Real.exp (-(2 * lam * t)) * G.l2Sq g

private lemma double_decay (hm : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1)
    {t lam : ℝ} (ht : 0 < t) (h : G.decay lam t) : G.decay lam (t + t) := by
  intro g hg h2 hz
  obtain ⟨hi,he⟩ := G.heat_preserve hm ht hg
  rw [← G.twice ht hg, mul_add, neg_add, Real.exp_add, mul_assoc]
  exact (h _ hi (G.heat_square hm ht hg).1 (he.trans hz)).trans
    (mul_le_mul_of_nonneg_left (h g hg h2 hz) (Real.exp_pos _).le)

/-- Self-adjointness and Young's inequality recover the square root of the bound. -/
lemma half_decay (hm : ∀ t > 0, ∀ x, ∫ y, G.p t x y ∂G.μ = 1)
    {t lam : ℝ} (ht : 0 < t) (h : G.decay lam (t + t)) : G.decay lam t := by
  intro g hg h2 hz
  let c := Real.exp (-(2 * lam * t))
  have hc : 0 < c := Real.exp_pos _
  have hs := add_pos ht ht
  have hi := (G.heat_pairing hs hg hg).1
  have hq := (G.heat_square hm hs hg).1
  have hy := integral_mono (hi.const_mul (2*c)) ((h2.const_mul (c^2)).add hq)
    (fun x => by dsimp; nlinarith only [sq_nonneg (c * g x - G.heat (t + t) g x)])
  rw [integral_const_mul, ← (G.heat_square hm ht hg).2, integral_add' (h2.const_mul (c^2)) hq,
    integral_const_mul] at hy
  have hd := h g hg h2 hz
  rw [mul_add, neg_add, Real.exp_add] at hd
  apply le_of_mul_le_mul_left _ hc
  change c * G.l2Sq (G.heat t g) ≤ c * (c * G.l2Sq g)
  change G.l2Sq (G.heat (t + t) g) ≤ c * c * G.l2Sq g at hd
  change 2*c * G.l2Sq (G.heat t g) ≤ c^2 * G.l2Sq g + G.l2Sq (G.heat (t + t) g) at hy
  linarith

end

private lemma dyadic (P : ℝ → Prop) (base : ∀ t, 1 ≤ t → t ≤ 2 → P t)
    (up : ∀ t, 0 < t → P t → P (t + t)) (down : ∀ t, 0 < t → P (t + t) → P t)
    (t : ℝ) (ht : 0 < t) : P t := by
  have large (u : ℝ) (hu : 1 ≤ u) : P u := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt u (by norm_num : (1:ℝ) < 2)
    induction n generalizing u with
    | zero => rw [pow_zero] at hn; linarith
    | succ n ih =>
      by_cases h : u ≤ 2
      · exact base u hu h
      rw [pow_succ] at hn
      simpa only [add_halves] using up (u/2) (by linarith) (ih _ (by linarith) (by linarith))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/t) (by norm_num : (1:ℝ) < 2)
  replace hn := (div_lt_iff₀ ht).mp hn
  induction n generalizing t with
  | zero => rw [pow_zero, one_mul] at hn; exact large t hn.le
  | succ n ih =>
    rw [pow_succ] at hn
    exact down t ht (ih _ (by linarith) (by linarith))

/-- Every compact kernel has a positive L² decay rate on mean-zero functions. -/
theorem exists_spectralGap :
    ∃ lam > 0, G.SpectralGap lam := by
  have hm := G.compact_mass
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have : IsFiniteMeasure G.μ := ⟨isCompact_univ.measure_lt_top⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨1, one_pos, fun t _ g _ _ _ => ?_⟩
    have hu : (univ : Set X) = ∅ := Set.eq_empty_of_forall_notMem fun x => isEmptyElim x
    have he : G.μ = 0 := Measure.measure_univ_eq_zero.mp (by rw [hu, measure_empty])
    simp [he]
  have hμ : 0 < G.μ.real univ := by
    have hne : G.μ univ ≠ 0 := by
      intro h0
      have h := hm 1 one_pos (Classical.arbitrary X)
      rw [Measure.measure_univ_eq_zero.mp h0, integral_zero_measure] at h
      exact zero_ne_one h
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨q, -, hq⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty (G.heat_joint one_pos).continuousOn
  let m := G.p 1 q.1 q.2
  have hm0 : 0 < m := G.pos 1 one_pos _ _
  have hmin : ∀ x y, m ≤ G.p 1 x y := fun x y => hq (mem_univ (x,y))
  obtain ⟨B,hB⟩ := G.p_bound one_pos
  let lam := m * G.μ.real univ / 4
  have hpos : 0 < lam := by unfold lam; positivity
  have base : ∀ t, 1 ≤ t → t ≤ 2 → G.decay lam t := by
    intro t ht ht' g hg h2 hz
    have low := G.p_lower one_pos (show 1 < t+t by linarith) hmin
      (fun x y => (le_abs_self _).trans (hB x y)) hm
    refine (G.heat_contract hm (by linarith : 0 < t) low hg h2 hz).trans ?_
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun x => sq_nonneg (g x))
    refine le_trans ?_ (Real.add_one_le_exp _)
    have he : 4 * lam = m * G.μ.real univ := by unfold lam; ring
    nlinarith
  refine ⟨lam, hpos, fun t ht g hg h2 hz => ?_⟩
  have hi := ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr h2).integrable
    (by norm_num : (1 : ENNReal) ≤ 2)
  exact dyadic (G.decay lam) base (fun _ hu => G.double_decay hm hu)
    (fun _ hu => G.half_decay hm hu) t ht g hi h2 hz

end LiYau.GradientKernel

namespace LiYau.TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X) [CompactSpace X]

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [CompactSpace X] in
omit [OpensMeasurableSpace X] in
/-- The kernel sections are positive, so the local chain rule applies to their logarithms. -/
lemma logp_floc_of_kernel (t : ℝ) (ht : 0 < t) (x : X) : G.Floc univ (G.logp x t) :=
  (G.wc_chain Real.log (fun r => r⁻¹) (Ioi 0) (G.p t x) isOpen_Ioi
    (fun z => G.pos t ht x z) (fun _ hr => Real.hasDerivAt_log (ne_of_gt hr))
    (continuousOn_id.inv₀ fun _ hr => ne_of_gt hr) (G.p_cont ht x) (G.kernel_Floc t ht x)).1

omit [GeodesicSpace X] in
/-- Proposition `compact-abstract` (a) from the short-time kernel inequality. -/
theorem compact_abstract_a_of_short_time {A Λ δ t0 : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hδ : 0 ≤ δ) (ht0 : 0 < t0)
    (hsmall : ∀ t, 0 < t → t ≤ t0 → ∀ x : X,
      ∀ᵐ y ∂G.μ, G.Γ (G.logp x t) y ≤ δ * G.logp' x t y + Λ + A / t) :
    ∃ A', 0 ≤ A' ∧ G.LY A' 0 δ := by
  have hFloc := G.logp_floc_of_kernel
  have hmass := G.toGradientKernel.compact_mass
  obtain ⟨lam, hlam, hgap⟩ := G.toGradientKernel.exists_spectralGap
  exact G.compact_abstract_a_spectral hA hΛ hδ ht0
    (fun t ht hle x => ⟨hFloc t ht x, hsmall t ht hle x⟩) hFloc hmass hlam hgap

end LiYau.TKernel
