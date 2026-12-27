/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Collars
public import LeanPool.MandelbrotLocalConnectivity.LemmaA2

/-!
# A holomorphic family of multipliers at a neutral fixed point is constant

`E t`, `|t| < r₀`, `r₀ > 1`, is a family of injective maps that is holomorphic in `t`; `E t ∘ f ∘
(E t)⁻¹` is holomorphic near `E t x` with derivative `lam t`. If `|lam 0| = 1` or `|lam 1| = 1`,
then `lam 1 = lam 0` (`mult_const`).

Proof. For a fixed number `m` and `z` near `x` the function `t ↦ (E t (f^m z) - E t x) / (E t z -
E t x)` omits `0` and `1`, and tends to `(lam t)^m` as `z → x`. By Schottky's theorem for it and
its inverse, `|lam t|^m` is between bounds that do not depend on `m`. So `|lam t| = 1` for all
`t`;
`lam` is holomorphic by Montel's theorem, so it is constant.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.TnF

/--
Schottky's theorem on the disk of radius `r₀`, between `0` and the points of a smaller disk
-/
lemma schot (hS : Near.Schottky) (K : ℝ) {ρ r₀ : ℝ} (hρ : ρ < r₀) (hr : 0 < r₀) :
    ∃ S : ℝ,
      ∀ g : ℂ → ℂ,
        DifferentiableOn ℂ g (ball 0 r₀) →
          (∀ z ∈ ball (0 : ℂ) r₀, g z ≠ 0 ∧ g z ≠ 1) →
            ∀ t : ℂ, ‖t‖ ≤ ρ → (‖g 0‖ ≤ K → ‖g t‖ ≤ S) ∧ (‖g t‖ ≤ K → ‖g 0‖ ≤ S) :=
  by
  obtain ⟨S, h⟩ := Near.Cyc.along_disk hS K (μ₁ := ρ / r₀) ((div_lt_one hr).2 hρ)
  refine ⟨S, fun g hg h01 t ht => ?_⟩
  have hm : MapsTo (fun z : ℂ => (r₀ : ℂ) * exp (arg t * I) * z) (ball 0 1) (ball 0 r₀) :=
    fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hr.le];
    nlinarith
  have h1 :=
    h (fun z => g ((r₀ : ℂ) * exp (arg t * I) * z)) (hg.comp (by fun_prop) hm) fun z hz =>
      h01 _ (hm hz)
  have h0ρ : 0 ≤ ρ / r₀ := div_nonneg ((norm_nonneg t).trans ht) hr.le
  have h2 : ‖t‖ / r₀ ∈ Icc 0 (ρ / r₀) := ⟨by positivity, by gcongr⟩
  have e : (r₀ : ℂ) * exp (arg t * I) * ((‖t‖ / r₀ : ℝ) : ℂ) = t :=
    by
    have : (r₀ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    rw [show (r₀ : ℂ) * exp (arg t * I) * (‖t‖ / r₀) = ‖t‖ * exp (arg t * I) by field_simp]
    exact norm_mul_exp_arg_mul_I t
  have a1 := h1 0 ⟨le_rfl, h0ρ⟩
  have a2 := h1 _ h2
  simp only [e] at a2
  simp only [ofReal_zero, mul_zero] at a1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := a1 h _ h2; rwa [e] at this
  · have := a2 h 0 ⟨le_rfl, h0ρ⟩; simpa using this

/--
a family of injective maps, holomorphic in `t`, that conjugates `f` near `x` to holomorphic maps
with derivatives `lam t`
-/
structure Fam (E : ℂ → ℂ → ℂ) (f : ℂ → ℂ) (x : ℂ) (r₀ : ℝ) (lam : ℂ → ℂ) : Prop where
  one_lt : 1 < r₀
  hol : ∀ z, DifferentiableOn ℂ (fun t => E t z) (ball 0 r₀)
  inj : ∀ t ∈ ball (0 : ℂ) r₀, Function.Injective (E t)
  cont : ∀ t ∈ ball (0 : ℂ) r₀, Continuous (E t)
  fcont : ContinuousAt f x
  fix : f x = x
  ne : ∀ᶠ z in 𝓝[≠] x, f z ≠ x
  conj :
    ∀ t ∈ ball (0 : ℂ) r₀,
      ∃ g : ℂ → ℂ, HasDerivAt g (lam t) (E t x) ∧ ∀ᶠ z in 𝓝 x, g (E t z) = E t (f z)
  ne0 : ∀ t ∈ ball (0 : ℂ) r₀, lam t ≠ 0

namespace Fam
variable {E : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {x : ℂ} {r₀ : ℝ} {lam : ℂ → ℂ} (Q : Fam E f x r₀ lam)
include Q

lemma tend : Tendsto f (𝓝[≠] x) (𝓝[≠] x) :=
  tendsto_nhdsWithin_iff.2 ⟨by
    have := Q.fcont.tendsto
    rw [Q.fix] at this
    exact this.mono_left nhdsWithin_le_nhds, Q.ne⟩

lemma tendE {t : ℂ} (ht : t ∈ ball (0 : ℂ) r₀) : Tendsto (E t) (𝓝[≠] x) (𝓝[≠] (E t x)) :=
  tendsto_nhdsWithin_iff.2
    ⟨((Q.cont t ht).tendsto x).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using fun h => hz (Q.inj t ht h)⟩

/-- the quotient for the iterate `m` -/
lemma quot (m : ℕ) {t : ℂ} (ht : t ∈ ball (0 : ℂ) r₀) :
    Tendsto (fun z => (E t (f^[m] z) - E t x) / (E t z - E t x)) (𝓝[≠] x) (𝓝 (lam t ^ m)) :=
  by
  obtain ⟨g, hg, hgE⟩ := Q.conj t ht
  have hgx : g (E t x) = E t x := by rw [hgE.self_of_nhds, Q.fix]
  have h1 : Tendsto (fun z => (E t (f z) - E t x) / (E t z - E t x)) (𝓝[≠] x) (𝓝 (lam t)) :=
    by
    have h2 := (hasDerivAt_iff_tendsto_slope.1 hg).comp (Q.tendE ht)
    refine h2.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hgE] with z hz
    rw [Function.comp_apply, slope_def_field, hz, hgx]
  have hit : ∀ m : ℕ, Tendsto f^[m] (𝓝[≠] x) (𝓝[≠] x) := fun m => by
    induction m with
    | zero => exact tendsto_id
    | succ m ih => rw [Function.iterate_succ']; exact Q.tend.comp ih
  induction m with
  | zero =>
    refine Tendsto.congr' ?_ (by rw [pow_zero]; exact tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Function.iterate_zero, id, div_self (sub_ne_zero.2 fun h => hz (Q.inj t ht h))]
  | succ m ih =>
    rw [pow_succ']
    refine ((h1.comp (hit m)).mul ih).congr' ?_
    filter_upwards [(hit m).eventually self_mem_nhdsWithin] with z hz
    have h3 : E t (f^[m] z) - E t x ≠ 0 := sub_ne_zero.2 fun h => hz (Q.inj t ht h)
    rw [Function.comp_apply, Function.iterate_succ_apply', div_mul_div_comm,
      mul_comm (E t (f (f^[m] z)) - E t x), mul_div_mul_left _ _ h3]

/-- the quotient as a function of `t` -/
lemma hol_quot (m : ℕ) {z : ℂ} (hz : z ≠ x) (hm : f^[m] z ≠ x) (hmz : f^[m] z ≠ z) :
    (DifferentiableOn ℂ (fun t => (E t (f^[m] z) - E t x) / (E t z - E t x)) (ball 0 r₀) ∧
        ∀ t ∈ ball (0 : ℂ) r₀,
          (E t (f^[m] z) - E t x) / (E t z - E t x) ≠ 0 ∧
            (E t (f^[m] z) - E t x) / (E t z - E t x) ≠ 1) ∧
      DifferentiableOn ℂ (fun t => ((E t (f^[m] z) - E t x) / (E t z - E t x))⁻¹)
          (ball 0 r₀) ∧
        ∀ t ∈ ball (0 : ℂ) r₀,
          ((E t (f^[m] z) - E t x) / (E t z - E t x))⁻¹ ≠ 0 ∧
            ((E t (f^[m] z) - E t x) / (E t z - E t x))⁻¹ ≠ 1 :=
  by
  have h1 : ∀ t ∈ ball (0 : ℂ) r₀, E t z - E t x ≠ 0 := fun t ht =>
    sub_ne_zero.2 fun h => hz (Q.inj t ht h)
  have h2 : ∀ t ∈ ball (0 : ℂ) r₀, E t (f^[m] z) - E t x ≠ 0 := fun t ht =>
    sub_ne_zero.2 fun h => hm (Q.inj t ht h)
  have h3 :
    ∀ t ∈ ball (0 : ℂ) r₀,
      (E t (f^[m] z) - E t x) / (E t z - E t x) ≠ 0 ∧
        (E t (f^[m] z) - E t x) / (E t z - E t x) ≠ 1 :=
    fun t ht =>
    ⟨div_ne_zero (h2 t ht) (h1 t ht), fun h =>
      hmz (Q.inj t ht (sub_left_injective ((div_eq_one_iff_eq (h1 t ht)).1 h)))⟩
  have h4 :
    DifferentiableOn ℂ (fun t => (E t (f^[m] z) - E t x) / (E t z - E t x)) (ball 0 r₀) :=
    ((Q.hol _).sub (Q.hol _)).div ((Q.hol _).sub (Q.hol _)) h1
  exact
    ⟨⟨h4, h3⟩, h4.inv fun t ht => (h3 t ht).1, fun t ht =>
      ⟨inv_ne_zero (h3 t ht).1, fun h => (h3 t ht).2 (inv_eq_one.1 h)⟩⟩

lemma iter_ne (m : ℕ) : ∀ᶠ z in 𝓝[≠] x, z ≠ x ∧ f^[m] z ≠ x :=
  by
  have hit : Tendsto f^[m] (𝓝[≠] x) (𝓝[≠] x) := by
    induction m with
    | zero => exact tendsto_id
    | succ m ih => rw [Function.iterate_succ']; exact Q.tend.comp ih
  filter_upwards [self_mem_nhdsWithin, hit.eventually self_mem_nhdsWithin] with z h1
    h2 using ⟨h1, h2⟩

/-- a bound that does not depend on `m` -/
lemma bound (hS : Near.Schottky) {ρ : ℝ} (hρ : ρ < r₀) : ∃ S : ℝ, ∀ t : ℂ, ‖t‖ ≤ ρ → ∀ m : ℕ,
    (‖lam 0‖ = 1 → ‖lam t‖ ^ m ≤ S ∧ (‖lam t‖ ^ m)⁻¹ ≤ S) ∧ (‖lam t‖ = 1 → ‖lam 0‖ ^ m ≤ S ∧ (‖lam
    0‖ ^ m)⁻¹ ≤ S) := by
  have hr : 0 < r₀ := one_pos.trans Q.one_lt
  obtain ⟨S, hS'⟩ := schot hS 2 hρ hr
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self hr
  -- transport of a bound from `a` to `b`
  have key : ∀ a ∈ ball (0 : ℂ) r₀, ∀ b ∈ ball (0 : ℂ) r₀, (∀ g : ℂ → ℂ, DifferentiableOn ℂ g
      (ball 0 r₀) → (∀ z ∈ ball (0 : ℂ) r₀, g z ≠ 0 ∧ g z ≠ 1) → ‖g a‖ ≤ 2 → ‖g b‖ ≤ S) → ∀ m : ℕ,
      ‖lam a‖ = 1 →
      ‖lam b‖ ^ m ≤ max S 1 ∧ (‖lam b‖ ^ m)⁻¹ ≤ max S 1 := fun a ha b hb H m h1 => by
    have q1 := Q.quot m ha; have q2 := Q.quot m hb
    have hna : ‖lam a ^ m‖ = 1 := by rw [norm_pow, h1, one_pow]
    have q3 := q1.inv₀ (pow_ne_zero m (Q.ne0 a ha)); have q4 := q2.inv₀ (pow_ne_zero m (Q.ne0 b hb))
    have e1 := q1.norm.eventually (gt_mem_nhds (show ‖lam a ^ m‖ < 2 by rw [hna]; norm_num))
    have e2 := q3.norm.eventually (gt_mem_nhds (show ‖(lam a ^ m)⁻¹‖ < 2 by
      rw [norm_inv, hna]; norm_num))
    constructor
    · rw [← norm_pow]
      refine le_of_tendsto q2.norm ?_
      filter_upwards [e1, Q.iter_ne m] with z h2 h3
      by_cases hmz : f^[m] z = z
      · rw [hmz, div_self (sub_ne_zero.2 fun h => h3.1 (Q.inj b hb h)), norm_one]; exact
          le_max_right _ _
      · obtain ⟨⟨a1, a2⟩, -, -⟩ := Q.hol_quot m h3.1 h3.2 hmz
        exact (H _ a1 a2 h2.le).trans (le_max_left _ _)
    · rw [← norm_pow, ← norm_inv]
      refine le_of_tendsto q4.norm ?_
      filter_upwards [e2, Q.iter_ne m] with z h2 h3
      by_cases hmz : f^[m] z = z
      · rw [hmz, div_self (sub_ne_zero.2 fun h => h3.1 (Q.inj b hb h)), inv_one, norm_one]; exact
          le_max_right _ _
      · obtain ⟨-, a1, a2⟩ := Q.hol_quot m h3.1 h3.2 hmz
        exact (H _ a1 a2 h2.le).trans (le_max_left _ _)
  refine ⟨max S 1, fun t ht m => ?_⟩
  have ht' : t ∈ ball (0 : ℂ) r₀ := mem_ball_zero_iff.2 (ht.trans_lt hρ)
  exact ⟨key 0 h0 t ht' (fun g g1 g2 => (hS' g g1 g2 t ht).1) m, key t ht' 0 h0 (fun g g1 g2 =>
      (hS' g g1 g2 t ht).2) m⟩

omit Q in
lemma eq_one_of_bound {a S : ℝ} (ha : 0 < a) (h : ∀ m : ℕ, a ^ m ≤ S ∧ (a ^ m)⁻¹ ≤ S) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt S ((one_lt_inv₀ ha).2 h1)
    have := (h m).2; rw [← inv_pow] at this; linarith
  · exact h1
  · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt S h1
    linarith [(h m).1]

/-- **The multiplier of a neutral fixed point is constant in the family.** -/
theorem mult_const (hS : Near.Schottky) (h : ‖lam 0‖ = 1 ∨ ‖lam 1‖ = 1) : lam 1 = lam 0 := by
  have hr : 0 < r₀ := one_pos.trans Q.one_lt
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self hr
  obtain ⟨ρ, hρ1, hρ⟩ := exists_between Q.one_lt
  obtain ⟨S, hb⟩ := Q.bound hS hρ
  have h1 : ‖(1 : ℂ)‖ ≤ ρ := by rw [norm_one]; exact hρ1.le
  have h0 : ‖lam 0‖ = 1 := by
    rcases h with h | h
    · exact h
    · exact eq_one_of_bound (norm_pos_iff.2 (Q.ne0 0 h00)) fun m => (hb 1 h1 m).2 h
  have hin : ∀ t ∈ ball (0 : ℂ) ρ, t ∈ ball (0 : ℂ) r₀ := fun t ht => ball_subset_ball hρ.le ht
  have hn : ∀ t ∈ ball (0 : ℂ) ρ, ‖lam t‖ = 1 := fun t ht => eq_one_of_bound (norm_pos_iff.2
      (Q.ne0 t (hin t ht))) fun m => (hb t (mem_ball_zero_iff.1 ht).le m).1 h0
  -- `lam` is holomorphic
  obtain ⟨S', hS'⟩ := schot hS 2 hρ hr
  let 𝒰 : Ultrafilter ℂ := Ultrafilter.of (𝓝[≠] x)
  have h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[≠] x := Ultrafilter.of_le _
  let G : ℂ → ℂ → ℂ := fun z t => (E t (f z) - E t x) / (E t z - E t x)
  have hq : ∀ t ∈ ball (0 : ℂ) r₀, Tendsto (fun z => G z t) (𝓝[≠] x) (𝓝 (lam t)) :=
      fun t ht => by simpa using Q.quot 1 ht
  have hbd : ∀ᶠ z in (𝒰 : Filter ℂ), DifferentiableOn ℂ (G z) (ball 0 ρ) ∧ ∀ t ∈ ball (0 : ℂ) ρ,
      ‖G z t‖ ≤ max S' 1 := by
    refine h𝒰 ?_
    filter_upwards [(hq 0 h00).norm.eventually (gt_mem_nhds (show ‖lam 0‖ < 2
        by rw [h0]; norm_num)), Q.iter_ne 1] with z h2 h3
    rw [Function.iterate_one] at h3
    refine ⟨(((Q.hol _).sub (Q.hol _)).div ((Q.hol _).sub (Q.hol _)) fun t ht => sub_ne_zero.2 fun
        h => h3.1 (Q.inj t ht h)).mono (ball_subset_ball hρ.le), fun t ht => ?_⟩
    by_cases hmz : f z = z
    · simp only [G]; rw [hmz, div_self (sub_ne_zero.2 fun h => h3.1 (Q.inj t (hin t ht) h)),
        norm_one]; exact le_max_right _ _
    · obtain ⟨⟨a1, a2⟩, -, -⟩ := Q.hol_quot 1 h3.1 (by simpa using h3.2) (by simpa using hmz)
      exact ((hS' _ a1 a2 t (mem_ball_zero_iff.1 ht).le).1 h2.le).trans (le_max_left _ _)
  obtain ⟨g, hg, hgl⟩ := Ident.montel (𝒰 := 𝒰) (U := ball (0 : ℂ) ρ) isOpen_ball (F := G)
      fun t ht => by
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball t ht
    exact ⟨r, hr, max S' 1, hbd.mono fun z hz => ⟨hz.1.mono hrs, fun w hw => hz.2 w (hrs hw)⟩⟩
  have hgl' : ∀ t ∈ ball (0 : ℂ) ρ, g t = lam t := fun t ht => tendsto_nhds_unique (hgl.tendsto_at
      ht) ((hq t (hin t ht)).mono_left h𝒰)
  have hρ0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (one_pos.trans hρ1)
  have h1ρ : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, norm_one]; exact hρ1
  have h5 := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) ρ).isPreconnected
      isOpen_ball hg hρ0 (fun t ht => by
    change ‖g t‖ ≤ ‖g 0‖; rw [hgl' t ht, hgl' 0 hρ0, hn t ht, h0]) h1ρ
  rw [Function.const_apply, hgl' 1 h1ρ, hgl' 0 hρ0] at h5
  exact h5

end Fam

end MLC.TnF
