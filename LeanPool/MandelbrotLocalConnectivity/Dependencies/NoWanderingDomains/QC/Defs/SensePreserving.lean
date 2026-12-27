/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.Defs.Analytic
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Hyperbolic.PathWinding.LogLiftHomotopy

/-!
# Topologically sense-preserving homeomorphisms

The geometric definition of a quasiconformal map should be purely topological and
metric: a homeomorphism plus a bound on the modulus distortion, with **no** a priori
differentiability. Orientation must still be imposed — otherwise anti-conformal maps
such as `z ↦ conj z` (which preserve every modulus) would qualify — but it must be a
*topological* condition, so that the a.e. differentiability and positivity of the
Jacobian are genuine *conclusions* of the geometric ⇒ analytic theorem rather than
hypotheses.

`SensePreserving f` is that topological orientation condition: a homeomorphism whose
small image circles wind `+1` about their image centre. The winding `+1` is expressed
without any winding-number machinery in the *definition* itself — the closed,
non-vanishing loop `θ ↦ f (z₀ + r e^{iθ}) - f z₀` admits a continuous logarithm `L`
(it always does, `exp` being a covering map of `ℂ∖{0}`), and the substantive condition
is that the total increment of `L` over `[0, 2π]` equals `2π i`. The orientation-
reversing map `z ↦ conj z` gives increment `-2π i`, so it is excluded.

The winding condition is imposed for **almost every** centre `z₀`. For a homeomorphism
the local degree is globally constant (it is a locally constant `ℤ`-valued function on
the connected plane), so this is equivalent to the everywhere condition, while matching
the a.e. form of the analytic orientation `OrientationPreservingHomeo` and keeping the
translation bridges to it free of a separate degree-constancy argument.

## Main definitions and results

* `SensePreserving f` — `f` is a homeomorphism with image winding `+1` about a.e. centre;
* `windingOne_iff_det_pos` — the local-degree core: at a point of differentiability with
  invertible derivative, image circles wind `+1` iff the Jacobian determinant is positive;
* `SensePreserving.of_orientationPreservingHomeo` — the analytic orientation
  (`IsHomeomorph` with a.e. positive Jacobian) implies the topological one (forward bridge);
* `SensePreserving.ae_det_pos` — a sense-preserving map that is a.e. differentiable with
  invertible derivative has a.e. positive Jacobian (backward bridge).

The two bridges let the analytic track keep the Jacobian condition
`OrientationPreservingHomeo` while the geometric track uses the topological
`SensePreserving`, with the equivalence theorem translating between them. Both reduce to
`windingOne_iff_det_pos`, built on the project's winding-number library
(`NoWanderingDomains/Hyperbolic/PathWinding/`).
-/

@[expose] public section

open Complex MeasureTheory
open scoped Topology Real

namespace NoWanderingDomains

/-- A planar homeomorphism `f : ℂ → ℂ` is **topologically sense-preserving** when, around
almost every point `z₀`, the small image circles wind `+1` about their image centre `f z₀`.
The winding `+1` is encoded without differentiability: the closed non-vanishing loop
`θ ↦ f (z₀ + r e^{iθ}) - f z₀` admits a continuous logarithm `L` (`exp` is a covering map
of `ℂ∖{0}`) whose total increment `L (2π) - L 0` over a turn equals `2π i`. The
orientation-reversing map `z ↦ conj z` gives increment `-2π i`, so it is excluded. -/
def SensePreserving (f : ℂ → ℂ) : Prop :=
  IsHomeomorph f ∧ ∀ᵐ z₀ : ℂ, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
    ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ θ : ℝ, Complex.exp (L θ)
        = f (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - f z₀) ∧
      L (2 * Real.pi) - L 0 = 2 * (Real.pi : ℂ) * Complex.I

/-- A sense-preserving map is in particular a homeomorphism. -/
theorem SensePreserving.isHomeomorph {f : ℂ → ℂ} (hf : SensePreserving f) :
    IsHomeomorph f := hf.1

/-- Every round image circle of a sense-preserving map has logarithmic increment `2πi`. -/
theorem SensePreserving.round_circle_log_increment {f : ℂ → ℂ} (hf : SensePreserving f) :
    ∀ (w₀ : ℂ) (R : ℝ), 0 < R → ∀ (Lc : ℝ → ℂ), Continuous Lc →
      (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Complex.exp (Lc θ) = f (w₀ + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - f w₀) →
      Lc (2 * Real.pi) - Lc 0 = 2 * (Real.pi : ℂ) * Complex.I := by
  have hfc : Continuous f := hf.1.continuous
  have hfinj : Function.Injective f := hf.1.injective
  -- pick a good center c and radius ρ₀ from hf.2
  obtain ⟨c, hc⟩ := hf.2.exists
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 : ℝ) < r := by
    rw [eventually_nhdsWithin_iff]; filter_upwards with r hr using hr
  obtain ⟨ρ₀, hρ₀_pos, Lρ, hLρc, hLρe, hLρincr⟩ := (hpos.and hc).exists
  intro w₀ R hR Lc hLcc hLce
  -- circle loop family parameterized by (center, radius)
  -- helper: exp(iθ) nonzero norm 1
  have hexp_ne : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := fun θ => Complex.exp_ne_zero _
  -- generic round circle loop nonvanishing for positive radius:
  have hcircle_ne : ∀ (a : ℂ) (ρ : ℝ), 0 < ρ → ∀ θ : ℝ,
      f (a + (ρ : ℂ) * Complex.exp ((θ : ℂ)*Complex.I)) - f a ≠ 0 := by
    intro a ρ hρ θ h
    have heq : f (a + (ρ : ℂ) * Complex.exp ((θ : ℂ)*Complex.I)) = f a := by
      rw [sub_eq_zero] at h; exact h
    have := hfinj heq
    have hz : (ρ : ℂ) * Complex.exp ((θ : ℂ)*Complex.I) = 0 := left_eq_add.mp this.symm
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact (ne_of_gt hρ) (by exact_mod_cast h1)
    · exact hexp_ne θ h2
  -- closedness of round circle loop in θ
  have hcircle_closed : ∀ (a : ℂ) (ρ : ℝ),
      f (a + (ρ : ℂ) * Complex.exp (((0 : ℝ):ℂ)*Complex.I)) - f a
      = f (a + (ρ : ℂ) * Complex.exp (((2*Real.pi : ℝ):ℂ)*Complex.I)) - f a := by
    intro a ρ
    with_reducible congr 3
    rw [show (((2 * Real.pi : ℝ) : ℂ)) * Complex.I
          = (((0 : ℝ):ℂ)) * Complex.I + ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- the homotopy U_A: center (1-s)c + s w₀, radius (1-s)ρ₀ + s R
  set cen : ℝ → ℂ := fun s => (1 - (s : ℂ)) * c + (s : ℂ) * w₀ with hcen
  set rad : ℝ → ℝ := fun s => (1 - s) * ρ₀ + s * R with hrad
  have hrad_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < rad s := by
    intro s hs; obtain ⟨h0, h1⟩ := hs
    rcases lt_or_eq_of_le h1 with hlt | heq
    · have : 0 < (1 - s) * ρ₀ := mul_pos (by linarith) hρ₀_pos
      simp only [hrad]; nlinarith [mul_nonneg h0 hR.le]
    · subst heq; simp only [hrad]; simpa using hR
  set U : ℝ → ℝ → ℂ :=
    fun s θ => f (cen s + ((rad s : ℝ):ℂ) * Complex.exp ((θ : ℂ)*Complex.I)) - f (cen s) with hU
  have hUc : ContinuousOn (Function.uncurry U)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    apply Continuous.continuousOn
    simp only [hU]
    refine Continuous.fun_sub ?_ ?_
    · refine hfc.comp ?_
      refine Continuous.fun_add ?_ ?_
      · refine Continuous.fun_add ?_ ?_
        · exact (continuous_const.fun_sub
            (Complex.continuous_ofReal.comp continuous_fst)).fun_mul continuous_const
        · exact (Complex.continuous_ofReal.comp continuous_fst).fun_mul continuous_const
      · refine Continuous.fun_mul ?_ (Complex.continuous_exp.comp ?_)
        · refine Complex.continuous_ofReal.comp ?_
          simp only [hrad]
          exact ((continuous_const.fun_sub continuous_fst).fun_mul continuous_const).fun_add
            (continuous_fst.fun_mul continuous_const)
        · exact (Complex.continuous_ofReal.comp continuous_snd).fun_mul continuous_const
    · refine hfc.comp ?_
      refine Continuous.fun_add ?_ ?_
      · exact (continuous_const.fun_sub
          (Complex.continuous_ofReal.comp continuous_fst)).fun_mul continuous_const
      · exact (Complex.continuous_ofReal.comp continuous_fst).fun_mul continuous_const
  have hUne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), U s θ ≠ 0 := by
    intro s hs θ _; exact hcircle_ne (cen s) (rad s) (hrad_pos s hs) θ
  have hUclosed : ∀ s ∈ Set.Icc (0 : ℝ) 1, U s 0 = U s (2 * Real.pi) := by
    intro s _; exact hcircle_closed (cen s) (rad s)
  -- U 0 = (c, ρ₀) circle; U 1 = (w₀, R) circle
  have hU0 : ∀ θ, U 0 θ = f (c + (ρ₀ : ℂ) * Complex.exp ((θ : ℂ)*Complex.I)) - f c := by
    intro θ; simp only [hU, hcen, hrad]; norm_num
  have hU1 : ∀ θ, U 1 θ = f (w₀ + (R : ℂ) * Complex.exp ((θ : ℂ)*Complex.I)) - f w₀ := by
    intro θ; simp only [hU, hcen, hrad]; norm_num
  -- apply HI with L0 := Lρ, L1 := Lc
  have hmain := log_increment_eq_of_homotopy (by norm_num) (by positivity)
    U hUc hUne hUclosed Lρ Lc hLρc hLcc
    (fun θ _ => by rw [hU0 θ]; exact hLρe θ)
    (fun θ hθ => by rw [hU1 θ]; exact hLce θ hθ)
  rw [hmain] at hLρincr
  exact hLρincr

private lemma transfer_log_lift {f : ℂ → ℂ} {z p q : ℂ} {c δ : ℝ}
    {A : ℂ →L[ℝ] ℂ} (hfc : Continuous f) (hc : 0 < c)
    (hArep : ∀ w : ℂ, A w = p * w + q * (starRingEnd ℂ) w)
    (hAlb : ∀ w : ℂ, c * ‖w‖ ≤ ‖A w‖)
    (hob : ∀ h : ℂ, ‖h‖ < δ → ‖f (z + h) - f z - A h‖ ≤ (c / 2) * ‖h‖) :
    ∀ (r : ℝ), 0 < r → r < δ →
        ∀ (V : ℂ) (Lℓ : ℝ → ℂ), Continuous Lℓ →
          (∀ θ : ℝ, Complex.exp (Lℓ θ)
            = (r : ℂ) * (p * Complex.exp ((θ : ℂ) * Complex.I)
              + q * Complex.exp (-((θ : ℂ) * Complex.I)))) →
          Lℓ (2 * Real.pi) - Lℓ 0 = V →
        ∃ Lstar : ℝ → ℂ, Continuous Lstar ∧
          (∀ θ : ℝ, Complex.exp (Lstar θ)
            = f (z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - f z) ∧
          Lstar (2 * Real.pi) - Lstar 0 = V := by
  intro r hr hrδ V Lℓ hLℓc hLℓe hLℓincr
  set γ : ℝ → ℂ := fun θ => f (z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - f z with hγ
  set ℓ : ℝ → ℂ := fun θ => (r : ℂ) * (p * Complex.exp ((θ : ℂ) * Complex.I)
      + q * Complex.exp (-((θ : ℂ) * Complex.I))) with hℓ
  have hnorm_eiθ : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
    intro θ; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hconj : ∀ θ : ℝ, (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I))
      = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    intro θ; rw [← Complex.exp_conj]; congr 1
    simp [Complex.conj_ofReal, Complex.conj_I]
  have hAℓ : ∀ θ : ℝ, A ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = ℓ θ := by
    intro θ
    rw [hArep, map_mul, hconj, Complex.conj_ofReal]
    simp only [hℓ]; ring
  have hr_eiθ_norm : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    intro θ
    rw [norm_mul, hnorm_eiθ, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hdiff : ∀ θ : ℝ, ‖γ θ - ℓ θ‖ ≤ (c / 2) * r := by
    intro θ
    have heq : γ θ - ℓ θ = f (z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - f z
        - A ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [hAℓ θ]
    rw [heq]
    have hb := hob ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      (by rw [hr_eiθ_norm]; exact hrδ)
    rw [hr_eiθ_norm] at hb
    exact hb
  have hℓlb : ∀ θ : ℝ, r * c ≤ ‖ℓ θ‖ := by
    intro θ
    rw [← hAℓ θ]
    have hlb := hAlb ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    rw [hr_eiθ_norm] at hlb
    linarith [hlb]
  have hℓne : ∀ θ : ℝ, ℓ θ ≠ 0 := by
    intro θ
    rw [← norm_pos_iff]
    have := hℓlb θ; nlinarith [hr, hc]
  have hclose : ∀ θ : ℝ, ‖γ θ - ℓ θ‖ < ‖ℓ θ‖ := by
    intro θ
    have h1 := hdiff θ
    have h2 := hℓlb θ
    nlinarith [hr, hc, norm_nonneg (γ θ - ℓ θ)]
  have hγc : Continuous γ := by
    simp only [hγ]
    refine Continuous.fun_sub ?_ continuous_const
    refine hfc.comp ?_
    refine continuous_const.fun_add ?_
    exact continuous_const.fun_mul (Complex.continuous_exp.comp (by fun_prop))
  have hℓc : Continuous ℓ := by
    simp only [hℓ]
    refine continuous_const.fun_mul (Continuous.fun_add ?_ ?_)
    · exact continuous_const.fun_mul (Complex.continuous_exp.comp (by fun_prop))
    · exact continuous_const.fun_mul (Complex.continuous_exp.comp (by fun_prop))
  -- both loops are 2π-periodic (their values at 0 and 2π agree)
  have hexp_loop : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (((2 * Real.pi : ℝ) : ℂ)) * Complex.I
          = ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I 1
  have hγper : γ 0 = γ (2 * Real.pi) := by
    simp only [hγ]
    with_reducible congr 2
    rw [show ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) by push_cast; ring,
        show ((0 : ℝ) : ℂ) = 0 by push_cast; ring]
    rw [show ((2 * Real.pi : ℂ)) * Complex.I
          = (0 : ℂ) * Complex.I + ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hℓper : ℓ 0 = ℓ (2 * Real.pi) := by
    simp only [hℓ]
    with_reducible congr 2
    · rw [show ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) by push_cast; ring,
          show ((0 : ℝ) : ℂ) = 0 by push_cast; ring]
      rw [show ((2 * Real.pi : ℂ)) * Complex.I
            = (0 : ℂ) * Complex.I + ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
            push_cast; ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [show -(((2 * Real.pi : ℝ) : ℂ) * Complex.I)
            = -(((0 : ℝ) : ℂ) * Complex.I)
              + ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- ratio ρ = γ / ℓ is in the slit plane, giving a global continuous log
  set ρ : ℝ → ℂ := fun θ => γ θ / ℓ θ with hρ
  have hρslit : ∀ θ : ℝ, ρ θ ∈ Complex.slitPlane := by
    intro θ
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hsub : ρ θ - 1 = (γ θ - ℓ θ) / ℓ θ := by
      simp only [hρ]; rw [div_sub_one (hℓne θ)]
    have hnormlt : ‖ρ θ - 1‖ < 1 := by
      rw [hsub, norm_div, div_lt_one (by rw [norm_pos_iff]; exact hℓne θ)]
      exact hclose θ
    have hbnd := Complex.abs_re_le_norm (ρ θ - 1)
    have hlt := lt_of_le_of_lt hbnd hnormlt
    have h2 := (abs_lt.mp hlt).1
    have hre : (ρ θ - 1).re = (ρ θ).re - 1 := by simp [Complex.sub_re]
    rw [hre] at h2; linarith
  have hρne : ∀ θ : ℝ, ρ θ ≠ 0 := fun θ => Complex.slitPlane_ne_zero (hρslit θ)
  have hρc : Continuous ρ := by simp only [hρ]; exact hγc.div₀ hℓc (fun θ => hℓne θ)
  refine ⟨fun θ => Lℓ θ + Complex.log (ρ θ), hLℓc.add (hρc.clog hρslit), ?_, ?_⟩
  · intro θ
    rw [Complex.exp_add, hLℓe θ, Complex.exp_log (hρne θ)]
    have hℓval : (r : ℂ) * (p * Complex.exp ((θ : ℂ) * Complex.I)
        + q * Complex.exp (-((θ : ℂ) * Complex.I))) = ℓ θ := rfl
    rw [hℓval]
    simp only [hρ]
    rw [mul_div_cancel₀ _ (hℓne θ)]
  · have hρper : ρ (2 * Real.pi) = ρ 0 := by simp only [hρ]; rw [← hγper, ← hℓper]
    simp only
    rw [hρper]
    have : Lℓ (2 * Real.pi) + Complex.log (ρ 0) - (Lℓ 0 + Complex.log (ρ 0))
        = Lℓ (2 * Real.pi) - Lℓ 0 := by ring
    rw [this, hLℓincr]

private lemma linear_log_lift_positive {p q : ℂ} :
    ∀ (r : ℝ), 0 < r → ‖q‖ < ‖p‖ →
        ∃ Lℓ : ℝ → ℂ, Continuous Lℓ ∧
          (∀ θ : ℝ, Complex.exp (Lℓ θ) = (r : ℂ) * (p * Complex.exp ((θ : ℂ) * Complex.I)
            + q * Complex.exp (-((θ : ℂ) * Complex.I)))) ∧
          Lℓ (2 * Real.pi) - Lℓ 0 = 2 * (Real.pi : ℂ) * Complex.I := by
  intro r hr hpq
  have hp_ne : p ≠ 0 := by
    intro h; rw [h] at hpq; simp only [norm_zero] at hpq
    exact absurd hpq (not_lt.mpr (norm_nonneg q))
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  set wθ : ℝ → ℂ := fun θ => 1 + (q / p) * Complex.exp (-(2 * (θ : ℂ) * Complex.I)) with hwθ
  have hnorm : ∀ θ : ℝ, ‖(q / p) * Complex.exp (-(2 * (θ : ℂ) * Complex.I))‖ < 1 := by
    intro θ
    rw [norm_mul]
    have he : ‖Complex.exp (-(2 * (θ : ℂ) * Complex.I))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.neg_re, Complex.mul_re, Complex.mul_im]
    rw [he, mul_one, norm_div, div_lt_one (by positivity)]
    exact hpq
  have hw_re : ∀ θ : ℝ, 0 < (wθ θ).re := by
    intro θ
    have h1 : (wθ θ).re = 1 + ((q / p) * Complex.exp (-(2 * (θ : ℂ) * Complex.I))).re := by
      simp [hwθ, Complex.add_re]
    rw [h1]
    have hbnd := Complex.abs_re_le_norm ((q / p) * Complex.exp (-(2 * (θ : ℂ) * Complex.I)))
    have hlt := lt_of_le_of_lt hbnd (hnorm θ)
    have h2 := (abs_lt.mp hlt).1
    linarith
  have hw_slit : ∀ θ : ℝ, wθ θ ∈ Complex.slitPlane := fun θ =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (hw_re θ))
  have hw_ne : ∀ θ : ℝ, wθ θ ≠ 0 := by
    intro θ h
    have hh := hw_re θ; rw [h] at hh; simp at hh
  have hwcont : Continuous wθ := by
    refine continuous_const.fun_add (Continuous.fun_mul continuous_const ?_)
    exact Complex.continuous_exp.comp (by fun_prop)
  refine ⟨fun θ => Complex.log ((r : ℂ) * p) + (θ : ℂ) * Complex.I + Complex.log (wθ θ),
    ?_, ?_, ?_⟩
  · refine Continuous.fun_add (Continuous.fun_add continuous_const ?_) (hwcont.clog hw_slit)
    exact Complex.continuous_ofReal.mul continuous_const
  · intro θ
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (mul_ne_zero hr_ne hp_ne),
        Complex.exp_log (hw_ne θ)]
    have key : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(2 * (θ : ℂ) * Complex.I))
        = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; ring_nf
    rw [hwθ]
    have expand : (r : ℂ) * p * Complex.exp ((θ : ℂ) * Complex.I) *
        (1 + q / p * Complex.exp (-(2 * (θ : ℂ) * Complex.I)))
        = (r : ℂ) * p * Complex.exp ((θ : ℂ) * Complex.I)
          + (r : ℂ) * (q / p * p)
            * (Complex.exp ((θ : ℂ) * Complex.I)
              * Complex.exp (-(2 * (θ : ℂ) * Complex.I))) := by
      ring
    rw [expand, key, div_mul_cancel₀ q hp_ne]
    ring
  · have hcancel : wθ (2 * Real.pi) = wθ 0 := by
      simp only [hwθ]
      have h1 : Complex.exp (-(2 * ((2 * Real.pi : ℝ) : ℂ) * Complex.I))
          = Complex.exp (-(2 * ((0 : ℝ) : ℂ) * Complex.I)) := by
        rw [show (-(2 * ((2 * Real.pi : ℝ) : ℂ) * Complex.I))
              = (-(2 * ((0 : ℝ) : ℂ) * Complex.I))
                + ((-2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [h1]
    simp only
    rw [hcancel]; push_cast; ring

private lemma linear_log_lift_negative {p q : ℂ} :
    ∀ (r : ℝ), 0 < r → ‖p‖ < ‖q‖ →
        ∃ Lℓ : ℝ → ℂ, Continuous Lℓ ∧
          (∀ θ : ℝ, Complex.exp (Lℓ θ) = (r : ℂ) * (p * Complex.exp ((θ : ℂ) * Complex.I)
            + q * Complex.exp (-((θ : ℂ) * Complex.I)))) ∧
          Lℓ (2 * Real.pi) - Lℓ 0 = -(2 * (Real.pi : ℂ) * Complex.I) := by
  intro r hr hpq
  have hq_ne : q ≠ 0 := by
    intro h; rw [h] at hpq; simp only [norm_zero] at hpq
    exact absurd hpq (not_lt.mpr (norm_nonneg p))
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  set wθ : ℝ → ℂ := fun θ => 1 + (p / q) * Complex.exp ((2 * (θ : ℂ) * Complex.I)) with hwθ
  have hnorm : ∀ θ : ℝ, ‖(p / q) * Complex.exp ((2 * (θ : ℂ) * Complex.I))‖ < 1 := by
    intro θ
    rw [norm_mul]
    have he : ‖Complex.exp ((2 * (θ : ℂ) * Complex.I))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    rw [he, mul_one, norm_div, div_lt_one (by positivity)]
    exact hpq
  have hw_re : ∀ θ : ℝ, 0 < (wθ θ).re := by
    intro θ
    have h1 : (wθ θ).re = 1 + ((p / q) * Complex.exp ((2 * (θ : ℂ) * Complex.I))).re := by
      simp [hwθ, Complex.add_re]
    rw [h1]
    have hbnd := Complex.abs_re_le_norm ((p / q) * Complex.exp ((2 * (θ : ℂ) * Complex.I)))
    have hlt := lt_of_le_of_lt hbnd (hnorm θ)
    have h2 := (abs_lt.mp hlt).1
    linarith
  have hw_slit : ∀ θ : ℝ, wθ θ ∈ Complex.slitPlane := fun θ =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (hw_re θ))
  have hw_ne : ∀ θ : ℝ, wθ θ ≠ 0 := by
    intro θ h
    have hh := hw_re θ; rw [h] at hh; simp at hh
  have hwcont : Continuous wθ := by
    refine continuous_const.fun_add (Continuous.fun_mul continuous_const ?_)
    exact Complex.continuous_exp.comp (by fun_prop)
  refine ⟨fun θ => Complex.log ((r : ℂ) * q) + (-(θ : ℂ) * Complex.I) + Complex.log (wθ θ),
    ?_, ?_, ?_⟩
  · refine Continuous.fun_add (Continuous.fun_add continuous_const ?_) (hwcont.clog hw_slit)
    exact (Complex.continuous_ofReal.neg).mul continuous_const
  · intro θ
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (mul_ne_zero hr_ne hq_ne),
        Complex.exp_log (hw_ne θ)]
    have key : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((2 * (θ : ℂ) * Complex.I))
        = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; ring_nf
    rw [hwθ]
    have expand : (r : ℂ) * q * Complex.exp (-(θ : ℂ) * Complex.I) *
        (1 + p / q * Complex.exp ((2 * (θ : ℂ) * Complex.I)))
        = (r : ℂ) * q * Complex.exp (-(θ : ℂ) * Complex.I)
          + (r : ℂ) * (p / q * q)
            * (Complex.exp (-(θ : ℂ) * Complex.I)
              * Complex.exp ((2 * (θ : ℂ) * Complex.I))) := by
      ring
    rw [expand, key, div_mul_cancel₀ p hq_ne]
    have hneg : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      congr 1; ring
    rw [hneg]; ring
  · have hcancel : wθ (2 * Real.pi) = wθ 0 := by
      simp only [hwθ]
      have h1 : Complex.exp ((2 * ((2 * Real.pi : ℝ) : ℂ) * Complex.I))
          = Complex.exp ((2 * ((0 : ℝ) : ℂ) * Complex.I)) := by
        rw [show ((2 * ((2 * Real.pi : ℝ) : ℂ) * Complex.I))
              = ((2 * ((0 : ℝ) : ℂ) * Complex.I))
                + ((2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [h1]
    simp only
    rw [hcancel]; push_cast; ring

/-- **Local degree equals the sign of the Jacobian.** At a point `z` where `f` is
differentiable with invertible derivative `A = fderiv ℝ f z`, the small image circles
about `f z` wind `+1` (admit a continuous logarithm with increment `2π i`) if and only if
`0 < det A`. This is the analytic core of both translation bridges: near `z`,
`f (z + h) - f z = A h + o(|h|)`, so for small `r` the image circle
`θ ↦ f (z + r e^{iθ}) - f z` is homotopic in `ℂ∖{0}` to the linear circle
`θ ↦ A (e^{iθ})`, whose winding about `0` is `sign (det A)` (in Wirtinger form
`A h = p·h + q·conj h` with `det A = ‖p‖² - ‖q‖²`, the term `p e^{iθ}` dominates exactly
when `‖p‖ > ‖q‖`, i.e. `det A > 0`). Built on the project's winding-number library
(`NoWanderingDomains/Hyperbolic/PathWinding/`). Continuity of `f` is needed so the image
loops `θ ↦ f (z + r e^{iθ}) - f z` are continuous (differentiability at the single point
`z` says nothing about `f` on the surrounding circles); both callers supply it from
`IsHomeomorph f`. -/
theorem windingOne_iff_det_pos {f : ℂ → ℂ} {z : ℂ} (hfc : Continuous f)
    (hz : DifferentiableAt ℝ f z) (hz' : (fderiv ℝ f z).det ≠ 0) :
    (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ θ : ℝ, Complex.exp (L θ)
        = f (z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - f z) ∧
      L (2 * Real.pi) - L 0 = 2 * (Real.pi : ℂ) * Complex.I)
    ↔ 0 < (fderiv ℝ f z).det := by
  classical
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  -- abbreviations
  set A : ℂ →L[ℝ] ℂ := fderiv ℝ f z with hAdef
  set p : ℂ := dz f z with hpdef
  set q : ℂ := dzbar f z with hqdef
  ----------------------------------------------------------------------------
  -- Wirtinger representation of A and the Jacobian identity.
  ----------------------------------------------------------------------------
  have hArep : ∀ w : ℂ, A w = p * w + q * (starRingEnd ℂ) w := by
    intro w
    rw [hpdef, hqdef, dz, dzbar]
    have hLw : A w = (↑w.re : ℂ) * A 1 + (↑w.im : ℂ) * A Complex.I := by
      conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]]
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have hcw : (starRingEnd ℂ) w = (↑w.re : ℂ) - ↑w.im * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im w]
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hw : w = (↑w.re : ℂ) + ↑w.im * Complex.I := (Complex.re_add_im w).symm
    rw [hLw, hcw]
    set sa : ℂ := (↑w.re : ℂ) with hsa
    set sb : ℂ := (↑w.im : ℂ) with hsb
    rw [hw]
    linear_combination (sb * A Complex.I) * Complex.I_mul_I
  have hdet_eq : A.det = ‖p‖ ^ 2 - ‖q‖ ^ 2 := by
    set a : ℝ := (A 1).re with ha
    set b : ℝ := (A 1).im with hb
    set c : ℝ := (A Complex.I).re with hc
    set d : ℝ := (A Complex.I).im with hd
    have hpval : p = (1 / 2 : ℂ) * ((A 1) - Complex.I * (A Complex.I)) := rfl
    have hqval : q = (1 / 2 : ℂ) * ((A 1) + Complex.I * (A Complex.I)) := rfl
    have hdet : A.det = a * d - b * c := by
      have key : ∀ M : ℂ →ₗ[ℝ] ℂ, LinearMap.det M
          = (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI M).det := fun M =>
        (LinearMap.det_toMatrix Complex.basisOneI M).symm
      rw [ContinuousLinearMap.det, key]
      have hb0 : (Complex.basisOneI : Module.Basis (Fin 2) ℝ ℂ) 0 = (1 : ℂ) := by
        simp [Complex.coe_basisOneI]
      have hb1 : (Complex.basisOneI : Module.Basis (Fin 2) ℝ ℂ) 1 = Complex.I := by
        simp [Complex.coe_basisOneI]
      have c00 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
          (↑A : ℂ →ₗ[ℝ] ℂ)) 0 0 = a := by
        rw [LinearMap.toMatrix_apply, hb0, Complex.coe_basisOneI_repr]; rfl
      have c10 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
          (↑A : ℂ →ₗ[ℝ] ℂ)) 1 0 = b := by
        rw [LinearMap.toMatrix_apply, hb0, Complex.coe_basisOneI_repr]; rfl
      have c01 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
          (↑A : ℂ →ₗ[ℝ] ℂ)) 0 1 = c := by
        rw [LinearMap.toMatrix_apply, hb1, Complex.coe_basisOneI_repr]; rfl
      have c11 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
          (↑A : ℂ →ₗ[ℝ] ℂ)) 1 1 = d := by
        rw [LinearMap.toMatrix_apply, hb1, Complex.coe_basisOneI_repr]; rfl
      have h0 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
          (↑A : ℂ →ₗ[ℝ] ℂ)) = !![a, c; b, d] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
            Matrix.cons_val_fin_one] <;>
          first | exact c00 | exact c01 | exact c10 | exact c11
      rw [h0, Matrix.det_fin_two_of]; ring
    have hp2 : ‖p‖ ^ 2 = ((a + d) ^ 2 + (b - c) ^ 2) / 4 := by
      rw [← Complex.normSq_eq_norm_sq, hpval, Complex.normSq_apply]
      have h12re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num [Complex.div_re]
      have h12im : (1 / 2 : ℂ).im = 0 := by norm_num [Complex.div_im]
      have hre : ((1 / 2 : ℂ) * ((A 1) - Complex.I * (A Complex.I))).re = (a + d) / 2 := by
        rw [ha, hd]
        simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im,
          Complex.I_re, Complex.I_im, h12re, h12im]
        ring
      have him : ((1 / 2 : ℂ) * ((A 1) - Complex.I * (A Complex.I))).im = (b - c) / 2 := by
        rw [hb, hc]
        simp only [Complex.mul_im, Complex.sub_re, Complex.mul_re, Complex.sub_im,
          Complex.I_re, Complex.I_im, h12re, h12im]
        ring
      rw [hre, him]; ring
    have hq2 : ‖q‖ ^ 2 = ((a - d) ^ 2 + (b + c) ^ 2) / 4 := by
      rw [← Complex.normSq_eq_norm_sq, hqval, Complex.normSq_apply]
      have h12re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num [Complex.div_re]
      have h12im : (1 / 2 : ℂ).im = 0 := by norm_num [Complex.div_im]
      have hre : ((1 / 2 : ℂ) * ((A 1) + Complex.I * (A Complex.I))).re = (a - d) / 2 := by
        rw [ha, hd]
        simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
          Complex.I_re, Complex.I_im, h12re, h12im]
        ring
      have him : ((1 / 2 : ℂ) * ((A 1) + Complex.I * (A Complex.I))).im = (b + c) / 2 := by
        rw [hb, hc]
        simp only [Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.add_im,
          Complex.I_re, Complex.I_im, h12re, h12im]
        ring
      rw [hre, him]; ring
    rw [hdet, hp2, hq2]; ring
  ----------------------------------------------------------------------------
  -- Antilipschitz lower bound for the invertible derivative A.
  ----------------------------------------------------------------------------
  have hAlb : ∃ c > 0, ∀ w : ℂ, c * ‖w‖ ≤ ‖A w‖ := by
    have hdetne : A.det ≠ 0 := hz'
    have hunit : IsUnit (A : ℂ →ₗ[ℝ] ℂ) := by
      rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rwa [ContinuousLinearMap.det] at hdetne
    have hker : LinearMap.ker (A : ℂ →ₗ[ℝ] ℂ) = ⊥ := by
      obtain ⟨u, hu⟩ := hunit
      rw [LinearMap.ker_eq_bot]
      have hinj : Function.Injective (u.inv ∘ₗ (A : ℂ →ₗ[ℝ] ℂ)) →
          Function.Injective (A : ℂ →ₗ[ℝ] ℂ) := by
        intro hcomp
        exact Function.Injective.of_comp (f := u.inv)
          (by rw [← LinearMap.coe_comp]; exact hcomp)
      apply hinj
      have hid : u.inv ∘ₗ (A : ℂ →ₗ[ℝ] ℂ) = LinearMap.id := by rw [← hu]; exact u.inv_val
      rw [hid]; exact Function.injective_id
    obtain ⟨K, hK, hAnti⟩ := (A : ℂ →ₗ[ℝ] ℂ).exists_antilipschitzWith hker
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    refine ⟨(K : ℝ)⁻¹, by positivity, fun w => ?_⟩
    have hd := hAnti.le_mul_dist (x := w) (y := 0)
    simp only [dist_zero_right, map_zero] at hd
    rw [inv_mul_le_iff₀ hKpos]
    exact hd
  obtain ⟨c, hc, hAlb⟩ := hAlb
  ----------------------------------------------------------------------------
  -- The little-o bound for the increment of f at z.
  ----------------------------------------------------------------------------
  have hob : ∃ δ > 0, ∀ h : ℂ, ‖h‖ < δ →
      ‖f (z + h) - f z - A h‖ ≤ (c / 2) * ‖h‖ := by
    have hlo : (fun h => f (z + h) - f z - A h) =o[𝓝 0] fun h => h := by
      have := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hz.hasFDerivAt)
      simpa only [hAdef] using this
    rw [Asymptotics.isLittleO_iff] at hlo
    have hc2 := hlo (show (0 : ℝ) < c / 2 by positivity)
    rw [Metric.eventually_nhds_iff] at hc2
    obtain ⟨δ, hδ, hmem⟩ := hc2
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have hball : dist h 0 < δ := by rwa [dist_zero_right]
    simpa using hmem hball
  obtain ⟨δ, hδ, hob⟩ := hob
  ----------------------------------------------------------------------------
  -- CORE: for any 0 < r < δ, an explicit lift Lℓ of the linear circle ℓ_r with
  -- increment V yields a GLOBAL continuous lift of the image loop γ_r with the
  -- same increment V (built from Lℓ and a slit-plane logarithm of γ_r / ℓ_r).
  ----------------------------------------------------------------------------
  have core := transfer_log_lift hfc hc hArep hAlb hob
  ----------------------------------------------------------------------------
  -- Small positive radii: eventually `0 < r ∧ r < δ` in `𝓝[>] 0`.
  ----------------------------------------------------------------------------
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r ∧ r < δ := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < r := by
      rw [eventually_nhdsWithin_iff]; filter_upwards with r hr using hr
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < δ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr using hr
    filter_upwards [h1, h2] with r hr1 hr2 using ⟨hr1, hr2⟩
  ----------------------------------------------------------------------------
  -- Assemble the iff.
  ----------------------------------------------------------------------------
  rw [hdet_eq]
  constructor
  · -- mp : the winding-one statement forces `‖q‖² < ‖p‖²`.
    intro hwind
    by_contra hnotpos
    -- `det ≤ 0` and `det ≠ 0` ⟹ `det < 0` ⟹ `‖p‖ < ‖q‖`.
    have hdetne : ‖p‖ ^ 2 - ‖q‖ ^ 2 ≠ 0 := by rw [← hdet_eq]; exact hz'
    have hltdet : ‖p‖ ^ 2 - ‖q‖ ^ 2 < 0 := lt_of_le_of_ne (not_lt.mp hnotpos) hdetne
    have hpqlt : ‖p‖ < ‖q‖ := by nlinarith [norm_nonneg p, norm_nonneg q]
    -- pick a small `r` admitting a winding-one lift.
    obtain ⟨r, ⟨hr, hrδ⟩, L, hLc, hLe, hLincr⟩ := (hsmall.and hwind).exists
    -- the negative explicit linear lift gives increment `-2πi`.
    obtain ⟨Lℓ, hLℓc, hLℓe, hLℓincr⟩ := linear_log_lift_negative r hr hpqlt
    obtain ⟨Lstar, hLstarc, hLstare, hLstarincr⟩ :=
      core r hr hrδ (-(2 * (Real.pi : ℂ) * Complex.I)) Lℓ hLℓc hLℓe hLℓincr
    -- by well-definedness, the given lift `L` has the same increment `-2πi`.
    have hLeqLstar : L (2 * Real.pi) - L 0 = Lstar (2 * Real.pi) - Lstar 0 := by
      refine log_increment_eq (by positivity) L Lstar hLc hLstarc ?_
      intro t _; rw [hLe t, hLstare t]
    rw [hLincr, hLstarincr] at hLeqLstar
    -- `2πi = -2πi` forces `2πi = 0`, contradiction.
    have : (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
      have h2 : (2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
        linear_combination hLeqLstar
      have h2' : (2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h2).resolve_left h2'
    exact h2pi_ne this
  · -- mpr : `0 < ‖p‖² - ‖q‖²` produces winding-one lifts for all small `r`.
    intro hpos
    have hpqgt : ‖q‖ < ‖p‖ := by nlinarith [norm_nonneg p, norm_nonneg q]
    filter_upwards [hsmall] with r hr_pair
    obtain ⟨hr, hrδ⟩ := hr_pair
    obtain ⟨Lℓ, hLℓc, hLℓe, hLℓincr⟩ := linear_log_lift_positive r hr hpqgt
    obtain ⟨Lstar, hLstarc, hLstare, hLstarincr⟩ :=
      core r hr hrδ (2 * (Real.pi : ℂ) * Complex.I) Lℓ hLℓc hLℓe hLℓincr
    exact ⟨Lstar, hLstarc, hLstare, hLstarincr⟩

/-- **Forward bridge (analytic ⇒ topological orientation).** An orientation-preserving
homeomorphism — a homeomorphism with almost-everywhere positive Jacobian determinant — is
topologically sense-preserving. At an a.e. point of differentiability with positive
Jacobian the image circles wind `+1` by `windingOne_iff_det_pos`. -/
theorem SensePreserving.of_orientationPreservingHomeo {f : ℂ → ℂ}
    (hf : OrientationPreservingHomeo f) : SensePreserving f := by
  refine ⟨hf.1, ?_⟩
  filter_upwards [hf.2] with z₀ hz₀
  have hdiff : DifferentiableAt ℝ f z₀ := by
    by_contra hnd
    rw [fderiv_zero_of_not_differentiableAt hnd] at hz₀
    simp [ContinuousLinearMap.det] at hz₀
  exact (windingOne_iff_det_pos hf.1.continuous hdiff (ne_of_gt hz₀)).mpr hz₀

/-- **Backward bridge (topological orientation ⇒ analytic, almost-everywhere form).** A
sense-preserving homeomorphism that is almost everywhere differentiable with invertible
derivative has almost-everywhere positive Jacobian determinant. At an a.e. point the image
circles wind `+1` (the sense-preserving hypothesis) and `windingOne_iff_det_pos` forces the
Jacobian to be positive. -/
theorem SensePreserving.ae_det_pos {f : ℂ → ℂ} (hf : SensePreserving f)
    (hae : ∀ᵐ z : ℂ, DifferentiableAt ℝ f z ∧ (fderiv ℝ f z).det ≠ 0) :
    ∀ᵐ z : ℂ, 0 < (fderiv ℝ f z).det := by
  filter_upwards [hf.2, hae] with z hwind hz
  exact (windingOne_iff_det_pos hf.1.continuous hz.1 hz.2).mp hwind

end NoWanderingDomains
