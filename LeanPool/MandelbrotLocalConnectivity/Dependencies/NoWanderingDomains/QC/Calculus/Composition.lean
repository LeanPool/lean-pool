/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.Defs.Geometric

/-!
# Quasiconformal calculus: composition

A geometric quasiconformal map is closed under composition: if `f` is geometrically
`Kf`-quasiconformal and `g` is geometrically `Kg`-quasiconformal, then `f ∘ g` is geometrically
`(Kf · Kg)`-quasiconformal. The modulus distortion bound composes multiplicatively,
`M((f∘g)(Q)) ≤ Kf · M(g(Q)) ≤ Kf · Kg · M(Q)`, realised through the image quadrilateral `g ∘ Q`
(`Quadrilateral.map`), whose connecting family is exactly `Q.imageCurveFamily g`.
-/

@[expose] public section

open Complex MeasureTheory
open scoped ENNReal Topology Real

namespace NoWanderingDomains

namespace Quadrilateral

/-- The image of a quadrilateral under a homeomorphism `g`, as a quadrilateral: its
parametrization is `g ∘ Q.toFun`, which is continuous and injective on the unit square. Its
sides and image region are the `g`-images of those of `Q`, and its connecting family is exactly
`Q.imageCurveFamily g`. -/
def map (Q : Quadrilateral) {g : ℂ → ℂ} (hg : IsHomeomorph g) : Quadrilateral where
  toFun := g ∘ Q.toFun
  continuous_toFun := hg.continuous.comp Q.continuous_toFun
  injOn_unitSquare := fun _ hx _ hy h => Q.injOn_unitSquare hx hy (hg.injective h)

@[simp] theorem map_toFun (Q : Quadrilateral) {g : ℂ → ℂ} (hg : IsHomeomorph g) :
    (Q.map hg).toFun = g ∘ Q.toFun := rfl

/-- The left side of `g ∘ Q` is the `g`-image of the left side of `Q`. -/
theorem map_leftSide (Q : Quadrilateral) {g : ℂ → ℂ} (hg : IsHomeomorph g) :
    (Q.map hg).leftSide = g '' Q.leftSide := by
  simp only [leftSide, map_toFun, Set.image_comp]

/-- The right side of `g ∘ Q` is the `g`-image of the right side of `Q`. -/
theorem map_rightSide (Q : Quadrilateral) {g : ℂ → ℂ} (hg : IsHomeomorph g) :
    (Q.map hg).rightSide = g '' Q.rightSide := by
  simp only [rightSide, map_toFun, Set.image_comp]

/-- The image region of `g ∘ Q` is the `g`-image of the image region of `Q`. -/
theorem map_image (Q : Quadrilateral) {g : ℂ → ℂ} (hg : IsHomeomorph g) :
    (Q.map hg).image = g '' Q.image := by
  simp only [image, map_toFun, Set.image_comp]

/-- The connecting family of the image quadrilateral `g ∘ Q` is exactly the image connecting
family of `Q` under `g`. -/
theorem map_curveFamily (Q : Quadrilateral) {g : ℂ → ℂ} (hg : IsHomeomorph g) :
    (Q.map hg).curveFamily = Q.imageCurveFamily g := by
  ext δ
  simp only [curveFamily, imageCurveFamily, Q.map_leftSide hg, Q.map_rightSide hg,
    Q.map_image hg, Set.mem_ofPred_eq]

/-- The image connecting family of `Q` under `f ∘ g` equals that of the image quadrilateral
`g ∘ Q` under `f`. -/
theorem imageCurveFamily_comp (Q : Quadrilateral) {f g : ℂ → ℂ} (hg : IsHomeomorph g) :
    Q.imageCurveFamily (f ∘ g) = (Q.map hg).imageCurveFamily f := by
  ext δ
  simp only [imageCurveFamily, Q.map_leftSide hg, Q.map_rightSide hg, Q.map_image hg,
    Set.image_comp, Set.mem_ofPred_eq]

end Quadrilateral

/-- **Sense-preservation is closed under composition.** The composite of two topologically
sense-preserving homeomorphisms is again sense-preserving. The homeomorphism part is
`IsHomeomorph.comp`. For the winding clause, the increment of a continuous logarithm of a closed
nonvanishing loop is invariant under homotopies through closed nonvanishing loops: a jointly
continuous family of such loops admits a jointly continuous family of lifts, whose endpoint
increment is `2πi` times a continuous `ℤ`-valued function of the parameter, hence constant. Two
consequences follow. First, every round image circle `θ ↦ f (w₀ + R e^{iθ}) − f w₀` winds `+1`
about `f w₀` for every centre `w₀` and radius `R > 0`, by homotoping centre and radius to a pair
supplied by the hypothesis on `f`. Second, the image loop `θ ↦ f (g z₀ + β(θ)) − f (g z₀)`, where
`β` is the small `g`-image circle about `g z₀` (a `+1` loop about `0` from the hypothesis on `g`),
is homotopic in the logarithm to the round circle `θ ↦ f (g z₀ + e^{iθ}) − f (g z₀)`, so it too
winds `+1`. A global continuous logarithm of the resulting loop has the same increment as
its interval lift. -/
theorem SensePreserving.comp {f g : ℂ → ℂ} (hf : SensePreserving f) (hg : SensePreserving g) :
    SensePreserving (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, ?_⟩
  have hfc : Continuous f := hf.1.continuous
  have hfinj : Function.Injective f := hf.1.injective
  have hgc : Continuous g := hg.1.continuous
  have hginj : Function.Injective g := hg.1.injective
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hexp_ne : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := fun θ => Complex.exp_ne_zero _
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 : ℝ) < r := by
    rw [eventually_nhdsWithin_iff]; filter_upwards with r hr using hr
  filter_upwards [hg.2] with z₀ hz₀
  filter_upwards [hpos, hz₀] with r hr hr_data
  obtain ⟨Lg, hLgc, hLge, hLgincr⟩ := hr_data
  set w₀ : ℂ := g z₀ with hw₀
  set rC : ℂ := (r : ℂ) with hrC
  -- target loop γ_F (all θ), continuous, periodic, nonvanishing
  set γF : ℝ → ℂ := fun θ => f (g (z₀ + rC * Complex.exp ((θ : ℂ)*Complex.I))) - f (g z₀) with hγF
  -- exp(Lg θ) = g(z₀ + r e^{iθ}) - g z₀
  have hβ : ∀ θ, Complex.exp (Lg θ) = g (z₀ + rC * Complex.exp ((θ : ℂ)*Complex.I)) - g z₀ := hLge
  -- γF θ = f (w₀ + exp(Lg θ)) - f w₀
  have hγF_eq : ∀ θ, γF θ = f (w₀ + Complex.exp (Lg θ)) - f w₀ := by
    intro θ; simp only [hγF, hw₀]
    rw [hβ θ]; ring_nf
  have hγFc : Continuous γF := by
    simp only [hγF]
    refine Continuous.fun_sub ?_ continuous_const
    refine hfc.comp (hgc.comp ?_)
    exact continuous_const.fun_add (continuous_const.fun_mul (Complex.continuous_exp.comp (by
        fun_prop)))
  have hrC_ne : rC ≠ 0 := by rw [hrC]; exact_mod_cast (ne_of_gt hr)
  have hγFne : ∀ θ, γF θ ≠ 0 := by
    intro θ h
    simp only [hγF] at h
    rw [sub_eq_zero] at h
    have h1 := hginj (hfinj h)
    have h2 : rC * Complex.exp ((θ : ℂ)*Complex.I) = 0 := left_eq_add.mp h1.symm
    rcases mul_eq_zero.mp h2 with h3 | h4
    · exact hrC_ne h3
    · exact hexp_ne θ h4
  -- the homotopy U from γF (s=0) to the unit circle at w₀ (s=1)
  set expo : ℝ → ℝ → ℂ := fun s θ => (1 - (s : ℂ)) * Lg θ + (s : ℂ) * ((θ : ℂ) * Complex.I)
      with hexpo
  set U : ℝ → ℝ → ℂ := fun s θ => f (w₀ + Complex.exp (expo s θ)) - f w₀ with hU
  have hexpoc : Continuous (Function.uncurry expo) := by
    simp only [hexpo]
    refine Continuous.fun_add ?_ ?_
    · exact (continuous_const.fun_sub (Complex.continuous_ofReal.comp continuous_fst)).fun_mul
        (hLgc.comp continuous_snd)
    · refine (Complex.continuous_ofReal.comp continuous_fst).fun_mul ?_
      exact (Complex.continuous_ofReal.comp continuous_snd).fun_mul continuous_const
  have hUc : ContinuousOn (Function.uncurry U)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    apply Continuous.continuousOn
    simp only [hU]
    refine Continuous.fun_sub ?_ continuous_const
    refine hfc.comp ?_
    refine continuous_const.fun_add (Complex.continuous_exp.comp ?_)
    exact hexpoc
  -- exp(expo s 0) and exp(expo s 2π) agree (increment 2πi)
  have hexpo_closed : ∀ s, Complex.exp (expo s (2 * Real.pi)) = Complex.exp (expo s 0) := by
    intro s
    simp only [hexpo]
    rw [Complex.exp_add, Complex.exp_add]
    have hLgexp : Complex.exp ((1 - (s : ℂ)) * Lg (2 * Real.pi))
        = Complex.exp ((1 - (s : ℂ)) * Lg 0)
          * Complex.exp ((1 - (s : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      with_reducible congr 1
      have : Lg (2 * Real.pi) = Lg 0 + (2 * (Real.pi : ℂ) * Complex.I) := by
        linear_combination hLgincr
      rw [this]; ring
    have hcircexp : Complex.exp ((s : ℂ) * (((2*Real.pi : ℝ):ℂ) * Complex.I))
        = Complex.exp ((s : ℂ) * (((0 : ℝ):ℂ) * Complex.I))
          * Complex.exp ((s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      with_reducible congr 1
      push_cast; ring
    rw [hLgexp, hcircexp]
    rw [show (1 - (s : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
          = (2 * (Real.pi : ℂ) * Complex.I) - (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
    rw [Complex.exp_sub]
    have h2pi1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I 1; push_cast at this
      rw [show (2 * (Real.pi : ℂ) * Complex.I) = (1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
      exact this
    rw [h2pi1]
    field_simp
  have hUne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), U s θ ≠ 0 := by
    intro s _ θ _ h
    simp only [hU] at h
    rw [sub_eq_zero] at h
    have hh := hfinj h
    exact Complex.exp_ne_zero _ (left_eq_add.mp hh.symm)
  have hUclosed : ∀ s ∈ Set.Icc (0 : ℝ) 1, U s 0 = U s (2 * Real.pi) := by
    intro s _
    simp only [hU]
    rw [hexpo_closed s]
  -- U 0 = γF
  have hU0 : ∀ θ, U 0 θ = γF θ := by
    intro θ
    simp only [hU, hexpo]
    rw [hγF_eq θ]
    with_reducible congr 2
    push_cast; ring_nf
  -- U 1 = unit circle at w₀
  have hU1 : ∀ θ, U 1 θ = f (w₀ + (1 : ℂ) * Complex.exp ((θ : ℂ)*Complex.I)) - f w₀ := by
    intro θ
    simp only [hU, hexpo]
    with_reducible congr 2
    push_cast; ring_nf
  -- Build an Icc-lift of γF
  obtain ⟨LbF, hLbFc, hLbFe⟩ := continuous_log_lift_of_continuous_ne_zero_Icc
    (le_of_lt h2pi) γF hγFc.continuousOn (fun θ _ => hγFne θ)
  -- Build an Icc-lift of the unit circle at w₀
  set circ : ℝ → ℂ := fun θ => f (w₀ + (1 : ℂ) * Complex.exp ((θ : ℂ)*Complex.I)) - f w₀ with hcirc
  have hcircc : Continuous circ := by
    simp only [hcirc]
    refine Continuous.fun_sub ?_ continuous_const
    refine hfc.comp (continuous_const.fun_add ?_)
    exact continuous_const.fun_mul (Complex.continuous_exp.comp (by fun_prop))
  have hcircne : ∀ θ, circ θ ≠ 0 := by
    intro θ h
    simp only [hcirc] at h
    rw [sub_eq_zero] at h
    have hh := hfinj h
    have h2 : (1 : ℂ) * Complex.exp ((θ : ℂ)*Complex.I) = 0 := left_eq_add.mp hh.symm
    rw [one_mul] at h2
    exact hexp_ne θ h2
  obtain ⟨Lcirc, hLcircc, hLcirce⟩ := continuous_log_lift_of_continuous_ne_zero_Icc
    (le_of_lt h2pi) circ hcircc.continuousOn (fun θ _ => hcircne θ)
  -- HI: LbF increment = Lcirc increment
  have hHI := log_increment_eq_of_homotopy (by norm_num) (by positivity)
    U hUc hUne hUclosed LbF Lcirc hLbFc hLcircc
    (fun θ hθ => by rw [hU0 θ]; exact hLbFe θ hθ)
    (fun θ hθ => by rw [hU1 θ]; exact hLcirce θ hθ)
  -- hDf: Lcirc increment = 2πi (round circle radius 1 at w₀)
  have hcirc_incr : Lcirc (2 * Real.pi) - Lcirc 0 = 2 * (Real.pi : ℂ) * Complex.I := by
    refine hf.round_circle_log_increment w₀ 1 one_pos Lcirc hLcircc ?_
    intro θ hθ
    rw [hLcirce θ hθ, hcirc]
    norm_num
  have hLbF_incr : LbF (2 * Real.pi) - LbF 0 = 2 * (Real.pi : ℂ) * Complex.I := by
    rw [hHI, hcirc_incr]
  -- Global lift of γF with increment 2πi
  obtain ⟨L, hLc, hLe⟩ := continuous_log_of_ne_zero 0 hγFc hγFne
  have hLincr := log_increment_eq h2pi.le L LbF hLc hLbFc
    (fun θ hθ => (hLe θ).trans (hLbFe θ hθ).symm)
  refine ⟨L, hLc, ?_, ?_⟩
  · intro θ
    rw [hLe θ]
    simp only [hγF, Function.comp_apply, hrC]
  · rw [hLincr, hLbF_incr]

/-- **Geometric quasiconformality is closed under composition.** If `f` is geometrically
`Kf`-quasiconformal and `g` is geometrically `Kg`-quasiconformal, then `f ∘ g` is geometrically
`(Kf · Kg)`-quasiconformal. For every quadrilateral `Q`, the image connecting family of `f ∘ g`
is the image family of the quadrilateral `g ∘ Q` under `f`, so the modulus distortion chains:
`M((f∘g)(Q)) ≤ Kf · M(g(Q)) = Kf · M(Q.imageCurveFamily g) ≤ Kf · Kg · M(Q)`. -/
theorem IsQCGeometric.comp {f g : ℂ → ℂ} {Kf Kg : ℝ}
    (hf : IsQCGeometric f Kf) (hg : IsQCGeometric g Kg) :
    IsQCGeometric (f ∘ g) (Kf * Kg) := by
  obtain ⟨hKf, hspf, hmodf⟩ := hf
  obtain ⟨hKg, hspg, hmodg⟩ := hg
  have hgh : IsHomeomorph g := hspg.isHomeomorph
  refine ⟨?_, hspf.comp hspg, fun Q => ?_⟩
  · nlinarith [hKf, hKg, mul_nonneg (sub_nonneg.2 hKf) (sub_nonneg.2 hKg)]
  · have hmapmod : (Q.map hgh).modulus = curveModulus (Q.imageCurveFamily g) := by
      rw [Quadrilateral.modulus, Q.map_curveFamily hgh]
    rw [Quadrilateral.imageCurveFamily_comp Q hgh]
    calc curveModulus ((Q.map hgh).imageCurveFamily f)
        ≤ ENNReal.ofReal Kf * (Q.map hgh).modulus := hmodf (Q.map hgh)
      _ = ENNReal.ofReal Kf * curveModulus (Q.imageCurveFamily g) := by rw [hmapmod]
      _ ≤ ENNReal.ofReal Kf * (ENNReal.ofReal Kg * Q.modulus) := by gcongr; exact hmodg Q
      _ = ENNReal.ofReal (Kf * Kg) * Q.modulus := by
          rw [ENNReal.ofReal_mul (le_trans zero_le_one hKf), mul_assoc]

end NoWanderingDomains
