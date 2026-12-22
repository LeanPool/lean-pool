/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import LeanPool.LiYau.HeatKernel

/-!
# On-diagonal lower bound and volume growth (paper, Lemma `on-diagonal`, Theorem A(b))

The statements here take conservativity and the first-moment bound (paper, Proposition
`ana-moment`) as hypotheses `hcons`, `hmom`; these are discharged in `LiYau/Moment.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



namespace HeatKernelSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (H : HeatKernelSpace X)

/-- The volume `V(x,r) = μ(B(x,r))`, as a real number. -/
noncomputable def V (x : X) (r : ℝ) : ℝ := (H.μ (ball x r)).toReal

omit [OpensMeasurableSpace X] in
lemma V_pos (x : X) {r : ℝ} (hr : 0 < r) : 0 < H.V x r := by
  have := H.isOpenPosMeasure
  exact ENNReal.toReal_pos (isOpen_ball.measure_ne_zero H.μ (nonempty_ball.mpr hr))
    (H.measure_ball_lt_top x r).ne

/-- Markov's inequality: if the first moment of `p_t(x,·)` is at most `r/2`, then
`p_t(x,·)` gives mass at least `1/2` to `B(x,r)`. -/
lemma half_mass_in_ball (hcons : ∀ t > 0, ∀ x, ∫ z, H.p t x z ∂H.μ = 1)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : X)
    (hint : Integrable (fun z => dist x z * H.p t x z) H.μ)
    (hmom : ∫ z, dist x z * H.p t x z ∂H.μ ≤ r / 2) :
    1 / 2 ≤ ∫ z in ball x r, H.p t x z ∂H.μ := by
  have hI := H.integrable t ht x
  have hsplit := integral_add_compl (μ := H.μ) (measurableSet_ball (x := x) (ε := r)) hI
  have hint' : Integrable (fun z => dist x z / r * H.p t x z) H.μ :=
    (hint.div_const r).congr (ae_of_all _ fun z => by ring)
  have h1 : ∫ z in (ball x r)ᶜ, H.p t x z ∂H.μ ≤
      ∫ z in (ball x r)ᶜ, dist x z / r * H.p t x z ∂H.μ := by
    refine setIntegral_mono_on hI.integrableOn hint'.integrableOn measurableSet_ball.compl ?_
    intro z hz
    have hd : r ≤ dist x z := by
      have : ¬ dist z x < r := hz
      rw [dist_comm]; exact not_lt.mp this
    have hp := (H.pos t ht x z).le
    calc H.p t x z = 1 * H.p t x z := by ring
      _ ≤ dist x z / r * H.p t x z :=
          mul_le_mul_of_nonneg_right ((one_le_div hr).mpr hd) hp
  have h2 : ∫ z in (ball x r)ᶜ, dist x z / r * H.p t x z ∂H.μ ≤
      ∫ z, dist x z / r * H.p t x z ∂H.μ :=
    setIntegral_le_integral hint' (ae_of_all _ fun z =>
      mul_nonneg (div_nonneg dist_nonneg hr.le) (H.pos t ht x z).le)
  have h3 : ∫ z, dist x z / r * H.p t x z ∂H.μ = (∫ z, dist x z * H.p t x z ∂H.μ) / r := by
    rw [← integral_div]; congr 1; ext z; ring
  have h4 : (∫ z, dist x z * H.p t x z ∂H.μ) / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr]; linarith
  rw [hcons t ht x] at hsplit
  linarith

omit [OpensMeasurableSpace X] in
/-- `p_{2t}(x,x) = ∫ p_t(x,z)² dμ(z)`. -/
lemma p_two_mul_diag {t : ℝ} (ht : 0 < t) (x : X) :
    H.p (2 * t) x x = ∫ z, H.p t x z ^ 2 ∂H.μ := by
  rw [two_mul, H.semigroup t ht t ht x x]
  congr 1; ext z; rw [H.symm t z x]; ring

omit [OpensMeasurableSpace X] in
omit [OpensMeasurableSpace X] in
/-- Cauchy–Schwarz on a set of finite positive measure: `(∫_B f)² ≤ μ(B) ∫_B f²`. -/
lemma sq_setIntegral_le {B : Set X} (_hB : MeasurableSet B) {m : ℝ} (hm : m = (H.μ B).toReal)
    (hm0 : 0 < m) (hfin : H.μ B < ⊤) {f : X → ℝ} (hf : Integrable f H.μ)
    (hf2 : Integrable (fun z => f z ^ 2) H.μ) :
    (∫ z in B, f z ∂H.μ) ^ 2 ≤ m * ∫ z in B, f z ^ 2 ∂H.μ := by
  have : IsFiniteMeasure (H.μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  set a := ∫ z in B, f z ∂H.μ
  set c := a / m
  have hnn : 0 ≤ ∫ z in B, (f z - c) ^ 2 ∂H.μ := integral_nonneg fun z => sq_nonneg _
  have hexp : ∫ z in B, (f z - c) ^ 2 ∂H.μ = ∫ z in B, f z ^ 2 ∂H.μ - 2 * c * a + c ^ 2 * m := by
    have e : (fun z => (f z - c) ^ 2) = fun z => (f z ^ 2 - 2 * c * f z) + c ^ 2 := by
      ext z; ring
    have i1 : IntegrableOn (fun z => f z ^ 2) B H.μ := hf2.integrableOn
    have i2 : IntegrableOn (fun z => 2 * c * f z) B H.μ := hf.integrableOn.const_mul (2 * c)
    have i3 : IntegrableOn (fun z => f z ^ 2 - 2 * c * f z) B H.μ := i1.sub i2
    rw [e, integral_add (f := fun z => f z ^ 2 - 2 * c * f z) (g := fun _ => c ^ 2) i3
      (integrable_const _),
      integral_sub (f := fun z => f z ^ 2) (g := fun z => 2 * c * f z) i1 i2,
      integral_const_mul, setIntegral_const, smul_eq_mul]
    rw [show H.μ.real B = m from hm.symm]
    ring
  rw [hexp] at hnn
  have : c * m = a := by simp only [c]; field_simp
  nlinarith [this]

/-- Paper, Lemma `on-diagonal`, second inequality: `1 ≤ 4 V(x,r) p_{2t}(x,x)` as soon as
`p_t(x,·)` gives mass `≥ 1/2` to `B(x,r)`. -/
lemma on_diagonal {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : X)
    (hhalf : 1 / 2 ≤ ∫ z in ball x r, H.p t x z ∂H.μ) :
    1 ≤ 4 * H.V x r * H.p (2 * t) x x := by
  have hCS := H.sq_setIntegral_le (B := ball x r) measurableSet_ball rfl (H.V_pos x hr)
    (H.measure_ball_lt_top x r) (H.integrable t ht x) (H.sq_integrable t ht x)
  have hle : ∫ z in ball x r, H.p t x z ^ 2 ∂H.μ ≤ ∫ z, H.p t x z ^ 2 ∂H.μ :=
    setIntegral_le_integral (H.sq_integrable t ht x) (ae_of_all _ fun z => sq_nonneg _)
  rw [H.p_two_mul_diag ht x]
  have hV := H.V_pos x hr
  have h14 : (1 / 2 : ℝ) ^ 2 ≤ (∫ z in ball x r, H.p t x z ∂H.μ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hhalf 2
  unfold V at hV ⊢
  nlinarith [mul_le_mul_of_nonneg_left hle hV.le]


variable [SecondCountableTopology X] [GeodesicSpace X]

/-- Paper, Theorem A(b), the volume growth estimate (proof of [BBG14, Thm 3.1] with the
on-diagonal bound of Lemma `on-diagonal`). For `0 < r ≤ R`,
`V(x,R) ≤ 4 (1 + δ/(4θ) (R/r)²)^{A/δ} e^{√Λ R + 1/2} V(x,r)`,
where `0 < θ` satisfies `θ + 2√(Aθ) ≤ 1/2`. In particular
`V(x,R) ≤ C (R/r)^{2A/δ} e^{√Λ R} V(x,r)` with `C` depending only on `A, δ`.
Conservativity `hcons` and the first-moment bound `hmom` are paper, Proposition `ana-moment`. -/
theorem volume_growth {A Λ δ θ : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : H.LY A Λ δ)
    (hcons : ∀ t > 0, ∀ x, ∫ z, H.p t x z ∂H.μ = 1)
    (hmomI : ∀ t > 0, ∀ x, Integrable (fun z => dist x z * H.p t x z) H.μ)
    (hmom : ∀ t > 0, ∀ x,
      ∫ z, dist x z * H.p t x z ∂H.μ ≤ Real.sqrt Λ * t + 2 * Real.sqrt (A * t))
    (x : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    H.V x R ≤ 4 * (1 + δ / (4 * θ) * (R / r) ^ 2) ^ (A / δ) *
      Real.exp (Real.sqrt Λ * R + 1 / 2) * H.V x r := by
  set L := Real.sqrt Λ with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hLsq : L ^ 2 = Λ := Real.sq_sqrt hΛ
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  -- the retention time
  set tr := θ * r ^ 2 / (1 + L * r) with htr
  have h1Lr : 0 < 1 + L * r := by positivity
  have htr0 : 0 < tr := by positivity
  have htr_le : tr ≤ θ * r ^ 2 := div_le_self (by positivity) (by nlinarith)
  have hLtr : L * tr ≤ θ * r := by
    rw [htr, mul_div_assoc', div_le_iff₀ h1Lr]; nlinarith [mul_nonneg hL0 hr.le]
  have hsqrt : Real.sqrt (A * tr) ≤ Real.sqrt (A * θ) * r := by
    calc Real.sqrt (A * tr) ≤ Real.sqrt (A * θ * r ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (A * θ) * r := by
          rw [Real.sqrt_mul (mul_nonneg hA hθ.le), Real.sqrt_sq hr.le]
  have hmomr : ∫ z, dist x z * H.p tr x z ∂H.μ ≤ r / 2 := by
    refine (hmom tr htr0 x).trans ?_
    nlinarith
  have hhalf := H.half_mass_in_ball hcons htr0 hr x (hmomI tr htr0 x) hmomr
  have hdiag := H.on_diagonal htr0 hr x hhalf
  set P := H.p (2 * tr) x x with hP
  -- the Harnack step
  set σ := δ * R ^ 2 / (2 * (1 + L * R)) with hσ
  have h1LR : 0 < 1 + L * R := by positivity
  have hσ0 : 0 < σ := by positivity
  set Cst := ((2 * tr + σ) / (2 * tr)) ^ (A / δ) *
    Real.exp (Λ * σ / δ + δ * R ^ 2 / (4 * σ)) with hCst
  have hstep : ∀ y ∈ ball x R, P ≤ H.p (2 * tr + σ) y x * Cst := by
    intro y hy
    have h := H.kernel_harnack_of_LY hδ hLY (s := 2 * tr) (t := 2 * tr + σ) (by positivity)
      (by linarith) x y x
    have e : 2 * tr + σ - 2 * tr = σ := by ring
    rw [e] at h
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (H.pos _ (by positivity) _ _).le
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    refine Real.exp_le_exp.mpr ?_
    have hd : dist x y ^ 2 ≤ R ^ 2 := by
      have := mem_ball.mp hy; rw [dist_comm] at this
      exact pow_le_pow_left₀ dist_nonneg this.le 2
    have : δ * dist x y ^ 2 / (4 * σ) ≤ δ * R ^ 2 / (4 * σ) := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    linarith
  have hσt : 0 < 2 * tr + σ := by positivity
  have hIy : Integrable (fun y => H.p (2 * tr + σ) y x) H.μ :=
    (H.integrable _ hσt x).congr (ae_of_all _ fun y => H.symm _ x y)
  have hint : H.V x R * P ≤ Cst := by
    have h1 : ∫ y in ball x R, P ∂H.μ ≤ ∫ y in ball x R, H.p (2 * tr + σ) y x * Cst ∂H.μ :=
      setIntegral_mono_on (integrableOn_const (H.measure_ball_lt_top x R).ne)
        (hIy.mul_const Cst).integrableOn measurableSet_ball hstep
    have h2 : ∫ y in ball x R, H.p (2 * tr + σ) y x * Cst ∂H.μ ≤
        ∫ y, H.p (2 * tr + σ) y x * Cst ∂H.μ :=
      setIntegral_le_integral (hIy.mul_const Cst) (ae_of_all _ fun y =>
        mul_nonneg (H.pos _ hσt _ _).le (by positivity))
    have h3 : ∫ y, H.p (2 * tr + σ) y x * Cst ∂H.μ = Cst := by
      rw [integral_mul_const]
      have : ∫ y, H.p (2 * tr + σ) y x ∂H.μ = ∫ y, H.p (2 * tr + σ) x y ∂H.μ := by
        congr 1; ext y; exact H.symm _ y x
      rw [this, hcons _ hσt x, one_mul]
    rw [setIntegral_const, smul_eq_mul] at h1
    have hVe : H.μ.real (ball x R) = H.V x R := rfl
    rw [hVe] at h1
    linarith
  -- the constant
  have hratio : (2 * tr + σ) / (2 * tr) ≤ 1 + δ / (4 * θ) * (R / r) ^ 2 := by
    have e : (2 * tr + σ) / (2 * tr) =
        1 + δ / (4 * θ) * (R / r) ^ 2 * ((1 + L * r) / (1 + L * R)) := by
      rw [htr, hσ]; field_simp; ring
    rw [e]
    have : (1 + L * r) / (1 + L * R) ≤ 1 := (div_le_one h1LR).mpr (by nlinarith)
    have : 0 ≤ δ / (4 * θ) * (R / r) ^ 2 := by positivity
    nlinarith
  have hexp : Λ * σ / δ + δ * R ^ 2 / (4 * σ) ≤ L * R + 1 / 2 := by
    have e : Λ * σ / δ + δ * R ^ 2 / (4 * σ) = L * R + 1 / (2 * (1 + L * R)) := by
      rw [hσ, ← hLsq]; field_simp; ring
    rw [e]
    have : 1 / (2 * (1 + L * R)) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); nlinarith [mul_nonneg hL0 hR.le]
    linarith
  have hCst : Cst ≤ (1 + δ / (4 * θ) * (R / r) ^ 2) ^ (A / δ) * Real.exp (L * R + 1 / 2) := by
    apply mul_le_mul (Real.rpow_le_rpow (by positivity) hratio (by positivity))
      (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
  have hVR := (H.V_pos x hR).le
  have hVr := H.V_pos x hr
  -- V(R) ≤ 4 V(r) V(R) P ≤ 4 V(r) Cst
  have : H.V x R ≤ 4 * H.V x r * Cst := by
    have := mul_le_mul_of_nonneg_left hdiag hVR
    nlinarith [mul_le_mul_of_nonneg_left hint (by linarith : (0:ℝ) ≤ 4 * H.V x r)]
  calc H.V x R ≤ 4 * H.V x r * Cst := this
    _ ≤ 4 * H.V x r * ((1 + δ / (4 * θ) * (R / r) ^ 2) ^ (A / δ) * Real.exp (L * R + 1 / 2)) :=
        mul_le_mul_of_nonneg_left hCst (by linarith)
    _ = _ := by ring

end HeatKernelSpace

end LiYau
