/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Compact.AbstractB

/-!
# Proposition `compact-abstract`(b) for every `f ∈ 𝓕`

* `DKernel.density_ext`: the density argument of `theoremB_F` (Step 3 of Theorem
  `main-semigroup-gradient`) for an arbitrary constant: a bound
  `√Γ(P_th) ≤ K P_t√Γ(h)` for bounded `h ∈ 𝓕` extends to all `f ∈ 𝓕`.
* `CDKernel` adds the finiteness of the energy, `∫Γ(h) < ∞` for `h ∈ 𝓕` (definition of the
  form domain); on a compact space `√Γ(h) ∈ L¹` then follows by Cauchy–Schwarz.
* `CDKernel.compact_abstract_b_F`: Proposition `compact-abstract`(b) for every `f ∈ 𝓕` and `t > 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace DKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : DKernel X)

omit [ProperSpace X] [GeodesicSpace X] in
/-- Density of bounded functions: a bound `√Γ(P_th) ≤ K P_t√Γ(h)` for bounded `h ∈ 𝓕` extends to
every `f ∈ 𝓕` (the argument of `theoremB_F`). -/
theorem density_ext {t : ℝ} (ht : 0 < t) (K : ℝ≥0∞) (hKt : K ≠ ⊤)
    (hbdd : ∀ h : X → ℝ, G.Fd h → (∃ M, ∀ y, |h y| ≤ M) →
      ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * h y ∂G.μ) x)) ≤
        K * ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ h y)) ∂G.μ)
    {f : X → ℝ} (hf : G.Fd f) :
    ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
      K * ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  obtain ⟨hfm, hf2⟩ := G.Fd_L2 f hf
  obtain ⟨hn, hnp, hlim⟩ := G.dense f hf
  set Pf : X → ℝ := fun z => ∫ y, G.p t z y * f y ∂G.μ with hPf
  set Pn : ℕ → X → ℝ := fun n z => ∫ y, G.p t z y * hn n y ∂G.μ with hPn
  have hPF := (G.Fd_P t ht f hf).1
  -- integrability of `p_t(z,·) f`
  have hpf : ∀ (h : X → ℝ), G.Fd h → ∀ z, Integrable (fun y => G.p t z y * h y) G.μ := by
    intro h hh z
    obtain ⟨hhm, hh2⟩ := G.Fd_L2 h hh
    have h1 : MemLp (G.p t z) 2 G.μ := (memLp_two_iff_integrable_sq
      (G.p_cont ht z).aestronglyMeasurable).2 (G.sq_integrable t ht z)
    have h2 : MemLp h 2 G.μ := (memLp_two_iff_integrable_sq hhm.aestronglyMeasurable).2 hh2
    exact h1.integrable_mul h2
  -- the error functions
  set ε : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ENNReal.ofReal (G.Γ (fun x => hn n x - f x) x) ∂G.μ with hε
  have hΔm : ∀ n, Measurable fun y => ENNReal.ofReal |Real.sqrt (G.Γ (hn n) y) -
      Real.sqrt (G.Γ f y)| := fun n =>
    ENNReal.measurable_ofReal.comp (((G.Γ_measurable _).sqrt.sub (G.Γ_measurable _).sqrt).abs)
  have hΔ' : ∀ n, Measurable fun x => ENNReal.ofReal |Real.sqrt (G.Γ Pf x) -
      Real.sqrt (G.Γ (Pn n) x)| := fun n =>
    ENNReal.measurable_ofReal.comp (((G.Γ_measurable _).sqrt.sub (G.Γ_measurable _).sqrt).abs)
  have hsqle : ∀ (a b c : ℝ), 0 ≤ c → |a - b| ≤ Real.sqrt c →
      ENNReal.ofReal |a - b| ^ 2 ≤ ENNReal.ofReal c := fun a b c hc h => by
    rw [← ENNReal.ofReal_pow (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |a - b| ^ 2 ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = c := Real.sq_sqrt hc
  have hE1 : ∀ n, ∫⁻ y, ENNReal.ofReal |Real.sqrt (G.Γ (hn n) y) - Real.sqrt (G.Γ f y)| ^ 2 ∂G.μ
      ≤ ε n := fun n => by
    refine lintegral_mono_ae ?_
    filter_upwards [G.Γ_lip (hn n) f (hnp n).1 hf] with y hy
    exact hsqle _ _ _ (G.Γ_nonneg _ _) hy
  have hE2 : ∀ n, ∫⁻ x, ENNReal.ofReal |Real.sqrt (G.Γ Pf x) - Real.sqrt (G.Γ (Pn n) x)| ^ 2 ∂G.μ
      ≤ ε n := fun n => by
    have hPnF := (G.Fd_P t ht (hn n) (hnp n).1).1
    have hdiff : (fun x => Pn n x - Pf x) =
        fun x => ∫ y, G.p t x y * (fun y => hn n y - f y) y ∂G.μ := by
      funext x
      simp only [hPn, hPf]
      rw [← integral_sub (hpf _ (hnp n).1 x) (hpf _ hf x)]
      congr 1; funext y; ring
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (G.Γ (fun x => Pn n x - Pf x) x) ∂G.μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [G.Γ_lip (Pn n) Pf hPnF hPF] with x hx
          rw [abs_sub_comm (Real.sqrt (G.Γ Pf x))]
          exact hsqle _ _ _ (G.Γ_nonneg _ _) hx
      _ ≤ ε n := by
          rw [hdiff]
          exact (G.Fd_P t ht _ (G.Fd_sub _ _ (hnp n).1 hf)).2
  -- pointwise inequality, for each `n`
  have hpt : ∀ n, ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ Pf x)) ≤
      K * ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ +
      K * ∫⁻ y, ENNReal.ofReal (G.p t x y) *
        ENNReal.ofReal |Real.sqrt (G.Γ (hn n) y) - Real.sqrt (G.Γ f y)| ∂G.μ +
      ENNReal.ofReal |Real.sqrt (G.Γ Pf x) - Real.sqrt (G.Γ (Pn n) x)| := by
    intro n
    have hB := hbdd (hn n) (hnp n).1 (hnp n).2
    filter_upwards [hB] with x hx
    have h1 : ENNReal.ofReal (Real.sqrt (G.Γ Pf x)) ≤ ENNReal.ofReal (Real.sqrt (G.Γ (Pn n) x)) +
        ENNReal.ofReal |Real.sqrt (G.Γ Pf x) - Real.sqrt (G.Γ (Pn n) x)| := by
      rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (Real.sqrt (G.Γ Pf x) -
        Real.sqrt (G.Γ (Pn n) x))])
    have h2 : ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ (hn n) y)) ∂G.μ ≤
        ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ +
        ∫⁻ y, ENNReal.ofReal (G.p t x y) *
          ENNReal.ofReal |Real.sqrt (G.Γ (hn n) y) - Real.sqrt (G.Γ f y)| ∂G.μ := by
      refine le_trans (lintegral_mono fun y => ?_) (le_of_eq (lintegral_add_right _
        ((ENNReal.measurable_ofReal.comp (G.p_cont ht x).measurable).mul (hΔm n))))
      simp only
      rw [← mul_add, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (abs_nonneg _)]
      refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
      linarith [le_abs_self (Real.sqrt (G.Γ (hn n) y) - Real.sqrt (G.Γ f y))]
    calc _ ≤ _ := h1
      _ ≤ K * (∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ +
            ∫⁻ y, ENNReal.ofReal (G.p t x y) *
              ENNReal.ofReal |Real.sqrt (G.Γ (hn n) y) - Real.sqrt (G.Γ f y)| ∂G.μ) +
            ENNReal.ofReal |Real.sqrt (G.Γ Pf x) - Real.sqrt (G.Γ (Pn n) x)| :=
          add_le_add (hx.trans (mul_le_mul_of_nonneg_left h2 zero_le)) le_rfl
      _ = _ := by rw [mul_add]
  -- the set inequality
  have hPsm : Measurable fun x => ∫⁻ y, ENNReal.ofReal (G.p t x y) *
      ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ :=
    G.meas_Pk' ht (ENNReal.measurable_ofReal.comp (G.Γ_measurable f).sqrt)
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp (G.Γ_measurable _).sqrt) fun E hE hEf => ?_
  set L := ∫⁻ x in E, K * ∫⁻ y, ENNReal.ofReal (G.p t x y) *
    ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ ∂G.μ with hL
  have hμE : (G.μ E) ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hEf.ne
  have hbound : ∀ n, ∫⁻ x in E, ENNReal.ofReal (Real.sqrt (G.Γ Pf x)) ∂G.μ ≤
      L + (K + 1) * ((ε n) ^ (1 / 2 : ℝ) * (G.μ E) ^ (1 / 2 : ℝ)) := by
    intro n
    have hA1 : ∫⁻ x in E, ∫⁻ y, ENNReal.ofReal (G.p t x y) *
        ENNReal.ofReal |Real.sqrt (G.Γ (hn n) y) - Real.sqrt (G.Γ f y)| ∂G.μ ∂G.μ ≤
        (ε n) ^ (1 / 2 : ℝ) * (G.μ E) ^ (1 / 2 : ℝ) := by
      refine (setLIntegral_le_sqrt (G.meas_Pk' ht (hΔm n)) E).trans
        (mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) zero_le)
      exact (G.P_contraction ht (hΔm n)).trans (hE1 n)
    have hA2 : ∫⁻ x in E, ENNReal.ofReal |Real.sqrt (G.Γ Pf x) - Real.sqrt (G.Γ (Pn n) x)| ∂G.μ
        ≤ (ε n) ^ (1 / 2 : ℝ) * (G.μ E) ^ (1 / 2 : ℝ) :=
      (setLIntegral_le_sqrt (hΔ' n) E).trans
        (mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hE2 n) (by norm_num)) zero_le)
    calc ∫⁻ x in E, ENNReal.ofReal (Real.sqrt (G.Γ Pf x)) ∂G.μ
        ≤ ∫⁻ x in E, (K * ∫⁻ y, ENNReal.ofReal (G.p t x y) *
              ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ +
            K * ∫⁻ y, ENNReal.ofReal (G.p t x y) *
              ENNReal.ofReal |Real.sqrt (G.Γ (hn n) y) - Real.sqrt (G.Γ f y)| ∂G.μ +
            ENNReal.ofReal |Real.sqrt (G.Γ Pf x) - Real.sqrt (G.Γ (Pn n) x)|) ∂G.μ :=
          lintegral_mono_ae (ae_restrict_of_ae (hpt n))
      _ = L + K * ∫⁻ x in E, ∫⁻ y, ENNReal.ofReal (G.p t x y) *
              ENNReal.ofReal |Real.sqrt (G.Γ (hn n) y) - Real.sqrt (G.Γ f y)| ∂G.μ ∂G.μ +
            ∫⁻ x in E, ENNReal.ofReal |Real.sqrt (G.Γ Pf x) - Real.sqrt (G.Γ (Pn n) x)| ∂G.μ := by
          refine (lintegral_add_right _ (hΔ' n)).trans ?_
          congr 1
          refine (lintegral_add_left (measurable_const.mul hPsm) _).trans ?_
          congr 1
          exact lintegral_const_mul _ (G.meas_Pk' ht (hΔm n))
      _ ≤ L + K * ((ε n) ^ (1 / 2 : ℝ) * (G.μ E) ^ (1 / 2 : ℝ)) +
            (ε n) ^ (1 / 2 : ℝ) * (G.μ E) ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by ring
  have hεlim : Tendsto (fun n => L + (K + 1) * ((ε n) ^ (1 / 2 : ℝ) * (G.μ E) ^ (1 / 2 : ℝ)))
      atTop (𝓝 (L + (K + 1) * ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (G.μ E) ^ (1 / 2 : ℝ)))) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ?_ (Or.inr (by simp [hKt])))
    exact ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_rpow_const.tendsto 0).comp hlim) (Or.inr hμE)
  have h := ge_of_tendsto' hεlim hbound
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_mul, mul_zero, add_zero] at h
  exact h

end DKernel

/-- `DKernel` with finite energy on `𝓕`. -/
structure CDKernel (X : Type*) [MetricSpace X] [MeasurableSpace X] extends DKernel X where
  /-- Finite energy: `𝓔(h,h) = ∫Γ(h) dμ < ∞` for `h ∈ 𝓕`. -/
  Fd_energy : ∀ h, Fd h → ∫⁻ x, ENNReal.ofReal (Γ h x) ∂μ < ⊤

namespace CDKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : CDKernel X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- On a finite measure space, `√Γ(h) ∈ L¹` for `h ∈ 𝓕` (Cauchy–Schwarz). -/
lemma sqrtΓ_integrable [IsFiniteMeasure G.μ] {h : X → ℝ} (hh : G.Fd h) :
    Integrable (fun y => Real.sqrt (G.Γ h y)) G.μ := by
  refine ⟨(G.Γ_measurable h).sqrt.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => Real.sqrt_nonneg _)]
  have hm : Measurable fun y => ENNReal.ofReal (Real.sqrt (G.Γ h y)) :=
    ENNReal.measurable_ofReal.comp (G.Γ_measurable h).sqrt
  have h1 := setLIntegral_le_sqrt (μ := G.μ) hm univ
  rw [Measure.restrict_univ] at h1
  have h2 : ∫⁻ y, ENNReal.ofReal (Real.sqrt (G.Γ h y)) ^ 2 ∂G.μ =
      ∫⁻ y, ENNReal.ofReal (G.Γ h y) ∂G.μ := lintegral_congr fun y => by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (G.Γ_nonneg _ _)]
  rw [h2] at h1
  refine h1.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (G.Fd_energy h hh).ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)

variable [CompactSpace X] [BorelSpace X]

/-- **Proposition `compact-abstract`(b)** for every `f ∈ 𝓕` and `t > 0`:
`√Γ(P_tf) ≤ K e^{-λ₁t} P_t√Γ(f)` a.e. -/
theorem compact_abstract_b_F {A δ θ t0 lam C : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A 0 δ)
    (ht0 : 0 < t0) (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hdec : G.toGradientKernel.KernelDecay (3 * t0 / 4) lam C) :
    ∃ K, 0 ≤ K ∧ ∀ t > 0, ∀ f : X → ℝ, G.Fd f →
      ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
        ENNReal.ofReal (K * Real.exp (-(lam * t))) *
          ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have : IsFiniteMeasure G.μ := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨K, hK, hb⟩ :=
    G.toDKernel.compact_abstract_b_all hA hδ hθ hθ4 hθA hLY ht0 hlam hC hdec
  refine ⟨K, hK, fun t ht f hf => G.toDKernel.density_ext ht _ ENNReal.ofReal_ne_top ?_ hf⟩
  intro h hh hM
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Eventually.of_forall fun z => isEmptyElim z
  have hct : Continuous (fun q : X × X => G.p t q.1 q.2) :=
    G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((t, q.1, q.2) : ℝ × X × X))
      (fun _ => ⟨ht, mem_univ _⟩)
  obtain ⟨q3, -, hq3⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hct.continuousOn
  have hΓh := G.sqrtΓ_integrable hh
  have hpint : ∀ z, Integrable (fun y => G.p t z y * Real.sqrt (G.Γ h y)) G.μ := by
    intro z
    refine (hΓh.const_mul (G.p t q3.1 q3.2)).mono'
      ((G.toGradientKernel.p_cont ht z).aestronglyMeasurable.mul hΓh.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G.pos t ht z y).le (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hq3 (mem_univ (z, y))) (Real.sqrt_nonneg _)
  filter_upwards [hb t ht h hh hM hΓh] with x hx
  have e1 : ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ h y)) ∂G.μ =
      ENNReal.ofReal (∫ y, G.p t x y * Real.sqrt (G.Γ h y) ∂G.μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hpint x)
      (Eventually.of_forall fun y => mul_nonneg (G.pos t ht x y).le (Real.sqrt_nonneg _))]
    exact lintegral_congr fun y => (ENNReal.ofReal_mul (G.pos t ht x y).le).symm
  rw [e1, ← ENNReal.ofReal_mul (mul_nonneg hK (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hx

end CDKernel

end LiYau
