/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Variance

/-!
# Theorem B(b) for all `f ∈ 𝓕` (Step 3 of the proof of Theorem `main-semigroup-gradient`)

`√Γ(P_tf) ≤ C e^{CΛt} P_t√Γ(f)` a.e. for every `f ∈ 𝓕` and `t > 0`, by density of bounded
functions in `𝓕` (the form is regular). The literature inputs are the fields of `DKernel`:
`𝓕 ⊆ L² ∩ 𝓕_loc`, `𝓕` is a linear space, `P_t` maps `𝓕` to `𝓕` and does not increase the
energy (spectral theorem), bounded elements are dense in `𝓕` for the energy, and the
Γ-calculus inequality `|√Γ(a) - √Γ(b)| ≤ √Γ(a - b)` [FOT, §3.2].

The paper's limit argument (`L²` convergence of both sides) is done on sets of finite measure in
`ℝ≥0∞`, with the `L²`-contraction of `P_t` (`P_contraction`) and Cauchy–Schwarz on the set
(`setLIntegral_le_sqrt`); no subsequence is needed.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


/-- Cauchy–Schwarz on a set: `∫_E u ≤ (∫ u²)^{1/2} μ(E)^{1/2}`. -/
lemma setLIntegral_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ≥0∞}
    (hu : Measurable u) (E : Set α) :
    ∫⁻ x in E, u x ∂μ ≤ (∫⁻ x, u x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ E) ^ (1 / 2 : ℝ) := by
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict E) Real.HolderConjugate.two_two
    hu.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_one,
    Measure.restrict_apply_univ] at hH
  refine hH.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)

/-- `TKernel` with the density of bounded functions in `𝓕`. -/
structure DKernel (X : Type*) [MetricSpace X] [MeasurableSpace X] extends TKernel X where
  /-- Elements of `𝓕` are Borel and square integrable. -/
  Fd_L2 : ∀ h, Fd h → Measurable h ∧ Integrable (fun x => h x ^ 2) μ
  /-- `𝓕 ⊆ 𝓕_loc(X)`. -/
  Fd_Floc : ∀ h, Fd h → Floc univ h
  /-- `𝓕` is a linear space. -/
  Fd_sub : ∀ a b, Fd a → Fd b → Fd fun x => a x - b x
  /-- `P_t(𝓕) ⊆ 𝓕` and `𝓔(P_th) ≤ 𝓔(h)` (spectral theorem). -/
  Fd_P : ∀ t > 0, ∀ h, Fd h → Fd (fun x => ∫ y, p t x y * h y ∂μ) ∧
    ∫⁻ x, ENNReal.ofReal (Γ (fun x => ∫ y, p t x y * h y ∂μ) x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (Γ h x) ∂μ
  /-- Regularity: bounded elements are dense in `𝓕` (`𝓕 ∩ C_c(X)` is dense [FOT, §1.1]). -/
  dense : ∀ h, Fd h → ∃ hn : ℕ → X → ℝ, (∀ n, Fd (hn n) ∧ ∃ M, ∀ y, |hn n y| ≤ M) ∧
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (Γ (fun x => hn n x - h x) x) ∂μ) atTop (𝓝 0)

namespace DKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : DKernel X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- Γ-calculus: `|√Γ(a) - √Γ(b)| ≤ √Γ(a - b)` for `a, b ∈ 𝓕` (subadditivity of `√Γ` and
`Γ(-f) = Γ(f)`). -/
theorem Γ_lip (a b : X → ℝ) (ha : G.Fd a) (hb : G.Fd b) : ∀ᵐ z ∂G.μ,
    |Real.sqrt (G.Γ a z) - Real.sqrt (G.Γ b z)| ≤ Real.sqrt (G.Γ (fun x => a x - b x) z) := by
  have hfa := G.Fd_Floc a ha
  have hfb := G.Fd_Floc b hb
  have hd := G.tk_lin 1 (-1) hfa hfb
  have e : (fun z => (1 : ℝ) * a z + -1 * b z) = fun z => a z - b z := funext fun z => by ring
  rw [e] at hd
  have hneg := (G.tk_smul _ (-1) hd).2
  have e2 : (fun z => (-1 : ℝ) * (a z - b z)) = fun z => b z - a z := funext fun z => by ring
  rw [e2] at hneg
  filter_upwards [G.sqrt_sub_le hfa hfb, G.sqrt_sub_le hfb hfa, hneg] with z h1 h2 h3
  rw [h3, neg_one_sq, one_mul] at h2
  rw [abs_le]; constructor <;> linarith

omit [ProperSpace X] [GeodesicSpace X] in
/-- Measurability of `x ↦ ∫⁻ p_s(x,y) k(y)`. -/
lemma meas_Pk' {s : ℝ} (hs : 0 < s) {k : X → ℝ≥0∞} (hk : Measurable k) :
    Measurable fun x => ∫⁻ y, ENNReal.ofReal (G.p s x y) * k y ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  exact ((ENNReal.measurable_ofReal.comp (G.toTKernel.p_joint hs).measurable).mul
    (hk.comp measurable_snd)).lintegral_prod_right'

omit [ProperSpace X] [GeodesicSpace X] in
/-- `P_t` is a contraction of `L²` (on nonnegative functions, in `ℝ≥0∞`). -/
lemma P_contraction {t : ℝ} (ht : 0 < t) {k : X → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (G.p t x y) * k y ∂G.μ) ^ 2 ∂G.μ ≤ ∫⁻ y, k y ^ 2 ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hmass : ∀ x, ∫⁻ y, ENNReal.ofReal (G.p t x y) ∂G.μ ≤ 1 := fun x => by
    rw [← ofReal_integral_eq_lintegral_ofReal (G.integrable t ht x)
      (Eventually.of_forall fun y => (G.pos t ht x y).le)]
    exact ENNReal.ofReal_le_one.2 (G.mass_le_one t ht x)
  have hpm : Measurable fun q : X × X => ENNReal.ofReal (G.p t q.1 q.2) :=
    ENNReal.measurable_ofReal.comp (G.toTKernel.p_joint ht).measurable
  calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal (G.p t x y) * k y ∂G.μ) ^ 2 ∂G.μ
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (G.p t x y) * k y ^ 2 ∂G.μ ∂G.μ :=
        lintegral_mono fun x => lintegral_sq_le_of_mass
          (ENNReal.measurable_ofReal.comp (G.p_cont ht x).measurable) hk (hmass x)
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (G.p t x y) * k y ^ 2 ∂G.μ ∂G.μ :=
        lintegral_lintegral_swap (hpm.mul ((hk.pow_const 2).comp measurable_snd)).aemeasurable
    _ = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (G.p t y x) ∂G.μ) * k y ^ 2 ∂G.μ := by
        refine lintegral_congr fun y => ?_
        have hm : Measurable fun x => ENNReal.ofReal (G.p t y x) :=
          ENNReal.measurable_ofReal.comp (G.p_cont ht y).measurable
        rw [← lintegral_mul_const _ hm]
        exact lintegral_congr fun x => by rw [G.symm t x y]
    _ ≤ ∫⁻ y, 1 * k y ^ 2 ∂G.μ :=
      lintegral_mono fun y => mul_le_mul_of_nonneg_right (hmass y) zero_le
    _ = _ := by simp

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

/-- **Theorem B(b) for all `f ∈ 𝓕`** (Theorem `main-semigroup-gradient`, Step 3):
`√Γ(P_tf) ≤ C e^{CΛt} P_t√Γ(f)` a.e. -/
theorem theoremB_F [BorelSpace X] {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) {f : X → ℝ} (hf : G.Fd f) :
    ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
      ENNReal.ofReal (TKernel.CB A δ θ * Real.exp (TKernel.CB A δ θ * (Λ * t))) *
        ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  refine G.density_ext ht _ ENNReal.ofReal_ne_top ?_ hf
  intro h hF ⟨M, hM⟩
  exact G.toTKernel.theoremB hA hΛ hδ hθ hθ4 hθA hLY ht
    (G.Fd_L2 h hF).1 (G.Fd_Floc h hF) hM

end DKernel

end LiYau
