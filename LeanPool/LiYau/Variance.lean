/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ThmC3

/-!
# Lemma `variance-subcommutation` and Theorem C, (v), (vi) ⇒ (iii)

* `VKernel` adds to `TKernel` the semigroup calculus for the quadratic case (`Φ(v) = v²`, `c = 0`)
  of Lemma `phi-interpolation` (`pair_deriv`, with the Γ-calculus rules `Γb_sq`, `Γb_mul` and the
  finiteness facts `P_Floc_L2`, `energy_P`), from which `var_deriv` (derivative step paired with
  `1_E`) is proved; the two endpoint limits
  (`var_lim0`, `var_limt`, now theorems from strong continuity in `L²`: `P_memLp`, `l2_cont0`,
  `l2_cont`), and `P_r f ∈ 𝓕` for bounded Borel `f` with
  compact support (`P_Fd`; with `𝓕 ⊆ 𝓕_loc(X)`, `Fd_Floc`, this gives `P_Floc`).
* `variance_sub`: Lemma `variance-subcommutation`,
  `2 (∫₀ᵗ κ⁻²) Γ(P_t f) ≤ P_t(f²) - (P_t f)²` a.e., under `Γ(P_s g) ≤
    κ(s)² P_sΓ(g)` for bounded Borel `g ∈ 𝓕`;
* `qBE2_of_qBE`: `√Γ(P_sg) ≤ c P_s√Γ(g)` ⇒ `Γ(P_sg) ≤ c² P_sΓ(g)` (Cauchy–Schwarz, mass ≤ 1);
* `variance_sub_sqrt`: the same under the quasi Bakry–Émery form of the hypothesis;
* `vq_to_wBE`, `vi_to_wBE`: Theorem C, (vi) ⇒ (iii) (weak Bakry–Émery part);
* `v_to_wBE`: Theorem C, (v) ⇒ (iii) (weak Bakry–Émery part; doubling is common to both).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


/-- Cauchy–Schwarz (Jensen) in `ℝ≥0∞` for a density of mass at most one:
`(∫ a g)² ≤ ∫ a g²`. -/
lemma lintegral_sq_le_of_mass {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a g : α → ℝ≥0∞} (ha : Measurable a) (hg : Measurable g) (h1 : ∫⁻ y, a y ∂μ ≤ 1) :
    (∫⁻ y, a y * g y ∂μ) ^ 2 ≤ ∫⁻ y, a y * g y ^ 2 ∂μ := by
  have e1 : ∫⁻ y, a y * g y ∂μ = ∫⁻ y, g y ∂(μ.withDensity a) :=
    (lintegral_withDensity_eq_lintegral_mul μ ha hg).symm
  have e2 : ∫⁻ y, a y * g y ^ 2 ∂μ = ∫⁻ y, g y ^ 2 ∂(μ.withDensity a) :=
    (lintegral_withDensity_eq_lintegral_mul μ ha (hg.pow_const 2)).symm
  have hν : μ.withDensity a univ ≤ 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact h1
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity a) Real.HolderConjugate.two_two
    hg.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_one] at hH
  have hsq : ∀ z : ℝ≥0∞, (z ^ (1 / 2 : ℝ)) ^ 2 = z := fun z => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [e1, e2]
  calc (∫⁻ y, g y ∂μ.withDensity a) ^ 2
      ≤ ((∫⁻ y, g y ^ 2 ∂μ.withDensity a) ^ (1 / 2 : ℝ) *
          (μ.withDensity a univ) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' hH 2
    _ = (∫⁻ y, g y ^ 2 ∂μ.withDensity a) * μ.withDensity a univ := by rw [mul_pow, hsq, hsq]
    _ ≤ (∫⁻ y, g y ^ 2 ∂μ.withDensity a) * 1 := by gcongr
    _ = _ := mul_one _

/-- `PoincareKernel` together with the quadratic interpolation identity (derivative form). -/
structure VarianceData (X : Type*) [MetricSpace X]
  [MeasurableSpace X] extends PoincareKernel X where
  /-- `𝓕 ⊆ 𝓕_loc(X)` (definition of `𝓕_loc`). -/
  Fd_Floc : ∀ h, Fd h → Floc univ h
  /-- `P_r f ∈ 𝓕` for bounded Borel `f` with compact support (`f ∈ L²`, and
  `P_r(L²) ⊆ Dom(L) ⊆ 𝓕` by analyticity of the semigroup [FOT, Lemma 1.3.3]). -/
  P_Fd : ∀ r > 0, ∀ f : X → ℝ, Measurable f → (∃ M, ∀ y, |f y| ≤ M) → HasCompactSupport f →
    Fd (fun x => ∫ y, p r x y * f y ∂μ)
  /-- `P_r g ∈ 𝓕 ⊆ 𝓕_loc(X)` for bounded Borel `g ∈ L²` (`P_r(L²) ⊆ Dom(L)` [FOT, Lemma 1.3.3]). -/
  P_Floc_L2 : ∀ r > 0, ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) →
    (∫⁻ y, ENNReal.ofReal (g y ^ 2) ∂μ) < ⊤ → Floc univ (fun x => ∫ y, p r x y * g y ∂μ)
  /-- Finite energy: `P_r f ∈ 𝓕`, so `∫Γ(P_r f) dμ < ∞` (bounded Borel `f` with compact support). -/
  energy_P : ∀ r > 0, ∀ f : X → ℝ, Measurable f → (∃ M, ∀ y, |f y| ≤ M) → HasCompactSupport f →
    (∫⁻ y, ENNReal.ofReal (Γ (fun x => ∫ z, p r x z * f z ∂μ) y) ∂μ) < ⊤
  /-- Γ-calculus, chain rule: `Γ(a, v²) = 2vΓ(a,v)` for bounded `a, v ∈ 𝓕_loc(X)` [FOT, §3.2]. -/
  Γb_sq : ∀ a v : X → ℝ, Floc univ a → Floc univ v → (∃ M, ∀ y, |a y| ≤ M) →
    (∃ M, ∀ y, |v y| ≤ M) → ∀ᵐ y ∂μ, Γb a (fun y => v y ^ 2) y = 2 * v y * Γb a v y
  /-- Γ-calculus, Leibniz rule: `Γ(av, v) = aΓ(v) + vΓ(a,v)` for bounded `a, v ∈ 𝓕_loc(X)`. -/
  Γb_mul : ∀ a v : X → ℝ, Floc univ a → Floc univ v → (∃ M, ∀ y, |a y| ≤ M) →
    (∃ M, ∀ y, |v y| ≤ M) →
    ∀ᵐ y ∂μ, Γb (fun y => a y * v y) v y = a y * Γ v y + v y * Γb a v y
  /-- Semigroup calculus in `L²` with integration by parts: for `a_s = P_s1_E` and
  `v_s = P_{t-s}f`, `∂ₛ⟨a_s, v_s²⟩ = ⟨La_s, v_s²⟩ - 2⟨a_sv_s, Lv_s⟩
  = ∫(2Γ(a_sv_s, v_s) - Γ(a_s, v_s²)) dμ` (`a_s, v_s ∈ Dom(L)` bounded, [FOT, Lemma 1.3.3]). -/
  pair_deriv : ∀ f : X → ℝ, Measurable f → (∃ M, ∀ y, |f y| ≤ M) → HasCompactSupport f →
    ∀ E : Set X, MeasurableSet E → μ E < ⊤ → ∀ t > 0, ∀ s ∈ Ioo 0 t,
    HasDerivAt (fun s => ∫ y, (∫ x in E, p s x y ∂μ) * (∫ z, p (t - s) y z * f z ∂μ) ^ 2 ∂μ)
      (∫ y, (2 * Γb (fun y => (∫ x in E, p s x y ∂μ) * ∫ z, p (t - s) y z * f z ∂μ)
          (fun y => ∫ z, p (t - s) y z * f z ∂μ) y -
        Γb (fun y => ∫ x in E, p s x y ∂μ) (fun y => (∫ z, p (t - s) y z * f z ∂μ) ^ 2) y) ∂μ) s
  /-- `P_r` maps bounded Borel functions of `L²` into `L²` (contraction, [FOT, §1.3]). -/
  P_memLp : ∀ r > 0, ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) → MemLp g 2 μ →
    MemLp (fun x => ∫ y, p r x y * g y ∂μ) 2 μ
  /-- Strong continuity of `P` in `L²` at `0` [FOT, Lemma 1.3.2]. -/
  l2_cont0 : ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) → MemLp g 2 μ →
    Tendsto (fun r => eLpNorm (fun x => ∫ y, p r x y * g y ∂μ - g x) 2 μ) (𝓝[>] 0) (𝓝 0)
  /-- Strong continuity of `r ↦ P_r g` in `L²` at `r₀ > 0`. -/
  l2_cont : ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) → MemLp g 2 μ → ∀ r0 > 0,
    Tendsto (fun r => eLpNorm (fun x => ∫ y, p r x y * g y ∂μ - ∫ y, p r0 x y * g y ∂μ) 2 μ)
      (𝓝 r0) (𝓝 0)

/-- The variance identities together with the kernel gradient machinery. -/
structure VKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends TKernel X, VarianceData X

/-- The Poincaré and variance data of the kernel. -/
add_decl_doc VKernel.toVarianceData

/-- Continuity of the `L²` pairing: if `a_i → a₀` and `b_i → b₀` in `L²`, then
`∫ a_i b_i → ∫ a₀ b₀`. -/
lemma tendsto_integral_mul_L2 {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {a b : ι → α → ℝ} {a0 b0 : α → ℝ} (ha : ∀ᶠ i in l, MemLp (a i) 2 μ)
    (hb : ∀ᶠ i in l, MemLp (b i) 2 μ) (ha0 : MemLp a0 2 μ) (hb0 : MemLp b0 2 μ)
    (hac : Tendsto (fun i => eLpNorm (a i - a0) 2 μ) l (𝓝 0))
    (hbc : Tendsto (fun i => eLpNorm (b i - b0) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, a i x * b i x ∂μ) l (𝓝 (∫ x, a0 x * b0 x ∂μ)) := by
  classical
  set a' : ι → α → ℝ := fun i => if MemLp (a i) 2 μ then a i else a0 with ha'def
  set b' : ι → α → ℝ := fun i => if MemLp (b i) 2 μ then b i else b0 with hb'def
  have ha' : ∀ i, MemLp (a' i) 2 μ := fun i => by
    by_cases h : MemLp (a i) 2 μ
    · simp only [ha'def, ite_eq_left h]; exact h
    · simp only [ha'def, ite_eq_right h]; exact ha0
  have hb' : ∀ i, MemLp (b' i) 2 μ := fun i => by
    by_cases h : MemLp (b i) 2 μ
    · simp only [hb'def, ite_eq_left h]; exact h
    · simp only [hb'def, ite_eq_right h]; exact hb0
  have hea : ∀ᶠ i in l, a' i = a i := ha.mono fun i h => by simp only [ha'def, ite_eq_left h]
  have heb : ∀ᶠ i in l, b' i = b i := hb.mono fun i h => by simp only [hb'def, ite_eq_left h]
  have hA : Tendsto (fun i => (ha' i).toLp (a' i)) l (𝓝 (ha0.toLp a0)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ ha' _ ha0).2
      (hac.congr' (hea.mono fun i h => by change _ = eLpNorm (a' i - a0) 2 μ; rw [h]))
  have hB : Tendsto (fun i => (hb' i).toLp (b' i)) l (𝓝 (hb0.toLp b0)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hb' _ hb0).2
      (hbc.congr' (heb.mono fun i h => by change _ = eLpNorm (b' i - b0) 2 μ; rw [h]))
  have key : ∀ (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
      @inner ℝ _ _ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have hI := Filter.Tendsto.inner (𝕜 := ℝ) hA hB
  simp only [key] at hI
  refine hI.congr' ?_
  filter_upwards [hea, heb] with i h1 h2
  rw [h1, h2]

namespace VarianceData

/-- `P_r f ∈ 𝓕 ⊆ 𝓕_loc(X)` for bounded Borel `f` with compact support. -/
theorem P_Floc {X : Type*} [MetricSpace X] [MeasurableSpace X] (G : VarianceData X) (r : ℝ)
    (hr : 0 < r) (f : X → ℝ) (hfm : Measurable f) (hfb : ∃ M, ∀ y, |f y| ≤ M)
    (hfc : HasCompactSupport f) : G.Floc univ (fun x => ∫ y, G.p r x y * f y ∂G.μ) :=
  G.Fd_Floc _ (G.P_Fd r hr f hfm hfb hfc)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : VarianceData X)

/-- `φ_E(s) = ⟨1_E, P_s (P_{t-s} f)²⟩`. -/
noncomputable def varφ (f : X → ℝ) (E : Set X) (t s : ℝ) : ℝ :=
  ∫ x in E, ∫ y, G.p s x y * (∫ z, G.p (t - s) y z * f z ∂G.μ) ^ 2 ∂G.μ ∂G.μ

/-- `L_E(s) = ⟨1_E, P_s Γ(P_{t-s} f)⟩` (in `ℝ≥0∞`). -/
noncomputable def varL (f : X → ℝ) (E : Set X) (t s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in E, ∫⁻ y, ENNReal.ofReal (G.p s x y) *
    ENNReal.ofReal (G.Γ (fun y => ∫ z, G.p (t - s) y z * f z ∂G.μ) y) ∂G.μ ∂G.μ

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma int_pf {t : ℝ} (ht : 0 < t) {f : X → ℝ} (hfm : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) (x : X) : Integrable (fun y => G.p t x y * f y) G.μ :=
  (G.integrable t ht x).mul_bdd hfm.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)

omit [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma abs_sq_le {f : X → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) (y : X) : |f y ^ 2| ≤ M ^ 2 := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- `(P_t f)² ≤ P_t(f²)` (Cauchy–Schwarz, sub-Markov). -/
lemma var_nonneg {t : ℝ} (ht : 0 < t) {f : X → ℝ} (hfm : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) (x : X) :
    (∫ y, G.p t x y * f y ∂G.μ) ^ 2 ≤ ∫ y, G.p t x y * f y ^ 2 ∂G.μ := by
  have i1 := G.int_pf ht hfm hM x
  have i2 := G.int_pf ht (hfm.pow_const 2) (abs_sq_le hM) x
  have i0 : Integrable (fun y => G.p t x y) G.μ := G.integrable t ht x
  have hm : ∫ y, G.p t x y ∂G.μ ≤ 1 := G.mass_le_one t ht x
  set c := ∫ y, G.p t x y * f y ∂G.μ with hc
  have key : ∫ y, (2 * c * (G.p t x y * f y) - c ^ 2 * G.p t x y) ∂G.μ ≤
      ∫ y, G.p t x y * f y ^ 2 ∂G.μ := by
    refine integral_mono ((i1.const_mul _).sub (i0.const_mul _)) i2 fun y => ?_
    have h0 := G.pos t ht x y
    nlinarith [mul_nonneg h0.le (sq_nonneg (f y - c))]
  rw [integral_sub (i1.const_mul _) (i0.const_mul _), integral_const_mul,
    integral_const_mul, ← hc] at key
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (sq_nonneg c)]

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- Cauchy–Schwarz for the measures `p_s(x,·)μ` and the sub-Markov bound (mass): the quasi
Bakry–Émery bound `√Γ(P_s g)(x) ≤ c P_s√Γ(g)(x)` implies `Γ(P_s g)(x) ≤ c² P_sΓ(g)(x)`
(paper, proof of Theorem C, (v) ⇒ (vi)). -/
lemma qBE2_of_qBE {s : ℝ} (hs : 0 < s) {c : ℝ} (hc : 0 ≤ c) (g : X → ℝ) (x : X)
    (hx : ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x)) ≤
      ENNReal.ofReal c *
        ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (Real.sqrt (G.Γ g y)) ∂G.μ) :
    ENNReal.ofReal (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x) ≤
      ENNReal.ofReal (c ^ 2) *
        ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (G.Γ g y) ∂G.μ := by
  have hmass : ∫⁻ y, ENNReal.ofReal (G.p s x y) ∂G.μ ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (G.integrable s hs x)
      (Eventually.of_forall fun y => (G.pos s hs x y).le)]
    exact ENNReal.ofReal_le_one.2 (G.mass_le_one s hs x)
  have hJ := lintegral_sq_le_of_mass (μ := G.μ) (a := fun y => ENNReal.ofReal (G.p s x y))
    (g := fun y => ENNReal.ofReal (Real.sqrt (G.Γ g y)))
    (ENNReal.measurable_ofReal.comp (G.p_cont hs x).measurable)
    (ENNReal.measurable_ofReal.comp (G.Γ_measurable _).sqrt) hmass
  have hsq : ∀ y, ENNReal.ofReal (Real.sqrt (G.Γ g y)) ^ 2 = ENNReal.ofReal (G.Γ g y) :=
    fun y => by rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (G.Γ_nonneg _ _)]
  simp only [hsq] at hJ
  calc ENNReal.ofReal (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x)
      = ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x)) ^ 2 := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (G.Γ_nonneg _ _)]
    _ ≤ (ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (G.p s x y) *
          ENNReal.ofReal (Real.sqrt (G.Γ g y)) ∂G.μ) ^ 2 := pow_le_pow_left' hx 2
    _ = ENNReal.ofReal (c ^ 2) * (∫⁻ y, ENNReal.ofReal (G.p s x y) *
          ENNReal.ofReal (Real.sqrt (G.Γ g y)) ∂G.μ) ^ 2 := by
        rw [mul_pow, ENNReal.ofReal_pow hc]
    _ ≤ _ := by gcongr

omit [ProperSpace X] [GeodesicSpace X] in
/-- `⟨1_E, P_s w⟩ = ⟨P_s 1_E, w⟩` for bounded Borel `w` and `μ(E) < ∞` (Fubini). -/
theorem var_fubini {s : ℝ} (hs : 0 < s) {w : X → ℝ} (hwm : Measurable w) {M : ℝ}
    (hM : ∀ y, |w y| ≤ M) (hM0 : 0 ≤ M) {E : Set X} (_hE : MeasurableSet E) (hEf : G.μ E < ⊤) :
    ∫ x in E, ∫ y, G.p s x y * w y ∂G.μ ∂G.μ = ∫ y, (∫ x in E, G.p s x y ∂G.μ) * w y ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have : IsFiniteMeasure (G.μ.restrict E) := isFiniteMeasure_restrict.2 hEf.ne
  have hjm : Measurable fun q : X × X => G.p s q.1 q.2 * w q.2 :=
    (G.toGradientKernel.p_joint hs).measurable.mul (hwm.comp measurable_snd)
  have hint : Integrable (fun q : X × X => G.p s q.1 q.2 * w q.2) ((G.μ.restrict E).prod G.μ) := by
    refine (integrable_prod_iff hjm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun x =>
      (G.int_pf hs hwm hM x), ?_⟩
    refine (integrable_const (M : ℝ)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (hjm.norm.stronglyMeasurable.integral_prod_right' (ν := G.μ)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ y, ‖G.p s x y * w y‖ ∂G.μ ≤ ∫ y, G.p s x y * M ∂G.μ := by
            refine integral_mono ((G.int_pf hs hwm hM x).norm) ((G.integrable s hs x).mul_const M)
              fun y => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.pos s hs x y)]
            exact mul_le_mul_of_nonneg_left (hM y) (G.pos s hs x y).le
        _ = (∫ y, G.p s x y ∂G.μ) * M := integral_mul_const _ _
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right (G.mass_le_one s hs x) hM0
        _ = M := one_mul M
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_mul_const]


omit [ProperSpace X] [GeodesicSpace X] in
/-- **Lemma `phi-interpolation`, `Φ(v) = v²`, `c = 0`, derivative step**: for `v_s = P_{t-s} f`
and `E` of finite measure, `s ↦ ⟨1_E, P_s(v_s²)⟩` is differentiable on `(0,t)` with derivative
`2⟨1_E, P_s Γ(v_s)⟩`, which is finite. From `pair_deriv`, `Γb_sq`, `Γb_mul` (the paper's
computation `-Γ(a, v²) + 2Γ(av, v) = 2aΓ(v)`), `var_fubini` and Tonelli. -/
theorem var_deriv (f : X → ℝ) (hfm : Measurable f) (hb : ∃ M, ∀ y, |f y| ≤ M)
    (hfc : HasCompactSupport f) (E : Set X) (hE : MeasurableSet E) (hEf : G.μ E < ⊤)
    (t : ℝ) (ht : t > 0) (s : ℝ) (hs : s ∈ Ioo 0 t) :
    (∫⁻ x in E, ∫⁻ y, ENNReal.ofReal (G.p s x y) *
        ENNReal.ofReal (G.Γ (fun y => ∫ z, G.p (t - s) y z * f z ∂G.μ) y) ∂G.μ ∂G.μ) ≠ ⊤ ∧
    HasDerivAt (fun s => ∫ x in E, ∫ y, G.p s x y * (∫ z, G.p (t - s) y z * f z ∂G.μ) ^ 2
        ∂G.μ ∂G.μ)
      (2 * (∫⁻ x in E, ∫⁻ y, ENNReal.ofReal (G.p s x y) *
        ENNReal.ofReal (G.Γ (fun y => ∫ z, G.p (t - s) y z * f z ∂G.μ) y) ∂G.μ ∂G.μ).toReal) s := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have : IsFiniteMeasure (G.μ.restrict E) := isFiniteMeasure_restrict.2 hEf.ne
  obtain ⟨M0, hM0⟩ := hb
  set M := max M0 0 with hMdef
  have hM : ∀ y, |f y| ≤ M := fun y => (hM0 y).trans (le_max_left _ _)
  have hM0' : 0 ≤ M := le_max_right _ _
  have hs0 : 0 < s := hs.1
  have hts : 0 < t - s := sub_pos.2 hs.2
  set v : X → ℝ := fun y => ∫ z, G.p (t - s) y z * f z ∂G.μ with hv
  set a : X → ℝ := fun y => ∫ x in E, G.p s x y ∂G.μ with ha
  have hvm : Measurable v := G.toGradientKernel.P_meas hts hfm
  have hvb : ∀ y, |v y| ≤ M := fun y => G.toGradientKernel.P_bound hts hM y
  -- `a = P_s 1_E`
  have hpsy : ∀ x y, G.p s x y = G.p s y x := fun x y => G.symm s x y
  have hae : a = fun y => ∫ x, G.p s y x * E.indicator (fun _ => (1 : ℝ)) x ∂G.μ := by
    funext y
    change (∫ x in E, G.p s x y ∂G.μ) = _
    rw [show (fun x => G.p s y x * E.indicator (fun _ => (1 : ℝ)) x) =
        E.indicator (fun x => G.p s y x) from funext fun x => by
          by_cases hx : x ∈ E <;> simp [hx], integral_indicator hE]
    exact setIntegral_congr_fun hE fun x _ => hpsy x y
  have ha0 : ∀ y, 0 ≤ a y := fun y => setIntegral_nonneg hE fun x _ => (G.pos s hs0 x y).le
  have ha1 : ∀ y, a y ≤ 1 := by
    intro y
    rw [hae]
    have := G.toGradientKernel.P_bound hs0 (f := E.indicator fun _ => (1 : ℝ)) (Mf := 1)
      (fun z => by by_cases hz : z ∈ E <;> simp [hz]) y
    exact (le_abs_self _).trans this
  have hab : ∀ y, |a y| ≤ 1 := fun y => by rw [abs_of_nonneg (ha0 y)]; exact ha1 y
  have ham : Measurable a := by
    rw [hae]
    exact G.toGradientKernel.P_meas hs0 (measurable_const.indicator hE)
  have haF : G.Floc univ a := by
    rw [hae]
    refine G.P_Floc_L2 s hs0 _ (measurable_const.indicator hE) ⟨1, fun z => by
      by_cases hz : z ∈ E <;> simp [hz]⟩ ?_
    calc (∫⁻ y, ENNReal.ofReal (E.indicator (fun _ => (1 : ℝ)) y ^ 2) ∂G.μ)
        = ∫⁻ y, E.indicator (fun _ => (1 : ℝ≥0∞)) y ∂G.μ := by
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ E <;> simp [hy]
      _ = G.μ E := by rw [lintegral_indicator hE]; simp
      _ < ⊤ := hEf
  have hvF : G.Floc univ v := G.P_Floc (t - s) hts f hfm ⟨M, hM⟩ hfc
  -- the derivative
  have hpair := G.pair_deriv f hfm ⟨M, hM⟩ hfc E hE hEf t ht s hs
  have hev : (fun s => ∫ x in E, ∫ y, G.p s x y * (∫ z, G.p (t - s) y z * f z ∂G.μ) ^ 2
        ∂G.μ ∂G.μ) =ᶠ[𝓝 s]
      fun s => ∫ y, (∫ x in E, G.p s x y ∂G.μ) * (∫ z, G.p (t - s) y z * f z ∂G.μ) ^ 2 ∂G.μ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
    have hts' : 0 < t - s' := sub_pos.2 hs'.2
    exact G.var_fubini hs'.1 ((G.toGradientKernel.P_meas hts' hfm).pow_const 2)
      (fun y => abs_sq_le (fun y => G.toGradientKernel.P_bound hts' hM y) y) (sq_nonneg M) hE hEf
  have hD : (∫ y, (2 * G.Γb (fun y => a y * v y) v y - G.Γb a (fun y => v y ^ 2) y) ∂G.μ) =
      2 * ∫ y, a y * G.Γ v y ∂G.μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [G.Γb_sq a v haF hvF ⟨1, hab⟩ ⟨M, hvb⟩,
      G.Γb_mul a v haF hvF ⟨1, hab⟩ ⟨M, hvb⟩] with y h1 h2
    rw [h1, h2]; ring
  -- `∫ a Γ(v) = ⟨1_E, P_sΓ(v)⟩` (Tonelli)
  have hΓm : Measurable (G.Γ v) := G.Γ_measurable v
  have hL : (∫⁻ x in E, ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (G.Γ v y) ∂G.μ ∂G.μ) =
      ∫⁻ y, ENNReal.ofReal (a y * G.Γ v y) ∂G.μ := by
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun y => ?_
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (ha0 y)]
      congr 1
      rw [ha, ofReal_integral_eq_lintegral_ofReal]
      · refine ((G.integrable s hs0 y).congr (Eventually.of_forall fun x => ?_)).integrableOn
        exact (hpsy x y).symm
      · exact Eventually.of_forall fun x => (G.pos s hs0 x y).le
    · exact ((ENNReal.measurable_ofReal.comp (G.toGradientKernel.p_joint hs0).measurable).mul
        (ENNReal.measurable_ofReal.comp (hΓm.comp measurable_snd))).aemeasurable
  have hfin : (∫⁻ y, ENNReal.ofReal (a y * G.Γ v y) ∂G.μ) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_)
      (G.energy_P (t - s) hts f hfm ⟨M, hM⟩ hfc)
    have := G.Γ_nonneg v y
    nlinarith [ha1 y, ha0 y]
  have hint : ∫ y, a y * G.Γ v y ∂G.μ =
      (∫⁻ y, ENNReal.ofReal (a y * G.Γ v y) ∂G.μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y =>
      mul_nonneg (ha0 y) (G.Γ_nonneg v y)) (ham.mul hΓm).aestronglyMeasurable
  refine ⟨by rw [hL]; exact hfin.ne, ?_⟩
  rw [hL, ← hint, ← hD]
  exact hpair.congr_of_eventuallyEq hev


omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- Bounded Borel functions with compact support are in `L²`. -/
lemma memLp_of_compact {f : X → ℝ} (hfm : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    (hfc : HasCompactSupport f) : MemLp f 2 G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hK := (hfc.measure_lt_top (μ := G.μ)).ne
  have hI : MemLp ((tsupport f).indicator fun _ => M) 2 G.μ :=
    memLp_indicator_const 2 (isClosed_tsupport f).measurableSet.nullMeasurableSet M (Or.inr hK)
  refine hI.of_le hfm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport f
  · rw [indicator_of_mem hy, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hM y).trans (le_abs_self M)
  · rw [image_eq_zero_of_notMem_tsupport hy, indicator_of_notMem hy]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma memLp_sq_of_bound {v : X → ℝ} (hv : MemLp v 2 G.μ) (hvm : Measurable v) {M : ℝ}
    (hM : ∀ y, |v y| ≤ M) : MemLp (fun y => v y ^ 2) 2 G.μ :=
  (hv.const_mul M).of_le (hvm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, abs_mul]
    have h0 := abs_nonneg (v y)
    nlinarith [hM y, abs_nonneg (M * v y), abs_mul M (v y), le_abs_self M])

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma eLpNorm_sq_sub_le {v w : X → ℝ} (hvm : Measurable v) (hwm : Measurable w) {M : ℝ}
    (hv : ∀ y, |v y| ≤ M) (hw : ∀ y, |w y| ≤ M) :
    eLpNorm ((fun y => v y ^ 2) - fun y => w y ^ 2) 2 G.μ ≤
      ENNReal.ofReal (2 * M) * eLpNorm (v - w) 2 G.μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hvm.pow_const 2).sub
    (hwm.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun y => ?_) 2
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [show v y ^ 2 - w y ^ 2 = (v y + w y) * (v y - w y) by ring, abs_mul]
  have h1 : |v y + w y| ≤ 2 * M := (abs_add_le _ _).trans (by linarith [hv y, hw y])
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- `∫_E p_s(·, y) = P_s 1_E(y)` (symmetry). -/
lemma setInt_eq_P' (s : ℝ) {E : Set X} (hE : MeasurableSet E) (y : X) :
    ∫ x in E, G.p s x y ∂G.μ = ∫ x, G.p s y x * E.indicator (fun _ => (1 : ℝ)) x ∂G.μ := by
  rw [show (fun x => G.p s y x * E.indicator (fun _ => (1 : ℝ)) x) =
      E.indicator (fun x => G.p s y x) from funext fun x => by
        by_cases hx : x ∈ E <;> simp [hx], integral_indicator hE]
  exact setIntegral_congr_fun hE fun x _ => G.symm s x y

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- `P_s 1_E` written as `∫_E p_s(·, y)` (symmetry). -/
lemma setInt_eq_P (s : ℝ) {E : Set X} (hE : MeasurableSet E) :
    (fun y => ∫ x in E, G.p s x y ∂G.μ) =
      fun y => ∫ x, G.p s y x * E.indicator (fun _ => (1 : ℝ)) x ∂G.μ := by
  funext y
  rw [show (fun x => G.p s y x * E.indicator (fun _ => (1 : ℝ)) x) =
      E.indicator (fun x => G.p s y x) from funext fun x => by
        by_cases hx : x ∈ E <;> simp [hx], integral_indicator hE]
  exact setIntegral_congr_fun hE fun x _ => G.symm s x y

omit [ProperSpace X] [GeodesicSpace X] in
/-- **Limit at `s ↓ 0`** of `⟨1_E, P_s(v_s²)⟩`, `v_s = P_{t-s}f` (strong continuity in `L²`:
fields `l2_cont0`, `l2_cont`, `P_memLp`; `var_fubini`, `tendsto_integral_mul_L2`). -/
theorem var_lim0 (f : X → ℝ) (hfm : Measurable f) (hb : ∃ M, ∀ y, |f y| ≤ M)
    (hfc : HasCompactSupport f) (E : Set X) (hE : MeasurableSet E) (hEf : G.μ E < ⊤)
    (t : ℝ) (ht : t > 0) :
    Tendsto (fun s => ∫ x in E, ∫ y, G.p s x y * (∫ z, G.p (t - s) y z * f z ∂G.μ) ^ 2 ∂G.μ ∂G.μ)
      (𝓝[>] 0) (𝓝 (∫ x in E, (∫ z, G.p t x z * f z ∂G.μ) ^ 2 ∂G.μ)) := by
  obtain ⟨M0, hM0⟩ := hb
  set M := max M0 0 with hMdef
  have hM : ∀ y, |f y| ≤ M := fun y => (hM0 y).trans (le_max_left _ _)
  have hMn : 0 ≤ M := le_max_right _ _
  have hfL := G.memLp_of_compact hfm hM hfc
  set v : ℝ → X → ℝ := fun r y => ∫ z, G.p r y z * f z ∂G.μ with hvdef
  set I : X → ℝ := E.indicator fun _ => (1 : ℝ) with hIdef
  have hIm : Measurable I := measurable_const.indicator hE
  have hIb : ∃ M, ∀ y, |I y| ≤ M := ⟨1, fun y => by by_cases hy : y ∈ E <;> simp [hIdef, hy]⟩
  have hIL : MemLp I 2 G.μ := memLp_indicator_const 2 hE.nullMeasurableSet 1 (Or.inr hEf.ne)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 t :=
    Ioo_mem_nhdsGT ht
  have haL : ∀ r > 0, MemLp (fun y => ∫ x in E, G.p r x y ∂G.μ) 2 G.μ := fun r hr => by
    rw [G.setInt_eq_P r hE]; exact G.P_memLp r hr I hIm hIb hIL
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∫ y, (fun y => ∫ x in E, G.p s x y ∂G.μ) y * (fun y => v (t - s) y ^ 2) y ∂G.μ =
      ∫ x in E, ∫ y, G.p s x y * (∫ z, G.p (t - s) y z * f z ∂G.μ) ^ 2 ∂G.μ ∂G.μ := by
    filter_upwards [hsmall] with s hs
    have hts : 0 < t - s := sub_pos.2 hs.2
    rw [G.var_fubini hs.1 ((G.toGradientKernel.P_meas hts hfm).pow_const 2)
      (fun y => abs_sq_le (fun y => G.toGradientKernel.P_bound hts hM y) y) (sq_nonneg M) hE hEf]
  have hlim : Tendsto (fun s => ∫ y, (fun y => ∫ x in E, G.p s x y ∂G.μ) y *
      (fun y => v (t - s) y ^ 2) y ∂G.μ) (𝓝[>] 0) (𝓝 (∫ y, I y * (v t y ^ 2) ∂G.μ)) := by
    have hvt : Tendsto (fun s : ℝ => t - s) (𝓝[>] 0) (𝓝 t) := by
      have : Tendsto (fun s : ℝ => t - s) (𝓝 0) (𝓝 (t - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      rw [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_integral_mul_L2 ?_ ?_ hIL
      (G.memLp_sq_of_bound (G.P_memLp t ht f hfm ⟨M, hM⟩ hfL) (G.toGradientKernel.P_meas ht hfm)
        (G.toGradientKernel.P_bound ht hM)) ?_ ?_
    · filter_upwards [hsmall] with s hs
      exact haL s hs.1
    · filter_upwards [hsmall] with s hs
      have hts : 0 < t - s := sub_pos.2 hs.2
      exact G.memLp_sq_of_bound (G.P_memLp _ hts f hfm ⟨M,
        hM⟩ hfL) (G.toGradientKernel.P_meas hts hfm)
        (G.toGradientKernel.P_bound hts hM)
    · refine (G.l2_cont0 I hIm hIb hIL).congr fun s => ?_
      congr 1
      funext x
      simp only [Pi.sub_apply]
      rw [G.setInt_eq_P' s hE x]
    · have h2 := (G.l2_cont f hfm ⟨M, hM⟩ hfL t ht).comp hvt
      have h3 : Tendsto (fun s => ENNReal.ofReal (2 * M) *
          eLpNorm ((fun x => ∫ y, G.p (t - s) x y * f y ∂G.μ) -
            fun x => ∫ y, G.p t x y * f y ∂G.μ) 2 G.μ) (𝓝[>] 0) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
          (a := ENNReal.ofReal (2 * M))
        rw [mul_zero] at this
        exact this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [hsmall] with s hs
      have hts : 0 < t - s := sub_pos.2 hs.2
      exact G.eLpNorm_sq_sub_le (G.toGradientKernel.P_meas hts hfm)
        (G.toGradientKernel.P_meas ht hfm)
        (G.toGradientKernel.P_bound hts hM) (G.toGradientKernel.P_bound ht hM)
  have htarget : ∫ y, I y * (v t y ^ 2) ∂G.μ = ∫ x in E, (∫ z, G.p t x z * f z ∂G.μ) ^ 2 ∂G.μ := by
    rw [← integral_indicator hE]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ E <;> simp [hIdef, hy, hvdef]
  rw [← htarget]
  exact hlim.congr' hev

omit [ProperSpace X] [GeodesicSpace X] in
/-- **Limit at `s ↑ t`** of `⟨1_E, P_s(v_s²)⟩`, `v_s = P_{t-s}f`: `⟨1_E, P_t(f²)⟩`. -/
theorem var_limt (f : X → ℝ) (hfm : Measurable f) (hb : ∃ M, ∀ y, |f y| ≤ M)
    (hfc : HasCompactSupport f) (E : Set X) (hE : MeasurableSet E) (hEf : G.μ E < ⊤)
    (t : ℝ) (ht : t > 0) :
    Tendsto (fun s => ∫ x in E, ∫ y, G.p s x y * (∫ z, G.p (t - s) y z * f z ∂G.μ) ^ 2 ∂G.μ ∂G.μ)
      (𝓝[<] t) (𝓝 (∫ x in E, ∫ z, G.p t x z * f z ^ 2 ∂G.μ ∂G.μ)) := by
  obtain ⟨M0, hM0⟩ := hb
  set M := max M0 0 with hMdef
  have hM : ∀ y, |f y| ≤ M := fun y => (hM0 y).trans (le_max_left _ _)
  have hMn : 0 ≤ M := le_max_right _ _
  have hfL := G.memLp_of_compact hfm hM hfc
  set v : ℝ → X → ℝ := fun r y => ∫ z, G.p r y z * f z ∂G.μ with hvdef
  set I : X → ℝ := E.indicator fun _ => (1 : ℝ) with hIdef
  have hIm : Measurable I := measurable_const.indicator hE
  have hIb : ∃ M, ∀ y, |I y| ≤ M := ⟨1, fun y => by by_cases hy : y ∈ E <;> simp [hIdef, hy]⟩
  have hIL : MemLp I 2 G.μ := memLp_indicator_const 2 hE.nullMeasurableSet 1 (Or.inr hEf.ne)
  have hsmall : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
  have haL : ∀ r > 0, MemLp (fun y => ∫ x in E, G.p r x y ∂G.μ) 2 G.μ := fun r hr => by
    rw [G.setInt_eq_P r hE]; exact G.P_memLp r hr I hIm hIb hIL
  have hev : ∀ᶠ s in 𝓝[<] t,
      ∫ y, (fun y => ∫ x in E, G.p s x y ∂G.μ) y * (fun y => v (t - s) y ^ 2) y ∂G.μ =
      ∫ x in E, ∫ y, G.p s x y * (∫ z, G.p (t - s) y z * f z ∂G.μ) ^ 2 ∂G.μ ∂G.μ := by
    filter_upwards [hsmall] with s hs
    have hts : 0 < t - s := sub_pos.2 hs.2
    rw [G.var_fubini hs.1 ((G.toGradientKernel.P_meas hts hfm).pow_const 2)
      (fun y => abs_sq_le (fun y => G.toGradientKernel.P_bound hts hM y) y) (sq_nonneg M) hE hEf]
  have hts0 : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun s : ℝ => t - s) (𝓝 t) (𝓝 (t - t)) :=
        (continuous_const.sub continuous_id).tendsto t
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.2 (show s < t from hs)
  have hlim : Tendsto (fun s => ∫ y, (fun y => ∫ x in E, G.p s x y ∂G.μ) y *
      (fun y => v (t - s) y ^ 2) y ∂G.μ) (𝓝[<] t)
      (𝓝 (∫ y, (fun y => ∫ x in E, G.p t x y ∂G.μ) y * f y ^ 2 ∂G.μ)) := by
    refine tendsto_integral_mul_L2 ?_ ?_ (haL t ht) (G.memLp_sq_of_bound hfL hfm hM) ?_ ?_
    · filter_upwards [hsmall] with s hs
      exact haL s hs.1
    · filter_upwards [hsmall] with s hs
      have hts : 0 < t - s := sub_pos.2 hs.2
      exact G.memLp_sq_of_bound (G.P_memLp _ hts f hfm ⟨M,
        hM⟩ hfL) (G.toGradientKernel.P_meas hts hfm)
        (G.toGradientKernel.P_bound hts hM)
    · refine ((G.l2_cont I hIm hIb hIL t ht).mono_left nhdsWithin_le_nhds).congr fun s => ?_
      congr 1
      funext x
      simp only [Pi.sub_apply]
      rw [G.setInt_eq_P' s hE x, G.setInt_eq_P' t hE x]
    · have h2 := (G.l2_cont0 f hfm ⟨M, hM⟩ hfL).comp hts0
      have h3 : Tendsto (fun s => ENNReal.ofReal (2 * M) *
          eLpNorm ((fun x => ∫ y, G.p (t - s) x y * f y ∂G.μ) - f) 2 G.μ) (𝓝[<] t) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
          (a := ENNReal.ofReal (2 * M))
        rw [mul_zero] at this
        exact this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [hsmall] with s hs
      have hts : 0 < t - s := sub_pos.2 hs.2
      exact G.eLpNorm_sq_sub_le (G.toGradientKernel.P_meas hts hfm) hfm
        (G.toGradientKernel.P_bound hts hM) hM
  have htarget : ∫ y, (fun y => ∫ x in E, G.p t x y ∂G.μ) y * f y ^ 2 ∂G.μ =
      ∫ x in E, ∫ z, G.p t x z * f z ^ 2 ∂G.μ ∂G.μ :=
    (G.var_fubini ht (hfm.pow_const 2) (fun y => abs_sq_le hM y) (sq_nonneg M) hE hEf).symm
  rw [← htarget]
  exact hlim.congr' hev

omit [ProperSpace X] [GeodesicSpace X] in
/-- **Lemma `variance-subcommutation`**: if `Γ(P_s g) ≤ κ(s)² P_sΓ(g)` for `0 < s < t` and
bounded Borel `g ∈ 𝓕_loc(X)`, then
`2 (∫₀ᵗ κ(s)⁻² ds) Γ(P_t f) ≤ P_t(f²) - (P_t f)²` a.e., for bounded Borel `f` with compact
support. -/
theorem variance_sub {t : ℝ} (ht : 0 < t) {κ : ℝ → ℝ} (hκ : ∀ s ∈ Ioo 0 t, 0 < κ s)
    (hκi : IntervalIntegrable (fun s => 1 / κ s ^ 2) volume 0 t)
    (hq : ∀ s ∈ Ioo 0 t, ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) → G.Fd g →
      ∀ᵐ x ∂G.μ, ENNReal.ofReal (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x) ≤
        ENNReal.ofReal (κ s ^ 2) *
          ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (G.Γ g y) ∂G.μ)
    {f : X → ℝ} (hfm : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfc : HasCompactSupport f) :
    ∀ᵐ x ∂G.μ, 2 * (∫ s in (0)..t, 1 / κ s ^ 2) * G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x ≤
      (∫ y, G.p t x y * f y ^ 2 ∂G.μ) - (∫ y, G.p t x y * f y ∂G.μ) ^ 2 := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hbdd : ∃ M, ∀ y, |f y| ≤ M := ⟨M, hM⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ∫ s in (0)..t, 1 / κ s ^ 2 := ⟨_, rfl⟩
  rw [← hK]
  have hK0 : 0 ≤ K := hK ▸ intervalIntegral.integral_nonneg ht.le fun s _ => by positivity
  have h2K : 0 ≤ 2 * K := by positivity
  -- pointwise: `Γ(P_t f) ≤ κ(s)² P_s Γ(P_{t-s} f)`
  have hpt : ∀ s ∈ Ioo 0 t, ∀ᵐ x ∂G.μ,
      ENNReal.ofReal (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x) ≤ ENNReal.ofReal (κ s ^ 2) *
        ∫⁻ y, ENNReal.ofReal (G.p s x y) *
          ENNReal.ofReal (G.Γ (fun y => ∫ z, G.p (t - s) y z * f z ∂G.μ) y) ∂G.μ := by
    intro s hs
    have hts : 0 < t - s := sub_pos.2 hs.2
    have hvm : Measurable (fun y => ∫ z, G.p (t - s) y z * f z ∂G.μ) :=
      G.toGradientKernel.P_meas hts hfm
    have hvb : ∀ y, |∫ z, G.p (t - s) y z * f z ∂G.μ| ≤ M := fun y =>
      G.toGradientKernel.P_bound hts hM y
    have hvF := G.P_Fd (t - s) hts f hfm hbdd hfc
    have hPv : (fun z => ∫ y, G.p s z y * (∫ w, G.p (t - s) y w * f w ∂G.μ) ∂G.μ) =
        fun z => ∫ y, G.p t z y * f y ∂G.μ := by
      funext z
      rw [G.toGradientKernel.P_semigroup hs.1 hts hfm hM z]
      have e : s + (t - s) = t := by ring
      rw [e]
    filter_upwards [hq s hs _ hvm ⟨M, hvb⟩ hvF] with x hx
    rw [hPv] at hx
    exact hx
  -- integrated form on sets of finite measure
  have hmain : (fun x => ENNReal.ofReal
      (2 * K * G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤ᵐ[G.μ]
      fun x => ENNReal.ofReal ((∫ y, G.p t x y * f y ^ 2 ∂G.μ) - (∫ y, G.p t x y
        * f y ∂G.μ) ^ 2) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (G.Γ_measurable _)))
      fun E hE hEf => ?_
    obtain ⟨J, hJ⟩ : ∃ J, J = ∫⁻ x in E,
        ENNReal.ofReal (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x) ∂G.μ := ⟨_, rfl⟩
    have hfield := fun s (hs : s ∈ Ioo 0 t) => G.var_deriv f hfm hbdd hfc E hE hEf t ht s hs
    have hJL : ∀ s ∈ Ioo 0 t, J ≤ ENNReal.ofReal (κ s ^ 2) * G.varL f E t s := by
      intro s hs
      rw [hJ, varL, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (ae_restrict_of_ae (hpt s hs))
    have hLfin : ∀ s ∈ Ioo 0 t, G.varL f E t s ≠ ⊤ := fun s hs => (hfield s hs).1
    have hs0 : t / 2 ∈ Ioo 0 t := ⟨half_pos ht, half_lt_self ht⟩
    have hJfin : J ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hLfin _ hs0)) (hJL _ hs0)
    have hDlow : ∀ s ∈ Ioo 0 t, 2 * J.toReal * (1 / κ s ^ 2) ≤ 2 * (G.varL f E t s).toReal := by
      intro s hs
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hLfin s hs))
        (hJL s hs)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h1
      have hk := pow_pos (hκ s hs) 2
      have : J.toReal * (1 / κ s ^ 2) ≤ (G.varL f E t s).toReal := by
        rw [mul_one_div, div_le_iff₀ hk]; linarith
      linarith
    -- the fundamental theorem of calculus with limits at the endpoints
    have hderiv : ∀ s ∈ Ioo 0 t,
        HasDerivAt (G.varφ f E t) (2 * (G.varL f E t s).toReal) s := fun s hs => (hfield s hs).2
    have hD0 : ∀ s ∈ Ioo 0 t, 0 ≤ 2 * (G.varL f E t s).toReal := fun s _ => by positivity
    have hlim0 : Tendsto (G.varφ f E t) (𝓝[>] 0)
        (𝓝 (∫ x in E, (∫ z, G.p t x z * f z ∂G.μ) ^ 2 ∂G.μ)) :=
      G.var_lim0 f hfm hbdd hfc E hE hEf t ht
    have hlimt : Tendsto (G.varφ f E t) (𝓝[<] t)
        (𝓝 (∫ x in E, ∫ z, G.p t x z * f z ^ 2 ∂G.μ ∂G.μ)) :=
      G.var_limt f hfm hbdd hfc E hE hEf t ht
    set F : ℝ → ℝ := update (update (G.varφ f E t) 0
      (∫ x in E, (∫ z, G.p t x z * f z ∂G.μ) ^ 2 ∂G.μ)) t
      (∫ x in E, ∫ z, G.p t x z * f z ^ 2 ∂G.μ ∂G.μ) with hF
    have hFd : ∀ s ∈ Ioo 0 t, HasDerivAt F (2 * (G.varL f E t s).toReal) s := by
      refine fun x hx => (hderiv x hx).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with _ hy
      rw [hF, update_of_ne hy.2.ne, update_of_ne hy.1.ne']
    have hFc : ContinuousOn F (Icc 0 t) := by
      rw [hF, continuousOn_update_iff, continuousOn_update_iff, Icc_sdiff_right, Ico_sdiff_left]
      refine ⟨⟨fun z hz => (hderiv z hz).continuousAt.continuousWithinAt, ?_⟩, ?_⟩
      · exact fun _ => hlim0.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
      · rintro -
        refine (hlimt.congr' ?_).mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
        filter_upwards [Ioo_mem_nhdsLT ht] with _ hz using (update_of_ne hz.1.ne' _ _).symm
    have hDi : IntegrableOn (fun s => 2 * (G.varL f E t s).toReal) (Ioc 0 t) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hFc hFd hD0
    have hDii : IntervalIntegrable (fun s => 2 * (G.varL f E t s).toReal) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hDi
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hderiv hDii
      hlim0 hlimt
    have hcmp : ∫ s in (0)..t, 2 * J.toReal * (1 / κ s ^ 2) ≤
        ∫ s in (0)..t, 2 * (G.varL f E t s).toReal :=
      intervalIntegral.integral_mono_on_of_le_Ioo ht.le (hκi.const_mul _) hDii hDlow
    rw [intervalIntegral.integral_const_mul, hftc, ← hK] at hcmp
    -- `b - a = ∫_E (P_t(f²) - (P_t f)²)`
    have hPm := G.toGradientKernel.P_meas ht hfm
    have hP2m := G.toGradientKernel.P_meas ht (hfm.pow_const 2)
    have hi1 : IntegrableOn (fun x => ∫ z, G.p t x z * f z ^ 2 ∂G.μ) E G.μ :=
      IntegrableOn.of_bound hEf hP2m.aestronglyMeasurable (M ^ 2)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact G.toGradientKernel.P_bound ht (abs_sq_le hM) x)
    have hi2 : IntegrableOn (fun x => (∫ z, G.p t x z * f z ∂G.μ) ^ 2) E G.μ :=
      IntegrableOn.of_bound hEf (hPm.pow_const 2).aestronglyMeasurable (M ^ 2)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (G.toGradientKernel.P_bound ht hM x) 2)
    have hsub : (∫ x in E, ∫ z, G.p t x z * f z ^ 2 ∂G.μ ∂G.μ) -
        ∫ x in E, (∫ z, G.p t x z * f z ∂G.μ) ^ 2 ∂G.μ =
        ∫ x in E, ((∫ y, G.p t x y * f y ^ 2 ∂G.μ) - (∫ y, G.p t x y * f y ∂G.μ) ^ 2) ∂G.μ :=
      (integral_sub hi1 hi2).symm
    have hVnn : 0 ≤ᵐ[G.μ.restrict E] fun x =>
        (∫ y, G.p t x y * f y ^ 2 ∂G.μ) - (∫ y, G.p t x y * f y ∂G.μ) ^ 2 :=
      Eventually.of_forall fun x => sub_nonneg.2 (G.var_nonneg ht hfm hM x)
    calc ∫⁻ x in E, ENNReal.ofReal
          (2 * K * G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x) ∂G.μ
        = ENNReal.ofReal (2 * K) * J := by
          rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [ENNReal.ofReal_mul h2K]
      _ = ENNReal.ofReal (2 * J.toReal * K) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hJfin]
          rw [← ENNReal.ofReal_mul h2K]; congr 1; ring
      _ ≤ ENNReal.ofReal (∫ x in E, ((∫ y, G.p t x y * f y ^ 2 ∂G.μ) -
            (∫ y, G.p t x y * f y ∂G.μ) ^ 2) ∂G.μ) :=
          ENNReal.ofReal_le_ofReal (hcmp.trans_eq hsub)
      _ = _ := ofReal_integral_eq_lintegral_ofReal (hi1.sub hi2) hVnn
  filter_upwards [hmain] with x hx
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (G.var_nonneg ht hfm hM x))).1 hx

omit [ProperSpace X] [GeodesicSpace X] in
/-- Lemma `variance-subcommutation` under the quasi Bakry–Émery form
`√Γ(P_s g) ≤ κ(s) P_s√Γ(g)` of the hypothesis (reduced to the quadratic form by `qBE2_of_qBE`). -/
theorem variance_sub_sqrt {t : ℝ} (ht : 0 < t) {κ : ℝ → ℝ} (hκ : ∀ s ∈ Ioo 0 t, 0 < κ s)
    (hκi : IntervalIntegrable (fun s => 1 / κ s ^ 2) volume 0 t)
    (hq : ∀ s ∈ Ioo 0 t, ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) → G.Fd g →
      ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x)) ≤
        ENNReal.ofReal (κ s) *
          ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (Real.sqrt (G.Γ g y)) ∂G.μ)
    {f : X → ℝ} (hfm : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfc : HasCompactSupport f) :
    ∀ᵐ x ∂G.μ, 2 * (∫ s in (0)..t, 1 / κ s ^ 2) * G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x ≤
      (∫ y, G.p t x y * f y ^ 2 ∂G.μ) - (∫ y, G.p t x y * f y ∂G.μ) ^ 2 :=
  G.variance_sub ht hκ hκi (fun s hs g hgm hgb hgF => (hq s hs g hgm hgb hgF).mono fun x hx =>
    G.qBE2_of_qBE hs.1 (hκ s hs).le g x hx) hfm hM hfc

omit [ProperSpace X] [GeodesicSpace X] in
/-- Weak Bakry–Émery bound from the quadratic estimate: if `Γ(P_s g) ≤ C² P_sΓ(g)` for
`0 < s ≤ R₀²` and bounded Borel `g ∈ 𝓕_loc(X)`, then
`‖√Γ(P_t g)‖_∞ ≤ (C/√2)/√t ‖g‖_∞` for `0 < t ≤ R₀²` and bounded Borel `g` with compact support. -/
theorem vq_to_wBE {R0 C : ℝ} (hC : 0 < C)
    (hq : ∀ s : ℝ, 0 < s → s ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) →
      G.Fd g → ∀ᵐ x ∂G.μ,
        ENNReal.ofReal (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x) ≤
        ENNReal.ofReal (C ^ 2) *
          ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (G.Γ g y) ∂G.μ)
    {t : ℝ} (ht : 0 < t) (htR : t ≤ R0 ^ 2) {g : X → ℝ} (hgm : Measurable g) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hgc : HasCompactSupport g) :
    ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
      C / Real.sqrt 2 / Real.sqrt t * M := by
  have hv := G.variance_sub ht (κ := fun _ => C) (fun _ _ => hC)
    (intervalIntegrable_const) (fun s hs => hq s hs.1 (hs.2.le.trans htR)) hgm hM hgc
  beta_reduce at hv
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hv
  filter_upwards [hv] with z hz
  have h1 : ∫ y, G.p t z y * g y ^ 2 ∂G.μ ≤ M ^ 2 :=
    (abs_le.1 (G.toGradientKernel.P_bound ht (abs_sq_le hM) z)).2
  have hsq := sq_nonneg (∫ y, G.p t z y * g y ∂G.μ)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
  set Γz := G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z with hΓz
  have hc2 : C ^ 2 * (1 / C ^ 2) = 1 := mul_one_div_cancel (by positivity)
  have hz' : 2 * t * Γz ≤ C ^ 2 * M ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left (hz.trans (by linarith : _ ≤ M ^ 2)) (sq_nonneg C)
    have e2 : C ^ 2 * (2 * (t * (1 / C ^ 2)) * Γz) = 2 * t * Γz := by
      calc C ^ 2 * (2 * (t * (1 / C ^ 2)) * Γz) = 2 * t * Γz * (C ^ 2 * (1 / C ^ 2)) := by ring
        _ = 2 * t * Γz := by rw [hc2, mul_one]
    linarith
  have hK : 0 ≤ C / Real.sqrt 2 / Real.sqrt t * M := mul_nonneg (by positivity) hM0
  have hΓle : Γz ≤ (C / Real.sqrt 2 / Real.sqrt t * M) ^ 2 := by
    have e : (C / Real.sqrt 2 / Real.sqrt t * M) ^ 2 = C ^ 2 * M ^ 2 / (2 * t) := by
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt ht.le]; ring
    rw [e, le_div_iff₀ (by positivity)]; linarith
  exact (Real.sqrt_le_sqrt hΓle).trans_eq (Real.sqrt_sq hK)

omit [ProperSpace X] [GeodesicSpace X] in
/-- **Theorem C, (v) ⇒ (iii)** (weak Bakry–Émery part): if `√Γ(P_s g) ≤ C P_s√Γ(g)` for
`0 < s ≤ R₀²` and bounded Borel `g ∈ 𝓕_loc(X)`, then
`‖√Γ(P_t g)‖_∞ ≤ (C/√2)/√t ‖g‖_∞` for `0 < t ≤ R₀²` and bounded Borel `g` with compact support. -/
theorem v_to_wBE {R0 C : ℝ} (hC : 0 < C)
    (hq : ∀ s : ℝ, 0 < s → s ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) →
      G.Fd g → ∀ᵐ x ∂G.μ,
        ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x)) ≤
        ENNReal.ofReal C *
          ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (Real.sqrt (G.Γ g y)) ∂G.μ)
    {t : ℝ} (ht : 0 < t) (htR : t ≤ R0 ^ 2) {g : X → ℝ} (hgm : Measurable g) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hgc : HasCompactSupport g) :
    ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
      C / Real.sqrt 2 / Real.sqrt t * M :=
  G.vq_to_wBE hC (fun s hs hsR g hgm hgb hgF => (hq s hs hsR g hgm hgb hgF).mono fun x hx =>
    G.qBE2_of_qBE hs hC.le g x hx) ht htR hgm hM hgc

omit [ProperSpace X] [GeodesicSpace X] in
/-- **Theorem C, (vi) ⇒ (iii)** (weak Bakry–Émery part): if `Γ(P_s g) ≤ C P_sΓ(g)` for
`0 < s ≤ R₀²` and bounded Borel `g ∈ 𝓕_loc(X)`, then
`‖√Γ(P_t g)‖_∞ ≤ (√C/√2)/√t ‖g‖_∞` for `0 < t ≤ R₀²` and bounded Borel `g` with compact support
(Lemma `variance-subcommutation` with `κ ≡ √C`). -/
theorem vi_to_wBE {R0 C : ℝ} (hC : 0 < C)
    (hq : ∀ s : ℝ, 0 < s → s ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → (∃ M, ∀ y, |g y| ≤ M) →
      G.Fd g → ∀ᵐ x ∂G.μ,
        ENNReal.ofReal (G.Γ (fun z => ∫ y, G.p s z y * g y ∂G.μ) x) ≤
        ENNReal.ofReal C *
          ∫⁻ y, ENNReal.ofReal (G.p s x y) * ENNReal.ofReal (G.Γ g y) ∂G.μ)
    {t : ℝ} (ht : 0 < t) (htR : t ≤ R0 ^ 2) {g : X → ℝ} (hgm : Measurable g) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hgc : HasCompactSupport g) :
    ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
      Real.sqrt C / Real.sqrt 2 / Real.sqrt t * M :=
  G.vq_to_wBE (Real.sqrt_pos.2 hC) (fun s hs hsR g hgm hgb hgF => by
    rw [Real.sq_sqrt hC.le]; exact hq s hs hsR g hgm hgb hgF) ht htR hgm hM hgc

end VarianceData

end LiYau
