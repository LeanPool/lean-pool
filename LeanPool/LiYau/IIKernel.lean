/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ChengYau

/-!
# Theorem C, (ii) ⇒ (PE): setting and first steps (paper, Section 6.5, `sec:rev-ii`)

`IIKernel` adds to `CYKernel` the facts of Dirichlet form theory used in Proposition
`local-poisson`:
* `Poisson_Floc`, `Poisson_lin`, `Poisson_const`, `Poisson_ae`: weak solutions lie in `𝓕_loc`,
  form a linear space containing the constants, and depend only on the a.e. class;
* `Γ_ae` (theorem): `Γ` depends only on the a.e. class on open sets;
* `local_ndl`: Lemma `local-PHI`(b), the near-diagonal lower bound under (VD)+(P) [HSC01];
* `harm_cont`: weakly harmonic functions have continuous versions (Lemma `local-PHI`(a));
* `pU_ck`, `gU`, `gU_mass`, `green_op`: Chapman–Kolmogorov for the killed kernel, the Green
  kernel `g^U = ∫₀^∞ p^U_t dt`, and `G^U = (-L^U)⁻¹` on a ball with `P^U_T1_U ≤ θ < 1`.

Theorems `green_mass` (`∫₀^∞P^U_t1_U dt ≤ T/(1-θ)`) and `green` (**Step 1 of Proposition
`local-poisson`**: `h = f + G^U(Lf)` is harmonic on `U` and `|h - f| ≤ T‖Lf‖_∞/(1-θ)`).

Proved here: `ae_le_on_open` (a.e. bounds of continuous functions hold everywhere on open sets),
`exists_at_dist`, `lipschitz_along` (local-to-global Lipschitz bound along a curve in an open set),
`kill_mass` (Step 1 of Proposition `local-poisson`: `P^U_{s²}1_U ≤ 1 - c_n/c³`), and
`bounded_CY` (Step 2: `√Γ(v) ≤ 2C‖v‖_∞/s` for bounded continuous harmonic `v`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


/-- A continuous function on an open set which is a.e. bounded there is bounded everywhere on
the set (full support). -/
lemma ae_le_on_open {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {U : Set X} (hU : IsOpen U) {h : X → ℝ}
    (hc : ContinuousOn h U) {K : ℝ} (hK : ∀ᵐ x ∂μ, x ∈ U → |h x| ≤ K) :
    ∀ x ∈ U, |h x| ≤ K := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hW : IsOpen (U ∩ (fun y => |h y|) ⁻¹' Ioi K) :=
    (hc.abs).isOpen_inter_preimage hU isOpen_Ioi
  have hpos : 0 < μ (U ∩ (fun y => |h y|) ⁻¹' Ioi K) := hW.measure_pos μ ⟨x, hx, hlt⟩
  have h0 : μ (U ∩ (fun y => |h y|) ⁻¹' Ioi K) = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine (measure_mono fun y hy => ?_).trans (le_of_eq (ae_iff.1 hK))
    simp only [mem_ofPred_eq, not_imp, not_le]
    exact ⟨hy.1, hy.2⟩
  exact hpos.ne' h0

/-- In a geodesic space, every distance `a ≤ d(x,y)` is attained from `x`. -/
lemma exists_at_dist {X : Type*} [MetricSpace X] [GeodesicSpace X] (x y : X) {a : ℝ}
    (ha : 0 ≤ a) (hay : a ≤ dist x y) : ∃ z, dist x z = a := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := GeodesicSpace.exists_curve x y
  have hD0 : 0 ≤ dist x y := dist_nonneg
  have hγc : Continuous γ := by
    refine (LipschitzWith.of_dist_le_mul (K := (dist x y).toNNReal) fun a b => ?_).continuous
    rw [Real.coe_toNNReal _ hD0, Real.dist_eq]; exact hγ a b
  have hφ : ContinuousOn (fun t => dist x (γ t)) (Icc 0 1) :=
    (continuous_const.dist hγc).continuousOn
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hφ
    (show a ∈ Icc ((fun t => dist x (γ t)) 0) ((fun t => dist x (γ t)) 1) by
      simp only [hγ0, hγ1, dist_self]; exact ⟨ha, hay⟩)
  exact ⟨γ t, ht⟩

/-- One direction of `lipschitz_along`. -/
lemma lipschitz_along_aux {X : Type*} [MetricSpace X] [GeodesicSpace X] {f : X → ℝ} {K : ℝ}
    (hK : 0 ≤ K) {U : Set X}
    (hloc : ∀ x ∈ U, ∀ k : NNReal, K < k → ∃ V ∈ 𝓝 x, LipschitzOnWith k f V)
    (x y : X) (hxy : closedBall y (dist x y) ⊆ U) : f x - f y ≤ K * dist x y := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := GeodesicSpace.exists_curve y x
  set D := dist y x with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hγU : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ U := fun r hr => hxy (by
    rw [mem_closedBall, dist_comm x y]
    have h1 := hγ r 0
    rw [hγ0, sub_zero, abs_of_nonneg hr.1] at h1
    calc dist (γ r) y ≤ D * r := h1
      _ ≤ D := by nlinarith [hr.2])
  have hfc : ∀ z ∈ U, ContinuousAt f z := fun z hz => by
    obtain ⟨V, hV, hL⟩ := hloc z hz (K + 1).toNNReal
      (by rw [Real.coe_toNNReal _ (by linarith)]; linarith)
    exact hL.continuousOn.continuousAt hV
  have hγc : Continuous γ := by
    refine (LipschitzWith.of_dist_le_mul (K := D.toNNReal) fun a b => ?_).continuous
    rw [Real.coe_toNNReal _ hD0, Real.dist_eq]; exact hγ a b
  set φ : ℝ → ℝ := fun r => f (γ r) with hφ
  have hφc : ContinuousOn φ (Icc 0 1) := fun r hr =>
    ((hfc _ (hγU r hr)).comp hγc.continuousAt).continuousWithinAt
  set B : ℝ → ℝ := fun r => φ 0 + K * D * r with hB
  have hBc : ContinuousOn B (Icc 0 1) := by rw [hB]; fun_prop
  have hBd : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivWithinAt B (K * D) (Ici r) r := fun r _ =>
    (((hasDerivAt_id' r).const_mul (K * D)).const_add (φ 0)).hasDerivWithinAt.congr_deriv
      (mul_one _)
  have hbound : ∀ r ∈ Ico (0 : ℝ) 1, ∀ ρ, K * D < ρ → ∃ᶠ z in 𝓝[>] r, slope φ r z < ρ := by
    intro r hr ρ hρ
    set ε := (ρ - K * D) / (D + 1) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    have hkD : (K + ε) * D < ρ := by
      have : ε * D < ρ - K * D := by
        rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      nlinarith
    obtain ⟨V, hV, hL⟩ := hloc (γ r) (hγU r (Ico_subset_Icc_self hr)) (K + ε).toNNReal
      (by rw [Real.coe_toNNReal _ (by linarith)]; linarith)
    obtain ⟨e, he, heV⟩ := Metric.mem_nhds_iff.1 hV
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT (show r < r + e / (D + 1) by
      have : 0 < e / (D + 1) := div_pos he (by linarith)
      linarith)] with z hz
    have hzr : 0 < z - r := sub_pos.2 hz.1
    have hdz : dist (γ z) (γ r) ≤ D * (z - r) := by
      have := hγ z r; rwa [abs_of_pos hzr] at this
    have hzV : γ z ∈ V := heV (by
      rw [mem_ball]
      have h2 : z - r < e / (D + 1) := by linarith [hz.2]
      have h3 : D * (z - r) < e := by
        rw [lt_div_iff₀ (by linarith)] at h2; nlinarith
      linarith)
    have hrV : γ r ∈ V := heV (mem_ball_self he)
    have h4 := hL.dist_le_mul (γ z) hzV (γ r) hrV
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq] at h4
    rw [slope_def_field, div_lt_iff₀ hzr]
    have h5 : φ z - φ r ≤ (K + ε) * (D * (z - r)) :=
      (le_abs_self _).trans (h4.trans (mul_le_mul_of_nonneg_left hdz (by linarith)))
    nlinarith
  have hcomp := image_le_of_liminf_slope_right_le_deriv_boundary hφc
    (by simp only [hB, mul_zero, add_zero, le_refl]) hBc hBd
    hbound (right_mem_Icc.2 zero_le_one)
  simp only [hφ, hB, hγ0, hγ1, mul_one] at hcomp
  rw [dist_comm]; linarith

/-- Local-to-global Lipschitz bound along a curve in an open set. -/
theorem lipschitz_along {X : Type*} [MetricSpace X] [GeodesicSpace X] {f : X → ℝ} {K : ℝ}
    (hK : 0 ≤ K) {U : Set X}
    (hloc : ∀ x ∈ U, ∀ k : NNReal, K < k → ∃ V ∈ 𝓝 x, LipschitzOnWith k f V)
    (x y : X) (hxy : closedBall y (dist x y) ⊆ U) : |f x - f y| ≤ K * dist x y := by
  have hneg : ∀ x ∈ U, ∀ k : NNReal, K < k → ∃ V ∈ 𝓝 x,
      LipschitzOnWith k (fun z => -f z) V := by
    intro z hz k hk
    obtain ⟨V, hV, hL⟩ := hloc z hz k hk
    exact ⟨V, hV, LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [Real.dist_eq, show -f a - -f b = -(f a - f b) by ring, abs_neg, ← Real.dist_eq]
      exact hL.dist_le_mul a ha b hb⟩
  have h1 := lipschitz_along_aux hK hloc x y hxy
  have h2 := lipschitz_along_aux hK hneg x y hxy
  rw [abs_le]; constructor <;> linarith

/-- The legacy convention quantifies over all representatives and sets.
For a globally Borel solution class, changes of representative must remain
measurable, and spatial regularity is local on open sets. -/
inductive PoissonScope
  | unrestricted
  | borel

/-- Only the Borel version needs the stated side condition. -/
def PoissonScope.require (scope : PoissonScope) (condition conclusion : Prop) : Prop :=
  match scope with
  | .unrestricted => conclusion
  | .borel => condition → conclusion

lemma PoissonScope.apply {scope : PoissonScope} {P Q : Prop}
    (h : scope.require P Q) (p : P) : Q := by
  cases scope
  · exact h
  · exact h p

/-- `CYKernel` with the facts used in Section 6.5, `sec:rev-ii`. -/
structure IIKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    (scope : PoissonScope := .borel) extends CYKernel X where
  Poisson_Floc : ∀ U f g, S.Poisson U f g → scope.require (IsOpen U) (Floc U f)
  Poisson_lin : ∀ U f g f' g', ∀ a b : ℝ, S.Poisson U f g → S.Poisson U f' g' →
    S.Poisson U (fun x => a * f x + b * f' x) (fun x => a * g x + b * g' x)
  Poisson_const : ∀ U : Set X, IsOpen U → ∀ c : ℝ, S.Poisson U (fun _ => c) (fun _ => 0)
  Poisson_ae : ∀ U f f' g, IsOpen U → S.Poisson U f g → (∀ᵐ x ∂μ, x ∈ U → f x = f' x) →
    scope.require (Measurable f') (S.Poisson U f' g)
  /-- Lemma `local-PHI`(b) [HSC01]: the constant `c_n` depends only on the doubling and
  Poincaré constants, not on the scale `R₀`. -/
  local_ndl : ∀ c CP : ℝ, 1 ≤ c → ∃ cn : ℝ, 0 < cn ∧ ∀ R0 : ℝ, 0 < R0 →
    (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r)) →
    PoincR0 μ Γ Floc R0 CP →
    ∀ s : ℝ, 0 < s → s ≤ cn * R0 → ∀ z w : X, dist z w ≤ 4 * s →
      cn / (μ (ball z s)).toReal ≤ p (s ^ 2) z w
  harm_cont : ∀ R0 c CP : ℝ, 0 < R0 → 1 ≤ c →
    (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r)) →
    PoincR0 μ Γ Floc R0 CP →
    ∀ (U : Set X) (h : X → ℝ), IsOpen U → S.Poisson U h (fun _ => 0) →
      ∃ h' : X → ℝ, ContinuousOn h' U ∧ ∀ᵐ x ∂μ, x ∈ U → h x = h' x
  /-- Chapman–Kolmogorov for the killed kernel [FOT, §4.4]. -/
  pU_ck : ∀ U : Set X, IsOpen U → ∀ t r : ℝ, 0 < t → 0 < r → ∀ w ∈ U, ∀ y ∈ U,
    ENNReal.ofReal (pU U (t + r) w y) =
      ∫⁻ z in U, ENNReal.ofReal (pU U t w z) * ENNReal.ofReal (pU U r z y) ∂μ
  /-- The Green kernel `g^U(w,·) = ∫₀^∞ p^U_t(w,·) dt` of a ball. -/
  gU : Set X → X → X → ℝ
  gU_meas : ∀ U w, Measurable (gU U w)
  gU_nonneg : ∀ U w y, 0 ≤ gU U w y
  /-- Tonelli for `g^U = ∫₀^∞ p^U_t dt`, on a ball whose killed semigroup decays. -/
  gU_mass : ∀ (x : X) (s T θ : ℝ), 0 < T → θ < 1 →
    (∀ w ∈ ball x s, ∫ y in ball x s, pU (ball x s) T w y ∂μ ≤ θ) → ∀ w ∈ ball x s,
    ∫⁻ y in ball x s, ENNReal.ofReal (gU (ball x s) w y) ∂μ =
      ∫⁻ t in Ioi 0, ∫⁻ y in ball x s, ENNReal.ofReal (pU (ball x s) t w y) ∂μ
  /-- [FOT, §4.4] and the spectral theorem: on such a ball, `G^U = ∫₀^∞ P^U_t dt` is
  `(-L^U)⁻¹`, so `L(G^U g) = -g` on `U` for bounded `g` (Step 1 of Proposition
  `local-poisson`). -/
  green_op : ∀ (x : X) (s T θ : ℝ), 0 < T → θ < 1 →
    (∀ w ∈ ball x s, ∫ y in ball x s, pU (ball x s) T w y ∂μ ≤ θ) →
    ∀ f g : X → ℝ, ∀ M : ℝ, S.Poisson (ball x s) f g → (∀ y ∈ ball x s, |g y| ≤ M) →
    S.Poisson (ball x s) (fun w => ∫ y in ball x s, gU (ball x s) w y * g y ∂μ) (fun y => -g y)

namespace IIKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
  {scope : PoissonScope} (G : IIKernel X scope)

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- `Γ` depends only on the a.e. class of `f` on an open set `U` (from `Γ_local`, `Γ_congr`). -/
theorem Γ_ae (U : Set X) (f f' : X → ℝ) (hU : IsOpen U) (hae : ∀ᵐ x ∂G.μ, x ∈ U → f x = f' x) :
    ∀ᵐ x ∂G.μ, x ∈ U → G.Γ f x = G.Γ f' x := by
  classical
  have h1 : U.piecewise f' f =ᵐ[G.μ] f := by
    filter_upwards [hae] with x hx
    by_cases h : x ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ h, hx h]
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]
  have h2 := G.Γ_congr _ _ h1
  have h3 := G.Γ_local (U.piecewise f' f) f' U hU fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  rw [ae_restrict_iff' hU.measurableSet] at h3
  filter_upwards [h2, h3] with x hx2 hx3 hxU
  rw [← hx2, hx3 hxU]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- The field `local_ndl` at a fixed scale `R₀`. -/
theorem local_ndl_at (R0 c CP : ℝ) (hR0 : 0 < R0) (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hP : PoincR0 G.μ G.Γ G.Floc R0 CP) :
    ∃ cn : ℝ, 0 < cn ∧ ∀ s : ℝ, 0 < s → s ≤ cn * R0 → ∀ z w : X, dist z w ≤ 4 * s →
      cn / (G.μ (ball z s)).toReal ≤ G.p (s ^ 2) z w := by
  obtain ⟨cn, hcn, h⟩ := G.local_ndl c CP hc
  exact ⟨cn, hcn, h R0 hR0 hD hP⟩

omit [ProperSpace X] [GeodesicSpace X] in
/-- Geometric decay of the killed mass: if `P^U_T 1_U ≤ θ` on an open set `U`, then
`∫₀^∞ P^U_t 1_U(w) dt ≤ T/(1-θ)` for `w ∈ U`. -/
theorem green_mass_of_ck_open (P : PIKernel X)
    (hck : ∀ U : Set X, IsOpen U → ∀ t r : ℝ, 0 < t → 0 < r → ∀ w ∈ U, ∀ y ∈ U,
      ENNReal.ofReal (P.pU U (t + r) w y) =
        ∫⁻ z in U, ENNReal.ofReal (P.pU U t w z) * ENNReal.ofReal (P.pU U r z y) ∂P.μ)
    {U : Set X} (ho : IsOpen U) {T θ : ℝ} (hT : 0 < T) (hθ : θ < 1)
    (hball : ∀ w ∈ U, ∫ y in U, P.pU U T w y ∂P.μ ≤ θ) {w : X}
    (hw : w ∈ U) :
    ∫⁻ t in Ioi 0, ∫⁻ y in U, ENNReal.ofReal (P.pU U t w y) ∂P.μ ≤
      ENNReal.ofReal (T / (1 - θ)) := by
  have : IsLocallyFiniteMeasure P.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, P.measure_ball_lt_top z 1⟩⟩
  obtain ⟨Mw, hMw⟩ : ∃ Mw : X → ℝ → ℝ≥0∞, Mw = fun w t =>
      ∫⁻ y in U, ENNReal.ofReal (P.pU U t w y) ∂P.μ := ⟨_, rfl⟩
  have hpm : ∀ t w, Measurable fun y => P.pU U t w y := fun t w =>
    (P.pU_meas U t).comp measurable_prodMk_left
  have hpUi : ∀ t, 0 < t → ∀ w, Integrable (fun y => P.pU U t w y) P.μ := fun t ht w =>
    (P.integrable t ht w).mono' (hpm t w).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (P.pU_nonneg _ _ _ _)]
      exact P.pU_le _ ho _ ht w y)
  have hθ0 : 0 ≤ θ := (setIntegral_nonneg ho.measurableSet fun y _ =>
    P.pU_nonneg _ _ _ _).trans (hball w hw)
  -- (i) `Mw ≤ 1`
  have h1 : ∀ t, 0 < t → ∀ w, Mw w t ≤ 1 := fun t ht w => by
    rw [hMw]
    calc ∫⁻ y in U, ENNReal.ofReal (P.pU U t w y) ∂P.μ
        ≤ ∫⁻ y, ENNReal.ofReal (P.p t w y) ∂P.μ :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y =>
            ENNReal.ofReal_le_ofReal (P.pU_le _ ho _ ht w y))
      _ = ENNReal.ofReal (∫ y, P.p t w y ∂P.μ) :=
          (ofReal_integral_eq_lintegral_ofReal (P.integrable t ht w)
            (ae_of_all _ fun y => (P.pos t ht w y).le)).symm
      _ ≤ 1 := ENNReal.ofReal_le_one.mpr (P.mass_le_one t ht w)
  -- (ii) `Mz T ≤ θ` on `U`
  have h2 : ∀ z ∈ U, Mw z T ≤ ENNReal.ofReal θ := fun z hz => by
    rw [hMw]; dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal (hpUi T hT z).integrableOn
      (ae_of_all _ fun y => P.pU_nonneg _ _ _ _)]
    exact ENNReal.ofReal_le_ofReal (hball z hz)
  -- (iii) `Mw (t + T) ≤ θ Mw t`
  have h3 : ∀ t, 0 < t → ∀ w ∈ U, Mw w (t + T) ≤ ENNReal.ofReal θ * Mw w t := by
    intro t ht w hw
    have hm : Measurable (uncurry fun (y z : X) =>
        ENNReal.ofReal (P.pU U t w z) * ENNReal.ofReal (P.pU U T z y)) :=
      (((P.pU_meas U t).comp (measurable_const.prodMk measurable_snd)).ennreal_ofReal).mul
        (((P.pU_meas U T).comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal)
    calc Mw w (t + T)
        = ∫⁻ y in U, ∫⁻ z in U, ENNReal.ofReal (P.pU U t w z) *
            ENNReal.ofReal (P.pU U T z y) ∂P.μ ∂P.μ := by
          rw [hMw]
          exact setLIntegral_congr_fun ho.measurableSet fun y hy =>
            hck U ho t T ht hT w hw y hy
      _ = ∫⁻ z in U, ∫⁻ y in U, ENNReal.ofReal (P.pU U t w z) *
            ENNReal.ofReal (P.pU U T z y) ∂P.μ ∂P.μ :=
          lintegral_lintegral_swap hm.aemeasurable
      _ = ∫⁻ z in U, ENNReal.ofReal (P.pU U t w z) * Mw z T ∂P.μ := by
          rw [hMw]
          exact lintegral_congr fun z =>
            lintegral_const_mul _ (hpm T z).ennreal_ofReal
      _ ≤ ∫⁻ z in U, ENNReal.ofReal (P.pU U t w z) * ENNReal.ofReal θ ∂P.μ :=
          setLIntegral_mono' ho.measurableSet fun z hz => by gcongr; exact h2 z hz
      _ = ENNReal.ofReal θ * Mw w t := by
          rw [lintegral_mul_const _ (hpm t w).ennreal_ofReal, mul_comm, hMw]
  -- (iv) `Mw t ≤ θ^k` on `(kT, (k+1)T]`
  have h4 : ∀ k : ℕ, ∀ w ∈ U, ∀ t ∈ Ioc ((k : ℝ) * T) ((k + 1 : ℕ) * T),
      Mw w t ≤ ENNReal.ofReal θ ^ k := by
    intro k
    induction k with
    | zero =>
      intro w _ t ht
      simp only [Nat.cast_zero, zero_mul] at ht
      simpa using h1 t ht.1 w
    | succ k ih =>
      intro w hw t ht
      have ht' : t - T ∈ Ioc ((k : ℝ) * T) ((k + 1 : ℕ) * T) := by
        push_cast at ht ⊢; constructor <;> nlinarith [ht.1, ht.2]
      have hpos : 0 < t - T := lt_of_le_of_lt (by positivity) ht'.1
      calc Mw w t = Mw w ((t - T) + T) := by rw [sub_add_cancel]
        _ ≤ ENNReal.ofReal θ * Mw w (t - T) := h3 _ hpos w hw
        _ ≤ ENNReal.ofReal θ * ENNReal.ofReal θ ^ k := by gcongr; exact ih w hw _ ht'
        _ = ENNReal.ofReal θ ^ (k + 1) := by rw [pow_succ']
  -- (v) integration
  have hcover : Ioi (0 : ℝ) ⊆ ⋃ k : ℕ, Ioc ((k : ℝ) * T) ((k + 1 : ℕ) * T) := by
    intro t ht
    have htT : 0 < t / T := div_pos ht hT
    have hc1 : 1 ≤ ⌈t / T⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; exact htT)
    refine mem_iUnion.2 ⟨⌈t / T⌉₊ - 1, ?_, ?_⟩
    · have := Nat.ceil_lt_add_one htT.le
      have e : ((⌈t / T⌉₊ - 1 : ℕ) : ℝ) = (⌈t / T⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hc1, Nat.cast_one]
      rw [e]
      have : ((⌈t / T⌉₊ : ℝ) - 1) < t / T := by linarith
      calc ((⌈t / T⌉₊ : ℝ) - 1) * T < t / T * T := mul_lt_mul_of_pos_right this hT
        _ = t := by field_simp
    · rw [Nat.sub_add_cancel hc1]
      calc t = t / T * T := by field_simp
        _ ≤ (⌈t / T⌉₊ : ℝ) * T := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hT.le
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (θ ^ k * T) = ENNReal.ofReal (T / (1 - θ)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_of_lt_one hθ0 hθ).mul_right T)]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hθ0 hθ, div_eq_mul_inv, mul_comm]
  calc ∫⁻ t in Ioi 0, ∫⁻ y in U, ENNReal.ofReal (P.pU U t w y) ∂P.μ
      = ∫⁻ t in Ioi 0, Mw w t := by rw [hMw]
    _ ≤ ∫⁻ t in ⋃ k : ℕ, Ioc ((k : ℝ) * T) ((k + 1 : ℕ) * T), Mw w t :=
        lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ t in Ioc ((k : ℝ) * T) ((k + 1 : ℕ) * T), Mw w t :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (θ ^ k * T) := by
        refine tsum_le_tsum fun k => ?_
        calc ∫⁻ t in Ioc ((k : ℝ) * T) ((k + 1 : ℕ) * T), Mw w t
            ≤ ∫⁻ _ in Ioc ((k : ℝ) * T) ((k + 1 : ℕ) * T), ENNReal.ofReal θ ^ k :=
              setLIntegral_mono' measurableSet_Ioc fun t ht => h4 k w hw t ht
          _ = ENNReal.ofReal (θ ^ k * T) := by
              rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul (pow_nonneg hθ0 _),
                ENNReal.ofReal_pow hθ0]
              congr 2; push_cast; ring
    _ = ENNReal.ofReal (T / (1 - θ)) := hgeom

omit [ProperSpace X] [GeodesicSpace X] in
/-- The ball case of the open-set estimate. -/
theorem green_mass_of_ck (P : PIKernel X)
    (hck : ∀ U : Set X, IsOpen U → ∀ t r : ℝ, 0 < t → 0 < r → ∀ w ∈ U, ∀ y ∈ U,
      ENNReal.ofReal (P.pU U (t + r) w y) =
        ∫⁻ z in U, ENNReal.ofReal (P.pU U t w z) * ENNReal.ofReal (P.pU U r z y) ∂P.μ)
    {x : X} {s T θ : ℝ} (hT : 0 < T) (hθ : θ < 1)
    (hball : ∀ w ∈ ball x s, ∫ y in ball x s, P.pU (ball x s) T w y ∂P.μ ≤ θ) {w : X}
    (hw : w ∈ ball x s) :
    ∫⁻ t in Ioi 0, ∫⁻ y in ball x s, ENNReal.ofReal (P.pU (ball x s) t w y) ∂P.μ ≤
      ENNReal.ofReal (T / (1 - θ)) :=
  green_mass_of_ck_open P hck isOpen_ball hT hθ hball hw

omit [ProperSpace X] [GeodesicSpace X] in
/-- Geometric decay of the killed mass: if `P^U_T 1_U ≤ θ` on `U = B(x,s)`, then
`∫₀^∞ P^U_t 1_U(w) dt ≤ T/(1-θ)` for `w ∈ U`. -/
theorem green_mass {x : X} {s T θ : ℝ} (hT : 0 < T) (hθ : θ < 1)
    (hball : ∀ w ∈ ball x s, ∫ y in ball x s, G.pU (ball x s) T w y ∂G.μ ≤ θ) {w : X}
    (hw : w ∈ ball x s) :
    ∫⁻ t in Ioi 0, ∫⁻ y in ball x s, ENNReal.ofReal (G.pU (ball x s) t w y) ∂G.μ ≤
      ENNReal.ofReal (T / (1 - θ)) :=
  green_mass_of_ck G.toPIKernel G.pU_ck hT hθ hball hw

omit [ProperSpace X] [GeodesicSpace X] in
/-- **Step 1 of Proposition `local-poisson`** (the Green-operator bound (Green-bound)):
if `P^U_T 1_U ≤ θ < 1` on `U = B(x,s)` and `Lf = g` on `U` with `|g| ≤ M`, then
`h = f + G^U g` is harmonic on `U` and `|h - f| ≤ T/(1-θ) · M` on `U`. -/
theorem green (x : X) (s T θ : ℝ) (hT : 0 < T) (hθ : θ < 1)
    (hball : ∀ w ∈ ball x s, ∫ y in ball x s, G.pU (ball x s) T w y ∂G.μ ≤ θ)
    (f g : X → ℝ) (M : ℝ) (hP : G.S.Poisson (ball x s) f g) (hM : ∀ y ∈ ball x s, |g y| ≤ M) :
    ∃ h : X → ℝ, G.S.Poisson (ball x s) h (fun _ => 0) ∧
      ∀ᵐ y ∂G.μ, y ∈ ball x s → |h y - f y| ≤ T / (1 - θ) * M := by
  have hGop := G.green_op x s T θ hT hθ hball f g M hP hM
  obtain ⟨Gg, hGg⟩ : ∃ Gg : X → ℝ,
      Gg = fun w => ∫ y in ball x s, G.gU (ball x s) w y * g y ∂G.μ := ⟨_, rfl⟩
  rw [← hGg] at hGop
  have hL := G.Poisson_lin _ f g Gg (fun y => -g y) 1 1 hP hGop
  have e : (fun x => 1 * g x + 1 * (fun y => -g y) x) = fun _ => (0 : ℝ) :=
    funext fun _ => by simp
  rw [e] at hL
  refine ⟨_, hL, ae_of_all _ fun w hw => ?_⟩
  have hθ1 : 0 < 1 - θ := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM w hw)
  have hr : 0 ≤ T / (1 - θ) * M := by positivity
  simp only [one_mul, add_sub_cancel_left]
  rw [hGg]
  have hb : ‖∫ y in ball x s, G.gU (ball x s) w y * g y ∂G.μ‖ₑ ≤
      ENNReal.ofReal (T / (1 - θ) * M) := by
    calc ‖∫ y in ball x s, G.gU (ball x s) w y * g y ∂G.μ‖ₑ
        ≤ ∫⁻ y in ball x s, ‖G.gU (ball x s) w y * g y‖ₑ ∂G.μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y in ball x s, ENNReal.ofReal (G.gU (ball x s) w y) * ENNReal.ofReal M ∂G.μ := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (G.gU_nonneg _ _ _),
            ← ENNReal.ofReal_mul (G.gU_nonneg _ _ _)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hM y hy) (G.gU_nonneg _ _ _))
      _ = (∫⁻ y in ball x s, ENNReal.ofReal (G.gU (ball x s) w y) ∂G.μ) * ENNReal.ofReal M :=
          lintegral_mul_const _ (G.gU_meas _ _).ennreal_ofReal
      _ ≤ ENNReal.ofReal (T / (1 - θ)) * ENNReal.ofReal M := by
          rw [G.gU_mass x s T θ hT hθ hball w hw]
          gcongr; exact G.green_mass hT hθ hball hw
      _ = ENNReal.ofReal (T / (1 - θ) * M) := (ENNReal.ofReal_mul (by positivity)).symm
  rw [Real.eNorm_eq_ofReal_abs] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp hb

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- **Step 1 of Proposition `local-poisson`**: if `d(x,z) = 2s`, then the killed kernel of
`U = B(x,s)` satisfies `P^U_{s²} 1_U ≤ 1 - c_n/c³` on `U`. -/
theorem kill_mass {R0 c cn : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hcn : 0 < cn)
    (hndl : ∀ s : ℝ, 0 < s → s ≤ cn * R0 → ∀ z w : X, dist z w ≤ 4 * s →
      cn / (G.μ (ball z s)).toReal ≤ G.p (s ^ 2) z w)
    {x : X} {s : ℝ} (hs : 0 < s) (hsc : s ≤ cn * R0) (hsR : 2 * s ≤ R0) {z : X}
    (hz : dist x z = 2 * s) :
    ∀ w ∈ ball x s, ∫ y in ball x s, G.pU (ball x s) (s ^ 2) w y ∂G.μ ≤ 1 - cn / c ^ 3 := by
  have := G.isOpenPosMeasure
  intro w hw
  have hs2 : 0 < s ^ 2 := by positivity
  have hpi : Integrable (fun y => G.p (s ^ 2) w y) G.μ := G.integrable _ hs2 w
  have hpUi : Integrable (fun y => G.pU (ball x s) (s ^ 2) w y) G.μ :=
    hpi.mono' ((G.pU_meas _ _).comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (G.pU_nonneg _ _ _ _)]
        exact G.pU_le _ isOpen_ball _ hs2 w y)
  -- disjointness
  have hdisj : Disjoint (ball x s) (ball z (s / 2)) := by
    rw [Set.disjoint_left]; intro y hy hy'
    rw [mem_ball] at hy hy'
    have := dist_triangle x y z; rw [dist_comm x y] at this; linarith
  have h1 : ∫ y in ball x s, G.pU (ball x s) (s ^ 2) w y ∂G.μ ≤
      ∫ y in ball x s, G.p (s ^ 2) w y ∂G.μ :=
    setIntegral_mono hpUi.integrableOn hpi.integrableOn fun y =>
      G.pU_le _ isOpen_ball _ hs2 w y
  have h2 : (∫ y in ball x s, G.p (s ^ 2) w y ∂G.μ) +
      ∫ y in ball z (s / 2), G.p (s ^ 2) w y ∂G.μ ≤ 1 := by
    rw [← setIntegral_union hdisj measurableSet_ball hpi.integrableOn hpi.integrableOn]
    exact (setIntegral_le_integral hpi (ae_of_all _ fun y => (G.pos _ hs2 w y).le)).trans
      (G.mass_le_one _ hs2 w)
  -- the lower bound on `B(z,s/2)`
  have hVw : 0 < (G.μ (ball w s)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos G.μ w hs).ne' (G.measure_ball_lt_top w s).ne
  have h3 : ∀ y ∈ ball z (s / 2), cn / (G.μ (ball w s)).toReal ≤ G.p (s ^ 2) w y := by
    intro y hy
    refine hndl s hs hsc w y ?_
    rw [mem_ball] at hy hw
    have h1 := dist_triangle4 w x z y
    rw [dist_comm z y] at h1; linarith
  have h4 : cn / (G.μ (ball w s)).toReal * (G.μ (ball z (s / 2))).toReal ≤
      ∫ y in ball z (s / 2), G.p (s ^ 2) w y ∂G.μ := by
    have := setIntegral_mono_on (integrableOn_const (G.measure_ball_lt_top z _).ne)
      hpi.integrableOn measurableSet_ball h3
    rwa [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm] at this
  -- volume comparison `V(w,s) ≤ c³ V(z,s/2)`
  have hsub : ball w s ⊆ ball z (2 * (2 * (2 * (s / 2)))) := by
    intro y hy; rw [mem_ball] at hy hw ⊢
    have := dist_triangle4 y w x z
    linarith
  have hV : G.μ (ball w s) ≤ ENNReal.ofReal (c ^ 3) * G.μ (ball z (s / 2)) := by
    calc G.μ (ball w s) ≤ G.μ (ball z (2 * (2 * (2 * (s / 2))))) := measure_mono hsub
      _ ≤ ENNReal.ofReal c * G.μ (ball z (2 * (2 * (s / 2)))) := hD z _ (by positivity)
          (by linarith)
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c * G.μ (ball z (2 * (s / 2)))) :=
          mul_le_mul' le_rfl (hD z _ (by positivity) (by linarith))
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c * (ENNReal.ofReal c * G.μ (ball z (s / 2)))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (hD z _ (by positivity) (by linarith)))
      _ = ENNReal.ofReal (c ^ 3) * G.μ (ball z (s / 2)) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have hV' : (G.μ (ball w s)).toReal ≤ c ^ 3 * (G.μ (ball z (s / 2))).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (G.measure_ball_lt_top z _).ne) hV
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have h5 : cn / c ^ 3 ≤ cn / (G.μ (ball w s)).toReal * (G.μ (ball z (s / 2))).toReal := by
    have hc3 : 0 < c ^ 3 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hc3 hVw]
    nlinarith
  linarith

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- **Step 2 of Proposition `local-poisson`**: under `(CY_{R₀})`, a continuous weakly harmonic
`v` on `B(z,2s)`, `s ≤ R₀`, with `|v| ≤ K`, satisfies `√Γ(v) ≤ 2CK/s` a.e. on `B(z,s)`. -/
theorem bounded_CY {R0 C : ℝ} (hCY : G.CY R0 C) {z : X} {s : ℝ} (hs : 0 < s) (hsR : s ≤ R0)
    {v : X → ℝ} (hP : G.S.Poisson (ball z (2 * s)) v (fun _ => 0))
    (hvc : ContinuousOn v (ball z (2 * s))) {K : ℝ} (hK : ∀ y ∈ ball z (2 * s), |v y| ≤ K) :
    ∀ᵐ y ∂G.μ, y ∈ ball z s → Real.sqrt (G.Γ v y) ≤ 2 * C * K / s := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK z (mem_ball_self (by positivity)))
  have hn : ∀ n : ℕ, ∀ᵐ y ∂G.μ, y ∈ ball z s →
      Real.sqrt (G.Γ v y) ≤ C / s * (2 * K + 1 / ((n : ℝ) + 1)) := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    set u : X → ℝ := fun y => v y + (K + ε) with hu
    have hPu : G.S.Poisson (ball z (2 * s)) u (fun _ => 0) := by
      have h := G.Poisson_lin _ _ _ _ _ 1 1 hP (G.Poisson_const _ isOpen_ball (K + ε))
      simp only [one_mul, mul_zero, add_zero] at h
      exact h
    have hcu : ContinuousOn u (ball z (2 * s)) := hvc.add continuousOn_const
    have hupos : ∀ y ∈ ball z (2 * s), 0 < u y := fun y hy => by
      have := neg_abs_le (v y); have := hK y hy; rw [hu]; simp only; linarith
    have hcy := hCY z s hs hsR u hPu hcu hupos
    have hsolK := G.harmonic_sol _ u isOpen_ball hPu hcu ({0} ×ˢ ball z (2 * s))
      (fun q hq => hq.2)
    have hlog := G.S.chain_log hsolK (fun q hq => hupos _ hq.2) 0 (ball z (2 * s)) isOpen_ball
      (subset_refl _)
    rw [G.S_μ, G.S_Γ, ae_restrict_iff' measurableSet_ball] at hlog
    filter_upwards [hcy, hlog] with y hy hly hyB
    have hy2 : y ∈ ball z (2 * s) := ball_subset_ball (by linarith) hyB
    have huy := hupos y hy2
    have hΓu : G.Γ u = G.Γ v := G.Γ_add_const v (K + ε)
    have h1 := hy hyB
    rw [hly hy2, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq huy.le, hΓu,
      div_le_iff₀ huy] at h1
    have hC : 0 ≤ C / s := by
      have := hy hyB; exact (Real.sqrt_nonneg _).trans this
    have huK : u y ≤ 2 * K + ε := by
      have := le_abs_self (v y); have := hK y hy2; rw [hu]; simp only; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left huK hC)
  filter_upwards [ae_all_iff.2 hn] with y hy hyB
  have hlim : Tendsto (fun n : ℕ => C / s * (2 * K + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (C / s * (2 * K + 0))) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (2 * K)).const_mul (C / s)
  have := ge_of_tendsto' hlim fun n => hy n hyB
  rw [add_zero] at this
  calc Real.sqrt (G.Γ v y) ≤ C / s * (2 * K) := this
    _ = 2 * C * K / s := by ring

end IIKernel

end LiYau
