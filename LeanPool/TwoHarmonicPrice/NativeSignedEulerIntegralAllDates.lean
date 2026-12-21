/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeDenseNoiseIdentification

/-! # The signed integral equation at every date of the original window -/
@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory Topology

namespace C201.AppendixB.Path

private theorem euler_prefix_grid_dense {a b : ℝ} (ab : a ≤ b) :
    Dense
      {t : Icc a b |
        ∃ l k : ℕ,
          k ≤ nativeEulerLimitGrid l ∧
            nativeUniformWindowTime ab (nativeEulerLimitGrid l) k = t} := by
  have dy := (native_signed_physical_dyadic_clocks ab Nat.one_pos).2
  apply dy.mono
  intro t ht
  obtain ⟨⟨l, k⟩, rfl⟩ := ht
  let n := 1 * 2 ^ l
  let q := 8 ^ l
  have np : 0 < n := by dsimp [n]; positivity
  have qp : 0 < q := by dsimp [q]; positivity
  have ng : n * q = nativeEulerLimitGrid l := by
    simp only [n, q, nativeEulerLimitGrid, one_mul, ← mul_pow]
    rfl
  have kl : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
  have kg : q * (k : ℕ) ≤ nativeEulerLimitGrid l := by
    rw [← ng, Nat.mul_comm q (k : ℕ)]
    exact Nat.mul_le_mul_right q kl
  refine ⟨l, q * (k : ℕ), kg, ?_⟩
  apply Subtype.ext
  rw [native_uniform_window_time_val ab (nativeEulerLimitGrid_pos l) kg,
    native_uniform_window_time_val ab np kl, ← ng]
  exact native_uniform_embedded_date a b np qp k

/-- The canonical signed path on the original sample satisfies the signed
integral equation for every original date, using a continuous version of
the unique native L² stochastic readings on the same prefixes. -/
theorem native_periodic_signed_euler_integral_all_dates {Ω d m : Type*}
    [M : MeasurableSpace Ω] [Fintype d] [Fintype m] (P : Measure Ω)
    [IsProbabilityMeasure P] {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → m → ℝ) (wd : NativeWindowDriverWitness P F W)
    (Wcont : ∀ᵐ ω ∂P, ∀ j, Continuous (fun t => W t ω j)) (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ) (Y : Ω → d → ℝ)
    (Ym : @Measurable Ω (d → ℝ) (F ⟨a, left_mem_Icc.2 ab⟩) _ Y) (period : d → ℝ)
    (pp : ∀ i, 0 < period i) (βc : ∀ i, ContDiff ℝ 1 (fun x => β x i))
    (vc : ∀ i, ContDiff ℝ 1 (fun x => v x i)) (sc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (βp : ∀ x z, β (x + nativeRectPeriod period z) = β x)
    (vp : ∀ x z, v (x + nativeRectPeriod period z) = v x)
    (sp : ∀ x z, σ (x + nativeRectPeriod period z) = σ x) (i : d) :
    let A (n : ℕ) (t : Icc a b) :=
      nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n)
        (fun s => W (projIcc a b ab s)) Y n t
    let X := nativeEulerPathLimit A
    ∃ (J : Icc a b → Lp ℝ 2 P) (I : Icc a b → Ω → ℝ),
      (∀ t,
          Tendsto
            (fun n =>
              ∫ ω,
                (nativePrefixUniformSum ab X (fun x => σ x i) W t (n + 1) ω - J t ω) ^ 2 ∂P)
            atTop (𝓝 0)) ∧
        (∀ t,
            ∀ u : Lp ℝ 2 P,
              Tendsto
                  (fun n =>
                    ∫ ω,
                      (nativePrefixUniformSum ab X (fun x => σ x i) W t (n + 1) ω - u ω) ^
                        2 ∂P)
                  atTop (𝓝 0) →
                u = J t) ∧
          (∀ t, I t =ᵐ[P] J t) ∧
            (∀ᵐ ω ∂P, Continuous (I · ω)) ∧
              ∀ t ω,
                X t ω i - Y ω i =
                  (∫ s in a..(t : ℝ),
                      nativeLiftSignedDrift sign β v (X (projIcc a b ab s) ω) i) +
                    Real.sqrt 2 * I t ω := by
  classical
  let A (n : ℕ) (t : Icc a b) :=
    nativeSignedLiftEulerPath sign β v σ (nativeUniformPhysicalDate a b n)
      (fun s => W (projIcc a b ab s)) Y n t
  let X := nativeEulerPathLimit A
  let left : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
  let drift := nativeLiftSignedDrift sign β v
  obtain ⟨_, rfl, xm, xa, xc, _, _, _, _⟩ :=
    native_periodic_signed_euler_continuous_adapted_limit P ab F W wd Wcont sign β v σ Y Ym
      period pp βc vc sc βp vp sp
  have dc (j : d) : ContDiff ℝ 1 (fun x => drift x j) :=
    (βc j).add (contDiff_const.mul (vc j))
  have dp (x : d → ℝ) (z : d → ℤ) : drift (x + nativeRectPeriod period z) = drift x := by
    funext j
    simp only [drift, nativeLiftSignedDrift, βp, vp]
  obtain ⟨C, _, _, C0, _, sb, _, _⟩ :=
    native_periodic_lift_euler_coefficients period pp drift σ dc sc dp sp
  obtain ⟨J, um, ui, uv, unq, hu⟩ :=
    nativePrefixUniformSum_uniform_square P ab F W wd X (fun x => σ x i) xm xc
      (fun j => (sc i j).continuous.measurable) (fun j => (sc i j).continuous) C C0
      (fun x j => sb x i j)
  let U (t : Icc a b) (n : ℕ) := nativePrefixUniformSum ab X (fun x => σ x i) W t (n + 1)
  have uc :=
    nativePrefixUniformSum_ae_continuous P ab X (fun x => σ x i) W xc Wcont
      (fun j => (sc i j).continuous)
  let D (t : Icc a b) (ω : Ω) := ∫ s in a..(t : ℝ), drift (X (projIcc a b ab s) ω) i
  let g (t : Icc a b) (ω : Ω) := (X t ω i - Y ω i - D t ω) / Real.sqrt 2
  have sqrt0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have gc : ∀ᵐ ω ∂P, Continuous (g · ω) := by
    filter_upwards [xc] with ω hω
    have q : Continuous (fun s : ℝ => drift (X (projIcc a b ab s) ω) i) :=
      (dc i).continuous.comp (hω.comp continuous_projIcc)
    have dcont : Continuous (D · ω) :=
      (intervalIntegral.continuous_primitive (fun x y => q.intervalIntegrable x y) a).comp
        continuous_subtype_val
    exact ((((continuous_apply i).comp hω).sub continuous_const).sub dcont).div_const _
  have ul (n : ℕ) (ω : Ω) : U left n ω = 0 := by
    unfold U nativePrefixUniformSum nativeUniformWindowSum
    apply sum_eq_zero
    intro k _
    apply sum_eq_zero
    intro j _
    have tie :
      nativeUniformWindowTime left.2.1 (n + 1) (k + 1) =
        nativeUniformWindowTime left.2.1 (n + 1) k := by
      apply Subtype.ext
      have val (q : ℕ) : (nativeUniformWindowTime left.2.1 (n + 1) q : ℝ) = a :=
        le_antisymm (nativeUniformWindowTime left.2.1 (n + 1) q).2.2
          (nativeUniformWindowTime left.2.1 (n + 1) q).2.1
      rw [val, val]
    rw [tie, sub_self, mul_zero]
  have left_zero : g left =ᵐ[P] J left := by
    have j0 : (0 : Lp ℝ 2 P) = J left := by
      apply unq left
      have e (n : ℕ) : (∫ ω, (U left n ω - (0 : Lp ℝ 2 P) ω) ^ 2 ∂P) = 0 := by
        calc
          _ = ∫ _ω : Ω, (0 : ℝ) ∂P := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω z
            simp only [ul, z, Pi.zero_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
          _ = 0 := integral_zero Ω ℝ
      change Tendsto (fun n => ∫ ω, (U left n ω - (0 : Lp ℝ 2 P) ω) ^ 2 ∂P) atTop (𝓝 0)
      simp only [e]
      exact tendsto_const_nhds
    rw [← j0]
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω z
    change (X left ω i - Y ω i - D left ω) / Real.sqrt 2 = _
    have x0 : X left ω i = Y ω i := congrFun (congrFun xa ω) i
    have d0 : D left ω = 0 := intervalIntegral.integral_same
    rw [x0, d0, z]
    simp
  have gdense (t : Icc a b) :
    t ∈
        {r : Icc a b |
          ∃ l k : ℕ,
            k ≤ nativeEulerLimitGrid l ∧
              nativeUniformWindowTime ab (nativeEulerLimitGrid l) k = r} →
      g t =ᵐ[P] J t := by
    intro ht
    obtain ⟨l, k, hk, rfl⟩ := ht
    by_cases k0 : k = 0
    · subst k
      have t0 : nativeUniformWindowTime ab (nativeEulerLimitGrid l) 0 = left := by
        apply Subtype.ext
        rw [native_uniform_window_time_val ab (nativeEulerLimitGrid_pos l) (Nat.zero_le _),
          native_uniform_physical_clock_start]
      rw [t0]
      exact left_zero
    · have kp : 0 < k := Nat.pos_of_ne_zero k0
      obtain ⟨u, ⟨uL2, h⟩, _⟩ :=
        native_periodic_signed_euler_integral_at_grid P ab F W wd Wcont sign β v σ Y Ym period
          pp βc vc sc βp vp sp i l k kp hk
      let r := nativeUniformWindowTime ab (nativeEulerLimitGrid l) k
      have ue : u = J r := unq r u uL2
      filter_upwards [h] with ω hω
      change g r ω = J r ω
      rw [← ue]
      change (X r ω i - Y ω i - D r ω) / Real.sqrt 2 = u ω
      apply (div_eq_iff sqrt0).2
      change X r ω i - Y ω i = D r ω + Real.sqrt 2 * u ω at hω
      linarith only [hω]
  have all (t : Icc a b) : g t =ᵐ[P] J t :=
    nativeEuler_prefix_identification_of_dense P U g J um ui uc gc uv hu
      (euler_prefix_grid_dense ab) gdense t
  refine ⟨J, g, uv, unq, all, gc, ?_⟩
  intro t ω
  change X t ω i - Y ω i = D t ω + Real.sqrt 2 * g t ω
  have prod_eq : g t ω * Real.sqrt 2 = X t ω i - Y ω i - D t ω := by
    dsimp only [g]
    exact div_mul_cancel₀ _ sqrt0
  linarith only [prod_eq]

end C201.AppendixB.Path
