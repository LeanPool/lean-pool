/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.LocalMechanism

/-!
# Section 5.4, `sec:hub`: parabolic Harnack inequality and interior Poisson estimate

`SolClass` is an abstract class of regular solutions of the heat equation on cylinders
(paper, Definition `regular-solution`): `Sol K v vt` means that `v` is a regular solution on
a neighbourhood of `K ⊆ ℝ × X` with time derivative `vt`. Its fields are the structural
facts used in Section 5: restriction, continuity, the time derivative, linearity
(constants are solutions), the slice equation `L v(s) = ∂ₜv(s)` (paper (slice-equation)),
`𝓕_loc` with the Γ-calculus used there, the Riemann sums in `𝓕` of Definition
`regular-solution`(b) (`riemann`) and the chain rule.

* `time_int` (**Step 2 of Proposition `local-mechanism`**, theorem): from `riemann`,
  `Γ_add_le`, `Γ_smul` and `riemann_le`.

* `temporal_center`: Lemma `temporal` at the centre of the cylinder.
* `PHI`, `PE`: Definition `hub`.
* `bh_H`, `bh_G`: Lemma `backward-harmonic`.
* `hub_regular`: Proposition `hub-LY`(a) for regular solutions.
-/

@[expose] public section

open Set Metric Filter Topology MeasureTheory

namespace LiYau



variable {X : Type*} [MetricSpace X]

/-- Lemma `temporal` at the centre: `∂ₜ log u(t₀,x₀) ≥ -θ₀/R²`. -/
theorem temporal_center [ProperSpace X] {b CH R t0 : ℝ} {x0 : X} (hb : 1 ≤ b) (hCH : 1 ≤ CH)
    (hR : 0 < R) {u ut : ℝ → X → ℝ}
    (hpos : ∀ q ∈ cyl t0 x0 R, 0 < u q.1 q.2)
    (hcu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (cyl t0 x0 R))
    (hcut : ContinuousOn (fun q : ℝ × X => ut q.1 q.2) (cyl t0 x0 R))
    (hder : ∀ q ∈ cyl t0 x0 R, HasDerivAt (fun t => u t q.2) (ut q.1 q.2) q.1)
    (hHu : ∀ s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R → u (s - h) z ≤ CH * u s z)
    (hHw : ∀ m s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      (∀ q ∈ cyl s z (b * Real.sqrt h), 0 ≤ ut q.1 q.2 + m * u q.1 q.2) →
      ut (s - h) z + m * u (s - h) z ≤ CH * (ut s z + m * u s z)) :
    -(theta0 b CH / R ^ 2) ≤ ut t0 x0 / u t0 x0 := by
  have hc : ContinuousAt (fun r : ℝ => -(theta0 b CH / (R - r) ^ 2)) 0 := by
    have : (R - 0) ^ 2 ≠ 0 := by simp [hR.ne']
    exact (ContinuousAt.div (f := fun _ => theta0 b CH) (g := fun r : ℝ => (R - r) ^ 2)
      continuousAt_const (by fun_prop) this).neg
  have ht : Tendsto (fun r : ℝ => -(theta0 b CH / (R - r) ^ 2)) (𝓝[>] 0)
      (𝓝 (-(theta0 b CH / (R - 0) ^ 2))) := hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_zero] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hR))]
    with r hr
  exact temporal hb hCH hR hpos hcu hcut hder hHu hHw hr.1 hr.2 (mem_cyl_self (le_of_lt hr.1))

variable [MeasurableSpace X]

/-- An abstract class of regular solutions (paper, Definition `regular-solution`). -/
structure SolClass (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  /-- The reference measure on the metric space. -/
  μ : Measure X
  /-- The energy density used for local gradient estimates. -/
  Γ : (X → ℝ) → X → ℝ
  Γ_nonneg : ∀ f y, 0 ≤ Γ f y
  /-- `Sol K v vt`: `v` is a regular solution near `K` with time derivative `vt`. -/
  Sol : Set (ℝ × X) → (ℝ → X → ℝ) → (ℝ → X → ℝ) → Prop
  sol_mono : ∀ {K K' v vt}, Sol K v vt → K' ⊆ K → Sol K' v vt
  sol_cont : ∀ {K v vt}, Sol K v vt →
    ContinuousOn (fun q : ℝ × X => v q.1 q.2) K ∧ ContinuousOn (fun q : ℝ × X => vt q.1 q.2) K ∧
    ∀ q ∈ K, HasDerivAt (fun t => v t q.2) (vt q.1 q.2) q.1
  /-- Constants are solutions and solutions form a linear space. -/
  sol_affine : ∀ {K v vt}, Sol K v vt → ∀ a c : ℝ,
    Sol K (fun t y => a * v t y + c) (fun t y => a * vt t y)
  sol_add : ∀ {K v vt v' vt'}, Sol K v vt → Sol K v' vt' →
    Sol K (fun t y => v t y + v' t y) (fun t y => vt t y + vt' t y)
  /-- The time derivative of a regular solution is a regular solution. -/
  sol_dt : ∀ {K v vt}, Sol K v vt → ∃ vtt, Sol K vt vtt
  /-- `Poisson U f g`: `L f = g` on `U` in the weak sense. -/
  Poisson : Set X → (X → ℝ) → (X → ℝ) → Prop
  /-- Paper (slice-equation). -/
  slice : ∀ {K v vt}, Sol K v vt → ∀ (s : ℝ) (U : Set X), IsOpen U → {s} ×ˢ U ⊆ K →
    Poisson U (v s) (vt s)
  /-- `Floc B f`: `f ∈ 𝓕_loc(B)`. -/
  Floc : Set X → (X → ℝ) → Prop
  /-- `𝓕_loc(B)` is a linear space. -/
  Floc_zero : ∀ B, Floc B (fun _ => 0)
  Floc_add : ∀ {B f g}, Floc B f → Floc B g → Floc B (fun y => f y + g y)
  Floc_smul : ∀ {B f} (a : ℝ), Floc B f → Floc B (fun y => a * f y)
  /-- Borel versions of the energy densities. -/
  Γ_meas : ∀ f, Measurable (Γ f)
  /-- Γ-calculus [FOT, §3.2]: `√Γ` is subadditive and `Γ(af) = a²Γ(f)` on `B`. -/
  Γ_add_le : ∀ {B f g}, IsOpen B → Floc B f → Floc B g → ∀ᵐ y ∂μ.restrict B,
    Real.sqrt (Γ (fun y => f y + g y) y) ≤ Real.sqrt (Γ f y) + Real.sqrt (Γ g y)
  Γ_smul : ∀ {B f} (a : ℝ), IsOpen B → Floc B f → ∀ᵐ y ∂μ.restrict B,
    Γ (fun y => a * f y) y = a ^ 2 * Γ f y
  /-- Slices of regular solutions lie in `𝓕_loc`. -/
  sol_Floc : ∀ {K v vt}, Sol K v vt → ∀ (s : ℝ) (B : Set X), IsOpen B → {s} ×ˢ B ⊆ K →
    Floc B (v s)
  /-- Definition `regular-solution`(b): `σ ↦ χ v(s - σ)` is `C¹` into `𝓕`, so the identity
  `u(s) - e^{-θh}u(s-h) = ∫₀ʰ e^{-θσ}(∂ₜu + θu)(s-σ) dσ` holds in `𝓕` near `B`, the integral
  being the limit in `𝓕` of its right-endpoint Riemann sums; by the contraction
  `‖√Γ(v)‖_{L²(B)} ≤ 𝓔(χv)^{1/2}` the energy densities of the errors tend to `0` in `L¹(B)`. -/
  riemann : ∀ {K u ut}, Sol K u ut → ∀ (B : Set X) (θ s h : ℝ), IsOpen B →
    Bornology.IsBounded B → 0 < h → Icc (s - h) s ×ˢ closure B ⊆ K →
    Tendsto (fun n : ℕ => ∫⁻ y in B, ENNReal.ofReal (Γ (fun y => u s y -
      Real.exp (-(θ * h)) * u (s - h) y - ∑ i ∈ Finset.range n, h / n *
        Real.exp (-(θ * (((i : ℝ) + 1) * h / n))) *
          (ut (s - ((i : ℝ) + 1) * h / n) y + θ * u (s - ((i : ℝ) + 1) * h / n) y)) y) ∂μ)
      atTop (𝓝 0)
  /-- Chain rule: `Γ(log u) = Γ(u)/u²` for positive solutions. -/
  chain_log : ∀ {K u ut}, Sol K u ut → (∀ q ∈ K, 0 < u q.1 q.2) → ∀ (s : ℝ) (B : Set X),
    IsOpen B → {s} ×ˢ B ⊆ K →
    ∀ᵐ y ∂μ.restrict B, Γ (fun y => Real.log (u s y)) y = Γ (u s) y / u s y ^ 2

namespace SolClass

variable (S : SolClass X)

/-- Right-endpoint Riemann sums of a function which is nonincreasing on `(0,h]` are at most
its integral. -/
lemma riemann_le {g : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hg : IntervalIntegrable g volume 0 h)
    (hmono : ∀ a ∈ Ioc 0 h, ∀ b ∈ Ioc 0 h, a ≤ b → g b ≤ g a) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, h / n * g (((i : ℝ) + 1) * h / n) ≤ ∫ σ in (0 : ℝ)..h, g σ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hint : ∀ k < n, IntervalIntegrable g volume ((k : ℝ) * h / n) (((k + 1 : ℕ) : ℝ) * h / n) :=
    fun k hk => by
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
      refine hg.mono_set ?_
      rw [uIcc_of_le (by gcongr; linarith), uIcc_of_le hh.le]
      refine Icc_subset_Icc (by positivity) ?_
      rw [div_le_iff₀ hn0]; nlinarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) * h / n) hint
  have h0 : ((0 : ℕ) : ℝ) * h / n = 0 := by simp
  have hN : (n : ℝ) * h / n = h := by field_simp
  simp only [h0, hN] at hsum
  rw [← hsum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk'
  have hc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hc]
  have hle : (k : ℝ) * h / n ≤ ((k : ℝ) + 1) * h / n := by gcongr; linarith
  have hb : ((k : ℝ) + 1) * h / n ∈ Ioc 0 h :=
    ⟨by positivity, by rw [div_le_iff₀ hn0]; nlinarith⟩
  calc h / n * g (((k : ℝ) + 1) * h / n)
      = ∫ _ in (k : ℝ) * h / n..((k : ℝ) + 1) * h / n, g (((k : ℝ) + 1) * h / n) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; ring
    _ ≤ ∫ σ in (k : ℝ) * h / n..((k : ℝ) + 1) * h / n, g σ := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hle intervalIntegrable_const
          (by rw [← hc]; exact hint k hk') fun σ hσ => ?_
        have hσ0 : 0 < σ := lt_of_le_of_lt (by positivity) hσ.1
        exact hmono σ ⟨hσ0, hσ.2.le.trans hb.2⟩ _ hb hσ.2.le

/-- Finite sublinearity of `√Γ` with nonnegative coefficients. -/
lemma sum_sqrt_le {B : Set X} (hB : IsOpen B) (f : ℕ → X → ℝ) (c : ℕ → ℝ) (n : ℕ) :
    (∀ i < n, S.Floc B (f i)) → (∀ i < n, 0 ≤ c i) →
    S.Floc B (fun y => ∑ i ∈ Finset.range n, c i * f i y) ∧ ∀ᵐ y ∂S.μ.restrict B,
      Real.sqrt (S.Γ (fun y => ∑ i ∈ Finset.range n, c i * f i y) y) ≤
        ∑ i ∈ Finset.range n, c i * Real.sqrt (S.Γ (f i) y) := by
  induction n with
  | zero =>
    intro _ _
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨S.Floc_zero B, ?_⟩
    filter_upwards [S.Γ_smul 0 hB (S.Floc_zero B)] with y hy
    simp only [zero_mul] at hy
    rw [hy]; simp
  | succ n ih =>
    intro hf hc
    obtain ⟨hF, hΓ⟩ := ih (fun i hi => hf i (by omega)) (fun i hi => hc i (by omega))
    have hfn := hf n (by omega)
    have hcn := hc n (by omega)
    have e : (fun y => ∑ i ∈ Finset.range (n + 1), c i * f i y) =
        fun y => (∑ i ∈ Finset.range n, c i * f i y) + c n * f n y :=
      funext fun y => Finset.sum_range_succ _ _
    rw [e]
    refine ⟨S.Floc_add hF (S.Floc_smul (c n) hfn), ?_⟩
    filter_upwards [hΓ, S.Γ_add_le hB hF (S.Floc_smul (c n) hfn), S.Γ_smul (c n) hB hfn]
      with y h1 h2 h3
    rw [Finset.sum_range_succ]
    rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcn] at h2
    linarith

/-- **Step 2 of Proposition `local-mechanism`** (the estimate (gradient-time-integral)):
for a regular solution `u`, `w = ∂ₜu + θu ≥ 0` on `B`, and a nonnegative nonincreasing
integrable `φ` on `(0,h]` with `√Γ(w(s-σ)) ≤ φ(σ) w(s)` a.e. on `B`,
`√Γ(u(s)) ≤ e^{-θh}√Γ(u(s-h)) + (∫₀ʰ e^{-θσ}φ(σ)dσ) w(s)` a.e. on `B`.
Proof: the identity `u(s) = e^{-θh}u(s-h) + R_n + D_n` with the Riemann sums `R_n`,
sublinearity and homogeneity of `√Γ`, the Riemann sums of the nonincreasing function
`e^{-θσ}φ(σ)` (`riemann_le`), and `∫_B Γ(D_n) → 0` (`riemann`). -/
theorem time_int [OpensMeasurableSpace X] {K : Set (ℝ × X)} {u ut : ℝ → X → ℝ}
    (hu : S.Sol K u ut) (B : Set X) (θ s h : ℝ) (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    (hθ : 0 ≤ θ) (hh : 0 < h) (hK : Icc (s - h) s ×ˢ closure B ⊆ K) (φ : ℝ → ℝ)
    (hφi : IntervalIntegrable φ volume 0 h) (hφ0 : ∀ σ ∈ Ioc 0 h, 0 ≤ φ σ)
    (hφa : AntitoneOn φ (Ioc 0 h)) (hW : ∀ y ∈ B, 0 ≤ ut s y + θ * u s y)
    (hb : ∀ σ ∈ Ioc 0 h, ∀ᵐ y ∂S.μ.restrict B,
      Real.sqrt (S.Γ (fun y => ut (s - σ) y + θ * u (s - σ) y) y) ≤ φ σ * (ut s y + θ * u s y)) :
    ∀ᵐ y ∂S.μ.restrict B, Real.sqrt (S.Γ (u s) y) ≤
      Real.exp (-(θ * h)) * Real.sqrt (S.Γ (u (s - h)) y) +
        (∫ σ in (0 : ℝ)..h, Real.exp (-(θ * σ)) * φ σ) * (ut s y + θ * u s y) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ σ in (0 : ℝ)..h, Real.exp (-(θ * σ)) * φ σ := ⟨_, rfl⟩
  rw [← hc]
  have hsub : ∀ τ ∈ Icc (s - h) s, {τ} ×ˢ B ⊆ K := fun τ hτ q hq => by
    refine hK ⟨?_, subset_closure hq.2⟩
    rw [mem_singleton_iff.mp hq.1]; exact hτ
  obtain ⟨vtt, hdt⟩ := S.sol_dt hu
  have hwF : ∀ τ ∈ Icc (s - h) s, S.Floc B (fun y => ut τ y + θ * u τ y) := fun τ hτ =>
    S.Floc_add (S.sol_Floc hdt τ B hB (hsub τ hτ))
      (S.Floc_smul θ (S.sol_Floc hu τ B hB (hsub τ hτ)))
  have hσmem : ∀ n : ℕ, ∀ i < n, ((i : ℝ) + 1) * h / n ∈ Ioc 0 h := by
    intro n i hi
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    exact ⟨by positivity, by rw [div_le_iff₀ hn]; nlinarith⟩
  have hIcc : ∀ σ ∈ Ioc 0 h, s - σ ∈ Icc (s - h) s := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  -- the pieces
  obtain ⟨Bf, hBf⟩ : ∃ F : X → ℝ, F = fun y => Real.exp (-(θ * h)) * u (s - h) y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → X → ℝ, R = fun n y => ∑ i ∈ Finset.range n, h / n *
      Real.exp (-(θ * (((i : ℝ) + 1) * h / n))) *
        (ut (s - ((i : ℝ) + 1) * h / n) y + θ * u (s - ((i : ℝ) + 1) * h / n) y) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → X → ℝ, D = fun n y => u s y - Real.exp (-(θ * h)) * u (s - h) y -
      ∑ i ∈ Finset.range n, h / n * Real.exp (-(θ * (((i : ℝ) + 1) * h / n))) *
        (ut (s - ((i : ℝ) + 1) * h / n) y + θ * u (s - ((i : ℝ) + 1) * h / n) y) := ⟨_, rfl⟩
  have hT : Tendsto (fun n : ℕ => ∫⁻ y in B, ENNReal.ofReal (S.Γ (D n) y) ∂S.μ) atTop (𝓝 0) := by
    rw [hD]; exact S.riemann hu B θ s h hB hBb hh hK
  have husF : S.Floc B (u s) := S.sol_Floc hu s B hB (hsub s ⟨by linarith, le_rfl⟩)
  have hus'F : S.Floc B (u (s - h)) := S.sol_Floc hu (s - h) B hB (hsub _ ⟨le_rfl, by linarith⟩)
  have hBfF : S.Floc B Bf := by rw [hBf]; exact S.Floc_smul _ hus'F
  have hRn : ∀ n : ℕ, S.Floc B (R n) ∧ ∀ᵐ y ∂S.μ.restrict B,
      Real.sqrt (S.Γ (R n) y) ≤ ∑ i ∈ Finset.range n, h / n *
        Real.exp (-(θ * (((i : ℝ) + 1) * h / n))) * Real.sqrt (S.Γ (fun y =>
          ut (s - ((i : ℝ) + 1) * h / n) y + θ * u (s - ((i : ℝ) + 1) * h / n) y) y) := by
    intro n
    have L := S.sum_sqrt_le hB
      (fun i y => ut (s - ((i : ℝ) + 1) * h / n) y + θ * u (s - ((i : ℝ) + 1) * h / n) y)
      (fun i => h / n * Real.exp (-(θ * (((i : ℝ) + 1) * h / n)))) n
      (fun i hi => hwF _ (hIcc _ (hσmem n i hi)))
      (fun i _ => mul_nonneg (div_nonneg hh.le (Nat.cast_nonneg _)) (Real.exp_pos _).le)
    rw [hR]; exact L
  have hDF : ∀ n, S.Floc B (D n) := fun n => by
    have e : D n = fun y => (u s y + -1 * Bf y) + -1 * R n y := funext fun y => by
      rw [hD, hBf, hR]; ring
    rw [e]
    exact S.Floc_add (S.Floc_add husF (S.Floc_smul (-1) hBfF)) (S.Floc_smul (-1) (hRn n).1)
  have hfun : ∀ n, u s = fun y => (Bf y + R n y) + D n y := fun n => funext fun y => by
    rw [hBf, hR, hD]; ring
  -- the bound by the Riemann sums of `e^{-θσ}φ(σ)`
  have hg : IntervalIntegrable (fun σ => Real.exp (-(θ * σ)) * φ σ) volume 0 h :=
    hφi.continuousOn_mul (by fun_prop)
  have hgmono : ∀ a ∈ Ioc 0 h, ∀ b ∈ Ioc 0 h, a ≤ b →
      Real.exp (-(θ * b)) * φ b ≤ Real.exp (-(θ * a)) * φ a := fun a ha b hb hab =>
    mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (hφa ha hb hab) (hφ0 b hb) (Real.exp_pos _).le
  -- the error term
  obtain ⟨E, hE⟩ : ∃ E : X → ℝ, E = fun y => max 0 (Real.sqrt (S.Γ (u s) y) -
      Real.exp (-(θ * h)) * Real.sqrt (S.Γ (u (s - h)) y) - c * (ut s y + θ * u s y)) := ⟨_, rfl⟩
  have key : ∀ n : ℕ, 1 ≤ n → ∀ᵐ y ∂S.μ.restrict B, E y ≤ Real.sqrt (S.Γ (D n) y) := by
    intro n hn
    have G5 : ∀ᵐ y ∂S.μ.restrict B, ∀ i : ℕ, i < n →
        Real.sqrt (S.Γ (fun y => ut (s - ((i : ℝ) + 1) * h / n) y +
          θ * u (s - ((i : ℝ) + 1) * h / n) y) y) ≤
          φ (((i : ℝ) + 1) * h / n) * (ut s y + θ * u s y) := by
      rw [ae_all_iff]; intro i
      by_cases hi : i < n
      · filter_upwards [hb _ (hσmem n i hi)] with y hy _ using hy
      · exact ae_of_all _ fun y h' => absurd h' hi
    filter_upwards [ae_restrict_mem hB.measurableSet,
      S.Γ_add_le hB (S.Floc_add hBfF (hRn n).1) (hDF n), S.Γ_add_le hB hBfF (hRn n).1,
      S.Γ_smul (Real.exp (-(θ * h))) hB hus'F, (hRn n).2, G5] with y hyB g1 g2 g3 g4 g5
    have hΓ : S.Γ (u s) y = S.Γ (fun y => (Bf y + R n y) + D n y) y :=
      congrFun (congrArg S.Γ (hfun n)) y
    have hBfy : Real.sqrt (S.Γ Bf y) = Real.exp (-(θ * h)) * Real.sqrt (S.Γ (u (s - h)) y) := by
      rw [hBf, g3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    have hWy := hW y hyB
    have hsum : ∑ i ∈ Finset.range n, h / n * Real.exp (-(θ * (((i : ℝ) + 1) * h / n))) *
        Real.sqrt (S.Γ (fun y => ut (s - ((i : ℝ) + 1) * h / n) y +
          θ * u (s - ((i : ℝ) + 1) * h / n) y) y) ≤ c * (ut s y + θ * u s y) := by
      calc _ ≤ ∑ i ∈ Finset.range n, h / n * Real.exp (-(θ * (((i : ℝ) + 1) * h / n))) *
            (φ (((i : ℝ) + 1) * h / n) * (ut s y + θ * u s y)) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (g5 i (Finset.mem_range.1 hi))
              (mul_nonneg (div_nonneg hh.le (Nat.cast_nonneg _)) (Real.exp_pos _).le)
        _ = (∑ i ∈ Finset.range n, h / n * (Real.exp (-(θ * (((i : ℝ) + 1) * h / n))) *
            φ (((i : ℝ) + 1) * h / n))) * (ut s y + θ * u s y) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ c * (ut s y + θ * u s y) := by
            refine mul_le_mul_of_nonneg_right ?_ hWy
            rw [hc]; exact riemann_le hh hg hgmono hn
    rw [hE]
    refine max_le (Real.sqrt_nonneg _) ?_
    rw [hΓ]
    linarith
  -- `∫_B E² = 0`
  have hcs : ContinuousOn (fun q : ℝ × X => u q.1 q.2) K := (S.sol_cont hu).1
  have hcts : ContinuousOn (fun q : ℝ × X => ut q.1 q.2) K := (S.sol_cont hu).2.1
  have hmaps : MapsTo (fun y : X => ((s, y) : ℝ × X)) B K := fun y hy =>
    hsub s ⟨by linarith, le_rfl⟩ ⟨mem_singleton s, hy⟩
  have hcont : Continuous (fun y : X => ((s, y) : ℝ × X)) := continuous_const.prodMk continuous_id
  have mvu : AEMeasurable (fun y => u s y) (S.μ.restrict B) :=
    (hcs.comp hcont.continuousOn hmaps).aemeasurable hB.measurableSet
  have mvt : AEMeasurable (fun y => ut s y) (S.μ.restrict B) :=
    (hcts.comp hcont.continuousOn hmaps).aemeasurable hB.measurableSet
  have mE : AEMeasurable (fun y => ENNReal.ofReal (E y ^ 2)) (S.μ.restrict B) := by
    rw [hE]
    refine ENNReal.measurable_ofReal.comp_aemeasurable (AEMeasurable.pow_const ?_ 2)
    exact aemeasurable_const.max ((((S.Γ_meas _).sqrt.aemeasurable).sub
      (((S.Γ_meas _).sqrt.aemeasurable).const_mul _)).sub ((mvt.add (mvu.const_mul θ)).const_mul c))
  have hle : ∫⁻ y in B, ENNReal.ofReal (E y ^ 2) ∂S.μ ≤ 0 := by
    refine ge_of_tendsto hT (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    refine lintegral_mono_ae ?_
    filter_upwards [key n hn] with y hy
    refine ENNReal.ofReal_le_ofReal ?_
    have hE0 : 0 ≤ E y := by rw [hE]; exact le_max_left _ _
    calc E y ^ 2 ≤ Real.sqrt (S.Γ (D n) y) ^ 2 := pow_le_pow_left₀ hE0 hy 2
      _ = S.Γ (D n) y := Real.sq_sqrt (S.Γ_nonneg _ _)
  have h0 := (lintegral_eq_zero_iff' mE).mp (le_antisymm hle bot_le)
  filter_upwards [h0] with y hy
  have hy' : E y ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
  have hE0 : 0 ≤ E y := by rw [hE]; exact le_max_left _ _
  have hEy : E y = 0 := by nlinarith
  have := le_max_right (0 : ℝ) (Real.sqrt (S.Γ (u s) y) -
      Real.exp (-(θ * h)) * Real.sqrt (S.Γ (u (s - h)) y) - c * (ut s y + θ * u s y))
  rw [hE] at hEy
  simp only at hEy
  linarith

/-- Definition `hub`(a): the parabolic Harnack inequality up to the radius `r₀`
(pointwise form; for continuous solutions the essential sup and inf are ordinary ones). -/
def PHI (r0 CPH : ℝ) : Prop :=
  ∀ (s : ℝ) (z : X) (r : ℝ), 0 < r → r ≤ r0 → ∀ v vt,
    S.Sol (Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r)) v vt →
    (∀ q ∈ Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r), 0 ≤ v q.1 q.2) →
    ∀ q ∈ Icc (s - 3 * r ^ 2) (s - 2 * r ^ 2) ×ˢ ball z r,
    ∀ q' ∈ Icc (s - r ^ 2) s ×ˢ ball z r, v q.1 q.2 ≤ CPH * v q'.1 q'.2

/-- Definition `hub`(b): the interior Poisson estimate up to the radius `r₀`. -/
def PE (r0 CPE : ℝ) : Prop :=
  ∀ (z : X) (r : ℝ), 0 < r → r ≤ r0 → ∀ (f g : X → ℝ) (M M' : ℝ),
    S.Poisson (ball z (2 * r)) f g → (∀ y ∈ ball z (2 * r), |f y| ≤ M) →
    (∀ y ∈ ball z (2 * r), |g y| ≤ M') →
    ∀ᵐ y ∂S.μ.restrict (ball z r), Real.sqrt (S.Γ f y) ≤ CPE * (M / r + r * M')

/-- (PE) with a larger constant. -/
theorem PE_const_mono {r0 C C' : ℝ} (hPE : S.PE r0 C) (hCC : C ≤ C') : S.PE r0 C' := by
  intro z r hr hrr f g M M' hP hM hM'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (mem_ball_self (by linarith)))
  have hM'0 : 0 ≤ M' := (abs_nonneg _).trans (hM' z (mem_ball_self (by linarith)))
  filter_upwards [hPE z r hr hrr f g M M' hP hM hM'] with y hy
  exact hy.trans (mul_le_mul_of_nonneg_right hCC (by positivity))

/-- Lemma `backward-harmonic`, first part: (PHI) applied with the radius `√(2h/5)`. -/
theorem bh_H {r0 CPH : ℝ} (hPHI : S.PHI r0 CPH) {s : ℝ} {z : X} {h : ℝ} (hh : 0 < h)
    (h3 : 3 * Real.sqrt h ≤ r0) {v vt : ℝ → X → ℝ} (hv : S.Sol (cyl s z (3 * Real.sqrt h)) v vt)
    (hv0 : ∀ q ∈ cyl s z (3 * Real.sqrt h), 0 ≤ v q.1 q.2) :
    ∀ q ∈ Icc (s - 6 * h / 5) (s - 4 * h / 5) ×ˢ ball z (Real.sqrt h / 2),
    ∀ y ∈ ball z (Real.sqrt h / 2), v q.1 q.2 ≤ CPH * v s y := by
  set r := Real.sqrt (2 * h / 5) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 2 * h / 5 := Real.sq_sqrt (by positivity)
  have hsh := Real.sqrt_nonneg h
  have hsh2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hrle : r ≤ Real.sqrt h := Real.sqrt_le_sqrt (by linarith)
  have h2r : 2 * r ≤ 3 * Real.sqrt h := by nlinarith
  have hrh : Real.sqrt h / 2 ≤ r := by nlinarith
  have hK : Icc (s - 4 * r ^ 2) s ×ˢ closedBall z (2 * r) ⊆ cyl s z (3 * Real.sqrt h) := by
    rintro ⟨t, y⟩ ⟨⟨h1, h2⟩, h3'⟩
    refine ⟨⟨?_, h2⟩, closedBall_subset_closedBall h2r h3'⟩
    rw [mul_pow, hsh2]; nlinarith
  intro q hq y hy
  refine hPHI s z r hr0 (by linarith) v vt (S.sol_mono hv hK) (fun q hq => hv0 q (hK hq)) q ?_
    (s, y) ?_
  · obtain ⟨⟨h1, h2⟩, h3'⟩ := hq
    exact ⟨⟨by nlinarith, by nlinarith⟩, ball_subset_ball hrh h3'⟩
  · exact ⟨⟨by nlinarith, le_rfl⟩, ball_subset_ball hrh hy⟩

/-- (H) with `b = 3`, `C_H = C_PH`. -/
theorem bh_H' {r0 CPH : ℝ} (hPHI : S.PHI r0 CPH) {s : ℝ} {z : X} {h : ℝ} (hh : 0 < h)
    (h3 : 3 * Real.sqrt h ≤ r0) {v vt : ℝ → X → ℝ} (hv : S.Sol (cyl s z (3 * Real.sqrt h)) v vt)
    (hv0 : ∀ q ∈ cyl s z (3 * Real.sqrt h), 0 ≤ v q.1 q.2) :
    v (s - h) z ≤ CPH * v s z := by
  have hz : z ∈ ball z (Real.sqrt h / 2) := mem_ball_self (by positivity)
  exact S.bh_H hPHI hh h3 hv hv0 (s - h, z) ⟨⟨by linarith, by linarith⟩, hz⟩ z hz

omit [MeasurableSpace X] in
lemma cyl_radius_le {s t a b : ℝ} {z x : X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : cyl s z a ⊆ cyl t x b) : a ≤ b := by
  have h1 := (h ⟨⟨le_rfl, by nlinarith⟩, mem_closedBall_self ha⟩ :
    ((s - a ^ 2, z) : ℝ × X) ∈ cyl t x b)
  have h2 := (h ⟨⟨by nlinarith, le_rfl⟩, mem_closedBall_self ha⟩ : ((s, z) : ℝ × X) ∈ cyl t x b)
  have k1 := h1.1.1
  have k2 := h2.1.2
  nlinarith

/-- `w = uₜ + m u` is a solution. -/
lemma sol_w {K : Set (ℝ × X)} {u ut : ℝ → X → ℝ} (hu : S.Sol K u ut) (m : ℝ) :
    ∃ wt, S.Sol K (fun t y => ut t y + m * u t y) wt := by
  obtain ⟨utt, hutt⟩ := S.sol_dt hu
  have h1 := S.sol_affine hu m 0
  have h2 := S.sol_add hutt h1
  simp only [add_zero] at h2
  exact ⟨_, h2⟩

/-- Lemma `temporal` for solutions, with (H) from (PHI): `∂ₜ log u ≥ -θ₀/R²` at the centre
of `Qbar_R(t₁,x₁)`, `R ≤ r₀`, `θ₀ = θ₀(3, C_PH)`. -/
theorem temporal_sol {r0 CPH : ℝ} (hPHI : S.PHI r0 CPH) (hCPH : 1 ≤ CPH) {t1 : ℝ} {x1 : X}
    {R : ℝ} (hR : 0 < R) (hRr0 : R ≤ r0) [ProperSpace X] {u ut : ℝ → X → ℝ}
    (hu : S.Sol (cyl t1 x1 R) u ut) (hpos : ∀ q ∈ cyl t1 x1 R, 0 < u q.1 q.2) :
    -(theta0 3 CPH / R ^ 2) ≤ ut t1 x1 / u t1 x1 := by
  obtain ⟨hcu, hcut, hder⟩ := S.sol_cont hu
  have hsub3 : ∀ s z h, 0 < h → cyl s z (3 * Real.sqrt h) ⊆ cyl t1 x1 R →
      3 * Real.sqrt h ≤ r0 := fun s z h hh hc =>
    (cyl_radius_le (by positivity) hR.le hc).trans hRr0
  refine temporal_center (by norm_num) hCPH hR hpos hcu hcut hder ?_ ?_
  · intro s z h hh hc
    exact S.bh_H' hPHI hh (hsub3 s z h hh hc) (S.sol_mono hu hc)
      (fun q hq => (hpos q (hc hq)).le)
  · intro m s z h hh hc hw
    obtain ⟨wt, hwt⟩ := S.sol_w hu m
    exact S.bh_H' hPHI hh (hsub3 s z h hh hc) (S.sol_mono hwt hc) hw

/-- **Lemma `backward-harmonic`**, (G): `√Γ(v(s-h)) ≤ C_Γ/√h · v(s)` a.e. on `B(z, √h/8)`,
`C_Γ = 8 C_PE C_PH (1 + θ₀)`, for nonnegative solutions on `Qbar_{3√h}(s,z)`, `3√h ≤ r₀`. -/
theorem bh_G [ProperSpace X] [OpensMeasurableSpace X] {r0 CPH CPE : ℝ}
    (hPHI : S.PHI r0 CPH) (hPE : S.PE r0 CPE)
    (hCPH : 1 ≤ CPH) (hCPE : 0 ≤ CPE) {s : ℝ} {z : X} {h : ℝ} (hh : 0 < h)
    (h3 : 3 * Real.sqrt h ≤ r0) {v vt : ℝ → X → ℝ} (hv : S.Sol (cyl s z (3 * Real.sqrt h)) v vt)
    (hv0 : ∀ q ∈ cyl s z (3 * Real.sqrt h), 0 ≤ v q.1 q.2) :
    ∀ᵐ y ∂S.μ.restrict (ball z (Real.sqrt h / 8)), Real.sqrt (S.Γ (v (s - h)) y) ≤
      8 * CPE * CPH * (1 + theta0 3 CPH) / Real.sqrt h * v s y := by
  set ρ := Real.sqrt h with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hh
  have hρ2 : ρ ^ 2 = h := Real.sq_sqrt hh.le
  have hθ0 : 0 ≤ theta0 3 CPH := theta0_nonneg hCPH
  set θ := theta0 3 CPH with hθ
  -- the region of (PHI)
  set Reg := Icc (s - 6 * h / 5) (s - 4 * h / 5) ×ˢ ball z (ρ / 2) with hReg
  have hReg3 : Reg ⊆ cyl s z (3 * ρ) := by
    rintro ⟨t, y⟩ ⟨⟨h1, h2⟩, h3'⟩
    refine ⟨⟨?_, by linarith⟩, ?_⟩
    · rw [mul_pow, hρ2]; linarith
    · rw [mem_ball] at h3'; rw [mem_closedBall]; linarith
  have hPH := S.bh_H hPHI hh h3 hv hv0
  -- the constant `S₀ = C_PH inf_{B(z,ρ/2)} v(s,·)`
  set Sset := v s '' ball z (ρ / 2) with hSset
  have hz : z ∈ ball z (ρ / 2) := mem_ball_self (by positivity)
  have hsy : ∀ y ∈ ball z (ρ / 2), ((s, y) : ℝ × X) ∈ cyl s z (3 * ρ) := fun y hy =>
    ⟨⟨by nlinarith, le_rfl⟩, mem_closedBall.mpr (by rw [mem_ball] at hy; linarith)⟩
  have hbdd : BddBelow Sset := ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hv0 _ (hsy y hy)⟩
  set S0 := CPH * sInf Sset with hS0
  have hS1 : ∀ q ∈ Reg, v q.1 q.2 ≤ S0 := by
    intro q hq
    have : v q.1 q.2 / CPH ≤ sInf Sset := by
      refine le_csInf ⟨_, mem_image_of_mem _ hz⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [div_le_iff₀ (by linarith)]; linarith [hPH q hq y hy]
    rw [hS0]; rw [div_le_iff₀ (by linarith)] at this; linarith
  have hS2 : ∀ y ∈ ball z (ρ / 2), S0 ≤ CPH * v s y := fun y hy =>
    mul_le_mul_of_nonneg_left (csInf_le hbdd (mem_image_of_mem _ hy)) (by linarith)
  have hS00 : 0 ≤ S0 := (hv0 _ (hReg3 ⟨⟨by linarith, by linarith⟩, hz⟩)).trans
    (hS1 (s - h, z) ⟨⟨by linarith, by linarith⟩, hz⟩)
  -- bounds on `∂ₜv(s-h,·)` on `B(z,ρ/4)`
  have hvt : ∀ y ∈ ball z (ρ / 4), |vt (s - h) y| ≤ 64 * θ * S0 / h := by
    intro y hy
    rw [mem_ball] at hy
    have hKy : cyl (s - h) y (ρ / 8) ⊆ Reg := by
      rintro ⟨t, y'⟩ ⟨⟨h1, h2⟩, h3'⟩
      rw [mem_closedBall] at h3'
      refine ⟨⟨?_, by linarith⟩, mem_ball.mpr (by linarith [dist_triangle y' y z])⟩
      have : (ρ / 8) ^ 2 = h / 64 := by rw [div_pow, hρ2]; norm_num
      linarith
    have hKy3 := hKy.trans hReg3
    have hvK := S.sol_mono hv hKy3
    have hR8 : ρ / 8 ≤ r0 := by linarith
    have hρ8 : 0 < ρ / 8 := by positivity
    have e64 : theta0 3 CPH / (ρ / 8) ^ 2 = 64 * θ / h := by
      rw [div_pow, hρ2]; field_simp; ring
    have hcen : ((s - h, y) : ℝ × X) ∈ Reg := hKy (mem_cyl_self hρ8.le)
    have hvy0 : 0 ≤ v (s - h) y := hv0 _ (hReg3 hcen)
    have hvyS : v (s - h) y ≤ S0 := hS1 _ hcen
    -- lower bound, from `v + ε`
    have hlow : ∀ ε > 0, -(64 * θ / h) * (v (s - h) y + ε) ≤ vt (s - h) y := by
      intro ε hε
      have h1 := S.sol_affine hvK 1 ε
      simp only [one_mul] at h1
      have h2 := S.temporal_sol hPHI hCPH hρ8 hR8 h1
        (fun q hq => by have := hv0 q (hKy3 hq); linarith)
      rw [e64, le_div_iff₀ (by linarith)] at h2
      linarith
    -- upper bound, from `S₀ - v + ε`
    have hup : ∀ ε > 0, vt (s - h) y ≤ 64 * θ / h * (S0 - v (s - h) y + ε) := by
      intro ε hε
      have h1 := S.sol_affine hvK (-1) (S0 + ε)
      have h2 := S.temporal_sol hPHI hCPH hρ8 hR8 h1
        (fun q hq => by have := hS1 q (hKy hq); linarith)
      rw [e64, le_div_iff₀ (by linarith)] at h2
      linarith
    have hl : -(64 * θ / h) * v (s - h) y ≤ vt (s - h) y := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc : 0 < 64 * θ / h + 1 := by positivity
      have := hlow (ε / (64 * θ / h + 1)) (by positivity)
      have k : 64 * θ / h * (ε / (64 * θ / h + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith [div_nonneg (mul_nonneg (by norm_num :
          (0:ℝ) ≤ 64) hθ0) hh.le]
      nlinarith
    have hu' : vt (s - h) y ≤ 64 * θ / h * (S0 - v (s - h) y) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc : 0 < 64 * θ / h + 1 := by positivity
      have := hup (ε / (64 * θ / h + 1)) (by positivity)
      have k : 64 * θ / h * (ε / (64 * θ / h + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith [div_nonneg (mul_nonneg (by norm_num :
          (0:ℝ) ≤ 64) hθ0) hh.le]
      nlinarith
    have hc0 : 0 ≤ 64 * θ / h := by positivity
    rw [abs_le]
    constructor
    · have : 64 * θ / h * v (s - h) y ≤ 64 * θ / h * S0 := mul_le_mul_of_nonneg_left hvyS hc0
      have e : 64 * θ * S0 / h = 64 * θ / h * S0 := by ring
      rw [e]; linarith
    · have : 64 * θ / h * (S0 - v (s - h) y) ≤ 64 * θ / h * S0 :=
        mul_le_mul_of_nonneg_left (by linarith) hc0
      have e : 64 * θ * S0 / h = 64 * θ / h * S0 := by ring
      rw [e]; linarith
  -- the Poisson estimate on `B(z, ρ/8)`
  have hρ8 : 0 < ρ / 8 := by positivity
  have hball : ball z (2 * (ρ / 8)) = ball z (ρ / 4) := by congr 1; ring
  have hslice : S.Poisson (ball z (2 * (ρ / 8))) (v (s - h)) (vt (s - h)) := by
    rw [hball]
    refine S.slice hv (s - h) _ isOpen_ball ?_
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    rw [mem_singleton_iff] at ht; subst ht
    exact hReg3 ⟨⟨by linarith, by linarith⟩, ball_subset_ball (by linarith) hy⟩
  have hfb : ∀ y ∈ ball z (2 * (ρ / 8)), |v (s - h) y| ≤ S0 := by
    intro y hy
    rw [hball] at hy
    have hcen : ((s - h, y) : ℝ × X) ∈ Reg :=
      ⟨⟨by linarith, by linarith⟩, ball_subset_ball (by linarith) hy⟩
    rw [abs_of_nonneg (hv0 _ (hReg3 hcen))]; exact hS1 _ hcen
  have hgb : ∀ y ∈ ball z (2 * (ρ / 8)), |vt (s - h) y| ≤ 64 * θ * S0 / h := by
    intro y hy; rw [hball] at hy; exact hvt y hy
  have hPE' := hPE z (ρ / 8) hρ8 (by linarith) (v (s - h)) (vt (s - h)) S0 (64 * θ * S0 / h)
    hslice hfb hgb
  filter_upwards [hPE', ae_restrict_mem measurableSet_ball] with y hy hyB
  have hyB2 : y ∈ ball z (ρ / 2) := ball_subset_ball (by linarith) hyB
  have e : CPE * (S0 / (ρ / 8) + ρ / 8 * (64 * θ * S0 / h)) = 8 * CPE * (1 + θ) / ρ * S0 := by
    rw [← hρ2]; field_simp; ring
  rw [e] at hy
  have hk : 0 ≤ 8 * CPE * (1 + θ) / ρ := by positivity
  calc Real.sqrt (S.Γ (v (s - h)) y) ≤ 8 * CPE * (1 + θ) / ρ * S0 := hy
    _ ≤ 8 * CPE * (1 + θ) / ρ * (CPH * v s y) := mul_le_mul_of_nonneg_left (hS2 y hyB2) hk
    _ = 8 * CPE * CPH * (1 + θ) / ρ * v s y := by ring

/-- **Proposition `hub-LY`(a)** for regular solutions: under (PHI) and (PE) up to the radius
`r₀`, every positive regular solution `u` on `Qbar_R(t₀,x₀)`, `R ≤ r₀`, satisfies at each time
`s ∈ (t₀ - R²/16, t₀]`, a.e. on `B(x₀,R/4)`,
`Γ(log u) - δ ∂ₜ log u ≤ δ(4θ₀ + 144)/R²`, `δ = max(1, 9C_Γ²)`, `C_Γ = 8C_PE C_PH(1+θ₀)`. -/
theorem hub_regular [ProperSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {r0 CPH CPE : ℝ} (hPHI : S.PHI r0 CPH) (hPE : S.PE r0 CPE) (hCPH : 1 ≤ CPH)
    (hCPE : 0 ≤ CPE) {t0 : ℝ} {x0 : X} {R : ℝ} (hR : 0 < R) (hRr0 : R ≤ r0)
    {u ut : ℝ → X → ℝ} (hu : S.Sol (cyl t0 x0 R) u ut) (hpos : ∀ q ∈ cyl t0 x0 R, 0 < u q.1 q.2)
    {s : ℝ} (hs1 : t0 - R ^ 2 / 16 < s) (hs2 : s ≤ t0) :
    ∀ᵐ y ∂S.μ.restrict (ball x0 (R / 4)),
      S.Γ (fun y => Real.log (u s y)) y -
          max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) * (ut s y / u s y) ≤
        max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) *
          (4 * theta0 3 CPH + 16 * 3 ^ 2) / R ^ 2 := by
  obtain ⟨hcu, hcut, hder⟩ := S.sol_cont hu
  have hθ0 := theta0_nonneg (b := 3) hCPH
  have hsub3 : ∀ s z h, 0 < h → cyl s z (3 * Real.sqrt h) ⊆ cyl t0 x0 R →
      3 * Real.sqrt h ≤ r0 := fun s z h hh hc =>
    (cyl_radius_le (by positivity) hR.le hc).trans hRr0
  have he : ∀ h : ℝ, (1 / 8 : ℝ) * Real.sqrt h = Real.sqrt h / 8 := fun h => by ring
  refine local_mechanism S.μ S.Γ S.Γ_nonneg (by norm_num : (1 : ℝ) ≤ 3) hCPH (by positivity)
    (by norm_num : (0 : ℝ) < 1 / 8) hR hpos hcu hcut hder ?_ ?_ ?_ ?_ hs1 hs2 ?_ ?_
  · intro s z h hh hc
    exact S.bh_H' hPHI hh (hsub3 s z h hh hc) (S.sol_mono hu hc) (fun q hq => (hpos q (hc hq)).le)
  · intro m s z h hh hc hw
    obtain ⟨wt, hwt⟩ := S.sol_w hu m
    exact S.bh_H' hPHI hh (hsub3 s z h hh hc) (S.sol_mono hwt hc) hw
  · intro s z h hh hc
    rw [he]
    exact S.bh_G hPHI hPE hCPH hCPE hh (hsub3 s z h hh hc) (S.sol_mono hu hc)
      (fun q hq => (hpos q (hc hq)).le)
  · intro m s z h hh hc hw
    rw [he]
    obtain ⟨wt, hwt⟩ := S.sol_w hu m
    exact S.bh_G hPHI hPE hCPH hCPE hh (hsub3 s z h hh hc) (S.sol_mono hwt hc) hw
  · intro θ h hθ hh hsh φ hφ hφ0 hφa hW hb
    refine S.time_int hu (ball x0 (R / 4)) θ s h isOpen_ball isBounded_ball hθ hh ?_ φ hφ hφ0
      hφa hW hb
    rintro ⟨t, y⟩ ⟨⟨h1, h2⟩, h3⟩
    replace h3 := closure_ball_subset_closedBall h3
    rw [mem_closedBall] at h3
    exact ⟨⟨by nlinarith, by linarith⟩, mem_closedBall.mpr (by linarith)⟩
  · refine S.chain_log hu hpos s (ball x0 (R / 4)) isOpen_ball ?_
    rintro ⟨t, y⟩ ⟨ht, h3⟩
    rw [mem_singleton_iff] at ht; subst ht
    rw [mem_ball] at h3
    exact ⟨⟨by nlinarith, hs2⟩, mem_closedBall.mpr (by linarith)⟩

/-- A property holding a.e. on every ball `B(x₀,ε)` holds a.e. on `X`. -/
lemma ae_of_balls [OpensMeasurableSpace X] [SecondCountableTopology X] (μ : Measure X)
    {ε : ℝ} (hε : 0 < ε) {P : X → Prop} (h : ∀ x0 : X, ∀ᵐ y ∂μ.restrict (ball x0 ε), P y) :
    ∀ᵐ y ∂μ, P y := by
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x0 : X => ball x0 ε) (fun x0 => isOpen_ball)
  have : Countable T := hT.to_subtype
  have hall : ∀ᵐ y ∂μ, ∀ x0 : T, y ∈ ball (x0 : X) ε → P y :=
    ae_all_iff.mpr fun x0 => (ae_restrict_iff' measurableSet_ball).mp (h x0)
  filter_upwards [hall] with y hy
  have : y ∈ ⋃ i ∈ T, ball i ε := by rw [hTU]; exact mem_iUnion.mpr ⟨y, mem_ball_self hε⟩
  obtain ⟨i, hiT, hyi⟩ := mem_iUnion₂.mp this
  exact hy ⟨i, hiT⟩ hyi

/-- **Proposition `hub-LY`(b)**: if the kernel sections `(s,y) ↦ p_s(x,y)` are positive regular
solutions, then for every `t > 0`, a.e. in `y`,
`Γ_y(log p_t(x,y)) - δ ∂ₜ log p_t(x,y) ≤ δ(4θ₀ + 144)(4/t + 1/r₀²)`. -/
theorem hub_kernel [ProperSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {r0 CPH CPE : ℝ} (hr0 : 0 < r0) (hPHI : S.PHI r0 CPH) (hPE : S.PE r0 CPE) (hCPH : 1 ≤ CPH)
    (hCPE : 0 ≤ CPE) {p p' : ℝ → X → X → ℝ} {x : X}
    (hker : ∀ K : Set (ℝ × X), (∀ q ∈ K, 0 < q.1) →
      S.Sol K (fun s y => p s x y) (fun s y => p' s x y))
    (hp : ∀ s > 0, ∀ y, 0 < p s x y) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y ∂S.μ, S.Γ (fun y => Real.log (p t x y)) y -
          max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) * (p' t x y / p t x y) ≤
        max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) *
          (4 * theta0 3 CPH + 16 * 3 ^ 2) * (4 / t + 1 / r0 ^ 2) := by
  set R := min (Real.sqrt t / 2) r0 with hRdef
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hR : 0 < R := lt_min (by positivity) hr0
  have hR1 : R ≤ Real.sqrt t / 2 := min_le_left _ _
  have hR2 : R ≤ r0 := min_le_right _ _
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hRt : R ^ 2 ≤ t / 4 := by
    have := pow_le_pow_left₀ hR.le hR1 2
    rw [div_pow, hst] at this; linarith
  have hθ0 := theta0_nonneg (b := 3) hCPH
  set δ := max 1 (9 * (8 * CPE * CPH * (1 + theta0 3 CPH)) ^ 2) with hδ
  have hδ0 : 0 ≤ δ := le_trans zero_le_one (le_max_left _ _)
  have hinv : 1 / R ^ 2 ≤ 4 / t + 1 / r0 ^ 2 := by
    rcases le_total (Real.sqrt t / 2) r0 with h | h
    · have hR' : R = Real.sqrt t / 2 := min_eq_left h
      have : 1 / R ^ 2 = 4 / t := by rw [hR', div_pow, hst]; field_simp; ring
      rw [this]; have : 0 ≤ 1 / r0 ^ 2 := by positivity
      linarith
    · have hR' : R = r0 := min_eq_right h
      rw [hR']; have : 0 ≤ 4 / t := by positivity
      linarith
  refine ae_of_balls S.μ (by positivity : 0 < R / 4) fun x0 => ?_
  have hpos' : ∀ q ∈ cyl t x0 R, 0 < q.1 := fun q hq => by
    have := hq.1.1; linarith
  have h := S.hub_regular hPHI hPE hCPH hCPE (t0 := t) (x0 := x0) hR hR2
    (hker _ hpos') (fun q hq => hp q.1 (hpos' q hq) q.2)
    (by nlinarith : t - R ^ 2 / 16 < t) le_rfl
  filter_upwards [h] with y hy
  refine hy.trans ?_
  have hc : 0 ≤ δ * (4 * theta0 3 CPH + 16 * 3 ^ 2) := by positivity
  calc δ * (4 * theta0 3 CPH + 16 * 3 ^ 2) / R ^ 2
      = δ * (4 * theta0 3 CPH + 16 * 3 ^ 2) * (1 / R ^ 2) := by ring
    _ ≤ δ * (4 * theta0 3 CPH + 16 * 3 ^ 2) * (4 / t + 1 / r0 ^ 2) :=
        mul_le_mul_of_nonneg_left hinv hc

end SolClass

end LiYau
