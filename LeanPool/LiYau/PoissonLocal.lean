/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.RevCut
public import LeanPool.LiYau.Absorption

/-!
# Lemma `rev-resolvent` and Proposition `smoothing-poisson`, Steps 1–2 (paper, Section 6.4,
  `sec:rev-iii`)

`PEKernel` adds the generator `L` (predicate `LDom g h`: `g ∈ Dom(L)`, `Lg = h`) with:
* `Lb_LDom`: the bound `Lb χ K` comes from a Borel version of `Lχ` with `|Lχ| ≤ K`;
* `L_local`: strong locality of `L` (`Lg = 0` where `g` is constant) [FOT, §3.2]; the
  locality of `Γ` (`Γ_local`, `Γ_congr`) is in `EnergyStructure`;
* `product`: the product rule `L(χg) = χLg + gLχ + 2Γ(χ,g)` (Γ-calculus);
* `ftc`: `g = P_Tg - ∫₀ᵀP_sLg ds` (semigroup calculus);
* `semigroup_int`: sublinearity of `√Γ` along `s ↦ P_sh` (Γ-calculus);
* `resolvent` (theorem): `√Γ(g) ≤ K₀ + ∫₀ᵀφ` from these three fields.

Proved: `rev_resolvent` (**Lemma `rev-resolvent`**,
`√Γ(g) ≤ C_w‖g‖_∞/√T + 2C_w√T‖Lg‖_∞`), and `local_grad` (Steps 1–2 of Proposition
`smoothing-poisson`: `(ρ - d(o,z))√Γ(g)(z) ≤ 3A` on `B(o,ρ)` when `√Γ(g)` is a priori bounded).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal Interval

namespace LiYau


/-- `CutKernel` with the generator. -/
structure PEKernel (X : Type*) [MetricSpace X] [MeasurableSpace X] extends CutKernel X where
  /-- `LDom g h`: `g ∈ Dom(L)` and `Lg = h` a.e. -/
  LDom : (X → ℝ) → (X → ℝ) → Prop
  Lb_LDom : ∀ χ : X → ℝ, ∀ K : ℝ, Lb χ K → ∃ h, LDom χ h ∧ Measurable h ∧ ∀ᵐ x ∂μ, |h x| ≤ K
  /-- Strong locality of `L`. -/
  L_local : ∀ g h : X → ℝ, LDom g h → ∀ U : Set X, IsOpen U → ∀ a : ℝ, (∀ x ∈ U, g x = a) →
    ∀ᵐ x ∂μ.restrict U, h x = 0
  Γb_meas : ∀ f g, Measurable (Γb f g)
  /-- Product rule. -/
  product : ∀ g k χ h : X → ℝ, LDom g k → LDom χ h → Continuous χ → HasCompactSupport χ →
    LDom (fun x => χ x * g x) (fun x => χ x * k x + g x * h x + 2 * Γb χ g x)
  /-- Semigroup calculus [FOT, Lemma 1.3.2]: for `g ∈ Dom(L)`, `P_Tg - g = ∫₀ᵀ P_sLg ds`. -/
  ftc : ∀ g h : X → ℝ, LDom g h → ∀ T > 0,
    ∀ᵐ x ∂μ, g x = ∫ y, p T x y * g y ∂μ - ∫ s in (0 : ℝ)..T, ∫ y, p s x y * h y ∂μ
  /-- Γ-calculus [FOT, §3.2]: sublinearity of `√Γ` and its integrated form along the
  `𝓕`-valued path `s ↦ P_s h` (Riemann sums in `𝓕`):
  `√Γ(P_Tg - ∫₀ᵀP_sh ds) ≤ √Γ(P_Tg) + ∫₀ᵀ √Γ(P_sh) ds`. -/
  semigroup_int : ∀ g h : X → ℝ, LDom g h → Measurable h → ∀ T > 0, ∀ φ : ℝ → ℝ,
    (∀ s ∈ Ioc 0 T, ∀ᵐ x ∂μ, Real.sqrt (Γ (fun x => ∫ y, p s x y * h y ∂μ) x) ≤ φ s) →
    IntervalIntegrable φ volume 0 T →
    ∀ᵐ x ∂μ, Real.sqrt (Γ (fun x => ∫ y, p T x y * g y ∂μ -
        ∫ s in (0 : ℝ)..T, ∫ y, p s x y * h y ∂μ) x) ≤
      Real.sqrt (Γ (fun x => ∫ y, p T x y * g y ∂μ) x) + ∫ s in (0 : ℝ)..T, φ s

namespace PEKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : PEKernel X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- `g = P_Tg - ∫₀ᵀP_sLg ds` (`ftc`) and the integrated sublinearity of `√Γ`
(`semigroup_int`, `Γ_congr`): `√Γ(g) ≤ K₀ + ∫₀ᵀ φ` when `√Γ(P_Tg) ≤ K₀` and
`√Γ(P_sLg) ≤ φ(s)` (paper, proof of Lemma `rev-resolvent`). -/
theorem resolvent (g h : X → ℝ) (hL : G.LDom g h) (hhm : Measurable h) (T : ℝ) (hT : 0 < T)
    (K0 : ℝ) (φ : ℝ → ℝ)
    (hK0 : ∀ᵐ x ∂G.μ, Real.sqrt (G.Γ (fun x => ∫ y, G.p T x y * g y ∂G.μ) x) ≤ K0)
    (hφ : ∀ s ∈ Ioc 0 T, ∀ᵐ x ∂G.μ,
      Real.sqrt (G.Γ (fun x => ∫ y, G.p s x y * h y ∂G.μ) x) ≤ φ s)
    (hφi : IntervalIntegrable φ volume 0 T) :
    ∀ᵐ x ∂G.μ, Real.sqrt (G.Γ g x) ≤ K0 + ∫ s in (0 : ℝ)..T, φ s := by
  have hc := G.Γ_congr _ _ (G.ftc g h hL T hT)
  filter_upwards [hc, G.semigroup_int g h hL hhm T hT φ hφ hφi, hK0] with x hx h1 h2
  rw [hx]
  linarith

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- `Γ` of a constant vanishes a.e. (Lemma `Lipschitz-calculus`(a) with `k = 0`). -/
lemma Γ_const (a : ℝ) : ∀ᵐ x ∂G.μ, G.Γ (fun _ => a) x = 0 := by
  have h := (G.lipschitz (U := univ) isOpen_univ
    (LipschitzWith.const (α := X) a).lipschitzOnWith).2
  rw [Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  exact le_antisymm (by simpa using hx) (G.Γ_nonneg _ _)

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- **Lemma `rev-resolvent`**: for `g ∈ Dom(L)` bounded with compact support and `Lg` bounded
and a.e. supported in a compact set, `√Γ(g) ≤ C_w‖g‖_∞/√T + 2C_w√T‖Lg‖_∞`, `0 < T ≤ R₀²`. -/
theorem rev_resolvent {R0 Cw : ℝ} (_hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    {T : ℝ} (hT : 0 < T) (hTR : T ≤ R0 ^ 2) {g h : X → ℝ} (hL : G.LDom g h)
    (hgm : Measurable g) {Sg : ℝ} (hSg : ∀ x, |g x| ≤ Sg) (hgc : HasCompactSupport g)
    (hhm : Measurable h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hMh : ∀ᵐ x ∂G.μ, |h x| ≤ Mh)
    {Kc : Set X} (hKc : IsCompact Kc) (hhK : ∀ᵐ x ∂G.μ, x ∉ Kc → h x = 0) :
    ∀ᵐ x ∂G.μ, Real.sqrt (G.Γ g x) ≤ Cw / Real.sqrt T * Sg + 2 * Cw * Real.sqrt T * Mh := by
  set h' : X → ℝ := Kc.indicator (fun x => max (-Mh) (min Mh (h x))) with hh'
  have hh'm : Measurable h' :=
    (measurable_const.max (measurable_const.min hhm)).indicator hKc.isClosed.measurableSet
  have hh'b : ∀ y, |h' y| ≤ Mh := fun y => by
    rw [hh']
    by_cases hy : y ∈ Kc
    · rw [indicator_of_mem hy, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · rw [indicator_of_notMem hy, abs_zero]; exact hMh0
  have hh'c : HasCompactSupport h' :=
    HasCompactSupport.intro hKc fun y hy => indicator_of_notMem hy _
  have hae : h' =ᵐ[G.μ] h := by
    filter_upwards [hMh, hhK] with y h1 h2
    rw [hh']
    by_cases hy : y ∈ Kc
    · rw [indicator_of_mem hy]
      rw [abs_le] at h1
      rw [min_eq_right h1.2, max_eq_right h1.1]
    · rw [indicator_of_notMem hy, h2 hy]
  have hP : ∀ s, (fun x => ∫ y, G.p s x y * h y ∂G.μ) = fun x => ∫ y, G.p s x y * h' y ∂G.μ :=
    fun s => funext fun x => integral_congr_ae (by
      filter_upwards [hae] with y hy; rw [hy])
  obtain ⟨hI, hJ⟩ := GradientKernel.integral_sqrt_bound (Λ := 0) (A := 1) one_pos hT
  simp only [Real.sqrt_zero, zero_add, Real.sqrt_one, zero_mul, one_mul] at hI hJ
  set φ : ℝ → ℝ := fun s => Cw * Mh * (1 / Real.sqrt s) with hφ
  have hφi : IntervalIntegrable φ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hI.const_mul (Cw * Mh))
  have hφint : ∫ s in (0 : ℝ)..T, φ s = 2 * Cw * Real.sqrt T * Mh := by
    rw [intervalIntegral.integral_of_le hT.le, hφ, integral_const_mul, hJ]; ring
  have hres := G.resolvent g h hL hhm T hT (Cw / Real.sqrt T * Sg) φ
    (hwBE T hT hTR g hgm Sg hSg hgc)
    (fun s hs => by
      rw [hP s]
      have := hwBE s hs.1 (hs.2.trans hTR) h' hh'm Mh hh'b hh'c
      filter_upwards [this] with x hx
      rw [hφ]; simp only; rw [mul_one_div] at *
      calc Real.sqrt (G.Γ (fun x => ∫ y, G.p s x y * h' y ∂G.μ) x) ≤ Cw / Real.sqrt s * Mh := hx
        _ = Cw * Mh / Real.sqrt s := by ring) hφi
  rw [hφint] at hres
  exact hres

/-- The constant `e = √η = 1/(48(C_w√C_Γ + 1))` of Step 2. -/
noncomputable def eta2 (c Cw : ℝ) : ℝ := 1 / (48 * (Cw * Real.sqrt (G.cutΓ c Cw) + 1))

/-- The constant `A = C_w S/e + 2C_w e(ρ²M + C_cut S)` of Step 2. -/
noncomputable def A2 (c Cw S M ρ : ℝ) : ℝ :=
  Cw * S / G.eta2 c Cw + 2 * Cw * G.eta2 c Cw * (ρ ^ 2 * M + G.cutC c Cw * S)

/-- **Proposition `smoothing-poisson`, Steps 1–2**: under (iii), if `g ∈ Dom(L)` is Borel with
`|g| ≤ S`, `Lg = k` with `|k| ≤ M` a.e. on `B(o,ρ)`, `ρ ≤ R₀`, and `√Γ(g)` is a priori
bounded on `B(o,ρ)`, then `(ρ - d(o,z))√Γ(g)(z) ≤ 3A` for a.e. `z ∈ B(o,ρ)`. -/
theorem local_grad_on
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) {o : X} {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R0)
    {g k : X → ℝ} (hL : G.LDom g k) (hgm : Measurable g) (hkm : Measurable k)
    {S M : ℝ} (hS0 : 0 ≤ S) (hS : ∀ x ∈ ball o ρ, |g x| ≤ S) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂G.μ, x ∈ ball o ρ → |k x| ≤ M)
    {N0 : ℝ} (hN0 : ∀ᵐ x ∂G.μ, x ∈ ball o ρ → Real.sqrt (G.Γ g x) ≤ N0) :
    ∀ᵐ z ∂G.μ, z ∈ ball o ρ →
      (ρ - dist o z) * Real.sqrt (G.Γ g z) ≤ 3 * G.A2 c Cw S M ρ := by
  set e := G.eta2 c Cw with he
  set CΓ := G.cutΓ c Cw with hCΓ
  have hCΓ0 : 0 ≤ CΓ := by
    rw [hCΓ, CutKernel.cutΓ, epsCut]; have := G.aΘ_nonneg; positivity
  set Cc := G.cutC c Cw with hCc
  have hCc0 : 0 ≤ Cc := G.cutC_nonneg c Cw
  have hden : 0 < 48 * (Cw * Real.sqrt CΓ + 1) := by positivity
  have he0 : 0 < e := by rw [he, eta2, ← hCΓ]; exact div_pos one_pos hden
  have he1 : e ≤ 1 := by
    rw [he, eta2, ← hCΓ, div_le_one hden]; nlinarith [Real.sqrt_nonneg CΓ]
  have hβ : 16 * Cw * e * Real.sqrt CΓ ≤ 1 / 3 := by
    have : e * (48 * (Cw * Real.sqrt CΓ + 1)) = 1 := by
      rw [he, eta2, ← hCΓ, one_div, inv_mul_cancel₀ hden.ne']
    nlinarith [Real.sqrt_nonneg CΓ, mul_nonneg hCw (Real.sqrt_nonneg CΓ)]
  set A := G.A2 c Cw S M ρ with hA
  have hA0 : 0 ≤ A := by rw [hA, A2, ← he, ← hCc]; positivity
  set β := 16 * Cw * e * Real.sqrt CΓ with hβdef
  have hβ0 : 0 ≤ β := by positivity
  have hstep : ∀ N : ℝ, 0 ≤ N →
      (∀ᵐ z ∂G.μ, z ∈ ball o ρ → (ρ - dist o z) * Real.sqrt (G.Γ g z) ≤ N) →
      ∀ w ∈ ball o ρ, ∀ᵐ z ∂G.μ, z ∈ ball w ((ρ - dist o w) / 2) →
        (ρ - dist o w) * Real.sqrt (G.Γ g z) ≤ A + β * N := by
    intro N hN hNv w hw
    set r := ρ - dist o w with hr
    have hr0 : 0 < r := by rw [mem_ball, dist_comm] at hw; rw [hr]; linarith
    have hrρ : r ≤ ρ := by rw [hr]; linarith [dist_nonneg (x := o) (y := w)]
    obtain ⟨χ, hχc, hχ01, hχ1, hχcs, -, hχLb, hχs3, hΓχ⟩ :=
      G.toCutKernel.rev_cut hgeo hc hD hCw hwBE hR0 w r hr0 (hrρ.trans hρR)
    obtain ⟨hχ, hLχ, hχm, hχb⟩ := G.Lb_LDom χ _ hχLb
    have hU : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
    have hχ0 : ∀ x ∈ (tsupport χ)ᶜ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    have hhχ0 : ∀ᵐ x ∂G.μ, x ∉ tsupport χ → hχ x = 0 := by
      have := G.L_local χ hχ hLχ _ hU 0 hχ0
      rwa [ae_restrict_iff' hU.measurableSet] at this
    have hΓχ0 : ∀ᵐ x ∂G.μ, x ∉ tsupport χ → G.Γ χ x = 0 := by
      have h1 := G.Γ_local χ (fun _ => 0) _ hU hχ0
      rw [ae_restrict_iff' hU.measurableSet] at h1
      filter_upwards [h1, G.Γ_const 0] with x hx h0 hxU
      rw [hx hxU, h0]
    -- the localized function
    have hprod := G.product g k χ hχ hL hLχ hχc hχcs
    set kk : X → ℝ := fun x => χ x * k x + g x * hχ x + 2 * G.Γb χ g x with hkk
    have hkkm : Measurable kk :=
      ((hχc.measurable.mul hkm).add (hgm.mul hχm)).add (measurable_const.mul (G.Γb_meas χ g))
    set Bd := M + S * (Cc / r ^ 2) + 2 * (Real.sqrt (CΓ / r ^ 2) * (4 * N / r)) with hBd
    have hBd0 : 0 ≤ Bd := by positivity
    have hkkb : ∀ᵐ x ∂G.μ, |kk x| ≤ Bd := by
      filter_upwards [hM, hχb, hhχ0, hΓχ0, G.cs χ g, hΓχ, hNv] with x hMx hbx h0x hΓ0x hcsx hΓx hNx
      by_cases hx : x ∈ tsupport χ
      · have hxB : x ∈ closedBall w (3 * r / 4) := hχs3 hx
        have hdx : dist o x ≤ dist o w + 3 * r / 4 := by
          have := dist_triangle o w x
          rw [mem_closedBall, dist_comm] at hxB; linarith
        have hxo : x ∈ ball o ρ := by rw [mem_ball, dist_comm]; linarith
        have hr4 : r / 4 ≤ ρ - dist o x := by linarith
        have hgx : Real.sqrt (G.Γ g x) ≤ 4 * N / r := by
          rw [le_div_iff₀ hr0]
          have := hNx hxo
          nlinarith [Real.sqrt_nonneg (G.Γ g x)]
        have hχx : Real.sqrt (G.Γ χ x) ≤ Real.sqrt (CΓ / r ^ 2) := Real.sqrt_le_sqrt hΓx
        have t1 : |χ x * k x| ≤ M := by
          rw [abs_mul, abs_of_nonneg (hχ01 x).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 x).2).trans (hMx hxo)
        have t2 : |g x * hχ x| ≤ S * (Cc / r ^ 2) := by
          rw [abs_mul]; exact mul_le_mul (hS x hxo) hbx (abs_nonneg _) hS0
        have t3 : |2 * G.Γb χ g x| ≤ 2 * (Real.sqrt (CΓ / r ^ 2) * (4 * N / r)) := by
          rw [abs_mul, abs_two]
          refine mul_le_mul_of_nonneg_left (hcsx.trans ?_) (by norm_num)
          exact mul_le_mul hχx hgx (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        calc |kk x| ≤ |χ x * k x| + |g x * hχ x| + |2 * G.Γb χ g x| := by
              rw [hkk]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ Bd := by rw [hBd]; linarith
      · have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have h2 : G.Γb χ g x = 0 := by
          have := hcsx; rw [hΓ0x hx, Real.sqrt_zero, zero_mul] at this
          exact abs_nonpos_iff.1 this
        rw [hkk]; simp only [h1, h0x hx, h2, zero_mul, mul_zero, add_zero, abs_zero]
        exact hBd0
    have hkkK : ∀ᵐ x ∂G.μ, x ∉ tsupport χ → kk x = 0 := by
      filter_upwards [hhχ0, hΓχ0, G.cs χ g] with x h0x hΓ0x hcsx hx
      have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h2 : G.Γb χ g x = 0 := by
        have := hcsx; rw [hΓ0x hx, Real.sqrt_zero, zero_mul] at this
        exact abs_nonpos_iff.1 this
      rw [hkk]; simp only [h1, h0x hx, h2, zero_mul, mul_zero, add_zero]
    have hχgb : ∀ x, |χ x * g x| ≤ S := fun x => by
      by_cases hx : x ∈ tsupport χ
      · have hb := hχs3 hx
        rw [mem_closedBall, dist_comm] at hb
        have hxo : x ∈ ball o ρ := by
          rw [mem_ball, dist_comm]
          linarith [dist_triangle o w x]
        rw [abs_mul, abs_of_nonneg (hχ01 x).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 x).2).trans (hS x hxo)
      rwa [image_eq_zero_of_notMem_tsupport hx,zero_mul,abs_zero]
    have hχgc : HasCompactSupport (fun x => χ x * g x) := hχcs.mul_right
    set T := e ^ 2 * r ^ 2 with hT
    have hT0 : 0 < T := by positivity
    have hTR : T ≤ R0 ^ 2 := by
      have h1 : e ^ 2 ≤ 1 := pow_le_one₀ he0.le he1
      have h2 : r ^ 2 ≤ R0 ^ 2 := pow_le_pow_left₀ hr0.le (hrρ.trans hρR) 2
      nlinarith [sq_nonneg r]
    have hsT : Real.sqrt T = e * r := by
      rw [hT, show e ^ 2 * r ^ 2 = (e * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hres := G.rev_resolvent hCw hwBE hT0 hTR hprod (hχc.measurable.mul hgm) hχgb hχgc
      hkkm hBd0 hkkb hχcs hkkK
    -- on `B(w,r/2)`, `χ g = g`
    have hloc := G.Γ_local (fun x => χ x * g x) g (ball w (r / 2)) isOpen_ball
      (fun x hx => by rw [hχ1 x hx, one_mul])
    rw [ae_restrict_iff' measurableSet_ball] at hloc
    filter_upwards [hres, hloc] with z hz hlz hzB
    rw [← hlz hzB, hsT] at *
    have hz' := hz
    rw [hsT] at hz'
    have hr2 : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr0.le hrρ 2
    have hsq : Real.sqrt (CΓ / r ^ 2) = Real.sqrt CΓ / r := by
      rw [Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr0.le]
    calc r * Real.sqrt (G.Γ (fun x => χ x * g x) z)
        ≤ r * (Cw / (e * r) * S + 2 * Cw * (e * r) * Bd) :=
          mul_le_mul_of_nonneg_left hz' hr0.le
      _ = Cw * S / e + 2 * Cw * e * (r ^ 2 * M + Cc * S) + β * N := by
          rw [hBd, hsq, hβdef]; field_simp; ring
      _ ≤ Cw * S / e + 2 * Cw * e * (ρ ^ 2 * M + Cc * S) + β * N := by
          gcongr
      _ = A + β * N := by rw [hA, A2, ← he, ← hCc]
  have hN0' : ∀ᵐ z ∂G.μ, z ∈ ball o ρ → (ρ - dist o z) * Real.sqrt (G.Γ g z) ≤ ρ * max N0 0 := by
    filter_upwards [hN0] with z hz hzB
    have h1 : 0 ≤ ρ - dist o z := by rw [mem_ball, dist_comm] at hzB; linarith
    have h2 : ρ - dist o z ≤ ρ := by linarith [dist_nonneg (x := o) (y := z)]
    exact mul_le_mul h2 ((hz hzB).trans (le_max_left _ _)) (Real.sqrt_nonneg _) hρ.le
  have habs := absorption (μ := G.μ) hA0 hβ0 (by linarith) (fun z => Real.sqrt_nonneg _)
    hstep hN0'
  filter_upwards [habs] with z hz hzB
  refine (hz hzB).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Global boundedness is enough for the local estimate. -/
theorem local_grad
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c Cw : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 →
      G.μ (ball x (2 * r)) ≤ ENNReal.ofReal c * G.μ (ball x r))
    (hCw : 0 ≤ Cw)
    (hwBE : ∀ t : ℝ, 0 < t → t ≤ R0 ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
      (∀ y, |g y| ≤ M) → HasCompactSupport g →
      ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤
        Cw / Real.sqrt t * M)
    (hR0 : 0 < R0) {o : X} {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R0)
    {g k : X → ℝ} (hL : G.LDom g k) (hgm : Measurable g) (hkm : Measurable k)
    {S M : ℝ} (hS0 : 0 ≤ S) (hS : ∀ x, |g x| ≤ S) (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂G.μ, x ∈ ball o ρ → |k x| ≤ M)
    {N0 : ℝ} (hN0 : ∀ᵐ x ∂G.μ, x ∈ ball o ρ → Real.sqrt (G.Γ g x) ≤ N0) :
    ∀ᵐ z ∂G.μ, z ∈ ball o ρ →
      (ρ - dist o z) * Real.sqrt (G.Γ g z) ≤ 3 * G.A2 c Cw S M ρ :=
  G.local_grad_on hgeo hc hD hCw hwBE hR0 hρ hρR hL hgm hkm hS0
    (fun x _ => hS x) hM0 hM hN0

end PEKernel

end LiYau
