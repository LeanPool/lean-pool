/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.MeasureTests
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Action
public import LeanPool.SolaUnique.Library.DMOP.Products.Defs

/-!
# The product identity at a fixed height

Bound the truncated flux and use the product formulation to construct
the signed measure representing the flux at a fixed height.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

open scoped ZeroAtInfty NNReal CompactlySupported BoundedContinuousFunction

/-! ### The product identity at one height -/

/-- The product identity tested with a Lipschitz `h` constant off `(-M, M)` and a smooth factor
`ψ` with bounded values and derivative. -/
theorem DL1_prod_apply {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {M : ℝ} (hM : 0 < M) {h : ℝ → ℝ}
    {K : NNReal} (hh : LipschitzWith K h) (hhM : ∀ t : ℝ, M ≤ t → h t = h M)
    (hhm : ∀ t : ℝ, t ≤ -M → h t = h (-M)) {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {C : ℝ} (hψC : ∀ x, |ψ x| ≤ C) (hDψC : ∀ x, ‖fderiv ℝ ψ x‖ ≤ C)
    (hw : ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (u x) * ψ x)) :
    Integrable (fun x => deriv h (u x) * ψ x * dot (a x (G x)) (G x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      μd.Integrable (fun x => h ((max ((-M : ℝ) : EReal)
        (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * ψ x) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * ψ x * dot (a x (G x)) (G x)) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            h (u x) * dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)) =
        (∫ᵛ x, h ((max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) *
            ψ x ∂<•μd) +
          h M * (∫ x, ψ (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) -
          h (-M) * ∫ x, ψ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  have hr : (n : ℝ) < n + 1 := by linarith
  have hr1 : (1 : ℝ) ≤ n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hψtop : MemLp ψ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound hψ.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hψC x)
  obtain ⟨h1, h2, h3, -, -, h6⟩ := hP.2.2 ((n : ℝ) + 1) hr ψ
    (fun x i => fderiv ℝ ψ x (Pi.single i 1)) h M hM (memSobolev_of_bounded_smooth hΩ hr1 hψ hψC
        hDψC)
    hψtop hψ.continuous.continuousOn ⟨K, hh⟩ hhM hhm hw
  exact ⟨h1, h2, h3, h6⟩

/-- A smooth function with compact support has bounded values and bounded derivative. -/
theorem DL1_bounds {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ, (∀ x, |ψ x| ≤ C) ∧ ∀ x, ‖fderiv ℝ ψ x‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨C2, hC2⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv (𝕜 := ℝ))
  exact ⟨max C1 C2, fun x => by rw [← Real.norm_eq_abs]; exact (hC1 x).trans (le_max_left _ _),
    fun x => (hC2 x).trans (le_max_right _ _)⟩

/-- The values of a signed integral of a function bounded by `c` are bounded by `c |μ|(X)`. -/
theorem DL1_abs_vint_le {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X) {f : X → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, |f x| ≤ c) :
    |∫ᵛ x, f x ∂<•μ| ≤ c * μ.variation.real Set.univ := by
  have : IsFiniteMeasure μ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  rw [← Real.norm_eq_abs]
  calc ‖∫ᵛ x, f x ∂<•μ‖ ≤ c * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ *
        μ.variation.real Set.univ :=
        VectorMeasure.norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf x)
    _ ≤ c * 1 * μ.variation.real Set.univ := by gcongr
    _ = c * μ.variation.real Set.univ := by ring

theorem DL1_tendsto_of_eq {f : ℕ → ℝ} {c : ℝ} (h : ∀ j, c = f j) :
    Tendsto f atTop (𝓝 c) :=
  tendsto_const_nhds.congr' (Eventually.of_forall h)

theorem DL1_tendsto_of_ev {f : ℕ → ℝ} {c : ℝ} (h : ∀ᶠ j in atTop, c = f j) :
    Tendsto f atTop (𝓝 c) :=
  tendsto_const_nhds.congr' h

/-- The flux bound at a height `k` (route step 3): for a smooth test `ψ` with `|ψ| ≤ L`,
`|∫_{|u| < k} a(x,G)·Dψ| ≤ (2 |μd|(Ω) + μp(Ω) + μm(Ω)) L`. The product identity with the inner
ramp `h_ε` and `ψ` expresses `∫ h_ε(u) a(x,G)·Dψ` through `μd` and the strip term
`∫ h_ε'(u) ψ a(x,G)·G`; the product identity with the odd ramp `(T_k - T_{k-ε})/ε` and the
factor `1` bounds the strip energy (`|h_ε'| ≤ s_ε'` off the kinks, where `G = 0` a.e.); then
`ε → 0`. -/
theorem DL1_flux_bound {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z)
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) {L : ℝ} (hL : ∀ x, |ψ x| ≤ L)
    (hint : Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    |∫ x in (Ω : Set (Fin n → ℝ)), {x | |u x| < k}.indicator
        (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x| ≤
      (2 * μd.variation.real Set.univ +
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ +
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ) * L := by
  have hT := hP.1
  have hum : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) := hT.1
  obtain ⟨v, hv0, hvv, hvg, -⟩ := hT.2.2.2.2 k hk
  obtain ⟨Cψ, hψC, hDψC⟩ := DL1_bounds hψ hψc
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hpos : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ dot (a x (G x)) (G x) := by
    filter_upwards [hcoer] with x hx
    exact (mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) p)).trans (hx (G x))
  -- the bound at each `ε ∈ (0, k)`
  have hstep : ∀ ε : ℝ, 0 < ε → ε < k →
      |∫ x in (Ω : Set (Fin n → ℝ)), DL1_inner k ε (u x) *
        dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))| ≤
      (2 * μd.variation.real Set.univ +
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ +
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ) * L := by
    intro ε hε hεk
    have hkε : 0 < k - ε := by linarith
    obtain ⟨Ki, hKi⟩ := DL1_lipschitz_inner (k := k) hε
    obtain ⟨Ko, hKo⟩ := DL1_lipschitz_odd (k := k) hε
    have hik : DL1_inner k ε k = 0 := DL1_inner_of_ge hε hεk (by rw [abs_of_pos hk])
    have hik' : DL1_inner k ε (-k) = 0 :=
      DL1_inner_of_ge hε hεk (by rw [abs_neg, abs_of_pos hk])
    have hiM : ∀ t : ℝ, k ≤ t → DL1_inner k ε t = DL1_inner k ε k := fun t ht => by
      rw [hik, DL1_inner_of_ge hε hεk (by rw [abs_of_pos (by linarith)]; exact ht)]
    have him : ∀ t : ℝ, t ≤ -k → DL1_inner k ε t = DL1_inner k ε (-k) := fun t ht => by
      rw [hik', DL1_inner_of_ge hε hεk (by rw [abs_of_neg (by linarith)]; linarith)]
    have hok : DL1_odd k ε k = 1 := by
      unfold DL1_odd
      rw [DL1_cut_of_ge (by linarith) le_rfl,
        DL1_cut_of_le (by linarith) (by linarith : -k ≤ k - ε), sub_zero]
    have hok' : DL1_odd k ε (-k) = -1 := by
      unfold DL1_odd
      rw [DL1_cut_of_le (by linarith) (by linarith : -k ≤ k - ε),
        DL1_cut_of_ge (by linarith) (by linarith : k ≤ -(-k)), zero_sub]
    have hoM : ∀ t : ℝ, k ≤ t → DL1_odd k ε t = DL1_odd k ε k := fun t ht => by
      rw [hok]
      unfold DL1_odd
      rw [DL1_cut_of_ge (by linarith) ht,
        DL1_cut_of_le (by linarith) (by linarith : -t ≤ k - ε), sub_zero]
    have hom : ∀ t : ℝ, t ≤ -k → DL1_odd k ε t = DL1_odd k ε (-k) := fun t ht => by
      rw [hok']
      unfold DL1_odd
      rw [DL1_cut_of_le (by linarith) (by linarith : t ≤ k - ε),
        DL1_cut_of_ge (by linarith) (by linarith : k ≤ -t), zero_sub]
    -- the product identity for `h_ε ψ`
    obtain ⟨w, hw0, -, hwv, -⟩ := DL1_test hΩ hk v hvv hvg hKi hψ hψc hψs
    obtain ⟨hI1, -, -, hE1⟩ := DL1_prod_apply hP hk hKi hiM him hψ hψC hDψC
      ⟨w, hw0, hwv.mono fun x hx => by
        rw [hx]
        beta_reduce
        rw [comp_trunc_eq_of_constOutside hk hiM him]⟩
    -- the product identity for the odd ramp and the factor `1`
    obtain ⟨v', hv'0, hv'v, -, -⟩ := hT.2.2.2.2 (k - ε) hkε
    have hy0 : ε⁻¹ • (v - v') ∈ zeroTraceSubspace Ω p :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _ hv0 hv'0)
    have hyv : (ε⁻¹ • (v - v')).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => DL1_odd k ε (u x) * (fun _ : Fin n → ℝ => (1 : ℝ)) x := by
      have e : (ε⁻¹ • (v - v')).value = ε⁻¹ • (v.value - v'.value) := rfl
      filter_upwards [Lp.coeFn_smul ε⁻¹ (v.value - v'.value), Lp.coeFn_sub v.value v'.value,
        hvv, hv'v] with x h1 h2 h3 h4
      rw [e, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, smul_eq_mul, mul_one,
        ← comp_trunc_eq_of_constOutside hk hoM hom (u x), DL1_odd_trunc hε hεk hk hkε,
            div_eq_inv_mul]
    obtain ⟨hJ1, -, -, hE2⟩ := DL1_prod_apply hP hk hKo hoM hom
      (ψ := fun _ => (1 : ℝ)) contDiff_const (C := 1) (fun _ => by simp) (fun _ => by simp)
      ⟨_, hy0, hyv⟩
    have hz : (∫ x in (Ω : Set (Fin n → ℝ)), DL1_odd k ε (u x) * dot (a x (G x))
        (fun i => fderiv ℝ (fun _ : Fin n → ℝ => (1 : ℝ)) x (Pi.single i 1))) = 0 := by
      simp [dot]
    rw [hz, hok, hok', add_zero] at hE2
    simp only [integral_const, smul_eq_mul] at hE2
    rw [hik, hik', zero_mul, zero_mul, sub_zero, add_zero] at hE1
    -- the bounds
    have hbd1 : |∫ᵛ x, DL1_inner k ε ((max ((-k : ℝ) : EReal) (min (k : EReal)
        (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•μd| ≤ L * μd.variation.real Set.univ :=
      DL1_abs_vint_le μd hL0 fun x => by
        rw [abs_mul, abs_of_nonneg (DL1_inner_nonneg hε hεk _)]
        calc DL1_inner k ε _ * |ψ x| ≤ 1 * L :=
              mul_le_mul (DL1_inner_le_one _) (hL x) (abs_nonneg _) zero_le_one
          _ = L := one_mul L
    have hbd2 : ∫ᵛ x, DL1_odd k ε ((max ((-k : ℝ) : EReal) (min (k : EReal)
        (U (x : Fin n → ℝ)))).toReal) * 1 ∂<•μd ≤ μd.variation.real Set.univ := by
      refine (le_abs_self _).trans ((DL1_abs_vint_le μd zero_le_one fun x => ?_).trans_eq
        (one_mul _))
      rw [mul_one]
      exact DL1_abs_odd_le hε hεk _
    have hdom : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        |deriv (DL1_inner k ε) (u x) * ψ x * dot (a x (G x)) (G x)| ≤
          L * (deriv (DL1_odd k ε) (u x) * 1 * dot (a x (G x)) (G x)) := by
      filter_upwards [hpos, DL1_grad_zero_level hT (k - ε), DL1_grad_zero_level hT k,
        DL1_grad_zero_level hT (-(k - ε)), DL1_grad_zero_level hT (-k)] with x hx0 h1 h2 h3 h4
      by_cases hG : G x = 0
      · simp [hG, dot]
      · have e1 : u x ≠ k - ε := fun h => hG (h1 h)
        have e2 : u x ≠ k := fun h => hG (h2 h)
        have e3 : -u x ≠ k - ε := fun h => hG (h3 (by linarith))
        have e4 : -u x ≠ k := fun h => hG (h4 (by linarith))
        have hd := DL1_deriv_inner_le hε e1 e2 e3 e4
        rw [abs_mul, abs_mul, abs_of_nonneg hx0, mul_one]
        calc |deriv (DL1_inner k ε) (u x)| * |ψ x| * dot (a x (G x)) (G x) ≤
            deriv (DL1_odd k ε) (u x) * L * dot (a x (G x)) (G x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hd (hL x) (abs_nonneg _)
                ((abs_nonneg _).trans hd)) hx0
          _ = L * (deriv (DL1_odd k ε) (u x) * dot (a x (G x)) (G x)) := by ring
    have hmain : |∫ x in (Ω : Set (Fin n → ℝ)),
        deriv (DL1_inner k ε) (u x) * ψ x * dot (a x (G x)) (G x)| ≤
        L * ∫ x in (Ω : Set (Fin n → ℝ)), deriv (DL1_odd k ε) (u x) * 1 *
          dot (a x (G x)) (G x) := by
      calc _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)),
            |deriv (DL1_inner k ε) (u x) * ψ x * dot (a x (G x)) (G x)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), L * (deriv (DL1_odd k ε) (u x) * 1 *
            dot (a x (G x)) (G x)) := integral_mono_ae hI1.abs (hJ1.const_mul L) hdom
        _ = _ := integral_const_mul L _
    have hEq : (∫ x in (Ω : Set (Fin n → ℝ)), DL1_inner k ε (u x) *
        dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) =
        (∫ᵛ x, DL1_inner k ε ((max ((-k : ℝ) : EReal) (min (k : EReal)
          (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•μd) -
        ∫ x in (Ω : Set (Fin n → ℝ)), deriv (DL1_inner k ε) (u x) * ψ x *
          dot (a x (G x)) (G x) := by linarith
    rw [hEq]
    have h3 := mul_le_mul_of_nonneg_left hbd2 hL0
    calc _ ≤ |∫ᵛ x, DL1_inner k ε ((max ((-k : ℝ) : EReal) (min (k : EReal)
          (U (x : Fin n → ℝ)))).toReal) * ψ x ∂<•μd| +
          |∫ x in (Ω : Set (Fin n → ℝ)), deriv (DL1_inner k ε) (u x) * ψ x *
            dot (a x (G x)) (G x)| := abs_sub _ _
      _ ≤ L * μd.variation.real Set.univ + L * ∫ x in (Ω : Set (Fin n → ℝ)),
          deriv (DL1_odd k ε) (u x) * 1 * dot (a x (G x)) (G x) := add_le_add hbd1 hmain
      _ ≤ _ := by rw [hE2]; nlinarith
  -- `ε → 0`
  set ε : ℕ → ℝ := fun j => k / ((j : ℝ) + 2) with hεdef
  have hε0 : ∀ j, 0 < ε j := fun j => div_pos hk (by positivity)
  have hεk : ∀ j, ε j < k := fun j => by
    change k / ((j : ℝ) + 2) < k
    rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), DL1_inner k (ε j) (u x) *
      dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), {x | |u x| < k}.indicator
        (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))) x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1))‖) (fun j => ?_)
      hint.norm (fun j => ?_) ?_
    · obtain ⟨K, hK⟩ := DL1_lipschitz_inner (k := k) (hε0 j)
      exact (hK.continuous.measurable.comp_aemeasurable hum).aestronglyMeasurable.mul
        hint.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (DL1_inner_nonneg (hε0 j) (hεk j) _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (DL1_inner_le_one _)
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : |u x| < k
      · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx)]
        have hev : ∀ᶠ j in atTop, ε j < k - |u x| :=
          hεlim.eventually (gt_mem_nhds (by linarith))
        refine DL1_tendsto_of_ev (hev.mono fun j hj => ?_)
        rw [DL1_inner_of_le (k := k) (t := u x) (hε0 j) (by linarith), one_mul]
      · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx)]
        refine DL1_tendsto_of_eq fun j => ?_
        rw [DL1_inner_of_ge (k := k) (t := u x) (hε0 j) (hεk j) (not_lt.1 hx), zero_mul]
  exact le_of_tendsto hlim.abs (Eventually.of_forall fun j => hstep (ε j) (hε0 j) (hεk j))

/-- A field in `Lᵖ'` of a finite measure pairs integrably with a continuous bounded field. -/
theorem DL1_integrable_dot {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {p : ℝ}
    (hp : 1 < p) {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : MemLp F (ENNReal.ofReal (p / (p - 1))) μ)
    {D : (Fin n → ℝ) → (Fin n → ℝ)} (hD : Continuous D) {C : ℝ} (hDC : ∀ x, ‖D x‖ ≤ C) :
    Integrable (fun x => dot (F x) (D x)) μ := by
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith)]
    linarith
  refine ((hF.integrable hp1).norm.const_mul (n * C)).mono'
    (PLaplace.continuous_dot.comp_aestronglyMeasurable
      (hF.aestronglyMeasurable.prodMk hD.aestronglyMeasurable))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_dot_le_dim_mul_norm _ _).trans ?_
  have hC : 0 ≤ C := (norm_nonneg _).trans (hDC x)
  have := mul_le_mul_of_nonneg_left (hDC x) (norm_nonneg (F x))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left this hn]

/-- The classical gradient of a smooth function with `‖Dψ‖ ≤ C` is continuous and bounded by `C`
in the sup norm. -/
theorem DL1_grad_bound {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {C : ℝ}
    (hDψC : ∀ x, ‖fderiv ℝ ψ x‖ ≤ C) :
    Continuous (fun x => (fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)) ∧
      ∀ x, ‖(fun i => fderiv ℝ ψ x (Pi.single i 1) : Fin n → ℝ)‖ ≤ C := by
  refine ⟨continuous_pi fun i => (hψ.continuous_fderiv (by simp)).clm_apply continuous_const,
    fun x => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hDψC x)
  refine (pi_norm_le_iff_of_nonneg hC0).2 fun i => ?_
  calc ‖fderiv ℝ ψ x (Pi.single i 1)‖ ≤ ‖fderiv ℝ ψ x‖ * ‖(Pi.single i 1 : Fin n → ℝ)‖ :=
        (fderiv ℝ ψ x).le_opNorm _
    _ ≤ C * 1 := by
        gcongr
        · exact hDψC x
        · rw [Pi.norm_single, norm_one]
    _ = C := mul_one C

/-- The pairing with the restricted flux is the restriction of the pairing. -/
theorem DL1_dot_indicator_left {n : ℕ} (S : Set (Fin n → ℝ)) (A : (Fin n → ℝ) → (Fin n → ℝ))
    (D : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    dot (S.indicator A x) (D x) = S.indicator (fun x => dot (A x) (D x)) x := by
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    simp [dot]

/-- The level datum at a height `k > 0` (route step 3): the functional
`ψ ↦ ∫_{|u| < k} a(x,G)·Dψ` on smooth tests is integration against a finite signed measure `α`
(flux bound, the Riesz representation theorem with density of smooth tests); `α = -div F` with `F
= 1_{|u| < k} a(x, G) ∈ Lᵖ'`, so `α` charges no
polar set (diffuseness of measures of the form `f - div g`) and acts on bounded `W^{1,p}_0(Ω)`
through quasi continuous versions (the diffuse measure action formula). -/
theorem DL1_alpha {n : ℕ} {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)] {hp : 1 < p}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (ha : IsCaratheodory Ω a) (hν : 0 < ν)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hP : IsProduct hn Ω hΩ p hp a μd μp μm u G U) {k : ℝ} (hk : 0 < k) :
    ∃ α : SignedMeasure ↥(Problem.dirichlet.carrier Ω),
      (∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) →
        Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Integrable ({x | |u x| < k}.indicator (fun x => dot (a x (G x))
            (fun i => fderiv ℝ ψ x (Pi.single i 1)))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ᵛ x, ψ (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
          {x | |u x| < k}.indicator (fun x => dot (a x (G x))
            (fun i => fderiv ℝ ψ x (Pi.single i 1))) x) ∧
      (∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
        IsPolar p (Subtype.val '' E) → α.totalVariation E = 0) ∧
      (∀ w : SobolevSpace Ω p, w ∈ zeroTraceSubspace Ω p →
        MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) →
        ∀ wt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
          wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value →
          α.Integrable (fun x => wt (x : Fin n → ℝ)) ∧
          Integrable (fun x => dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x)
            (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•α = ∫ x in (Ω : Set (Fin n → ℝ)),
            dot ({x | |u x| < k}.indicator (fun x => a x (G x)) x) (WithLp.ofLp (w.grad x))) := by
  have hT := hP.1
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨v, -, hvv, hvg, -⟩ := hT.2.2.2.2 k hk
  -- `a(x, 0) = 0` a.e.
  have hzero : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0 := by
    filter_upwards [ha.2, hfield] with x hx hfx
    refine eq_zero_of_continuous_coercive hx fun z => ?_
    exact (mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) p)).trans (hfx.2.1 z).1
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z :=
    hfield.mono fun x hx z => (hx.2.1 z).1
  -- the flux `F = 1_{|u| < k} a(x, G)` is in `Lᵖ'`
  set F : (Fin n → ℝ) → (Fin n → ℝ) := fun x => {x | |u x| < k}.indicator (fun x => a x (G x)) x
    with hFdef
  have hfl := memLp_flux hp ha.1 ha.2 hk₀ (hfield.mono fun x hx z => (hx.2.1 z).2)
    (Lp.memLp v.grad)
  have hfl' : MemLp (fun x => a x (WithLp.ofLp (v.grad x))) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hfl
  have hF : MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine hfl'.ae_eq ?_
    filter_upwards [hvg, hzero] with x h1 h2
    rw [h1]
    change _ = {x | |u x| < k}.indicator (fun x => a x (G x)) x
    by_cases hx : |u x| < k
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx),
        Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx)]
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx),
        Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx), h2]
  -- integrability of the full flux against a smooth test
  have hfull : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) →
      Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    intro ψ hψ hψc hψs
    obtain ⟨Cψ, hψC, hDψC⟩ := DL1_bounds hψ hψc
    have hc1 : LipschitzWith 0 (fun _ : ℝ => (1 : ℝ)) := LipschitzWith.const 1
    obtain ⟨w, hw0, -, hwv, -⟩ := DL1_test hΩ hk v hvv hvg hc1 hψ hψc hψs
    obtain ⟨-, hI2, -, -⟩ := DL1_prod_apply hP hk hc1 (fun _ _ => rfl) (fun _ _ => rfl) hψ hψC
      hDψC ⟨w, hw0, hwv⟩
    exact hI2.congr (Eventually.of_forall fun x => one_mul _)
  have hDint : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) →
      Integrable (fun x => dot (F x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    intro ψ hψ hψc _
    obtain ⟨Cψ, -, hDψC⟩ := DL1_bounds hψ hψc
    exact DL1_integrable_dot hp hF (DL1_grad_bound hψ hDψC).1 (DL1_grad_bound hψ hDψC).2
  have hCst : 0 ≤ 2 * μd.variation.real Set.univ +
      (μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ +
      (μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ :=
    add_nonneg (add_nonneg (mul_nonneg zero_le_two measureReal_nonneg) measureReal_nonneg)
      measureReal_nonneg
  have hpt : ∀ ψ : (Fin n → ℝ) → ℝ,
      (fun x => dot (F x) (fun i => fderiv ℝ ψ x (Pi.single i 1))) = fun x =>
        {x | |u x| < k}.indicator (fun x => dot (a x (G x))
          (fun i => fderiv ℝ ψ x (Pi.single i 1))) x := fun ψ =>
    funext fun x => DL1_dot_indicator_left _ (fun x => a x (G x))
      (fun x i => fderiv ℝ ψ x (Pi.single i 1)) x
  obtain ⟨α, hα, -⟩ := DL1_measure_of_bound hΩ F (fun φ hφ => hDint φ hφ.1 hφ.2.1 hφ.2.2) hCst
    (fun φ hφ L _ hφL => by
      rw [hpt φ]
      exact DL1_flux_bound hν hcoer hP hk hφ.1 hφ.2.1 hφ.2.2 hφL (hfull φ hφ.1 hφ.2.1 hφ.2.2))
  have hrep : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      α.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => (fun _ => (0 : ℝ)) x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•α =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fun _ => (0 : ℝ)) x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    intro φ h1 h2 h3
    obtain ⟨Cφ, hφC, -⟩ := DL1_bounds h1 h2
    refine ⟨?_, by simp, hDint φ h1 h2 h3, ?_⟩
    · have : IsFiniteMeasure α.variation := by
        rw [← SignedMeasure.totalVariation_eq_variation]
        infer_instance
      exact (integrable_const Cφ).mono' (h1.continuous.comp
          continuous_subtype_val).aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hφC x)
    · rw [← hα φ ⟨h1, h2, h3⟩]
      simp
  have hd2 := diffuse_of_representsLoad hn Ω hΩ p hp (f := fun _ => (0 : ℝ)) (g := F)
    (integrable_zero _ _ _) hF hrep
  refine ⟨α, fun ψ h1 h2 h3 => ⟨hfull ψ h1 h2 h3, ?_, ?_⟩, hd2, ?_⟩
  · have := hDint ψ h1 h2 h3
    rw [hpt ψ] at this
    exact this
  · rw [← hα ψ ⟨h1, h2, h3⟩, hpt ψ]
  · intro w hw0 hwb wt hwt hwtw
    obtain ⟨h1, -, h3, h4⟩ := integral_qc_of_representsLoad hn Ω hΩ p hp
      (f := fun _ => (0 : ℝ)) (g := F) (integrable_zero _ _ _) hF hrep w hw0 hwb wt hwt hwtw
    refine ⟨h1, h3, ?_⟩
    rw [h4, hFdef]
    simp

end PLaplace.DMOP
