/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEE

/-! # Two close quadratic-like maps of one class, I: the model with a free tubing

Paper proof: `notes-review/DH4-proof.md`, section 2 (Lemma D), in the coordinates of the target
(`TnE.Pair`): the map is `p w ↦ w²`.
* `straightenO`: the straightening of a model map is conformal where the model is conformal near
  infinity;
* `far_id`, `out_id`: a conformal map near infinity that commutes with `f_y` is the identity, and
  so on every connected set outside which it commutes;
* `model`: a model map of a pair, equal to it on `|w| < s`, for any `s` with `ρ₁ < s² < R²`. -/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Dh
open MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Fib MLC.Lit NoWanderingDomains
open Function (invFunOn)

/-! ## 1. The straightening -/

/-! ## 2. Rigidity at infinity -/

/-- **a homeomorphism that is conformal near infinity and commutes there with `f_y` is the
identity near infinity** -/
theorem far_id {b : ℂ ≃ₜ ℂ} {y : ℂ} {S : ℝ} (hd : DifferentiableOn ℂ b {z | S < ‖z‖})
    (hc : ∀ z : ℂ, S < ‖z‖ → b (f y z) = f y (b z)) : ∃ S', ∀ z : ℂ, S' < ‖z‖ → b z = z := by
  have hinf : Tendsto b (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]; exact b.isClosedEmbedding.tendsto_cocompact
  -- the coordinate at infinity
  set S₁ := max S 1 with hS₁
  have hS1 : 0 < S₁ := one_pos.trans_le (le_max_right _ _)
  set g : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else (b ζ⁻¹)⁻¹ with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hgz : ∀ {ζ : ℂ}, ζ ≠ 0 → g ζ = (b ζ⁻¹)⁻¹ := fun h => by simp [hg, h]
  have hgt : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ζ : ℂ => (b ζ⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 0) := tendsto_inv₀_cobounded.comp
        (hinf.comp tendsto_inv₀_nhdsNE_zero)
    exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with ζ hζ using (hgz hζ).symm)
  have hgc : ContinuousAt g 0 := by
    rw [continuousAt_iff_punctured_nhds, hg0]; exact hgt
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, ∀ z : ℂ, S₂ < ‖z‖ → b z ≠ 0 := by
    obtain ⟨S₂, -, h⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 (hinf.eventually
        (Bornology.eventually_ne_cobounded (0 : ℂ)))
    exact ⟨S₂, fun z hz => h (show S₂ ≤ ‖z‖ from hz.le)⟩
  set S₃ := max S₁ S₂ with hS₃
  have h30 : 0 < S₃ := hS1.trans_le (le_max_left _ _)
  have hbig : ∀ ζ ∈ ball (0 : ℂ) S₃⁻¹, ζ ≠ 0 → S₃ < ‖ζ⁻¹‖ := fun ζ hζ h0 => by
    rw [norm_inv, lt_inv_comm₀ h30 (norm_pos_iff.2 h0)]; exact mem_ball_zero_iff.1 hζ
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) S₃⁻¹ := mem_ball_self (inv_pos.2 h30)
  have hgd : DifferentiableOn ℂ g (ball 0 S₃⁻¹) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_ball.mem_nhds
        h0b)).1 ⟨fun ζ hζ => ?_, hgc⟩
    have h1 := hbig ζ hζ.1 hζ.2
    have hz : ζ ≠ 0 := hζ.2
    have h2 : DifferentiableAt ℂ b ζ⁻¹ := hd.differentiableAt ((isOpen_lt continuous_const
        continuous_norm).mem_nhds ((le_max_left S 1).trans_lt ((le_max_left _ _).trans_lt h1)))
    have h3 : DifferentiableAt ℂ (fun ζ : ℂ => (b ζ⁻¹)⁻¹) ζ := (h2.comp ζ (differentiableAt_inv
        hz)).inv (hS₂ _ ((le_max_right _ _).trans_lt h1))
    exact (h3.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hz] with u hu using hgz hu)).differentiableWithinAt
  have hgi : InjOn g (ball 0 S₃⁻¹) := fun u hu v hv e => by
    have h1 : ∀ {u : ℂ}, u ∈ ball (0 : ℂ) S₃⁻¹ → u ≠ 0 → g u ≠ 0 := fun hu h0 => by
      rw [hgz h0]; exact inv_ne_zero (hS₂ _ ((le_max_right _ _).trans_lt (hbig _ hu h0)))
    by_cases hu0 : u = 0
    · by_contra hne
      have hv0 : v ≠ 0 := fun h => hne (hu0.trans h.symm)
      exact h1 hv hv0 (by rw [← e, hu0, hg0])
    · have hv0 : v ≠ 0 := fun h => h1 hu hu0 (by rw [e, h, hg0])
      rw [hgz hu0, hgz hv0] at e
      exact inv_injective (b.injective (inv_injective e))
  have ha0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hgd hgi h0b
  set a := (deriv g 0)⁻¹ with ha
  have hlim : Tendsto (fun z => b z / z) (Bornology.cobounded ℂ) (𝓝 a) := by
    have h1 : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds
        h0b)).hasDerivAt
    have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).inv₀ ha0
    have h3 := h2.comp (tendsto_inv₀_cobounded' (α := ℂ))
    refine h3.congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
    simp only [Function.comp, slope_def_field, hg0, sub_zero, hgz (inv_ne_zero hz), inv_inv]
    rw [inv_div, div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  -- the multiplier at infinity is `1`
  have hz2 : Tendsto (fun z : ℂ => y / z ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => y * (z⁻¹) ^ 2) (Bornology.cobounded ℂ) (𝓝 (y * 0 ^ 2)) :=
        (tendsto_inv₀_cobounded.pow 2).const_mul y
    rw [zero_pow two_ne_zero, mul_zero] at h1
    exact h1.congr fun z => by rw [inv_pow, div_eq_mul_inv]
  have hfinf : Tendsto (f y) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (f := fun z : ℂ => ‖z‖ ^ 2 - ‖y‖) (fun z => ?_) ?_
    · have := norm_sub_le (z ^ 2 + y) y
      rw [add_sub_cancel_right, norm_pow] at this
      change _ ≤ ‖z ^ 2 + y‖; linarith
    · exact tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp
        tendsto_norm_cobounded_atTop)
  have ha1 : a = 1 := by
    have h1 : Tendsto (fun z => b (f y z) / f y z * (1 + y / z ^ 2)) (Bornology.cobounded ℂ)
        (𝓝 (a * (1 + 0))) := (hlim.comp hfinf).mul (hz2.const_add 1)
    have h2 : Tendsto (fun z => (b z / z) ^ 2 + y / z ^ 2) (Bornology.cobounded ℂ) (𝓝 (a ^ 2 + 0))
        := (hlim.pow 2).add hz2
    have h3 : (fun z => b (f y z) / f y z * (1 + y / z ^ 2)) =ᶠ[Bornology.cobounded ℂ]
        fun z => (b z / z) ^ 2 + y / z ^ 2 := by
      filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ), hfinf.eventually
          (Bornology.eventually_ne_cobounded (0 : ℂ)),
          tendsto_norm_cobounded_atTop.eventually_gt_atTop S] with z z1 z2 z3
      have h5 : 1 + y / z ^ 2 = f y z / z ^ 2 := by simp only [f]; field_simp
      rw [h5, hc z z3, div_mul_div_cancel₀ z2]
      simp only [f]; field_simp
    have h4 := tendsto_nhds_unique (h1.congr' h3) h2
    have h5 : a * (a - 1) = 0 := by linear_combination -h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (inv_ne_zero ha0))
  -- the difference is multiplied by a large factor
  rw [ha1] at hlim
  obtain ⟨S₄, -, h4⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 (hlim.eventually
      (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4)))
  set T := max (max S₄ S) (3 + ‖y‖) with hT
  have hy := norm_nonneg y
  have hT3 : 3 + ‖y‖ ≤ T := le_max_right _ _
  have h5 : ∀ z : ℂ, T < ‖z‖ → ‖b z - z‖ ≤ ‖z‖ / 4 := fun z hz => by
    have h0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; linarith
    have h6 := h4 (x := z) (show S₄ ≤ ‖z‖ from ((le_max_left _ _).trans (le_max_left _ _)).trans
        hz.le)
    rw [dist_eq_norm] at h6
    rw [show b z - z = (b z / z - 1) * z by field_simp, norm_mul]
    nlinarith [norm_nonneg z]
  have h6 : ∀ z : ℂ, T < ‖z‖ → T < ‖f y z‖ ∧ ‖f y z‖ ≤ 5 / 4 * ‖z‖ ^ 2 := fun z hz => by
    have a1 := norm_sub_le (z ^ 2 + y) y
    rw [add_sub_cancel_right, norm_pow] at a1
    have a2 := norm_add_le (z ^ 2) y
    rw [norm_pow] at a2
    constructor
    · change T < ‖z ^ 2 + y‖; nlinarith
    · change ‖z ^ 2 + y‖ ≤ _; nlinarith
  have ind : ∀ (m : ℕ) (z : ℂ), T < ‖z‖ → ‖b z - z‖ ≤ (5 / 6) ^ m * ‖z‖ := fun m => by
    induction m with
    | zero => intro z hz; have := h5 z hz; rw [pow_zero, one_mul]; linarith [norm_nonneg z]
    | succ m ih =>
      intro z hz
      obtain ⟨b1, b2⟩ := h6 z hz
      have h7 := ih _ b1
      rw [hc z (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hz), show f y (b z)
          - f y z = (b z - z) * (b z + z) by simp only [f]; ring, norm_mul] at h7
      have h8 : 3 / 2 * ‖z‖ ≤ ‖b z + z‖ := by
        have a1 := norm_sub_le (b z + z) (b z - z)
        rw [show b z + z - (b z - z) = 2 * z by ring, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
            at a1
        linarith [h5 z hz]
      have hz0 : 0 < ‖z‖ := by linarith
      have hp : (0 : ℝ) < (5 / 6) ^ m := by positivity
      have h9 : ‖b z - z‖ * (3 / 2) * ‖z‖ ≤ (5 / 6) ^ m * (5 / 4) * ‖z‖ * ‖z‖ := by
        calc ‖b z - z‖ * (3 / 2) * ‖z‖ = ‖b z - z‖ * (3 / 2 * ‖z‖) := by ring
          _ ≤ ‖b z - z‖ * ‖b z + z‖ := mul_le_mul_of_nonneg_left h8 (norm_nonneg _)
          _ ≤ (5 / 6) ^ m * ‖f y z‖ := h7
          _ ≤ (5 / 6) ^ m * (5 / 4 * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left b2 hp.le
          _ = _ := by ring
      have h10 := le_of_mul_le_mul_right h9 hz0
      rw [pow_succ]; linarith
  refine ⟨T, fun z hz => ?_⟩
  have h1 : Tendsto (fun m : ℕ => ((5 : ℝ) / 6) ^ m * ‖z‖) atTop (𝓝 0) :=
      by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (5 : ℝ) / 6 < 1)).mul_const ‖z‖
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' h1 fun m => ind m z hz))

/--
a connected set `X`, without `0`, whose points go to a set `Y ⊆ X` where `b = id`: then `b = id`
on `X`
-/
lemma out_id {b : ℂ ≃ₜ ℂ} {y : ℂ} {X Y : Set ℂ} (hX : IsPreconnected X)
    (h0 : ∀ z ∈ X, b z ≠ 0) (hc : ∀ z ∈ X, b (f y z) = f y (b z)) (hm : MapsTo (f y) X Y)
    (hY : EqOn b id Y) {z₀ : ℂ} (hz : z₀ ∈ X) (h1 : b z₀ = z₀) : EqOn b id X :=
  by
  refine fun z hz' =>
    (hX.eq_of_sq_eq (f := b) (g := id) b.continuous.continuousOn continuousOn_id
        (fun x hx => ?_) (fun {x} hx e => ?_) hz h1)
      hz'
  · have h2 := hc x hx
    rw [hY (hm hx)] at h2
    have h3 : x ^ 2 + y = b x ^ 2 + y := h2
    simp only [Pi.pow_apply, id]; exact (add_right_cancel h3).symm
  · have h2 := hc x hx
    rw [hY (hm hx)] at h2
    have h3 : x ^ 2 + y = b x ^ 2 + y := h2
    have h4 : x = 0 := e
    rw [h4] at h3
    exact h0 x hx (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h4]; linear_combination -h3))

/-! ## 3. The model of a pair -/

lemma ext_conn {s : ℝ} (hs : 0 < s) : IsPreconnected {z : ℂ | s ≤ ‖z‖} :=
  by
  have h1 :
    {z : ℂ | s ≤ ‖z‖} = (fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)) '' (Ici s ×ˢ univ) :=
    by
    ext z; constructor
    · intro hz; exact ⟨(‖z‖, arg z), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have hr : s ≤ r := hr
      change s ≤ ‖(r : ℂ) * exp (θ * I)‖
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (hs.le.trans hr)];
      exact hr
  rw [h1]
  exact ((convex_Ici s).isPreconnected.prod isPreconnected_univ).image _ (by fun_prop)

/--
**a model map of a pair, with a free scale `s`** (the first part of the proof of `TnE.e1`)
-/
theorem model {p : ℂ → ℂ} {R ρ ρ₁ s : ℝ} (P : Pair p R ρ) (h1 : ρ < ρ₁) (hs0 : 0 < s)
    (hs : ρ₁ < s ^ 2) (hsR : s < R) :
    ∃ (L : ℂ ≃ₜ ℂ) (K : ℝ),
      IsQCGeometric L K ∧
        Mod L (p '' ball 0 s) {z : ℂ | ρ₁ < ‖z‖} ∧
          (∀ w : ℂ, ‖w‖ < s → L (p w) = w) ∧ p '' ball 0 s = {z | ‖L z‖ < s} :=
  by
  have hρ : 0 < ρ₁ := P.nonneg.trans h1
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hsn : ∀ t : ℂ, ‖(s : ℂ) * t‖ = s * ‖t‖ := fun t => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs0.le]
  obtain ⟨K, hext⟩ := extend' hρ h1 ((one_lt_div hs0).2 hsR)
  have hR := P.one_lt
  have hsm : ∀ t ∈ ball (0 : ℂ) (R / s), (s : ℂ) * t ∈ ball (0 : ℂ) R := fun t ht =>
    by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [hsn]; rw [lt_div_iff₀ hs0] at ht; linarith
  obtain ⟨Ω, c, hc, hcρ, hK, e1, e2⟩ :=
    hext (m := fun t => p (s * t)) (P.diff.comp (by fun_prop) hsm)
      (fun a ha b hb e => mul_left_cancel₀ hsc (P.inj (hsm a ha) (hsm b hb) e))
      (fun t ht => (P.bd _ (hsm t ht)).trans_lt h1)
      (by rw [mul_zero]; exact P.bd _ (mem_ball_self (one_pos.trans hR)))
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have ha : (s : ℂ) / c ≠ 0 := div_ne_zero hsc hc
  set L : ℂ ≃ₜ ℂ := Ω.symm.trans (Homeomorph.mulLeft₀ _ ha) with hL
  have hLz : ∀ z, L z = s / c * Ω.symm z := fun z => rfl
  have hLn : ∀ z, ‖L z‖ = s / ‖c‖ * ‖Ω.symm z‖ := fun z => by
    rw [hLz, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hs0.le]
  have hLK : IsQCGeometric L K :=
    by
    rw [show (L : ℂ → ℂ) = affineMap (s / c) 0 ∘ Ω.symm from
        funext fun z => by rw [hLz, Function.comp, affineMap_apply, add_zero]]
    exact isQCGeometric_affine_comp (symm_geometric hK) ha
  have hLp : ∀ w : ℂ, ‖w‖ < s → L (p w) = w := fun w hw =>
    by
    have h1 : ‖w / s‖ < 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hs0.le, div_lt_one hs0]; exact hw
    have h2 := e1 _ h1
    rw [mul_div_cancel₀ _ hsc] at h2
    have h3 : Ω.symm (p w) = c * (w / s) := by rw [Homeomorph.symm_apply_eq, h2]
    rw [hLz, h3]; field_simp
  have hA : p '' ball 0 s = {z | ‖L z‖ < s} :=
    by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; change ‖L (p w)‖ < s; rw [hLp w (mem_ball_zero_iff.1 hw)];
      exact mem_ball_zero_iff.1 hw
    · intro hz
      have hz : ‖L z‖ < s := hz
      refine ⟨L z, mem_ball_zero_iff.2 hz, ?_⟩
      have h1 : ‖L z / s‖ < 1 := by
        rw [norm_div, norm_real, Real.norm_of_nonneg hs0.le, div_lt_one hs0]; exact hz
      have h3 := e1 _ h1
      rw [mul_div_cancel₀ _ hsc] at h3
      rw [← h3, hLz, show c * (s / c * Ω.symm z / s) = Ω.symm z by field_simp,
        Ω.apply_symm_apply]
  have hsD : ball (0 : ℂ) s ⊆ ball 0 R := ball_subset_ball hsR.le
  have hAρ : ∀ z ∈ p '' ball 0 s, ‖z‖ < ρ₁ := by
    rintro _ ⟨w, hw, rfl⟩; exact (P.bd _ (hsD hw)).trans_lt h1
  have hO : ∀ z ∈ {z : ℂ | ρ₁ < ‖z‖}, L z = s / c * z := fun z hz => by
    rw [hLz,
      show Ω.symm z = z by rw [Homeomorph.symm_apply_eq]; exact (e2 z (le_of_lt hz)).symm]
  have hκ : 1 < s ^ 2 / ρ₁ := by rw [one_lt_div hρ]; exact hs
  have hgrow : ∀ z ∈ {z : ℂ | ρ₁ < ‖z‖}, s ^ 2 / ρ₁ * ‖z‖ ≤ ‖Qm L z‖ := fun z hz =>
    by
    have hz' : ρ₁ < ‖z‖ := hz
    rw [Qm, hO z hz, norm_pow, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hs0.le]
    calc
      s ^ 2 / ρ₁ * ‖z‖ = s ^ 2 * (ρ₁ * ‖z‖) / ρ₁ ^ 2 := by field_simp
      _ ≤ s ^ 2 * (‖z‖ * ‖z‖) / ‖c‖ ^ 2 := by gcongr
      _ = _ := by field_simp
  have hOO : MapsTo (Qm L) {z : ℂ | ρ₁ < ‖z‖} {z : ℂ | ρ₁ < ‖z‖} := fun z hz =>
    by
    have hz' : ρ₁ < ‖z‖ := hz
    have := hgrow z hz
    change ρ₁ < ‖Qm L z‖; nlinarith
  refine
    ⟨L, K, hLK,
      ⟨⟨_, hLK⟩, P.image_open isOpen_ball hsD, isOpen_lt continuous_const continuous_norm,
        ?_, ?_, hOO, fun z hz => ?_, fun z hz h => ?_, ?_, fun z hz => ?_⟩,
      hLp, hA⟩
  · obtain ⟨j, j1, j2⟩ := P.inv
    refine (j1.mono (image_mono hsD)).congr ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [hLp w (mem_ball_zero_iff.1 hw), j2 w (hsD hw)]
  · exact
      (Differentiable.differentiableOn (f := fun z : ℂ => (s : ℂ) / c * z)
            (by fun_prop)).congr
        hO
  · rw [hA] at hz
    have h6 : s ≤ ‖L z‖ := not_lt.1 hz
    change ρ₁ < ‖L z ^ 2‖
    rw [norm_pow]; nlinarith
  · exact absurd h (not_lt.2 (hAρ z hz).le)
  · exact isBounded_iff_forall_norm_le.2 ⟨ρ₁, fun z hz => not_lt.1 hz⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]
    have h5 : ∀ n : ℕ, (s ^ 2 / ρ₁) ^ n * ‖z‖ ≤ ‖(Qm L)^[n] z‖ := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        refine le_trans ?_ (hgrow _ (hOO.iterate n hz))
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by positivity)
    exact
      tendsto_atTop_mono h5
        ((tendsto_pow_atTop_atTop_of_one_lt hκ).atTop_mul_const (hρ.trans hz))

/-- the filled Julia set of the pair is that of the model -/
lemma kp_eq {p : ℂ → ℂ} {R ρ s : ℝ} {L : ℂ ≃ₜ ℂ} (P : Pair p R ρ) (hs0 : 0 < s)
    (hs : ρ < s ^ 2) (hsR : s < R) (hL : ∀ w : ℂ, ‖w‖ < s → L (p w) = w) :
    Kp p = {z | ∀ n, (Qm L)^[n] z ∈ p '' ball 0 s} :=
  by
  have hsD : ball (0 : ℂ) s ⊆ ball 0 R := ball_subset_ball hsR.le
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 : ∀ i, ‖w i‖ < s := fun i =>
      lt_of_pow_lt_pow_left₀ 2 hs0.le ((P.code (hw (i + 1)).1 (hw i).2).trans_lt hs)
    have h2 : ∀ n, (Qm L)^[n] (p (w 0)) = p (w n) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, Qm, hL _ (h1 n), (hw n).2]
    intro n
    rw [h2]; exact mem_image_of_mem p (mem_ball_zero_iff.2 (h1 n))
  · intro hz
    have h1 : ∀ i, p (L ((Qm L)^[i] z)) = (Qm L)^[i] z ∧ ‖L ((Qm L)^[i] z)‖ < s := fun i =>
      by
      obtain ⟨w, hw, e⟩ := hz i
      rw [← e, hL w (mem_ball_zero_iff.1 hw)]; exact ⟨rfl, mem_ball_zero_iff.1 hw⟩
    refine ⟨fun n => L ((Qm L)^[n] z), fun i => ⟨mem_ball_zero_iff.2 ?_, ?_⟩, (h1 0).1⟩
    · have h2 : ‖L ((Qm L)^[i] z)‖ ^ 2 ≤ ρ :=
        by
        rw [← norm_pow,
          show L ((Qm L)^[i] z) ^ 2 = (Qm L)^[i + 1] z by
            rw [Function.iterate_succ_apply', Qm],
          ← (h1 (i + 1)).1]
        exact P.bd _ (hsD (mem_ball_zero_iff.2 (h1 (i + 1)).2))
      nlinarith [P.lt_one, norm_nonneg (L ((Qm L)^[i] z))]
    · rw [(h1 (i + 1)).1, Function.iterate_succ_apply', Qm]

/-- **the straightening of a pair by any model map** -/
theorem cj_of {p : ℂ → ℂ} {R ρ s : ℝ} {L : ℂ ≃ₜ ℂ} {O : Set ℂ} (P : Pair p R ρ)
    (hs0 : 0 < s) (hs : (1 + ρ) / 2 ≤ s ^ 2) (hsR : s < R) (hM : Mod L (p '' ball 0 s) O)
    (hL : ∀ w : ℂ, ‖w‖ < s → L (p w) = w) (h0 : p 0 ∈ Kp p) :
    ∃ (H : ℂ ≃ₜ ℂ) (y : ℂ) (K : ℝ),
      y ∈ M ∧
        Cj p ρ K H y ∧ Hl p H ∧ (∀ z, H (Qm L z) = f y (H z)) ∧ DifferentiableOn ℂ H O :=
  by
  have hKA := kp_eq P hs0 (by linarith [P.lt_one]) hsR hL
  obtain ⟨K, hK⟩ := hM.qc
  obtain ⟨H, y, hqc, -, hdyn, hz, hhol⟩ := straightenO hM hK
  have him := hM.image_K hdyn
  rw [← hKA] at him
  have hz0 : L.symm 0 = p 0 := by rw [Homeomorph.symm_apply_eq]; exact (hL 0
    (by rw [norm_zero]; exact hs0)).symm
  rw [hz0] at hz
  refine ⟨H, y, _, ?_, ⟨hqc, hz, fun w hw => ?_, him⟩, ?_, hdyn, ?_⟩
  · have h1 := mem_image_of_mem H h0
    rw [him, hz] at h1; exact h1
  · rw [← hdyn, Qm, hL w (lt_of_pow_lt_pow_left₀ 2 hs0.le (hw.trans_le hs))]
  · rw [Hl, hKA]; exact hhol.mono fun z h1 h2 => h1 (.inl h2)
  · exact hol_on hqc hM.openO (hhol.mono fun z h1 h2 => dz_hol (h1 (.inr h2)))

end MLC.Dh
