/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtF
public import LeanPool.MandelbrotLocalConnectivity.FlJ
public import LeanPool.MandelbrotLocalConnectivity.AlignModel

/-!
# The tower in the plane: proof of `PlaneGoal`

* `blaschke`: a proper holomorphic map `f` of the disk to itself with fibres of at most 2 points,
  `f⁻¹(0) = {0}` and `f' 0 = 0` is `u z²`, `|u| = 1`. (`f = u zⁿ` by the maximum principle for `f
  / zⁿ` and its
  inverse; `n = 2` by counting a fibre.)
* `Mob a`: the automorphism `Pick.φ a` of the disk, extended to a homeomorphism of the plane,
  radially.
* `planeGoal`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ENNReal ComplexConjugate

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw

/-! ## 1. Proper maps of the disk -/

/-- maximum principle on the open disk, for boundary values in the sense of limits -/
lemma le_one_of_bd {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hb : ∀ ε > 0, ∃ r < 1, ∀ z ∈ ball (0 : ℂ) 1, r < ‖z‖ → ‖h z‖ ≤ 1 + ε) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 1 := by
  intro z hz
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr, H⟩ := hb ε hε
  have hz1 : ‖z‖ < 1 := by simpa using hz
  obtain ⟨s, h1, h2⟩ := exists_between (max_lt hr (max_lt hz1 one_pos))
  have h3 : r < s := (le_max_left _ _).trans_lt h1
  have h4 : ‖z‖ < s := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h1
  have h5 : 0 < s := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h1
  refine
    norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) s) isBounded_ball
      ((hd.mono ?_).diffContOnCl) (fun w hw => ?_) (subset_closure (by simpa using h4))
  · exact closure_ball_subset_closedBall.trans (closedBall_subset_ball h2)
  · rw [frontier_ball _ h5.ne', mem_sphere_zero_iff_norm] at hw
    exact H w (by simpa [hw] using h2) (by rwa [hw])

theorem blaschke {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f (ball 0 1)
    (ball 0 1)) (hp : ∀ A ⊆ ball (0 : ℂ) 1, IsCompact A → IsCompact (ball (0 : ℂ) 1 ∩ f ⁻¹' A))
    (h2 : ∀ w, {z ∈ ball (0 : ℂ) 1 | f z = w}.encard ≤ 2) (h0 : ∀ z ∈ ball (0 : ℂ) 1, f z =
        0 ↔ z = 0) (hd0 : deriv f 0 = 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = u * z ^ 2 := by
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf0 : f 0 = 0 := (h0 0 m0).2 rfl
  -- the modulus tends to 1
  have hbd : ∀ s < 1, ∃ r < 1, ∀ z ∈ ball (0 : ℂ) 1, r < ‖z‖ → s < ‖f z‖ := by
    intro s hs
    have hA := hp (closedBall 0 s) (closedBall_subset_ball hs) (isCompact_closedBall _ _)
    rcases (ball (0 : ℂ) 1 ∩ f ⁻¹' closedBall 0 s).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, fun z hz _ => by
        by_contra h
        exact notMem_empty z (he ▸ ⟨hz, by simpa using not_lt.1 h⟩)⟩
    · obtain ⟨x, hx, hx'⟩ := hA.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x‖, by simpa using hx.1, fun z hz h => by
        by_contra h'
        exact absurd (hx' (show z ∈ _ from ⟨hz, by simpa using not_lt.1 h'⟩)) (not_le.2 h)⟩
  -- the order at 0
  have han : AnalyticAt ℂ f 0 := hd.analyticAt (isOpen_ball.mem_nhds m0)
  have hnl : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := fun h => by
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, nhdsWithin_le_nhds
          (isOpen_ball.mem_nhds m0)] with z h1 h2 h3
      exact h2 ((h0 z h3).1 h1)
    exact h1.exists.elim fun _ h => h
  obtain ⟨n, g, g1, g2, g3⟩ := han.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnl
  simp only [sub_zero, smul_eq_mul] at g3
  let q : ℂ → ℂ := update (fun z => f z / z ^ n) 0 (g 0)
  have q0 : q 0 = g 0 := update_self _ _ _
  have qn : ∀ z ≠ 0, q z = f z / z ^ n := fun z hz => update_of_ne hz _ _
  have qf : ∀ z ≠ 0, f z = q z * z ^ n := fun z hz => by rw [qn z hz, div_mul_cancel₀ _
      (pow_ne_zero _ hz)]
  have qg : q =ᶠ[𝓝 0] g := by
    filter_upwards [g3] with z hz
    by_cases h : z = 0
    · rw [h, q0]
    · rw [qn z h, hz, mul_div_cancel_left₀ _ (pow_ne_zero _ h)]
  have hqd : DifferentiableOn ℂ q (ball 0 1) := fun z hz => by
    by_cases h : z = 0
    · rw [h]; exact (g1.differentiableAt.congr_of_eventuallyEq qg).differentiableWithinAt
    · have h1 : DifferentiableAt ℂ (fun z => f z / z ^ n) z := (hd.differentiableAt
        (isOpen_ball.mem_nhds hz)).div (by fun_prop) (pow_ne_zero _ h)
      exact (h1.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds h] with w hw using qn w hw)).differentiableWithinAt
  have hqne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := fun z hz => by
    by_cases h : z = 0
    · rw [h, q0]; exact g2
    · rw [qn z h]; exact div_ne_zero (fun h1 => h ((h0 z hz).1 h1)) (pow_ne_zero _ h)
  have hf1 : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1 := fun z hz => by simpa using hm hz
  have hpow : ∀ s < 1, ∃ r < 1, 0 ≤ r ∧ ∀ z : ℂ, ‖z‖ < 1 → r < ‖z‖ → s < ‖z‖ ^ n := by
    intro s hs
    have h1 : ∀ᶠ x : ℝ in 𝓝[<] 1, s < x ^ n := nhdsWithin_le_nhds (((continuous_pow n).tendsto' (1
        : ℝ) 1 (one_pow n)).eventually (lt_mem_nhds hs))
    obtain ⟨l, h2, h3⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 from one_pos)).1 h1
    exact ⟨max l 0, max_lt h2 one_pos, le_max_right _ _, fun z hz hz' => h3 ⟨(le_max_left _
        _).trans_lt hz', hz⟩⟩
  have u1 := le_one_of_bd hqd (fun ε hε => by
    obtain ⟨r, r1, r2, r3⟩ := hpow (1 / (1 + ε)) (by rw [div_lt_one (by positivity)]; linarith)
    refine ⟨r, r1, fun z hz hrz => ?_⟩
    have hz0 : z ≠ 0 := norm_pos_iff.1 (r2.trans_lt hrz)
    have h1 := r3 z (by simpa using hz) hrz
    rw [qn z hz0, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 hz0) n)]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith [hf1 z hz])
  have u2 := le_one_of_bd (h := fun z => (q z)⁻¹) (hqd.inv hqne) (fun ε hε => by
    obtain ⟨r, r1, r3⟩ := hbd (1 / (1 + ε)) (by rw [div_lt_one (by positivity)]; linarith)
    refine ⟨max r 0, max_lt r1 one_pos, fun z hz hrz => ?_⟩
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt hrz)
    have h1 := r3 z hz ((le_max_left _ _).trans_lt hrz)
    have h2 : 0 < ‖f z‖ := lt_trans (by positivity) h1
    have h3 : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz).le
    rw [qn z hz0, inv_div, norm_div, norm_pow, div_le_iff₀ h2]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith)
  have u3 : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ = 1 := fun z hz => by
    have h1 := u2 z hz
    rw [norm_inv] at h1
    exact le_antisymm (u1 z hz) (by simpa using (inv_le_one₀ (norm_pos_iff.2 (hqne z hz))).1 h1)
  have u4 : EqOn q (const ℂ (q 0)) (ball 0 1) := eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball _ _).isPreconnected isOpen_ball hqd m0 fun z hz => by
    simp only [mem_ofPred_eq, comp_apply]; rw [u3 z hz, u3 0 m0]
  have hn0 : n ≠ 0 := fun h => by
    have h1 : f 0 = 0 ^ n * g 0 := g3.self_of_nhds
    rw [h, hf0, pow_zero, one_mul] at h1; exact g2 h1.symm
  have key : ∀ z ∈ ball (0 : ℂ) 1, f z = q 0 * z ^ n := fun z hz => by
    by_cases h : z = 0
    · rw [h, hf0, zero_pow hn0, mul_zero]
    · rw [qf z h, u4 hz, const_apply]
  have hq0 := u3 0 m0
  have hn1 : n ≠ 1 := fun h => by
    have h1 : f =ᶠ[𝓝 0] fun z => q 0 * z := by
      filter_upwards [isOpen_ball.mem_nhds m0] with z hz
      rw [key z hz, h, pow_one]
    rw [h1.deriv_eq] at hd0
    have h2 : deriv (fun z : ℂ => q 0 * z) 0 = q 0 := by simp
    rw [h2] at hd0; rw [hd0, norm_zero] at hq0; exact zero_ne_one hq0
  have hn2 : n ≤ 2 := by
    have hζ := Complex.isPrimitiveRoot_exp n hn0
    set ζ := Complex.exp (2 * π * I / n) with hζd
    have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hn0
    have h3 : ((fun i : ℕ => ζ ^ i * (1 / 2 : ℂ)) '' (Finset.range n : Set ℕ)) ⊆ {z ∈ ball (0 : ℂ)
        1 | f z = q 0 * (1 / 2) ^ n} := by
      rintro _ ⟨i, -, rfl⟩
      have h4 : ζ ^ i * (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_pow, hζ1]; norm_num
      refine ⟨h4, ?_⟩
      rw [key _ h4, mul_pow, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have h5 := (encard_le_encard h3).trans (h2 _)
    rw [InjOn.encard_image, encard_coe_eq_coe_finsetCard, Finset.card_range] at h5
    · exact_mod_cast h5
    · intro i hi j hj e
      exact hζ.pow_inj (by simpa using hi) (by simpa using hj) (mul_right_cancel₀ (by norm_num) e)
  have : n = 2 := by omega
  subst this
  exact ⟨q 0, hq0, key⟩

/-! ## 2. Automorphisms of the disk as homeomorphisms of the plane -/

lemma den_ne' {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := fun h => by
  have h1 : ‖conj a * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
  rw [← sub_eq_zero.1 h, norm_one] at h1; exact lt_irrefl _ h1

lemma φ_norm_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖Pick.φ a z‖ = 1 := by
  have h := norm_pos_iff.2 (den_ne' ha hz.le)
  have h1 := Pick.sq_one_sub a z
  rw [hz, one_pow, sub_self, zero_mul, add_zero] at h1
  rw [Pick.φ, norm_div, div_eq_one_iff_eq h.ne']
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1).symm

lemma φ_neg' {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : Pick.φ (-a) (Pick.φ a z) = z := by
  have h := den_ne' ha hz
  have h1 : (1 : ℂ) - conj a * a ≠ 0 := den_ne' ha ha.le
  have h2 : (1 : ℂ) - conj (-a) * Pick.φ a z = (1 - conj a * a) / (1 - conj a * z) := by
    rw [Pick.φ, map_neg]; field_simp; ring
  rw [show Pick.φ (-a) (Pick.φ a z) = (Pick.φ a z - -a) / (1 - conj (-a) * Pick.φ a z) from rfl, h2]
  have h3 : Pick.φ a z - -a = z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [Pick.φ, sub_neg_eq_add, div_add' _ _ _ h]; congr 1; ring
  rw [h3, div_div_div_cancel_right₀ h, mul_div_cancel_right₀ _ h1]

/-- `max 1 |z|` -/
def rad (z : ℂ) : ℝ := max 1 ‖z‖
lemma rad_pos (z : ℂ) : 0 < rad z := lt_max_of_lt_left one_pos
lemma rad_ne (z : ℂ) : (rad z : ℂ) ≠ 0 := ofReal_ne_zero.2 (rad_pos z).ne'
lemma rad_cont : Continuous rad := continuous_const.max continuous_norm
lemma rad_le (z : ℂ) : ‖z / rad z‖ ≤ 1 := by
  rw [norm_div, norm_real, Real.norm_of_nonneg (rad_pos z).le, div_le_one (rad_pos z)];
  exact le_max_right _ _

/-- `Pick.φ a` on the disk, extended radially -/
def mobE (a z : ℂ) : ℂ := rad z * Pick.φ a (z / rad z)

lemma mobE_def (a z : ℂ) : mobE a z = rad z * Pick.φ a (z / rad z) := rfl

lemma mobE_in (a : ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) : mobE a z = Pick.φ a z := by
  simp [mobE, rad, max_eq_left hz]

lemma rad_mobE {a : ℂ} (ha : ‖a‖ < 1) (z : ℂ) : rad (mobE a z) = rad z :=
  by
  rcases le_or_gt ‖z‖ 1 with h | h
  · rw [mobE_in a h]
    have h1 : ‖Pick.φ a z‖ ≤ 1 :=
      by
      rcases h.lt_or_eq with h | h
      exacts [(Pick.φ_lt ha h).le, (φ_norm_one ha h).le]
    simp [rad, max_eq_left h, max_eq_left h1]
  · have h1 : rad z = ‖z‖ := max_eq_right h.le
    have h2 : ‖z / rad z‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg (rad_pos z).le, h1,
        div_self (by linarith)]
    have h3 : ‖mobE a z‖ = rad z := by
      rw [mobE_def, norm_mul, φ_norm_one ha h2, norm_real,
        Real.norm_of_nonneg (rad_pos z).le, mul_one]
    rw [rad, h3]; exact max_eq_right (le_max_left _ _)

lemma mobE_cont {a : ℂ} (ha : ‖a‖ < 1) : Continuous (mobE a) :=
  by
  have h1 : Continuous fun z : ℂ => (rad z : ℂ) := continuous_ofReal.comp rad_cont
  have h2 : Continuous fun z : ℂ => z / (rad z : ℂ) :=
    Continuous.div (f := fun z : ℂ => z) continuous_id h1 rad_ne
  exact
    h1.mul
      ((h2.sub continuous_const).div (continuous_const.sub (continuous_const.mul h2))
        fun z => den_ne' ha (rad_le z))

lemma mobE_neg {a : ℂ} (ha : ‖a‖ < 1) (z : ℂ) : mobE (-a) (mobE a z) = z :=
  by
  have h1 : mobE a z / rad z = Pick.φ a (z / rad z) :=
    by rw [mobE_def]; exact mul_div_cancel_left₀ _ (rad_ne z)
  rw [mobE_def (-a), rad_mobE ha, h1, φ_neg' ha (rad_le z), mul_div_cancel₀ _ (rad_ne z)]

/-- the homeomorphism of the plane that extends `Pick.φ a` -/
def Mob {a : ℂ} (ha : ‖a‖ < 1) : ℂ ≃ₜ ℂ where
  toFun := mobE a
  invFun := mobE (-a)
  left_inv := mobE_neg ha
  right_inv z := by have := mobE_neg (a := -a) (by rwa [norm_neg]) z; rwa [neg_neg] at this
  continuous_toFun := mobE_cont ha
  continuous_invFun := mobE_cont (by rwa [norm_neg])

lemma Mob_ball {a : ℂ} (ha : ‖a‖ < 1) (z : ℂ) :
    mobE a z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 :=
  by
  have key :
    ∀ {a : ℂ}, ‖a‖ < 1 → ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → mobE a z ∈ ball (0 : ℂ) 1 :=
    fun ha z hz => by
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [mobE_in _ hz'.le]; simpa using Pick.φ_lt ha hz'
  exact
    ⟨fun h => by have := key (a := -a) (by rwa [norm_neg]) h; rwa [mobE_neg ha] at this,
      key ha⟩

/-! ## 3. The double cover -/

/-- A double cover stays one after homeomorphisms on both sides. -/
lemma dbl_conj {f : ℂ → ℂ} {x₀ : ℂ} (B : Dbl f x₀) (α β : ℂ ≃ₜ ℂ) :
    Dbl (fun z => α (f (β z))) (β.symm x₀) :=
  by
  have e : β (β.symm x₀) = x₀ := β.apply_symm_apply x₀
  have hp : IsProperMap fun z => α (f (β z)) :=
    α.isProperMap.comp (B.proper.comp β.isProperMap)
  have h2 : ∀ w ≠ α (f (β (β.symm x₀))), ((fun z => α (f (β z))) ⁻¹' { w }).ncard = 2 :=
    fun w hw => by
    rw [e] at hw
    have h1 : (fun z => α (f (β z))) ⁻¹' { w } = β.symm '' (f ⁻¹' {α.symm w}) :=
      by
      ext z
      constructor
      · intro h; exact ⟨β z, by
            simp only [mem_preimage, mem_singleton_iff] at h ⊢
            rw [← h, α.symm_apply_apply], β.symm_apply_apply z⟩
      · rintro ⟨y, hy, rfl⟩; simp only [mem_preimage, mem_singleton_iff] at hy ⊢
        rw [β.apply_symm_apply, hy, α.apply_symm_apply]
    rw [h1, ncard_image_of_injective _ β.symm.injective]
    exact B.two _ fun h => hw (by rw [← h, α.apply_symm_apply])
  refine ⟨hp, fun z hz => ?_, h2, ?_⟩
  · have h1 := B.single (β z) (by have := α.injective hz; rwa [e] at this)
    rw [← h1, β.symm_apply_apply]
  · refine
      hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
        (fun w hw => finite_of_ncard_ne_zero (by rw [h2 w hw]; norm_num)) ?_
    have h3 : IsLocalHomeomorphOn (fun z => f (β z)) (β ⁻¹' { x₀ }ᶜ) :=
      B.locHomeo.comp (β.isLocalHomeomorph.isLocalHomeomorphOn (s := β ⁻¹' { x₀ }ᶜ))
        fun z hz => hz
    refine
      (α.isLocalHomeomorph.isLocalHomeomorphOn (s := univ)).comp
        (h3.mono fun z hz h => hz ?_) (mapsTo_univ _ _)
    change β z = x₀ at h
    change α (f (β z)) = α (f (β (β.symm x₀)))
    rw [h, e]

lemma dbl_sq : Dbl (fun z : ℂ => z ^ 2) 0 := by
  have := AlignM.double_f 0
  have e : f 0 = fun z : ℂ => z ^ 2 := by ext z; simp [f]
  rwa [e] at this

/-- a homeomorphism `z ↦ u z` -/
def rotH {u : ℂ} (hu : u ≠ 0) : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ u hu

/-! ## 4. One step -/

/--
**One step in the disk**: a proper map of degree 2 with a critical point is the restriction of a
double cover of the plane.
-/
theorem step {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1))
    (hp : ∀ A ⊆ ball (0 : ℂ) 1, IsCompact A → IsCompact (ball (0 : ℂ) 1 ∩ f ⁻¹' A))
    (h2 : ∀ w, {z ∈ ball (0 : ℂ) 1 | f z = w}.encard ≤ 2) {c : ℂ} (hc : c ∈ ball (0 : ℂ) 1)
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, f z = f c → z = c) (hd0 : deriv f c = 0) :
    ∃ F : ℂ → ℂ, Dbl F c ∧ F ⁻¹' ball 0 1 = ball 0 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, F z = f z :=
  by
  have hc1 : ‖c‖ < 1 := by simpa using hc
  have hb1 : ‖f c‖ < 1 := by simpa using hm hc
  have hc' : ‖-c‖ < 1 := by rwa [norm_neg]
  have hb' : ‖-f c‖ < 1 := by rwa [norm_neg]
  have M : ∀ {a : ℂ}, ‖a‖ < 1 → MapsTo (Pick.φ a) (ball 0 1) (ball 0 1) := fun ha z hz => by
    simpa using Pick.φ_lt ha (by simpa using hz)
  have N : ∀ {a : ℂ}, ‖a‖ < 1 → ∀ z ∈ ball (0 : ℂ) 1, Pick.φ (-a) (Pick.φ a z) = z :=
    fun ha z hz => Pick.φ_neg ha (by simpa using hz)
  have N' : ∀ {a : ℂ}, ‖a‖ < 1 → ∀ z ∈ ball (0 : ℂ) 1, Pick.φ a (Pick.φ (-a) z) = z :=
    fun {a} ha z hz => by have := N (a := -a) (by rwa [norm_neg]) z hz; rwa [neg_neg] at this
  have e0 : Pick.φ (-c) 0 = c := by simp [Pick.φ]
  let g : ℂ → ℂ := fun z => Pick.φ (f c) (f (Pick.φ (-c) z))
  have gm : MapsTo g (ball 0 1) (ball 0 1) := (M hb1).comp (hm.comp (M hc'))
  have gd : DifferentiableOn ℂ g (ball 0 1) :=
    (Pick.φ_diff hb1).comp (hd.comp (Pick.φ_diff hc') (M hc')) (hm.comp (M hc'))
  have g0 : ∀ z ∈ ball (0 : ℂ) 1, g z = 0 ↔ z = 0 := fun z hz =>
    by
    have hz' := hm (M hc' hz)
    constructor
    · intro h
      have h1 : f (Pick.φ (-c) z) = f c :=
        by
        have h2 := N hb1 _ hz'
        rw [show Pick.φ (f c) (f (Pick.φ (-c) z)) = 0 from h] at h2
        rw [← h2]; simp [Pick.φ]
      have h3 := h0 _ (M hc' hz) h1
      rw [← N' hc1 z hz, h3]; simp [Pick.φ]
    · rintro rfl; change Pick.φ (f c) (f (Pick.φ (-c) 0)) = 0; rw [e0]; simp [Pick.φ]
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have gd0 : deriv g 0 = 0 :=
    by
    have k1 : HasDerivAt (Pick.φ (-c)) _ 0 :=
      ((Pick.φ_diff hc').differentiableAt (isOpen_ball.mem_nhds m0)).hasDerivAt
    have k2 : HasDerivAt f 0 (Pick.φ (-c) 0) := by
      rw [e0, ← hd0]
      exact (hd.differentiableAt (isOpen_ball.mem_nhds hc)).hasDerivAt
    have k3 : HasDerivAt (Pick.φ (f c)) _ (f (Pick.φ (-c) 0)) :=
      ((Pick.φ_diff hb1).differentiableAt (isOpen_ball.mem_nhds (hm (M hc' m0)))).hasDerivAt
    have := (k3.comp (0 : ℂ) (k2.comp (0 : ℂ) k1)).deriv
    rw [zero_mul, mul_zero] at this; exact this
  have gp : ∀ A ⊆ ball (0 : ℂ) 1, IsCompact A → IsCompact (ball (0 : ℂ) 1 ∩ g ⁻¹' A) :=
    fun A hA hAc =>
    by
    have h1 : IsCompact (Pick.φ (-f c) '' A) :=
      hAc.image_of_continuousOn ((Pick.φ_diff hb').continuousOn.mono hA)
    have h2 :=
      (hp _ (((M hb').mono_left hA).image_subset) h1).image_of_continuousOn
        ((Pick.φ_diff hc1).continuousOn.mono inter_subset_left)
    convert h2 using 1
    ext z; constructor
    · rintro ⟨hz, hz'⟩
      exact ⟨Pick.φ (-c) z, ⟨M hc' hz, g z, hz', N hb1 _ (hm (M hc' hz))⟩, N' hc1 z hz⟩
    · rintro ⟨y, ⟨hy, a, ha, hya⟩, rfl⟩
      refine ⟨M hc1 hy, ?_⟩
      change Pick.φ (f c) (f (Pick.φ (-c) (Pick.φ c y))) ∈ A
      rw [N hc1 y hy, ← hya, N' hb1 a (hA ha)]; exact ha
  have g2 : ∀ w, {z ∈ ball (0 : ℂ) 1 | g z = w}.encard ≤ 2 := fun w =>
    by
    have h1 :
      Pick.φ (-c) '' {z ∈ ball (0 : ℂ) 1 | g z = w} ⊆
        {z ∈ ball (0 : ℂ) 1 | f z = Pick.φ (-f c) w} :=
      by
      rintro _ ⟨z, ⟨hz, rfl⟩, rfl⟩
      exact ⟨M hc' hz, (N hb1 _ (hm (M hc' hz))).symm⟩
    rw [← InjOn.encard_image (f := Pick.φ (-c))]
    · exact (encard_le_encard h1).trans (h2 _)
    · intro a ha b hb e
      rw [← N' hc1 a ha.1, e, N' hc1 b hb.1]
  obtain ⟨u, u1, u2⟩ := blaschke gd gm gp g2 g0 gd0
  have hu : u ≠ 0 := norm_pos_iff.1 (by rw [u1]; exact one_pos)
  have B := dbl_conj dbl_sq ((rotH hu).trans (Mob hb')) (Mob hc1)
  have ec : (Mob hc1).symm 0 = c :=
    by
    change mobE (-c) 0 = c
    rw [mobE_in _ (by simp), e0]
  rw [ec] at B
  have hF :
    ∀ z, ((rotH hu).trans (Mob hb')) ((Mob hc1 z) ^ 2) = mobE (-f c) (u * mobE c z ^ 2) :=
    fun z => rfl
  refine ⟨_, B, ?_, fun z hz => ?_⟩
  · ext z
    rw [mem_preimage, hF, Mob_ball hb', ← Mob_ball hc1 z, mem_ball_zero_iff,
      mem_ball_zero_iff, norm_mul, u1, one_mul, norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  · have hz1 : ‖z‖ < 1 := by simpa using hz
    have h4 := u2 _ (M hc1 hz)
    have h5 : g (Pick.φ c z) ∈ ball (0 : ℂ) 1 := gm (M hc1 hz)
    rw [hF, mobE_in c hz1.le, ← h4, mobE_in _ (by simpa using (mem_ball_zero_iff.1 h5).le)]
    change Pick.φ (-f c) (Pick.φ (f c) (f (Pick.φ (-c) (Pick.φ c z)))) = f z
    rw [N hc1 z hz, N hb1 _ (hm hz)]

/-! ## 5. The tower -/

/-- **`PlaneGoal` holds.** -/
theorem planeGoal : PlaneGoal := by
  intro p _ U C fs is T hcr
  have hU : ∀ k, IsOpen (U k) := T.opn
  choose ψ a hψ using fun k => (T.holes k).unif
  -- conformal maps to the disk
  have hr : ∀ k, ∃ r : ℂ → ℂ, DifferentiableOn ℂ r (U k) ∧ MapsTo r (U k) (ball 0 1) ∧ (∀ z ∈ U k,
      ψ k (r z) = z) ∧ ∀ w ∈ ball (0 : ℂ) 1, r (ψ k w) = w := fun k => by
    obtain ⟨σ, -, s2, s3, s4, s5⟩ := Fl.exists_inv isOpen_ball (hψ k).diff (hψ k).inj
    rw [(hψ k).image] at s2 s3 s4
    exact ⟨σ, s2, s3, s4, s5⟩
  choose r r1 r2 r3 r4 using hr
  have ψm : ∀ k, MapsTo (ψ k) (ball 0 1) (U k) := fun k w hw => (hψ k).image ▸ mem_image_of_mem _ hw
  have ri : ∀ k, InjOn (r k) (U k) := fun k u hu v hv e => by rw [← r3 k u hu, e, r3 k v hv]
  have hC : ∀ k i, C k i ⊆ U k := fun k => (T.holes k).sub
  choose c₀ c1 c2 using hcr
  have cU : ∀ k, c₀ k ∈ U (k + 1) := fun k => hC _ _ (c1 k)
  -- the steps
  have hs : ∀ k, ∃ F : ℂ → ℂ, Dbl F (r (k + 1) (c₀ k)) ∧ F ⁻¹' ball 0 1 = ball 0 1 ∧ ∀ z ∈ ball (0
      : ℂ) 1, F z = r k (fs k (ψ (k + 1) z)) := fun k => by
    have e0 : ψ (k + 1) (r (k + 1) (c₀ k)) = c₀ k := r3 _ _ (cU k)
    have m1 : MapsTo (fun z => fs k (ψ (k + 1) z)) (ball 0 1) (U k) := (T.f_maps k).comp (ψm _)
    have d1 : DifferentiableOn ℂ (fun z => fs k (ψ (k + 1) z)) (ball 0 1) := (T.f_holo k).comp (hψ
        _).diff (ψm _)
    refine step ((r1 k).comp d1 m1) ((r2 k).comp m1) (fun A hA hAc => ?_) (fun w => ?_)
        (r2 _ (cU k)) (fun z hz e => ?_) ?_
    · have h1 : IsCompact (ψ k '' A) := hAc.image_of_continuousOn ((hψ k).diff.continuousOn.mono hA)
      have h2 := (Fl.tw_proper T k h1 (((ψm k).mono_left hA).image_subset)).image_of_continuousOn
          ((r1 (k + 1)).continuousOn.mono inter_subset_left)
      convert h2 using 1
      ext z; constructor
      · rintro ⟨hz, hz'⟩
        exact ⟨ψ (k + 1) z, ⟨ψm _ hz, _, hz', r3 k _ (m1 hz)⟩, r4 _ z hz⟩
      · rintro ⟨y, ⟨hy, b, hb, hyb⟩, rfl⟩
        refine ⟨r2 _ hy, ?_⟩
        change r k (fs k (ψ (k + 1) (r (k + 1) y))) ∈ A
        rw [r3 _ y hy, ← hyb, r4 k b (hA hb)]; exact hb
    · have h1 : ψ (k + 1) '' {z ∈ ball (0 : ℂ) 1 | r k (fs k (ψ (k + 1) z)) = w} ⊆ {z ∈ U (k + 1)
        | fs k z = ψ k w} := by
        rintro _ ⟨z, ⟨hz, rfl⟩, rfl⟩
        exact ⟨ψm _ hz, (r3 k _ (m1 hz)).symm⟩
      rw [← InjOn.encard_image (f := ψ (k + 1)) ((hψ (k + 1)).inj.mono (sep_subset _ _))]
      exact (encard_le_encard h1).trans (T.f_two k _)
    · have e' : r k (fs k (ψ (k + 1) z)) = r k (fs k (ψ (k + 1) (r (k + 1) (c₀ k)))) := e
      rw [e0] at e'
      have h1 := Fl.crit_only T (cU k) (c2 k) _ (ψm _ hz) (ri k (m1 hz) (T.f_maps k (cU k)) e')
      rw [← h1, r4 _ z hz]
    · have k1 : HasDerivAt (ψ (k + 1)) _ (r (k + 1) (c₀ k)) := ((hψ _).diff.differentiableAt
        (isOpen_ball.mem_nhds (r2 _ (cU k)))).hasDerivAt
      have k2 : HasDerivAt (fs k) 0 (ψ (k + 1) (r (k + 1) (c₀ k))) := by
        rw [e0, ← c2 k]; exact ((T.f_holo k).differentiableAt ((hU _).mem_nhds (cU k))).hasDerivAt
      have k3 : HasDerivAt (r k) _ (fs k (ψ (k + 1) (r (k + 1) (c₀ k)))) := ((r1
          k).differentiableAt ((hU _).mem_nhds (m1 (r2 _ (cU k))))).hasDerivAt
      have := (HasDerivAt.comp (r (k + 1) (c₀ k)) k3 (HasDerivAt.comp (r (k + 1) (c₀ k))
          k2 k1)).deriv
      rw [zero_mul, mul_zero] at this; exact this
  choose F F1 F2 F3 using hs
  have hcomm : ∀ k, ∀ z ∈ U (k + 1), F k (r (k + 1) z) = r k (fs k z) := fun k z hz => by rw [F3 k
      _ (r2 _ hz), r3 _ z hz]
  refine ⟨F, fun k => r (k + 1) (c₀ k), fun k i => r k '' C k i, r, F1, ⟨fun k i => ?_,
      fun k i => ?_, fun k i j hij => ?_, fun k => mem_image_of_mem _ (c1 k), fun k i => ?_⟩, r1,
    fun k => ⟨r2 k, ri k, fun w hw => ⟨ψ k w, ψm k hw, r4 k w hw⟩⟩, fun _ _ => rfl, hcomm, F2⟩
  · exact ((T.holes k).compact i).image_of_continuousOn ((r1 k).continuousOn.mono (hC k i))
  · exact ((T.holes k).conn i).image _ ((r1 k).continuousOn.mono (hC k i))
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    exact disjoint_left.1 ((T.holes k).disj i j hij) hu (ri k (hC k j hv) (hC k i hu) e ▸ hv)
  · rw [← T.f_cyc k i, image_image, image_image]
    exact image_congr fun z hz => hcomm k z (hC _ _ hz)

end MLC.Ct
