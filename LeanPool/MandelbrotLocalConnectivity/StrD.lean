/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrC
public import LeanPool.MandelbrotLocalConnectivity.PlanarPairs
public import LeanPool.MandelbrotLocalConnectivity.JulExt
public import LeanPool.MandelbrotLocalConnectivity.BoettR
public import LeanPool.MandelbrotLocalConnectivity.CoverH
public import LeanPool.MandelbrotLocalConnectivity.ParaJE

/-! # The logarithmic coordinate of a hybrid conjugacy outside the filled Julia set

`X c s = Yb (e^s) c` is the inverse Böttcher map in the coordinate `s`, `Re s > 0`. For a hybrid
conjugacy `T` of `f_y` to `f_y'`, `y, y' ∈ M`: `T (X y s) = X y' (ℓ s)` for small `Re s > 0`,
where `ℓ` is continuous,
`ℓ (s + 2πi) = ℓ s + 2πi` and `ℓ (2 s) = 2 ℓ s` (`exists_log`). The first equation says that `T`
winds the boundary of the filled Julia set once, counterclockwise; this is where the orientation
is used. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Str
open MLC.Gehr MLC.BersR MLC.Mr MLC.Fib MLC.FinOrb MLC.Btt MLC.PlanarPairs
open NoWanderingDomains
open Function (invFunOn)

/-! ## 1. Winding once -/

/-- the loop `γ` winds once around `0`, counterclockwise -/
def W1 (γ : Circle → ℂ) : Prop :=
  ∃ θ : ℝ → ℂ,
    Continuous θ ∧ (∀ t : ℝ, γ (Circle.exp t) = exp (θ t)) ∧ θ (2 * π) = θ 0 + 2 * π * I

lemma ofReal_circle_mem {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (u : Circle) :
    (r : ℂ) * u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, norm_real,
    Real.norm_of_nonneg hr.1.le];
  exact hr.2

lemma norm_circle {r : ℝ} (hr : 0 < r) (u : Circle) : ‖(r : ℂ) * u‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg hr.le]

lemma W1.of_wind {Γ : C(Circle, ℂ)} {γ : Circle → ℂ} (h : Wind Γ) (he : ∀ u, γ u = Γ u) : W1 γ := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  exact ⟨θ, h1, fun t => by rw [he, h2], h3⟩

lemma W1.wind {Γ : C(Circle, ℂ)} {γ : Circle → ℂ} (h : W1 γ) (he : ∀ u, γ u = Γ u) : Wind Γ := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  exact ⟨θ, h1, fun t => by rw [← he, h2], h3⟩

/-- a family of loops over a connected space -/
lemma W1.family {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {F : Y × Circle → ℂ}
    (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) {q : Y} (h : W1 fun u => F (q, u)) (q' : Y) :
    W1 fun u => F (q', u) :=
  by
  let G : C(Y × Circle, ℂ) := ⟨F, hF⟩
  exact
    .of_wind
      (wind_family (Γ := G.curry) G.curry.continuous (fun x u => h0 (x, u))
        (h.wind fun u => rfl) q')
      fun u => rfl

/-- small circles about a point with positive Jacobian -/
lemma wind_small {f : ℂ → ℂ} (hf : ContinuousOn f (ball 0 1)) (hd : DifferentiableAt ℝ f 0)
    (hdet : 0 < (fderiv ℝ f 0).det) : ∃ ρ ∈ Ioo (0 : ℝ) 1, W1 fun u => f (ρ * u) - f 0 :=
  by
  set α := dz f 0 with hα
  set β := dzbar f 0 with hβ
  have hαβ : ‖β‖ < ‖α‖ := by
    rw [BersR.det_eq] at hdet
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hα0 : 0 < ‖α‖ := (norm_nonneg _).trans_lt hαβ
  have h1 :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      ‖f w - f 0 - (α * w + β * (starRingEnd ℂ) w)‖ ≤ (‖α‖ - ‖β‖) / 2 * ‖w‖ :=
    by
    have h := hd.hasFDerivAt.isLittleO.def (show 0 < (‖α‖ - ‖β‖) / 2 by linarith)
    filter_upwards [h] with w hw
    rw [sub_zero, ← wir_dz f, wir_apply] at hw; exact hw
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set ρ := min (δ / 2) (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ1 : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ0, (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨ρ, hρ1, ?_⟩
  let L : C(Circle, ℂ) := ⟨fun u => ρ * α * u, by fun_prop⟩
  let F : C(Circle, ℂ) :=
    ⟨fun u => f (ρ * u) - f 0,
      (hf.comp_continuous (by fun_prop) fun u => ofReal_circle_mem hρ1 u).sub
        continuous_const⟩
  have hL : Wind L :=
    ⟨fun t => log (ρ * α) + t * I, by fun_prop, fun t => by
      rw [Complex.exp_add,
        exp_log (mul_ne_zero (by exact_mod_cast hρ0.ne') (norm_pos_iff.1 hα0))];
      simp [L, Circle.coe_exp], by push_cast; ring⟩
  refine .of_wind (Γ := F) (hL.perturb fun u => ?_) fun u => rfl
  have h3 := h2 (y := (ρ : ℂ) * u) (by
        rw [dist_zero_right, norm_circle hρ0]
        exact (min_le_left _ _).trans_lt (by linarith))
  rw [norm_circle hρ0] at h3
  have h4 :
    F u - L u =
      (f (ρ * u) - f 0 - (α * (ρ * u) + β * (starRingEnd ℂ) (ρ * u))) +
        β * (starRingEnd ℂ) (ρ * u) :=
    by simp only [F, L, ContinuousMap.coe_mk]; ring
  have h5 : ‖β * (starRingEnd ℂ) ((ρ : ℂ) * u)‖ = ‖β‖ * ρ := by
    rw [norm_mul, RCLike.norm_conj, norm_circle hρ0]
  have h6 : ‖L u‖ = ρ * ‖α‖ := by simp [L, abs_of_pos hρ0]
  rw [h4, h6]
  refine (norm_add_le _ _).trans_lt ?_
  rw [h5]; nlinarith

/--
**an injective map of the disk with positive Jacobian at `0`** winds every circle once around the
image of every point inside
-/
theorem wind_of_diff {f : ℂ → ℂ} (hf : ContinuousOn f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hd : DifferentiableAt ℝ f 0) (hdet : 0 < (fderiv ℝ f 0).det) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) {b : ℂ} (hb : ‖b‖ < r) : W1 fun u => f (r * u) - f b :=
  by
  obtain ⟨ρ, hρ, w1⟩ := wind_small hf hd hdet
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have p1 : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have w2 : W1 fun u => f (r * u) - f 0 :=
    by
    have c1 : Continuous fun x : Ioo (0 : ℝ) 1 × Circle => ((x.1 : ℝ) : ℂ) * (x.2 : ℂ) := by
      fun_prop
    have c2 :
      Continuous fun x : Ioo (0 : ℝ) 1 × Circle => f (((x.1 : ℝ) : ℂ) * (x.2 : ℂ)) :=
      hf.comp_continuous c1 fun x => ofReal_circle_mem x.1.property x.2
    have c3 :
      Continuous fun x : Ioo (0 : ℝ) 1 × Circle => f (((x.1 : ℝ) : ℂ) * (x.2 : ℂ)) - f 0 :=
      c2.sub continuous_const
    have c4 : ∀ x : Ioo (0 : ℝ) 1 × Circle, f (((x.1 : ℝ) : ℂ) * (x.2 : ℂ)) - f 0 ≠ 0 :=
      fun x h =>
      by
      have h3 := hi (ofReal_circle_mem x.1.property x.2) h00 (sub_eq_zero.1 h)
      have h4 := norm_circle x.1.property.1 x.2
      rw [h3, norm_zero] at h4; exact x.1.property.1.ne h4
    exact W1.family c3 c4 (q := ⟨ρ, hρ⟩) w1 ⟨r, hr⟩
  have hrb : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr.2.le
  have p2 : PreconnectedSpace (ball (0 : ℂ) r) :=
    Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  have c1 : Continuous fun x : ball (0 : ℂ) r × Circle => (r : ℂ) * (x.2 : ℂ) := by fun_prop
  have c2 : Continuous fun x : ball (0 : ℂ) r × Circle => f ((r : ℂ) * (x.2 : ℂ)) :=
    hf.comp_continuous c1 fun x => ofReal_circle_mem hr x.2
  have c2' : Continuous fun x : ball (0 : ℂ) r × Circle => f (x.1 : ℂ) :=
    hf.comp_continuous (continuous_subtypeVal.comp continuous_fst) fun x => hrb x.1.property
  have c4 : ∀ x : ball (0 : ℂ) r × Circle, f ((r : ℂ) * (x.2 : ℂ)) - f (x.1 : ℂ) ≠ 0 :=
    fun x h =>
    by
    have h3 := hi (ofReal_circle_mem hr x.2) (hrb x.1.property) (sub_eq_zero.1 h)
    have h4 := norm_circle hr.1 x.2
    rw [h3] at h4
    have h5 := mem_ball_zero_iff.1 x.1.property
    linarith
  exact
    W1.family (c2.sub c2') c4 (q := ⟨0, mem_ball_self hr.1⟩) w2 ⟨b, mem_ball_zero_iff.2 hb⟩

/-! ## 2. The exterior of the filled Julia set -/

variable {c y y' : ℂ}

lemma FJ_eq (c : ℂ) : FJ c = {z | Gr c z = 0} := RootActual.Kf_eq c

lemma isSimplyConnected_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hn : S.Nonempty) : IsSimplyConnected S :=
  by
  have : ContractibleSpace S := hS.contractibleSpace hn
  unfold IsSimplyConnected; infer_instance

/-- `Yb w c - q = w · exp (Λ w)` for a point `q` of the filled Julia set -/
lemma ext_log (hc : c ∈ M) {q : ℂ} (hq : Gr c q = 0) :
    ∃ Λ : ℂ → ℂ,
      ContinuousOn Λ {w | 1 < ‖w‖} ∧ ∀ w : ℂ, 1 < ‖w‖ → Yb w c - q = w * exp (Λ w) :=
  by
  have hr : rad c = 1 := by rw [rad, Gr_M hc, neg_zero, Real.exp_zero]
  have h1 := vb_sol c
  rw [hr] at h1
  have h2 : ContinuousOn (fun ξ => vb ξ c - q * ξ) (ball 0 1) :=
    h1.hol.continuousOn.sub (by fun_prop)
  have hw0 : ∀ w : ℂ, 1 < ‖w‖ → w ≠ 0 := fun w hw => norm_pos_iff.1 (one_pos.trans hw)
  have h3 : ∀ w : ℂ, 1 < ‖w‖ → Yb w c - q = w * (vb w⁻¹ c - q * w⁻¹) := fun w hw =>
    by
    have := hw0 w hw
    rw [Yb]; field_simp
  have h4 : (0 : ℂ) ∉ (fun ξ => vb ξ c - q * ξ) '' ball 0 1 :=
    by
    rintro ⟨ξ, hξ, h0⟩
    dsimp only at h0
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · rw [mul_zero, sub_zero, h1.one] at h0; exact one_ne_zero h0
    · have h5 : 1 < ‖ξ⁻¹‖ := by rw [norm_inv]; exact
      (one_lt_inv₀ (norm_pos_iff.2 hξ0)).2 (mem_ball_zero_iff.1 hξ)
      have h6 := h3 ξ⁻¹ h5
      rw [inv_inv, h0, mul_zero, sub_eq_zero] at h6
      have h7 := Yb_gr (c := c) h5 (by rw [Gr_M hc]; exact Real.log_pos h5)
      rw [h6, hq] at h7
      exact (Real.log_pos h5).ne h7
  obtain ⟨Λ, l1, l2⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp
      (isSimplyConnected_of_convex (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self one_pos⟩)
      isOpen_ball h2 h4
  have hin : ∀ w : ℂ, 1 < ‖w‖ → w⁻¹ ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  refine
    ⟨fun w => Λ w⁻¹,
      l1.comp (continuousOn_inv₀.mono fun w hw => hw0 w hw) fun w hw => hin w hw,
      fun w hw => ?_⟩
  have := l2 (hin w hw)
  simp only [Function.comp] at this
  rw [h3 w hw, this]

/--
a loop outside the filled Julia set that winds once around a point of it winds once in the
Böttcher coordinate
-/
lemma W1.out (hc : c ∈ M) {q : ℂ} (hq : Gr c q = 0) {γ ω : Circle → ℂ} (hω : Continuous ω)
    (h1 : ∀ u, 1 < ‖ω u‖) (h2 : ∀ u, γ u = Yb (ω u) c) (h : W1 fun u => γ u - q) : W1 ω :=
  by
  obtain ⟨θ, a1, a2, a3⟩ := h
  obtain ⟨Λ, l1, l2⟩ := ext_log hc hq
  have h3 : Continuous fun t : ℝ => Λ (ω (Circle.exp t)) :=
    l1.comp_continuous (hω.comp Circle.exp.continuous) fun t => h1 _
  refine ⟨fun t => θ t - Λ (ω (Circle.exp t)), a1.sub h3, fun t => ?_, ?_⟩
  · have h4 := a2 t
    simp only [h2, l2 _ (h1 _)] at h4
    rw [Complex.exp_sub, ← h4, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  · simp only [Circle.exp_two_pi, Circle.exp_zero]; rw [a3]; ring

/-- the Böttcher coordinate -/
noncomputable def Bo (c : ℂ) : ℂ → ℂ := invFunOn (fun w => Yb w c) {w | 1 < ‖w‖}

lemma Bo_spec (hc : c ∈ M) {z : ℂ} (hz : 0 < Gr c z) : 1 < ‖Bo c z‖ ∧ Yb (Bo c z) c = z := by
  obtain ⟨w, h1, h2⟩ := HypJ.boettcher_onto (boett hc) hz
  have h3 : z ∈ (fun w => Yb w c) '' {w | 1 < ‖w‖} := ⟨w, h1, h2⟩
  exact ⟨Function.invFunOn_mem h3, Function.invFunOn_eq h3⟩

lemma Yb_gr' (hc : c ∈ M) {w : ℂ} (hw : 1 < ‖w‖) : Gr c (Yb w c) = Real.log ‖w‖ :=
  Yb_gr hw (by rw [Gr_M hc]; exact Real.log_pos hw)

lemma Yb_pos (hc : c ∈ M) {w : ℂ} (hw : 1 < ‖w‖) : 0 < Gr c (Yb w c) := by
  rw [Yb_gr' hc hw]; exact Real.log_pos hw

lemma Bo_Yb (hc : c ∈ M) {w : ℂ} (hw : 1 < ‖w‖) : Bo c (Yb w c) = w :=
  (boett hc).inj (Bo_spec hc (Yb_pos hc hw)).1 hw (Bo_spec hc (Yb_pos hc hw)).2

lemma Bo_hol (hc : c ∈ M) : DifferentiableOn ℂ (Bo c) {z | 0 < Gr c z} := by
  have h1 := (Two.inv_holo HypJ.isOpen_out (boett hc).diff (boett hc).inj).2
  have h2 : (fun w => Yb w c) '' {w | 1 < ‖w‖} = {z | 0 < Gr c z} := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact Yb_pos hc hw
    · intro hz; exact ⟨Bo c z, (Bo_spec hc hz).1, (Bo_spec hc hz).2⟩
  rwa [h2] at h1

lemma Bo_dyn (hc : c ∈ M) {z : ℂ} (hz : 0 < Gr c z) : Bo c (f c z) = Bo c z ^ 2 := by
  obtain ⟨h1, h2⟩ := Bo_spec hc hz
  have h3 : 1 < ‖Bo c z ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ h1 two_ne_zero
  have h4 := (boett hc).step _ h1
  rw [h2] at h4
  rw [h4, Bo_Yb hc h3]

/-- the inverse Böttcher map in the logarithmic coordinate -/
noncomputable def X (c s : ℂ) : ℂ := Yb (exp s) c

lemma one_lt_exp {s : ℂ} (hs : 0 < s.re) : 1 < ‖exp s‖ :=
  by rw [norm_exp]; exact Real.one_lt_exp_iff.2 hs

lemma X_gr (hc : c ∈ M) {s : ℂ} (hs : 0 < s.re) : Gr c (X c s) = s.re := by
  rw [X, Yb_gr' hc (one_lt_exp hs), norm_exp, Real.log_exp]

lemma X_per (c s : ℂ) : X c (s + 2 * π * I) = X c s := by rw [X, exp_periodic, ← X]

lemma X_surj (hc : c ∈ M) {z : ℂ} (hz : 0 < Gr c z) : ∃ s : ℂ, s.re = Gr c z ∧ X c s = z := by
  obtain ⟨h1, h2⟩ := Bo_spec hc hz
  have h0 : Bo c z ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
  refine ⟨log (Bo c z), ?_, by rw [X, exp_log h0, h2]⟩
  rw [log_re, ← Yb_gr' hc h1, h2]

lemma X_dyn (hc : c ∈ M) {s : ℂ} (hs : 0 < s.re) : f c (X c s) = X c (2 * s) := by
  have := (boett hc).step _ (one_lt_exp hs)
  rw [X, this, X, ← Complex.exp_natCast_mul]; norm_num

lemma X_hol (hc : c ∈ M) : DifferentiableOn ℂ (X c) {s | 0 < s.re} :=
  (boett hc).diff.comp differentiable_exp.differentiableOn fun _ hs => one_lt_exp hs

/-! ## 3. The logarithmic coordinate of the conjugacy -/

/-- the strip `0 < Re s < ε` -/
def St (ε : ℝ) : Set ℂ := {s | 0 < s.re ∧ s.re < ε}

lemma St_open (ε : ℝ) : IsOpen (St ε) :=
  IsOpen.inter (s := {s : ℂ | 0 < s.re}) (t := {s : ℂ | s.re < ε})
    (isOpen_lt continuous_const continuous_re) (isOpen_lt continuous_re continuous_const)
lemma St_convex (ε : ℝ) : Convex ℝ (St ε) :=
  (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt ε)
lemma St_add {ε : ℝ} {s : ℂ} (hs : s ∈ St ε) : s + 2 * π * I ∈ St ε := by simpa [St] using hs

/-- a neighborhood of the filled Julia set contains a sublevel set of the potential -/
lemma exists_level (_hy : y ∈ M) {Ω : Set ℂ} (hΩ : IsOpen Ω) (h : FJ y ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ {z | Gr y z < ε} ⊆ Ω :=
  by
  have h1 : IsCompact ({z | Gr y z ≤ 1} ∩ Ωᶜ) :=
    (isCompact_of_isClosed_isBounded (isClosed_le (Delay.Gr_continuous y) continuous_const)
          (level_bdd y 1)).inter_right
      hΩ.isClosed_compl
  rcases eq_empty_or_nonempty ({z | Gr y z ≤ 1} ∩ Ωᶜ) with he | hne
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    by_contra hcon
    exact (he.subset ⟨(show Gr y z ≤ 1 from le_of_lt hz), hcon⟩ : z ∈ (∅ : Set ℂ))
  · obtain ⟨x, hx, hm⟩ := h1.exists_isMinOn hne (Delay.Gr_continuous y).continuousOn
    have hx0 : 0 < Gr y x :=
      (Gr_nonneg y x).lt_of_ne' fun h0 => hx.2 (h (by rw [FJ_eq]; exact h0))
    refine ⟨min (Gr y x) 1, lt_min hx0 one_pos, fun z (hz : Gr y z < _) => ?_⟩
    by_contra hcon
    exact
      absurd (hm ⟨(hz.trans_le (min_le_right _ _)).le, hcon⟩)
        (not_le.2 (hz.trans_le (min_le_left _ _)))

variable {Ω : Set ℂ} {T : ℂ → ℂ} {H : ℝ}

lemma Trans.pos (A : Trans y y' Ω T H) {z : ℂ} (hz : z ∈ Ω) (h : 0 < Gr y z) : 0 < Gr y' (T z) := by
  refine (Gr_nonneg _ _).lt_of_ne' fun h0 => ?_
  have h1 : T z ∈ T '' FJ y := by rw [A.image, FJ_eq]; exact h0
  obtain ⟨x, hx, e⟩ := h1
  have h2 := A.mqc.inj (A.sub hx) hz e
  rw [h2, FJ_eq] at hx
  exact h.ne' hx

lemma Trans.zero (A : Trans y y' Ω T H) {z : ℂ} (h : Gr y z = 0) : Gr y' (T z) = 0 := by
  have h1 : T z ∈ FJ y' := by rw [← A.image]; exact mem_image_of_mem T (by rw [FJ_eq]; exact h)
  rwa [FJ_eq] at h1

/-- **the conjugacy winds once**: there is a loop in the strip on which this can be read off -/
theorem Trans.loop (A : Trans y y' Ω T H) (hy : y ∈ M) (hy' : y' ∈ M) {ε : ℝ} (hε : 0 < ε)
    (hεΩ : {z | Gr y z < ε} ⊆ Ω) :
    ∃ θ : ℝ → ℂ, Continuous θ ∧ (∀ t, θ t ∈ St ε) ∧ θ (2 * π) = θ 0 + 2 * π * I ∧ ∃ θ' : ℝ → ℂ,
        Continuous θ' ∧ (∀ t, exp (θ' t) = Bo y' (T (X y (θ t)))) ∧ θ' (2 * π) = θ' 0 + 2 * π * I
        := by
  set P : Set ℂ := {z | Gr y z < ε} with hP
  have hPo : IsOpen P := isOpen_lt (Delay.Gr_continuous y) continuous_const
  have hPe : P = Delay.Om y (-Real.logb 2 ε) := by
    ext z; rw [Delay.mem_Om, neg_neg, Real.rpow_logb two_pos (by norm_num) hε]; rfl
  have h0P : (0 : ℂ) ∈ P := by change Gr y 0 < ε; rw [Gr_M hy]; exact hε
  -- a good base point
  obtain ⟨a₀, ha₀, hd₀, hdet₀⟩ : ∃ a₀ ∈ P, DifferentiableAt ℝ T a₀ ∧ 0 < (fderiv ℝ T a₀).det := by
    by_contra! hcon
    have h1 : volume P = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 A.det)
      intro z hz h
      exact absurd (h (hεΩ hz)).2 (not_lt.2 (hcon z hz (h (hεΩ hz)).1))
    exact (hPo.measure_pos volume ⟨0, h0P⟩).ne' h1
  obtain ⟨E, hE⟩ := CoverFacts.omegaRiemann ParaJ.riemann y (Gr_M hy) (-Real.logb 2 ε)
      a₀ (by rw [← hPe]; exact ha₀)
  rw [← hPe] at hE
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hEm : MapsTo E (ball 0 1) P := fun b hb => by rw [← hE.image]; exact mem_image_of_mem E hb
  have hEd : HasDerivAt E (deriv E 0) 0 := (hE.diff.differentiableAt (isOpen_ball.mem_nhds
      h00)).hasDerivAt
  have hE0 : deriv E 0 ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hE.diff hE.inj h00
  obtain ⟨e1, -, e3⟩ := RingD.fderiv_hol hEd
  have hEdet : 0 < (fderiv ℝ E 0).det := by rw [e3]; have := norm_pos_iff.2 hE0; positivity
  -- a circle around the preimage of the filled Julia set
  obtain ⟨g1, g2⟩ := Two.inv_holo isOpen_ball hE.diff hE.inj
  rw [hE.image] at g1 g2
  set J := invFunOn E (ball 0 1)
  have hKc : IsCompact (FJ y) := RootActual.Kf_compact y
  have hKP : FJ y ⊆ P := fun z hz => by
    rw [FJ_eq] at hz
    change Gr y z < ε
    rw [show Gr y z = 0 from hz]
    exact hε
  have h0K : (0 : ℂ) ∈ FJ y := by rw [FJ_eq]; exact Gr_M hy
  obtain ⟨x, hx, hxm⟩ := (hKc.image_of_continuousOn (g2.continuousOn.mono hKP)).exists_isMaxOn
      ((show (FJ y).Nonempty from ⟨0, h0K⟩).image J) continuous_norm.continuousOn
  have hx1 : ‖x‖ < 1 := by obtain ⟨z, hz, rfl⟩ := hx; exact mem_ball_zero_iff.1 (g1 z (hKP hz)).1
  obtain ⟨r, r1, r2⟩ := exists_between hx1
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨(norm_nonneg _).trans_lt r1, r2⟩
  have hrm : ∀ u : Circle, E (r * u) ∈ P := fun u => hEm (ofReal_circle_mem hr u)
  have hrpos : ∀ u : Circle, 0 < Gr y (E (r * u)) := fun u => by
    refine (Gr_nonneg _ _).lt_of_ne' fun h0 => ?_
    have h1 : E (r * u) ∈ FJ y := by rw [FJ_eq]; exact h0
    have h2 : J (E (r * u)) = r * u := hE.inj (g1 _ (hrm u)).1 (ofReal_circle_mem hr u)
        (g1 _ (hrm u)).2
    have h3 : ‖J (E (r * u))‖ ≤ ‖x‖ := hxm (mem_image_of_mem J h1)
    rw [h2, norm_circle hr.1] at h3; linarith
  have hb : ‖J 0‖ < r := (hxm (mem_image_of_mem J h0K) : ‖J 0‖ ≤ ‖x‖).trans_lt r1
  have hJ0 : E (J 0) = 0 := (g1 0 h0P).2
  have hTc : ContinuousOn T P := A.mqc.cont.mono hεΩ
  -- the two winding numbers
  have w1 := wind_of_diff hE.diff.continuousOn hE.inj e1 hEdet hr hb
  rw [hJ0] at w1
  have hd' : HasFDerivAt (fun b => T (E b)) ((fderiv ℝ T a₀).comp (fderiv ℝ E 0)) 0 := by
    refine HasFDerivAt.comp 0 ?_ e1.hasFDerivAt
    rw [hE.zero]; exact hd₀.hasFDerivAt
  have w2 := wind_of_diff (f := fun b => T (E b)) (hTc.comp hE.diff.continuousOn hEm)
      (fun a ha b hb e => hE.inj ha hb (A.mqc.inj (hεΩ (hEm ha)) (hεΩ (hEm hb)) e))
    hd'.differentiableAt (by rw [hd'.fderiv, det_comp]; exact mul_pos hdet₀ hEdet) hr hb
  rw [hJ0] at w2
  have hcE : Continuous fun u : Circle => E (r * u) := hE.diff.continuousOn.comp_continuous (by
      fun_prop) fun u => ofReal_circle_mem hr u
  have hcT : Continuous fun u : Circle => T (E (r * u)) := hTc.comp_continuous hcE hrm
  have hpT : ∀ u : Circle, 0 < Gr y' (T (E (r * u))) := fun u => A.pos (hεΩ (hrm u)) (hrpos u)
  obtain ⟨θ, a1, a2, a3⟩ := w1.out hy (Gr_M hy) (ω := fun u => Bo y (E (r * u))) ((Bo_hol
      hy).continuousOn.comp_continuous hcE hrpos) (fun u => (Bo_spec hy (hrpos u)).1)
      fun u => (Bo_spec hy (hrpos u)).2.symm
  obtain ⟨θ', b1, b2, b3⟩ := w2.out hy' (A.zero (Gr_M hy)) (ω := fun u => Bo y' (T (E (r * u))))
      ((Bo_hol hy').continuousOn.comp_continuous hcT hpT) (fun u => (Bo_spec hy' (hpT u)).1)
      fun u => (Bo_spec hy' (hpT u)).2.symm
  have hXθ : ∀ t, X y (θ t) = E (r * Circle.exp t) := fun t => by rw [X, ← a2]; exact (Bo_spec hy
      (hrpos _)).2
  refine ⟨θ, a1, fun t => ?_, a3, θ', b1, fun t => ?_, b3⟩
  · have h1 : 0 < (θ t).re := by
      rw [← Real.one_lt_exp_iff, ← norm_exp, ← a2]; exact (Bo_spec hy (hrpos _)).1
    refine ⟨h1, ?_⟩
    rw [← X_gr hy h1, hXθ]; exact hrm _
  · rw [← b2, hXθ]

/-- **the conjugacy in the logarithmic coordinates** -/
theorem Trans.exists_log (A : Trans y y' Ω T H) (hy : y ∈ M) (hy' : y' ∈ M) : ∃ (ε : ℝ)
    (ℓ : ℂ → ℂ), 0 < ε ∧ {z | Gr y z < ε} ⊆ Ω ∧ ContinuousOn ℓ (St ε) ∧ (∀ s ∈ St ε,
    0 < (ℓ s).re ∧ T (X y s) = X y' (ℓ s)) ∧
    (∀ s ∈ St ε, ℓ (s + 2 * π * I) = ℓ s + 2 * π * I) ∧ ∀ s ∈ St (ε / 2), ℓ (2 * s) = 2 * ℓ s := by
  obtain ⟨ε, hε, hεΩ⟩ := exists_level hy A.mqc.isOpen A.sub
  have hXΩ : ∀ s ∈ St ε, X y s ∈ Ω := fun s hs => hεΩ (by
    change Gr y _ < ε; rw [X_gr hy hs.1]; exact hs.2)
  have hXp : ∀ s ∈ St ε, 0 < Gr y' (T (X y s)) := fun s hs => A.pos (hXΩ s hs)
      (by rw [X_gr hy hs.1]; exact hs.1)
  have hgc : ContinuousOn (fun s => Bo y' (T (X y s))) (St ε) :=
    (Bo_hol hy').continuousOn.comp (A.mqc.cont.comp ((X_hol hy).continuousOn.mono fun s hs =>
        hs.1) hXΩ) hXp
  have hSn : (St ε).Nonempty := ⟨((ε / 2 : ℝ) : ℂ), half_pos hε, half_lt_self hε⟩
  obtain ⟨ℓ, l1, l2⟩ := Complex.exists_continuousOn_eqOn_exp_comp (isSimplyConnected_of_convex
      (St_convex ε) hSn) (St_open ε) hgc (by
    rintro ⟨s, hs, h0⟩
    have := (Bo_spec hy' (hXp s hs)).1
    dsimp only at h0
    rw [h0, norm_zero] at this; linarith)
  have hle : ∀ s ∈ St ε, exp (ℓ s) = Bo y' (T (X y s)) := fun s hs => l2 hs
  have hpc := (St_convex ε).isPreconnected
  -- the period
  obtain ⟨θ, a1, a2, a3, θ', b1, b2, b3⟩ := A.loop hy hy' hε hεΩ
  have per0 : ℓ (θ 0 + 2 * π * I) - ℓ (θ 0) = 2 * π * I := by
    have h1 := ArmLoop.log_unique (T := ℝ) isPreconnected_univ (L₁ := fun t => ℓ (θ t)) (L₂ := θ')
        (l1.comp a1.continuousOn fun t _ => a2 t) b1.continuousOn
      (fun t _ => by rw [hle _ (a2 t), b2]) (mem_univ 0) (mem_univ (2 * π))
    rw [← a3, h1, b3]; ring
  have per : ∀ s ∈ St ε, ℓ (s + 2 * π * I) = ℓ s + 2 * π * I := fun s hs => by
    have h1 := ArmLoop.log_unique hpc (L₁ := fun s => ℓ (s + 2 * π * I)) (L₂ := ℓ)
        (l1.comp (by fun_prop) fun s hs => St_add hs) l1
      (fun t ht => by rw [hle _ ht, hle _ (St_add ht), X_per]) (a2 0) hs
    linear_combination h1 + per0
  -- the dynamics
  have h2 : ∀ s ∈ St (ε / 2), 2 * s ∈ St ε := fun s hs => by
    have hre : (2 * s).re = 2 * s.re := by simp
    refine ⟨?_, ?_⟩ <;> rw [hre] <;> linarith [hs.1, hs.2]
  have h2' : St (ε / 2) ⊆ St ε := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have dyn : ∀ s ∈ St (ε / 2), exp (ℓ (2 * s)) = exp (2 * ℓ s) := fun s hs => by
    have hs' := h2' hs
    rw [hle _ (h2 s hs), ← X_dyn hy hs.1, A.dyn _ (hXΩ s hs'), Bo_dyn hy' (hXp s hs'),
        ← hle s hs', ← Complex.exp_natCast_mul]; norm_num
  have hs₀ : ((ε / 4 : ℝ) : ℂ) ∈ St (ε / 2) := by constructor <;> rw [ofReal_re] <;> linarith
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (dyn _ hs₀)
  have hm' : ∀ s ∈ St (ε / 2), ℓ (2 * s) = 2 * ℓ s + m * (2 * π * I) := fun s hs => by
    have h1 := ArmLoop.log_unique (St_convex (ε / 2)).isPreconnected (L₁ := fun s => ℓ (2 * s))
        (L₂ := fun s => 2 * ℓ s) (l1.comp (by fun_prop) h2) (continuousOn_const.mul (l1.mono h2'))
        dyn hs₀ hs
    linear_combination h1 + hm
  have hle' : ∀ s, exp (ℓ s + m * (2 * π * I)) = exp (ℓ s) := fun s => exp_periodic.int_mul m _
  refine ⟨ε, fun s => ℓ s + m * (2 * π * I), hε, hεΩ, l1.add continuousOn_const, fun s hs => ⟨?_,
      ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · rw [← Real.one_lt_exp_iff, ← norm_exp, hle', hle s hs]; exact (Bo_spec hy' (hXp s hs)).1
  · change _ = Yb (exp (ℓ s + m * (2 * π * I))) y'
    rw [hle', hle s hs, (Bo_spec hy' (hXp s hs)).2]
  · dsimp only; rw [per s hs]; ring
  · dsimp only; rw [hm' s hs]; ring

end MLC.Str
