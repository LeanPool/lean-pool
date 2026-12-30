/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.ExtendFrom
public import LeanPool.MandelbrotLocalConnectivity.HypJB
public import LeanPool.MandelbrotLocalConnectivity.ArmWire
public import LeanPool.MandelbrotLocalConnectivity.CenterShort
public import LeanPool.MandelbrotLocalConnectivity.MotionFacts

/-!
# Continuous extension of the Böttcher map of a hyperbolic polynomial

`juliaExt : ArmWire.JuliaExt`, without hypotheses. As in `MLC/HypJB.lean`, with the inverse
Böttcher map `Φ` on `|z| > 1` and `z ↦ z²` in the place of the return map. `ext_of_trap` is the
statement for every
`c` with a trap, that is, for every `z² + c` with an attracting cycle (`ext_attr`).
`boettcher_onto`: `Φ` maps onto the complement of the filled Julia set.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.HypJ
open MLC.FinOrb MLC.Delay MLC.Centers MLC.CoverFacts MLC.ArcOrder

variable {c : ℂ} {Φ : ℂ → ℂ}

lemma isOpen_out : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm

/-- the exterior version of `hl_ball`, near the circle -/
theorem hl_ext (hd : DifferentiableOn ℂ Φ {w | 1 < ‖w‖}) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hα1 : α ≤ 1) (h : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ≤ 4 → ‖deriv Φ ζ‖ ≤ C * (‖ζ‖ - 1) ^ (α - 1)) :
    ∃ g : ℂ → ℂ,
      ContinuousOn g {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∧ EqOn g Φ {z | 1 < ‖z‖ ∧ ‖z‖ ≤ 2} :=
  by
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have r0 : ∀ k, 0 < r k := fun k => by positivity
  have r1 : ∀ k, r k < 1 := fun k => by rw [div_lt_one (by positivity)]; have
        : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hm : ∀ x : ℝ, 0 < x → ∀ z : ℂ, 1 ≤ ‖z‖ → 1 + x ≤ ‖((1 + x : ℝ) : ℂ) * z‖ :=
    fun x h0 z hz => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith
  have hm2 : ∀ x : ℝ, 0 < x → x < 1 → ∀ z : ℂ, ‖z‖ ≤ 2 → ‖((1 + x : ℝ) : ℂ) * z‖ ≤ 4 :=
    fun x h0 h1 z hz => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg z]
  have hsub : {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ ≤ 2} ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := fun z hz =>
    ⟨hz.1.le, hz.2⟩
  refine
    ext_unif hsub (F := fun k z => Φ (((1 + r k : ℝ) : ℂ) * z))
      (bd_tendsto (C := 2 * C / α) hα) (fun k => ?_) (fun k l hkl z hz => ?_) fun z hz => ?_
  · exact
      hd.continuousOn.comp (by fun_prop) fun z hz =>
        (show 1 < 1 + r k by linarith [r0 k]).trans_le (hm _ (r0 k) z hz.1)
  · have hrl : r l ≤ r k :=
      by
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hd' :
      ∀ x ∈ Icc (r l) (r k),
        HasDerivAt (fun x : ℝ => Φ (((1 + x : ℝ) : ℂ) * z))
          (deriv Φ (((1 + x : ℝ) : ℂ) * z) * (1 * z)) x :=
      fun x hx => by
      have hx0 := (r0 l).trans_le hx.1
      have h1 :=
        (hd.differentiableAt
            (isOpen_out.mem_nhds
              ((show 1 < 1 + x by linarith).trans_le (hm x hx0 z hz.1)))).hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => ((1 + x : ℝ) : ℂ) * z) (1 * z) x :=
        by
        have := (((hasDerivAt_id x).const_add 1).ofReal_comp).mul_const z
        simpa using this
      exact HasDerivAt.comp x h1 h2
    refine rad (r0 l) hrl hα (by positivity) hd' fun x hx => ?_
    have hx0 := (r0 l).trans_le hx.1
    have hx1 := hx.2.trans_lt (r1 k)
    have h3 := hm x hx0 z hz.1
    have h4 : (‖((1 + x : ℝ) : ℂ) * z‖ - 1) ^ (α - 1) ≤ x ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
    have h5 :=
      (h _ ((show 1 < 1 + x by linarith).trans_le h3) (hm2 x hx0 hx1 z hz.2)).trans
        (mul_le_mul_of_nonneg_left h4 hC)
    rw [norm_mul, one_mul]
    have h6 : 0 ≤ C * x ^ (α - 1) := (norm_nonneg _).trans h5
    calc
      _ ≤ (C * x ^ (α - 1)) * 2 := by gcongr; exact hz.2
      _ = _ := by ring
  · have h1 : Tendsto (fun k : ℕ => ((1 + r k : ℝ) : ℂ) * z) atTop (𝓝 z) :=
      by
      have h2 : Tendsto r atTop (𝓝 0) :=
        by
        change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0)
        simp_rw [one_div];
        exact
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h3 := ((continuous_ofReal.tendsto _).comp (h2.const_add 1)).mul_const z
      simpa using h3
    exact (hd.continuousOn.continuousAt (isOpen_out.mem_nhds hz.1)).tendsto.comp h1

/-- `Φ` is bounded near the circle -/
lemma boe_bdd (hΦ : Boettcher c Φ) (R : ℝ) :
    ∃ D, 0 < D ∧ ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ R → ‖Φ w‖ ≤ D :=
  by
  refine
    ⟨Real.exp (Real.log (max R 2) + Real.log (1 + ‖c‖)), Real.exp_pos _, fun w h1 h2 =>
      (norm_le_exp_Lp _).trans (Real.exp_le_exp.2 ((Lp_le c _).trans ?_))⟩
  rw [Gr_boettcher hΦ h1]
  have := Real.log_le_log (by linarith) (h2.trans (le_max_left R 2)); linarith

/-- **The estimate at the circle**, for every `c` with a trap in the filled Julia set -/
theorem boe_holder (hΦ : Boettcher c Φ) {L : Set ℂ} {η : ℝ} (T : Trap c L η)
    (hLK : ∀ z ∈ L, Gr c z = 0) :
    ∃ C α : ℝ,
      0 ≤ C ∧
        0 < α ∧
          α ≤ 1 ∧ ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ≤ 4 → ‖deriv Φ ζ‖ ≤ C * (‖ζ‖ - 1) ^ (α - 1) :=
  by
  obtain ⟨D, hD, hD'⟩ := boe_bdd hΦ 16
  obtain ⟨C, ϑ, hC, hϑ0, hϑ1, hex⟩ := T.expand D
  obtain ⟨α, hα, hα1, hgeo⟩ := geo hϑ0 hϑ1 2
  have h4α : 0 < (4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  refine ⟨2 * D * C * 4 ^ α, α, by positivity, hα, hα1, fun ζ h1 h2 => ?_⟩
  have hx : 0 < ‖ζ‖ - 1 := by
    linarith
      -- the first time out of the disk of radius `4`
  have hfin : ∃ j : ℕ, 4 < ‖ζ‖ ^ 2 ^ j :=
    by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt 4 h1
    exact ⟨j, hj.trans_le (pow_le_pow_right₀ h1.le Nat.lt_two_pow_self.le)⟩
  classical
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hfin = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec hfin; rw [h, pow_zero, pow_one] at this; linarith
  have hk1 : 4 < ‖ζ‖ ^ 2 ^ (k + 1) := hk ▸ Nat.find_spec hfin
  have hk2 : ‖ζ‖ ^ 2 ^ k ≤ 4 := not_lt.1 (Nat.find_min hfin (by omega))
  have h3 : 1 ≤ 4 * (‖ζ‖ - 1) * 2 ^ k :=
    by
    by_contra! h
    have e1 : ‖ζ‖ ^ 2 ^ (k + 1) ≤ Real.exp ((‖ζ‖ - 1) * 2 ^ (k + 1)) :=
      by
      have := Real.add_one_le_exp (‖ζ‖ - 1)
      rw [sub_add_cancel] at this
      calc
        _ ≤ Real.exp (‖ζ‖ - 1) ^ 2 ^ (k + 1) := pow_le_pow_left₀ (by linarith) this _
        _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have e2 : (‖ζ‖ - 1) * 2 ^ (k + 1) ≤ 1 := by rw [pow_succ]; linarith
    have e3 := Real.exp_le_exp.2 e2
    linarith [Real.exp_one_lt_three]
  have h5 :=
    hgeo 4 (‖ζ‖ - 1) (by norm_num) hx k h3
      (by norm_num)
        -- the estimate of Cauchy for `f^k Φ`
  have hs : ∀ y ∈ ball ζ (‖ζ‖ - 1), 1 < ‖y‖ ∧ ‖y ^ 2 ^ k‖ ≤ 16 := fun y hy =>
    by
    rw [mem_ball, dist_eq_norm] at hy
    have e1 := norm_sub_norm_le ζ y
    rw [norm_sub_rev] at e1
    have e2 := norm_le_norm_add_norm_sub' y ζ
    have e3 : ‖y‖ ≤ ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg (‖ζ‖ - 1)]
    refine ⟨by linarith, ?_⟩
    rw [norm_pow]
    calc
      _ ≤ (‖ζ‖ ^ 2) ^ 2 ^ k := pow_le_pow_left₀ (norm_nonneg _) e3 _
      _ = (‖ζ‖ ^ 2 ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ 4 ^ 2 := by gcongr
      _ = 16 := by norm_num
  have hb : ∀ y : ℂ, 1 < ‖y‖ → ‖y ^ 2 ^ k‖ ≤ 16 → ∀ i ≤ k, ‖(f c)^[i] (Φ y)‖ ≤ D :=
    fun y e1 e2 i hi => by
    rw [hΦ.iter i y e1]
    refine hD' _ (by rw [norm_pow]; exact one_lt_pow₀ e1 (by positivity)) (le_trans ?_ e2)
    rw [norm_pow, norm_pow]; exact pow_le_pow_right₀ e1.le (Nat.pow_le_pow_right two_pos hi)
  have hζs := hs ζ (mem_ball_self hx)
  have h6 : ‖deriv (fun b => (f c)^[k] (Φ b)) ζ‖ ≤ 2 * D / (‖ζ‖ - 1) :=
    by
    refine
      Complex.norm_deriv_le_div_of_mapsTo_ball
        (((iter_diff c k).comp_differentiableOn hΦ.diff).mono fun y hy => (hs y hy).1)
        (fun y hy => ?_) hx
    rw [mem_closedBall, dist_eq_norm]
    exact
      (norm_sub_le _ _).trans
        (by
          have := hb y (hs y hy).1 (hs y hy).2 k le_rfl
          have := hb ζ hζs.1 hζs.2 k le_rfl
          linarith)
  have h7 : deriv (fun b => (f c)^[k] (Φ b)) ζ = deriv (f c)^[k] (Φ ζ) * deriv Φ ζ :=
    (((iter_diff c k) (Φ ζ)).hasDerivAt.comp ζ
        (hΦ.diff.differentiableAt (isOpen_out.mem_nhds h1)).hasDerivAt).deriv
  rw [h7, norm_mul] at h6
  have h8 :=
    hex k (Φ ζ) (hb ζ hζs.1 hζs.2) fun h =>
      by
      have e1 := hLK _ h
      rw [Gr_iter, Gr_boettcher hΦ h1] at e1
      have := Real.log_pos h1
      exact absurd e1 (by positivity)
  set E := ‖deriv (f c)^[k] (Φ ζ)‖ with hE
  calc
    ‖deriv Φ ζ‖ = 1 * ‖deriv Φ ζ‖ := (one_mul _).symm
    _ ≤ (C * ϑ ^ k * E) * ‖deriv Φ ζ‖ := by gcongr
    _ = C * ϑ ^ k * (E * ‖deriv Φ ζ‖) := by ring
    _ ≤ C * (4 ^ α * (‖ζ‖ - 1) ^ α) * (2 * D / (‖ζ‖ - 1)) := by gcongr
    _ = _ := by rw [Real.rpow_sub hx, Real.rpow_one]; field_simp

/-- **`Φ` maps onto the complement of the filled Julia set** -/
theorem boettcher_onto (hΦ : Boettcher c Φ) {x : ℂ} (hx : 0 < Gr c x) :
    ∃ w : ℂ, 1 < ‖w‖ ∧ Φ w = x :=
  by
  set A := Φ '' {w | 1 < ‖w‖} with hA
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    rw [←
      ((hΦ.diff.analyticAt (isOpen_out.mem_nhds hw)).hasStrictDerivAt).map_nhds_eq
        (Koebe.deriv_ne_zero_of_injOn isOpen_out hΦ.diff hΦ.inj hw)]
    exact
      image_mem_map
        (isOpen_out.mem_nhds hw)
          -- `A` is closed in the complement of `K_c`
  have hAc : ∀ y ∈ closure A, 0 < Gr c y → y ∈ A := fun y hy h0 =>
    by
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 hy
    choose v hv hvu using hu
    have h1 : Tendsto (fun j => Real.log ‖v j‖) atTop (𝓝 (Gr c y)) :=
      by
      refine (((Gr_continuous c).tendsto y).comp hut).congr fun j => ?_
      rw [Function.comp, ← hvu j, Gr_boettcher hΦ (hv j)]
    have h2 : Tendsto (fun j => ‖v j‖) atTop (𝓝 (Real.exp (Gr c y))) :=
      ((Real.continuous_exp.tendsto _).comp h1).congr fun j =>
        Real.exp_log (one_pos.trans (hv j))
    obtain ⟨b, hb⟩ := h2.bddAbove_range
    obtain ⟨a, -, s, hs, hsa⟩ :=
      (isCompact_closedBall (0 : ℂ) b).tendsto_subseq fun j =>
        mem_closedBall_zero_iff.2 (hb (mem_range_self j))
    have h3 : ‖a‖ = Real.exp (Gr c y) :=
      tendsto_nhds_unique ((continuous_norm.tendsto a).comp hsa) (h2.comp hs.tendsto_atTop)
    have ha : 1 < ‖a‖ := by rw [h3]; exact Real.one_lt_exp_iff.2 h0
    refine
      ⟨a, ha,
        tendsto_nhds_unique
          (((hΦ.diff.continuousOn.continuousAt (isOpen_out.mem_nhds ha)).tendsto.comp
                hsa).congr
            fun j => hvu (s j))
          (hut.comp hs.tendsto_atTop)⟩
  by_contra hxA
  have hxA' : x ∉ A := fun ⟨w, h1, h2⟩ => hxA ⟨w, h1, h2⟩
  have hGo : IsOpen {z | 0 < Gr c z} :=
    isOpen_lt continuous_const
      (Gr_continuous c)
        -- the points outside a large disk are in `A`
  have hbig : {z : ℂ | 1 + ‖c‖ < ‖z‖} ⊆ A :=
    by
    have h1 : ∀ z : ℂ, 1 + ‖c‖ < ‖z‖ → 0 < Gr c z := fun z hz =>
      lt_of_le_of_ne (Gr_nonneg c z) fun h => absurd (norm_le_of_Gr' h.symm) (not_le.2 hz)
    obtain ⟨j, hj⟩ := hΦ.escape (w := 2) (by norm_num) (1 + ‖c‖)
    refine
      (MotionFacts.out_conn (1 + ‖c‖) (by positivity)).subset_left_of_subset_union hAo
        isClosed_closure.isOpen_compl
        (disjoint_left.2 fun x h1 h2 => h2 (subset_closure h1)) (fun z hz => ?_)
        ⟨_, hj, by
          rw [hΦ.iter j 2 (by norm_num)]
          refine ⟨(2 : ℂ) ^ 2 ^ j, ?_, rfl⟩
          change 1 < ‖(2 : ℂ) ^ 2 ^ j‖
          rw [norm_pow]
          exact one_lt_pow₀ (by norm_num) (by positivity)⟩
    by_cases h : z ∈ closure A
    · exact Or.inl (hAc z h (h1 z hz))
    · exact Or.inr h
  set D := {z | 0 < Gr c z} ∩ (closure A)ᶜ with hD
  have hDb : Bornology.IsBounded D :=
    isBounded_iff_forall_norm_le.2
      ⟨1 + ‖c‖, fun z hz => not_lt.1 fun h => hz.2 (subset_closure (hbig h))⟩
  have hxD : x ∈ D := ⟨hx, fun h => hxA' (hAc x h hx)⟩
  have hDo : IsOpen D := hGo.inter isClosed_closure.isOpen_compl
  have hfr : ∀ z ∈ frontier D, Gr c z ≤ 0 := fun z hz =>
    by
    by_contra! h
    rw [hDo.frontier_eq] at hz
    have h3 : z ∈ A := by by_contra h4; exact hz.2 ⟨h, fun h5 => h4 (hAc z h5 h)⟩
    obtain ⟨y, hyA, hyD⟩ := mem_closure_iff.1 hz.1 A hAo h3
    exact hyD.2 (subset_closure hyA)
  exact absurd hx (not_lt.2 (Gr_max hDb hfr (subset_closure hxD) le_rfl))

/-- **Carathéodory extension of the Böttcher map**, for every `c` with a trap -/
theorem ext_of_trap (hΦ : Boettcher c Φ) {L : Set ℂ} {η : ℝ} (T : Trap c L η) (hLK : ∀ z ∈ L,
    Gr c z = 0) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ {z | 1 ≤ ‖z‖} ∧ EqOn ψ Φ {z | 1 < ‖z‖} ∧ frontier {z | Gr c z = 0}
        ⊆ ψ '' sphere 0 1 := by
  obtain ⟨C, α, hC, hα, hα1, h⟩ := boe_holder hΦ T hLK
  obtain ⟨g, hg, he⟩ := hl_ext hΦ.diff hC hα hα1 h
  have hlim : ∀ z ∈ {z : ℂ | 1 ≤ ‖z‖}, ∃ y, Tendsto Φ (𝓝[{w | 1 < ‖w‖}] z) (𝓝 y) := fun z hz => by
    by_cases h1 : 1 < ‖z‖
    · exact ⟨_, hΦ.diff.continuousOn z h1⟩
    have h2 : ‖z‖ ≤ 1 := not_lt.1 h1
    have h3 : {w : ℂ | ‖w‖ < 2} ∈ 𝓝 z := (isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖z‖ < 2 by linarith)
    refine ⟨g z, ((hg z ⟨hz, by linarith⟩).mono_of_mem_nhdsWithin ?_).tendsto.congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h3] with w e1 e2 using
        ⟨(show 1 < ‖w‖ from e1).le, (show ‖w‖ < 2 from e2).le⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h3] with w e1 e2 using he
        ⟨e1, (show ‖w‖ < 2 from e2).le⟩
  have hψ : ContinuousOn (extendFrom {w | 1 < ‖w‖} Φ) {z | 1 ≤ ‖z‖} := continuousOn_extendFrom
      ArmWire.ext_sub hlim
  have hψe : EqOn (extendFrom {w | 1 < ‖w‖} Φ) Φ {z | 1 < ‖z‖} := fun z hz => extendFrom_eq
      (subset_closure hz) (hΦ.diff.continuousOn z hz)
  refine ⟨_, hψ, hψe, fun x hx => ?_⟩
  set ψ := extendFrom {w | 1 < ‖w‖} Φ
  -- a boundary point is a limit of points `Φ (v j)`
  have hKc : IsClosed {z | Gr c z = 0} := isClosed_eq (Gr_continuous c) continuous_const
  have hx0 : Gr c x = 0 := hKc.frontier_subset hx
  have h1 : x ∈ closure {z | Gr c z = 0}ᶜ := by rw
      [frontier_eq_closure_inter_closure] at hx; exact hx.2
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 h1
  have h2 : ∀ j, ∃ v : ℂ, 1 < ‖v‖ ∧ Φ v = u j := fun j => boettcher_onto hΦ (lt_of_le_of_ne
      (Gr_nonneg c _) fun h => hu j h.symm)
  choose v hv hvu using h2
  have h3 : Tendsto (fun j => Real.log ‖v j‖) atTop (𝓝 0) := by
    rw [← hx0]
    refine (((Gr_continuous c).tendsto x).comp hut).congr fun j => ?_
    rw [Function.comp, ← hvu j, Gr_boettcher hΦ (hv j)]
  have h4 : Tendsto (fun j => ‖v j‖) atTop (𝓝 1) := by
    have := ((Real.continuous_exp.tendsto _).comp h3).congr fun j => Real.exp_log (one_pos.trans
        (hv j))
    rwa [Real.exp_zero] at this
  obtain ⟨b, hb⟩ := h4.bddAbove_range
  obtain ⟨a, -, s, hs, hsa⟩ := (isCompact_closedBall (0 : ℂ) b).tendsto_subseq fun j =>
      mem_closedBall_zero_iff.2 (hb (mem_range_self j))
  have h5 : ‖a‖ = 1 := tendsto_nhds_unique ((continuous_norm.tendsto a).comp hsa)
      (h4.comp hs.tendsto_atTop)
  refine ⟨a, mem_sphere_zero_iff_norm.2 h5, ?_⟩
  have h6 : Tendsto (v ∘ s) atTop (𝓝[{z | 1 ≤ ‖z‖}] a) := tendsto_nhdsWithin_iff.2 ⟨hsa,
      Eventually.of_forall fun j => (hv (s j)).le⟩
  exact tendsto_nhds_unique (((hψ a h5.ge).tendsto.comp h6).congr fun j => by
      rw [Function.comp, Function.comp, hψe (hv (s j)), hvu]; rfl) (hut.comp hs.tendsto_atTop)

/--
the Julia set of every `z² + c` with an attracting cycle is a continuous image of the circle
-/
theorem ext_attr (hRM : Ident.RiemannMapping) {w : ℂ} {n : ℕ} (hn : 0 < n)
    (hw : (f c)^[n] w = w) (hd : ‖deriv (f c)^[n] w‖ < 1) (hΦ : Boettcher c Φ) :
    ∃ ψ : ℂ → ℂ,
      ContinuousOn ψ {z | 1 ≤ ‖z‖} ∧
        EqOn ψ Φ {z | 1 < ‖z‖} ∧ frontier {z | Gr c z = 0} ⊆ ψ '' sphere 0 1 :=
  by
  obtain ⟨L, η, -, hLK, T⟩ := exists_trap hn hw hd (crit_to hRM hn hw hd)
  exact ext_of_trap hΦ T fun z hz => interior_subset (hLK hz)

/-- **`ArmWire.JuliaExt`**: the case in which `0` is periodic -/
theorem juliaExt : ArmWire.JuliaExt := fun c n Φ hn h0 hΦ => by
  have hd : deriv (f c)^[n] 0 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.succ_eq_add_one, deriv_iter_succ]; simp
  obtain ⟨L, η, -, hLK, T⟩ := exists_trap hn h0 (by rw [hd]; simp) fun s hs => ⟨n - 1, by
    have h1 : (f c)^[n - 1] c = 0 := by
      rw [← h0]; conv_rhs => rw [show n = n - 1 + 1 by omega, iterate_succ_apply]
      simp [f]
    rw [h1]; exact mem_ball_self hs⟩
  exact ext_of_trap hΦ T fun z hz => interior_subset (hLK hz)

end MLC.HypJ
