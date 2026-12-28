/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB
public import LeanPool.MandelbrotLocalConnectivity.CoverH

/-! # The charts of the immediate basins: `ParamFacts.HasCharts₀`

`hasCharts₀` proves `ParamFacts.HasCharts₀`, that is [Jas26b, Lemma 5.1(a)] with the attracting
cycle as a function of the multiplier, from three textbook theorems (all ACCEPTED):
`Ident.RiemannMapping`, `CoverFacts.Caratheodory` and `CoverFacts.HypJordan` (the immediate basins
of a hyperbolic `z² + c` are Jordan domains).

* The Blaschke form of the return map on the critical basin is `CoverFacts.Att.main`. `rot`: the
  rotation by `a/|a|` brings it to `(μ/|μ|) Q_{|μ|}`.
* `crit_pos`: the critical point is at `b0 q = (1-q)/(1+q)`, where `|μ| = rs q`: the return map
  has derivative `0` there, and `r b² - 2b + r = 0` has one root in the disk.
* `closed_charts`: the charts of the other basins, transported by the injective iterates, and the
  extension to the closed disk.
* `att_unique`, `att_stable`: the point `a(μ)` of the cycle in the critical basin is unique, and
  it agrees near `μ₀` with the continuation of `a(μ₀)` by the implicit function theorem,
  since a compact connected set in the basin that contains `0` and `a(μ₀)` stays in the interior
  of the filled Julia set. So `a` is holomorphic, also at `μ = 0`, where `a = 0`. -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.ChartsBase
open MLC.FinOrb MLC.Delay MLC.Centers MLC.CoverFacts

/-! ## 1. The normal form -/

/-- the return map in the normalized coordinate -/
noncomputable def sg (μ b : ℂ) : ℂ := μ / ‖μ‖ * Qr ‖μ‖ b

lemma sg_eq (μ b : ℂ) : sg μ b = -(μ / ‖μ‖) * bb ‖μ‖ b := by
  unfold sg Qr bb; rw [conj_ofReal]; ring

lemma unit_norm {μ : ℂ} (h0 : 0 < ‖μ‖) : ‖μ / ‖μ‖‖ = 1 := by
  rw [norm_div, norm_real, norm_norm, div_self h0.ne']

lemma nn {μ : ℂ} (h1 : ‖μ‖ < 1) : ‖((‖μ‖ : ℝ) : ℂ)‖ < 1 := by rwa [norm_real, norm_norm]

lemma sg_cont {μ : ℂ} (h1 : ‖μ‖ < 1) : ContinuousOn (sg μ) (closedBall 0 1) :=
  (continuousOn_const.mul (bb_cont (nn h1))).congr fun b _ => sg_eq μ b

lemma sg_maps {μ : ℂ} (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) :
    MapsTo (sg μ) (closedBall 0 1) (closedBall 0 1) := fun b hb =>
  by
  rw [mem_closedBall_zero_iff] at hb ⊢
  rw [sg_eq, norm_mul, norm_neg, unit_norm h0, one_mul]; exact bb_le (nn h1) hb

lemma sg_maps' {μ : ℂ} (h0 : 0 < ‖μ‖) (h1 : ‖μ‖ < 1) :
    MapsTo (sg μ) (ball 0 1) (ball 0 1) := fun b hb =>
  by
  rw [mem_ball_zero_iff] at hb ⊢
  rw [sg_eq, norm_mul, norm_neg, unit_norm h0, one_mul]
  have h2 := bl_id (‖μ‖ : ℂ) b
  have h3 : 0 < (1 - ‖((‖μ‖ : ℝ) : ℂ)‖ ^ 2) * (1 - ‖b‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg ((‖μ‖ : ℝ) : ℂ), nn h1])
      (by nlinarith [norm_nonneg b])
  have h4 : ‖b - ‖μ‖‖ < ‖1 - conj (‖μ‖ : ℂ) * b‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]; linarith
  have h5 := (norm_nonneg _).trans_lt h4
  rw [bb, norm_div, norm_mul, div_lt_one h5]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb.le).trans_lt h4

/-- **The rotation** that brings the return map to the normal form -/
theorem rot (hRM : Ident.RiemannMapping) {c w μ : ℂ} {n : ℕ} (A : Att c w n)
    (hμ : deriv (f c)^[n] w = μ) (h0 : 0 < ‖μ‖) :
    ∃ β, RiemannMap β (cp c w) w ∧ ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n] (β b) = β (sg μ b) :=
  by
  obtain ⟨φ, κ, a, H, k1, k2, k3, -, k5⟩ := A.main hRM
  rw [hμ] at k3
  have ha : ‖a‖ = ‖μ‖ := by have := congrArg norm k3; rwa [norm_mul, k1, one_mul, norm_neg] at this
  have hr : ((‖μ‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  have hac : conj a * a = (‖μ‖ : ℂ) ^ 2 := by rw [conj_mul', ha]
  set ω : ℂ := a / ‖μ‖ with hω
  have hω1 : ‖ω‖ = 1 := by rw [hω, norm_div, norm_real, norm_norm, ha, div_self h0.ne']
  have hω0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hω1]; exact one_pos)
  have hrm : ∀ {ω b : ℂ}, ‖ω‖ = 1 → b ∈ ball (0 : ℂ) 1 → ω * b ∈ ball (0 : ℂ) 1 :=
    fun hω hb => by rw [mem_ball_zero_iff] at hb ⊢; rwa [norm_mul, hω, one_mul]
  have hω1' : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω1, inv_one]
  refine
    ⟨fun b => φ (ω * b),
      ⟨H.diff.comp (by fun_prop) fun b hb => hrm hω1 hb, fun a ha b hb h =>
        mul_left_cancel₀ hω0 (H.inj (hrm hω1 ha) (hrm hω1 hb) h), ?_,
        (congrArg φ (mul_zero ω)).trans H.zero⟩,
      fun b hb => ?_⟩
  · refine
      Subset.antisymm (image_subset_iff.2 fun b hb => H.maps (hrm hω1 hb)) fun u hu => ?_
    rw [← H.image] at hu
    obtain ⟨b, hb, rfl⟩ := hu
    exact ⟨ω⁻¹ * b, hrm hω1' hb, congrArg φ (mul_inv_cancel_left₀ hω0 b)⟩
  · change (f c)^[n] (φ (ω * b)) = φ (ω * sg μ b)
    rw [k5 _ (hrm hω1 hb), sg_eq]; congr 1
    have e1 : ω * b - a = ω * (b - ‖μ‖) := by rw [hω]; field_simp
    have e2 : conj a * (ω * b) = conj (‖μ‖ : ℂ) * b := by
      rw [conj_ofReal, hω, show conj a * (a / ‖μ‖ * b) = conj a * a / ‖μ‖ * b by ring, hac];
      field_simp
    have e3 : κ * ω = -(μ / ‖μ‖) := by rw [hω, ← mul_div_assoc, k3, neg_div]
    rw [bb, e1, e2, bb, ← e3]; ring

/-- **The position of the critical point** -/
theorem crit_pos {c w μ : ℂ} {n : ℕ} (hn : 0 < n) {β : ℂ → ℂ} (H : RiemannMap β (cp c w) w)
    (hβ : ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n] (β b) = β (sg μ b)) (hc : 0 ∈ cp c w) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hμ : ‖μ‖ = rs q) : β (b0 q) = 0 :=
  by
  have hq2 : (0 : ℝ) < 1 + q ^ 2 := by positivity
  have h0 : 0 < ‖μ‖ := by rw [hμ, rs]; exact div_pos (by nlinarith) hq2
  have h1 : ‖μ‖ < 1 := by rw [hμ, rs, div_lt_one hq2]; nlinarith
  rw [← H.image] at hc
  obtain ⟨b, hb, hb0⟩ := hc
  have hb1 := mem_ball_zero_iff.1 hb
  set r : ℂ := (‖μ‖ : ℂ) with hr
  have hden : 1 - r * b ≠ 0 := by have := bl_den (nn h1) hb1.le; rwa [conj_ofReal] at this
  have d1 : HasDerivAt (fun b => (f c)^[n] (β b)) 0 b :=
    by
    have a1 := (H.diff.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
    have a2 : HasDerivAt (f c)^[n] 0 (β b) :=
      by
      have := MLC.FinOrb.iter_deriv c (β b) n
      rwa [Finset.prod_eq_zero (Finset.mem_range.2 hn)
          (by rw [iterate_zero, id, hb0, mul_zero])] at
        this
    exact (a2.comp b a1).congr_deriv (zero_mul _)
  have d2 :
    HasDerivAt (sg μ)
      (μ / r *
        (((1 * (r - b) + b * (-1)) * (1 - r * b) - b * (r - b) * (-(r * 1))) /
          (1 - r * b) ^ 2))
      b :=
    ((((hasDerivAt_id' b).fun_mul ((hasDerivAt_id' b).const_sub r)).fun_div
          (((hasDerivAt_id' b).const_mul r).const_sub 1) hden).const_mul
      (μ / r))
  have hs : sg μ b ∈ ball (0 : ℂ) 1 := sg_maps' h0 h1 hb
  have d3 := (H.diff.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt.comp b d2
  have h3 :=
    d1.unique
      (d3.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hb) hβ))
  have h4 :=
    (mul_eq_zero.1 h3.symm).resolve_left
      (Koebe.deriv_ne_zero_of_injOn isOpen_ball H.diff H.inj hs)
  have h5 : μ / r ≠ 0 := norm_pos_iff.1 (by rw [unit_norm h0]; exact one_pos)
  have h6 :=
    (div_eq_zero_iff.1 ((mul_eq_zero.1 h4).resolve_left h5)).resolve_right
      (pow_ne_zero 2 hden)
  have hq2' : (1 + (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hq2.ne'
  have h7 : r * (1 + (q : ℂ) ^ 2) = 1 - (q : ℂ) ^ 2 := by rw [hr, hμ, rs]; push_cast; field_simp
  have h8 : ((1 + q) * b - (1 - q)) * ((1 - q) * b - (1 + q)) = 0 := by
    linear_combination (1 + (q : ℂ) ^ 2) * h6 - (b ^ 2 + 1) * h7
  have h9 : (1 + (q : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (1 + q : ℝ) ≠ 0)
  rcases mul_eq_zero.1 h8 with h | h
  · have : b = (b0 q : ℝ) := by rw [b0]; push_cast; field_simp; linear_combination h
    rw [← this, hb0]
  · exfalso
    have h10 : ‖(1 - (q : ℂ)) * b‖ = 1 + q := by
      rw [sub_eq_zero.1 h, show (1 + (q : ℂ)) = ((1 + q : ℝ) : ℂ) by push_cast; rfl,
        norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, show (1 - (q : ℂ)) = ((1 - q : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg (by linarith)] at h10
    nlinarith

/-! ## 2. The charts of all basins of the cycle on the closed disk -/

/-- A coordinate of the critical basin in which the return map is `σ` gives charts of all basins
of the cycle on the closed disk, in which `f` is `σ` on the critical basin and the identity on the
others. -/
theorem closed_charts (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hJ : HypJordan) {c w : ℂ}
    {n : ℕ} (A : Att c w n) {β σ : ℂ → ℂ} (Hβ : RiemannMap β (cp c w) w)
    (hσc : ContinuousOn σ (closedBall 0 1)) (hσm : MapsTo σ (closedBall 0 1) (closedBall 0 1))
        (hσm' : MapsTo σ (ball 0 1) (ball 0 1))
    (hβF : ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n] (β b) = β (σ b)) :
    ∃ g : ℕ → ℂ → ℂ, EqOn (g 0) β (ball 0 1) ∧ ∀ i < n, JordanChart (g i) ∧ g i '' ball 0 1 =
        cp c ((f c)^[i] w) ∧ g i 0 = (f c)^[i] w ∧
      ∀ b ∈ closedBall (0 : ℂ) 1, f c (g i b) = g ((i + 1) % n) (if i = 0 then σ b else b) := by
  have hn := A.pos
  have hK : ∀ i, (f c)^[i] w ∈ intK c := fun i => iter_intK A.intK' i
  have hfix : ∀ i, (f c)^[n] ((f c)^[i] w) = (f c)^[i] w := fun i => by rw [← iterate_add_apply,
      add_comm, iterate_add_apply, A.fix]
  obtain ⟨χ, X⟩ := Hβ.inv
  -- the charts on the open disk
  have key : ∀ i, ∃ B : ℂ → ℂ, i < n → RiemannMap B (cp c ((f c)^[i] w)) ((f c)^[i] w) ∧ (i =
      0 → B = β) ∧ (0 < i → ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n - i] (B b) = β b) := fun i => by
    by_cases hi : i < n
    swap
    · exact ⟨β, fun h => absurd h hi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨β, fun _ => ⟨Hβ, fun _ => rfl, fun h => absurd h (lt_irrefl _)⟩⟩
    obtain ⟨φi, Hi⟩ := exists_cp hRM (mem_cp (hK i))
    have him := iter_cp (hK i) (n - i)
    rw [← iterate_add_apply, Nat.sub_add_cancel hi.le, A.fix] at him
    have hm : ∀ u ∈ cp c ((f c)^[i] w), (f c)^[n - i] u ∈ cp c w :=
        fun u hu => by rw [← him]; exact mem_image_of_mem _ hu
    have hinj : InjOn (f c)^[n - i] (cp c ((f c)^[i] w)) := iter_inj hRM (hK i) _ fun j hj => by
      rw [← iterate_add_apply]; exact A.crit_notMem hRM fun h => absurd (Nat.le_of_dvd (by omega)
          h) (by omega)
    have HG : RiemannMap (fun b => χ ((f c)^[n - i] (φi b))) (ball 0 1) 0 := by
      refine ⟨X.diff.comp ((iter_diff c _).comp_differentiableOn Hi.diff) fun b hb => hm _
          (Hi.maps hb), ?_, ?_, ?_⟩
      · exact fun a ha b hb h => Hi.inj ha hb (hinj (Hi.maps ha) (Hi.maps hb) (X.inj (hm _
          (Hi.maps ha)) (hm _ (Hi.maps hb)) h))
      · refine Subset.antisymm (image_subset_iff.2 fun b hb => X.maps (hm _ (Hi.maps hb)))
          fun b hb => ?_
        have h1 := Hβ.maps hb
        rw [← him, ← Hi.image] at h1
        obtain ⟨_, ⟨b', hb', rfl⟩, h2⟩ := h1
        exact ⟨b', hb', (congrArg χ h2).trans (X.left b hb)⟩
      · rw [Hi.zero, ← iterate_add_apply, Nat.sub_add_cancel hi.le, A.fix, X.χw]
    obtain ⟨γ, Y⟩ := HG.inv
    refine ⟨fun b => φi (γ b), fun _ => ⟨⟨Hi.diff.comp Y.diff Y.maps, fun a ha b hb h => Y.inj ha
        hb (Hi.inj (Y.maps ha) (Y.maps hb) h), ?_, (congrArg φi Y.χw).trans Hi.zero⟩,
      fun h => absurd h hi0.ne', fun _ b hb => ?_⟩⟩
    · refine Subset.antisymm (image_subset_iff.2 fun b hb => Hi.maps (Y.maps hb)) fun u hu => ?_
      rw [← Hi.image] at hu
      obtain ⟨b, hb, rfl⟩ := hu
      exact ⟨_, HG.maps hb, by simp only []; rw [Y.left b hb]⟩
    · have h1 := Y.right b hb
      simp only [] at h1 ⊢
      rw [← X.right _ (hm _ (Hi.maps (Y.maps hb))), h1]
  choose B hB using key
  have hdyn : ∀ i < n, ∀ z ∈ ball (0 : ℂ) 1, f c (B i z) = B ((i + 1) % n) (if i =
      0 then σ z else z) := fun i hi z hz => by
    set z' : ℂ := if i = 0 then σ z else z with hz'
    have hz'm : z' ∈ ball (0 : ℂ) 1 := by rw [hz']; split_ifs <;> [exact hσm' hz; exact hz]
    have h1 : (f c)^[n - (i + 1)] (f c (B i z)) = β z' := by
      rw [← iterate_succ_apply, show (n - (i + 1)).succ = n - i by omega]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [(hB 0 hi).2.1 rfl, Nat.sub_zero, hβF z hz, hz', ite_eq_left rfl]
      · rw [(hB i hi).2.2 hi0 z hz, hz', ite_eq_right hi0.ne']
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h]
      have hinj : InjOn (f c)^[n - (i + 1)] (cp c ((f c)^[i + 1] w)) := iter_inj hRM (hK _)
          _ fun j hj => by
        rw [← iterate_add_apply]; exact A.crit_notMem hRM fun h => absurd (Nat.le_of_dvd (by
            omega) h) (by omega)
      refine hinj ?_ ((hB _ h).1.maps hz'm) (h1.trans ((hB _ h).2.2 (by omega) z' hz'm).symm)
      rw [iterate_succ_apply', ← f_cp (hK i)]; exact mem_image_of_mem _ ((hB i hi).1.maps hz)
    · have : i + 1 = n := by omega
      rw [this, Nat.sub_self, iterate_zero, id] at h1
      rw [h1, this, Nat.mod_self, (hB 0 hn).2.1 rfl]
  -- the extension to the closed disk
  have key2 : ∀ i, ∃ g : ℂ → ℂ, i < n → ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1)
      ∧ EqOn g (B i) (ball 0 1) := fun i => by
    by_cases hi : i < n
    · obtain ⟨g, hg⟩ := exists_ext hC hJ hn (hfix i) (A.mult i) (hB i hi).1
      exact ⟨g, fun _ => hg⟩
    · exact ⟨B i, fun h => absurd h hi⟩
  choose g hg using key2
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  refine ⟨g, fun b hb => by rw [(hg 0 hn).2.2 hb, (hB 0 hn).2.1 rfl], fun i hi => ⟨⟨(hg i hi).1,
      (hg i hi).2.1, (hB i hi).1.diff.congr (hg i hi).2.2⟩,
    by rw [(hg i hi).2.2.image_eq, (hB i hi).1.image], by rw [(hg i hi).2.2 (mem_ball_self
        one_pos), (hB i hi).1.zero], ?_⟩⟩
  set τ : ℂ → ℂ := fun b => if i = 0 then σ b else b with hτ
  have hτc : ContinuousOn τ (closedBall 0 1) := by simp only [hτ]; split_ifs <;> [exact hσc; exact
      continuousOn_id]
  have hτm : MapsTo τ (closedBall 0 1) (closedBall 0 1) := fun b hb => by
    simp only [hτ]; split_ifs <;> [exact hσm hb; exact hb]
  have hτm' : MapsTo τ (ball 0 1) (ball 0 1) :=
    fun b hb => by simp only [hτ]; split_ifs <;> [exact hσm' hb; exact hb]
  have hm : (i + 1) % n < n := Nat.mod_lt _ hn
  have hE : EqOn (fun b => f c (g i b)) (fun b => g ((i + 1) % n) (τ b)) (closedBall 0 1) := by
    rw [← hcl]
    refine EqOn.of_subset_closure (s := ball 0 1) (fun b hb => ?_)
        (by rw [hcl]; exact (f_cont c).comp_continuousOn (hg i hi).1)
      (by rw [hcl]; exact (hg _ hm).1.comp hτc hτm) subset_closure Subset.rfl
    rw [(hg i hi).2.2 hb, hdyn i hi b hb, (hg _ hm).2.2 (hτm' hb)]
  exact fun b hb => hE hb

/-! ## 3. The attracting cycle -/

/-- the point of an attracting cycle in the critical basin is unique -/
lemma att_unique (hRM : Ident.RiemannMapping) {c w v : ℂ} {n : ℕ} (A : Att c w n)
    (hv : (f c)^[n] v = v) (h0 : 0 ∈ cp c v) (hvK : v ∈ intK c) : v = w :=
  by
  have h1 : v ∈ cp c w := by rw [cp_eq A.crit, ← cp_eq h0]; exact mem_cp hvK
  exact fix_unique hRM A.fix A.intK' (by simpa using A.mult 0) h1 hv

lemma exists_att' (hRM : Ident.RiemannMapping) {c z μ : ℂ} {n : ℕ} (h : IsCycle c n z μ)
    (h1 : ‖μ‖ < 1) : ∃ w, Att c w n ∧ IsCycle c n w μ :=
  by
  rcases eq_or_ne μ 0 with rfl | h0
  · obtain ⟨i, hi⟩ := IsCycle.exists_of_mem (h.mult_eq_zero.1 rfl)
    have h2 := SatRoot.isCycle_shift h i
    rw [hi] at h2
    exact ⟨0, att_center h2, h2⟩
  · obtain ⟨w, A, hw⟩ := exists_att hRM h (norm_pos_iff.2 h0) h1
    exact ⟨w, A, A.pos, A.per, hw⟩

/-- **Stability of the critical basin**: a fixed point of `f^n` that depends continuously on the
parameter and is `w₀` at `c₀` stays in the critical basin. -/
theorem att_stable (hRM : Ident.RiemannMapping) {c₀ w₀ : ℂ} {n : ℕ} (A : Att c₀ w₀ n)
    : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, w₀), 0 ∈ cp p.1 p.2 ∧ p.2 ∈ intK p.1 := by
  have hn := A.pos
  have hJc : ∀ m, Continuous fun p : ℂ × ℂ => (f p.1)^[m] p.2 := fun m => (Vertex.differentiable_J
      m).continuous
  -- a small disk that `f_c^n` maps into itself for `c` near `c₀`
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ u ∈ closedBall w₀ r, (f c₀)^[n] u ∈ ball w₀ r := by
    have hd : ‖deriv (f c₀)^[n] w₀‖ < 1 := by simpa using A.mult 0
    obtain ⟨q, hq1, hq2⟩ := exists_between hd
    have h1 := ((iter_diff c₀ n) w₀).hasDerivAt.isLittleO.def (sub_pos.2 hq1)
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨r / 2, half_pos hr, fun u hu => ?_⟩
    rw [mem_closedBall_iff_norm] at hu
    have h3 := hr' u (by rw [mem_ball_iff_norm]; linarith)
    rw [A.fix] at h3
    have h4 := norm_add_le ((f c₀)^[n] u - w₀ - (u - w₀) • deriv (f c₀)^[n] w₀) ((u - w₀)
        • deriv (f c₀)^[n] w₀)
    rw [sub_add_cancel, norm_smul] at h4
    rw [mem_ball_iff_norm]
    have hq0 : 0 ≤ q := (norm_nonneg _).trans hq1.le
    have h5 : q * ‖u - w₀‖ ≤ q * (r / 2) := mul_le_mul_of_nonneg_left hu hq0
    have h6 : q * (r / 2) < 1 * (r / 2) := mul_lt_mul_of_pos_right hq2 (half_pos hr)
    linarith
  have hN : ∀ᶠ c in 𝓝 c₀, ∀ u ∈ closedBall w₀ r, (f c)^[n] u ∈ ball w₀ r :=
    (isCompact_closedBall w₀ r).eventually_forall_of_forall_eventually fun u hu => (hJc
        n).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hr' u hu))
  have hNK : ∀ᶠ c in 𝓝 c₀, ball w₀ r ⊆ intK c := by
    filter_upwards [hN] with c hc
    refine interior_maximal (fun u hu => Gr_zero_of hn (B := ‖w₀‖ + r) fun j => ?_) isOpen_ball
    have h3 : (f c)^[n * j] u ∈ ball w₀ r := by
      induction j with
      | zero => simpa using hu
      | succ j ih => rw [Nat.mul_succ, add_comm,
        iterate_add_apply]; exact hc _ (ball_subset_closedBall ih)
    rw [mem_ball_iff_norm] at h3
    have := norm_sub_norm_le ((f c)^[n * j] u) w₀
    linarith
  -- a compact connected neighborhood of `w₀` in the basin that contains `0`
  obtain ⟨φ, H⟩ := exists_cp hRM (mem_cp A.intK')
  obtain ⟨χ, B, R⟩ := exists_ret A.fix A.intK' H
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨ρ, h1, h2⟩ := exists_between (max_lt (mem_ball_zero_iff.1 (R.maps A.crit))
      one_half_lt_one)
  have hρ0 : 0 < ρ := one_half_pos.trans ((le_max_right _ _).trans_lt h1)
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball h2
  set C := φ '' closedBall 0 ρ with hC
  have hCk : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
      (H.diff.continuousOn.mono hsub)
  have hCc : IsPreconnected C := (convex_closedBall _ _).isPreconnected.image _
      (H.diff.continuousOn.mono hsub)
  have h0C : (0 : ℂ) ∈ C := ⟨χ 0, mem_closedBall_zero_iff.2 ((le_max_left _ _).trans h1.le),
      R.right 0 A.crit⟩
  have hCn : C ∈ 𝓝 w₀ := by
    refine mem_of_superset ((inj_open H.diff H.inj (ball_subset_closedBall.trans hsub)
        isOpen_ball).mem_nhds ⟨0, mem_ball_self hρ0, H.zero⟩) (image_mono ball_subset_closedBall)
  obtain ⟨q, q0, q1, q2⟩ := contr R.B_diff R.B_maps R.B_zero
    (by rw [R.B_deriv]; simpa using A.mult 0) h2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ v ∈ C, (f c₀)^[n * k] v ∈ ball w₀ r := by
    have h1 : φ ⁻¹' ball w₀ r ∈ 𝓝 (0 : ℂ) := (H.diff.differentiableAt (isOpen_ball.mem_nhds
        h00)).continuousAt.preimage_mem_nhds
      (by rw [H.zero]; exact ball_mem_nhds _ hr)
    obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hs q1
    refine ⟨k, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    have hb' := mem_closedBall_zero_iff.1 hb
    have h3 : ∀ j, (f c₀)^[n * j] (φ b) = φ (B^[j] b) ∧ B^[j] b ∈ ball (0 : ℂ) 1 := fun j => by
      induction j with
      | zero => exact ⟨rfl, hsub hb⟩
      | succ j ih =>
        exact ⟨by rw [Nat.mul_succ, add_comm, iterate_add_apply, ih.1, R.B_conj _ ih.2,
            iterate_succ_apply'], by rw [iterate_succ_apply']; exact R.B_maps ih.2⟩
    rw [(h3 k).1]
    refine hs' (mem_ball_zero_iff.2 ((contr_iter q0 q1 q2 hb' k).trans_lt ?_))
    exact (mul_le_of_le_one_right (pow_nonneg q0 k) (hb'.trans h2.le)).trans_lt hk
  have hCK : ∀ᶠ c in 𝓝 c₀, C ⊆ intK c := by
    have h3 : ∀ᶠ c in 𝓝 c₀, ∀ u ∈ C, (f c)^[n * k] u ∈ ball w₀ r :=
      hCk.eventually_forall_of_forall_eventually fun u hu => (hJc (n *
          k)).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hk u hu))
    filter_upwards [h3, hNK] with c h4 h5 u hu
    exact (iter_intK_iff (n * k)).1 (h5 (h4 u hu))
  rw [nhds_prod_eq]
  filter_upwards [hCK.prod_mk hCn] with p hp
  have hpK := hp.1 hp.2
  exact ⟨cp_max hCc hp.2 (mem_cp hpK) hp.1 h0C, hpK⟩

/-! ## 4. `HasCharts₀` -/

/--
**`ParamFacts.HasCharts₀`** ([Jas26b, Lemma 5.1(a)], and the holomorphic dependence of the
attracting cycle on the multiplier) from the Riemann mapping theorem, Carathéodory's theorem and
the
theorem that the immediate basins of hyperbolic quadratic polynomials are Jordan domains. -/
theorem hasCharts₀ (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hJ : HypJordan) :
    ParamFacts.HasCharts₀ := by
  intro κ ψ n hκ h
  have key : ∀ μ : ℂ, ∃ w, ‖μ‖ < 1 → Att (ψ μ) w n ∧ IsCycle (ψ μ) n w μ := fun μ =>
    by
    by_cases h1 : ‖μ‖ < 1
    · obtain ⟨z, hz⟩ := h.att μ h1
      obtain ⟨w, hw⟩ := exists_att' hRM hz h1
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h h1⟩
  choose a ha using key
  have key2 :
    ∀ μ : ℂ,
      ∃ B : ℕ → ℂ → ℂ,
        0 < ‖μ‖ →
          ‖μ‖ < 1 →
            (∀ q : ℝ, 0 < q → q < 1 → ‖μ‖ = rs q → B 0 (b0 q) = 0) ∧
              ∀ i < n,
                JordanChart (B i) ∧
                  B i '' ball 0 1 = cp (ψ μ) ((f (ψ μ))^[i] (a μ)) ∧
                    B i 0 = (f (ψ μ))^[i] (a μ) ∧
                      ∀ b ∈ closedBall (0 : ℂ) 1,
                        f (ψ μ) (B i b) = B ((i + 1) % n) (if i = 0 then sg μ b else b) :=
    fun μ => by
    by_cases h01 : 0 < ‖μ‖ ∧ ‖μ‖ < 1
    · obtain ⟨h0, h1⟩ := h01
      obtain ⟨A, hc⟩ := ha μ h1
      obtain ⟨β, Hβ, hβ⟩ := rot hRM A hc.mult h0
      obtain ⟨g, g0, hg⟩ :=
        closed_charts hRM hC hJ A Hβ (sg_cont h1) (sg_maps h0 h1) (sg_maps' h0 h1) hβ
      refine ⟨g, fun _ _ => ⟨fun q q0 q1 hq => ?_, hg⟩⟩
      have h2 := b0_mem q0 q1
      have h3 : ((b0 q : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg h2.1.le]; linarith
      rw [g0 h3]; exact crit_pos A.pos Hβ hβ A.crit q0 q1 hq
    · exact ⟨fun _ => id, fun h0 h1 => absurd ⟨h0, h1⟩ h01⟩
  choose B hB using key2
  refine
    ⟨a, B,
      ⟨fun μ₀ hμ₀ => ?_, fun μ h1 => (ha μ h1).2, fun μ h0 h1 i hi =>
        ((hB μ h0 h1).2 i hi).1, fun μ h0 h1 i hi => ?_, fun μ h0 h1 i hi =>
        ((hB μ h0 h1).2 i hi).2.2.1, ?_, fun μ h0 h1 i hi => ((hB μ h0 h1).2 i hi).2.2.2,
        fun μ q q0 q1 hq => ?_, fun μ h0 h1 i hi j hj hij => ?_⟩⟩
  · -- `a` is holomorphic
    have h1 := mem_ball_zero_iff.1 hμ₀
    obtain ⟨A, hc⟩ := ha μ₀ h1
    have hd : HasDerivAt (f (ψ μ₀))^[n] μ₀ (a μ₀) := by
      have := ((iter_diff (ψ μ₀) n) (a μ₀)).hasDerivAt; rwa [hc.mult] at this
    obtain ⟨γ, γa, γ0, γf, -⟩ :=
      exists_cont A.fix hd (fun h => by rw [h, norm_one] at h1; exact lt_irrefl _ h1)
    have hψ := h.analytic (show ‖μ₀‖ < 1 + κ by linarith)
    have hγψ : AnalyticAt ℂ (fun μ => γ (ψ μ)) μ₀ := AnalyticAt.comp (g := γ) (f := ψ) γa hψ
    have h2 : Tendsto (fun μ => (ψ μ, γ (ψ μ))) (𝓝 μ₀) (𝓝 (ψ μ₀, a μ₀)) := by
      have := hψ.continuousAt.tendsto.prodMk_nhds hγψ.continuousAt.tendsto; rwa [γ0] at this
    have h3 : a =ᶠ[𝓝 μ₀] fun μ => γ (ψ μ) :=
      by
      filter_upwards [h2.eventually (att_stable hRM A), hψ.continuousAt.eventually γf,
        isOpen_ball.mem_nhds hμ₀] with μ h4 h5 h6
      exact (att_unique hRM (ha μ (mem_ball_zero_iff.1 h6)).1 h5 h4.1 h4.2).symm
    exact (hγψ.differentiableAt.congr_of_eventuallyEq h3).differentiableWithinAt
  · have A := (ha μ h1).1
    rw [((hB μ h0 h1).2 i hi).2.1, basin_eq, ← iter_cp A.intK' i, cp_eq A.crit,
      iter_cp (cp_sub A.crit) i]
  · have h1 : ‖(0 : ℂ)‖ < 1 := by simp
    obtain ⟨z, hz⟩ := h.att 0 h1
    obtain ⟨i, hi⟩ := IsCycle.exists_of_mem (hz.mult_eq_zero.1 rfl)
    have h2 := SatRoot.isCycle_shift hz i
    rw [hi] at h2
    have h3 := att_center h2
    exact (att_unique hRM (ha 0 h1).1 h3.fix h3.crit h3.intK').symm
  · have h1 := rs_mem q0 q1
    exact (hB μ (hq ▸ h1.1) (hq ▸ h1.2)).1 q q0 q1 hq
  · have A := (ha μ h1).1
    rw [((hB μ h0 h1).2 i hi).2.1, ((hB μ h0 h1).2 j hj).2.1];
    exact cycle_disj hRM A.pos A.per A.mult hi hj hij

end MLC.ChartsBase
