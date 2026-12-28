/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.QcCompA

/-!
# `Ident.RiemannMapping` from `CoverFacts.PlaneUnif` and the theorem of Schoenflies

`riemannMapping`. Let `P` be the universal covering of `U` by the disk. If `P` is not injective,
take the largest `r` such that `P` is injective on `|z| < r`. There are `u ≠ v` with `|u| = |v| =
r` and
`P u = P v` (`first_touch`), and `P` maps the radii to `u` and to `v` to a Jordan curve in `U`. It
bounds a disk (Schoenflies), which is in `U`, because `U` contains the filled hulls of its compact
subsets. The disk lifts to the covering, so the curve lifts to a closed curve, and `u = v`, a
contradiction (`cover_inj`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Unif
open MLC.CoverFacts MLC.Cusp MLC.ArmLoop

variable {U : Set ℂ} {P : ℂ → ℂ}

/--
two points with the same image, in the closure of a disk on which `P` is injective, are on its
boundary
-/
lemma on_circle (h : Univ U P) (hU : IsOpen U) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hi : InjOn P (ball 0 r)) {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hne : x ≠ y)
    (he : P x = P y) : ‖x‖ = r := by
  by_contra hc
  have hx' : x ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (lt_of_le_of_ne hx hc)
  obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne
  have h1 : IsOpen (P '' (A ∩ ball 0 r)) :=
    h.open_image hU (hA.inter isOpen_ball)
      (inter_subset_right.trans (ball_subset_ball hr1.le))
  have h2 : ContinuousAt P y :=
    (h.diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hy.trans_lt hr1)))).continuousAt
  have h3 :=
    inter_mem (mem_map.1 (h2 (h1.mem_nhds (he ▸ mem_image_of_mem P ⟨hxA, hx'⟩))))
      (hB.mem_nhds hyB)
  have h4 : y ∈ closure (ball (0 : ℂ) r) := by
    rw [closure_ball _ hr0.ne']
    exact mem_closedBall_zero_iff.2 hy
  obtain ⟨y', ⟨⟨x', ⟨hx1, hx2⟩, hx3⟩, hy1⟩, hy2⟩ := mem_closure_iff_nhds.1 h4 _ h3
  exact disjoint_left.1 hAB hx1 (hi hx2 hy2 hx3 ▸ hy1)

lemma first_touch (h : Univ U P) (hU : IsOpen U) (hni : ¬InjOn P (ball 0 1)) :
    ∃ (r : ℝ) (u v : ℂ),
      0 < r ∧ r < 1 ∧ ‖u‖ = r ∧ ‖v‖ = r ∧ u ≠ v ∧ P u = P v ∧ InjOn P (ball 0 r) :=
  by
  set A : Set ℝ := {ρ | ρ ≤ 1 ∧ InjOn P (ball 0 ρ)} with hA
  have hbdd : BddAbove A := ⟨1, fun ρ hρ => hρ.1⟩
  obtain ⟨ε, hε, hεA⟩ : ∃ ε > 0, ε ∈ A :=
    by
    obtain ⟨V, hV, h0, hi⟩ := h.inj_near (u := 0) (by simp)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV 0 h0
    exact
      ⟨min ε 1, lt_min hε one_pos, min_le_right _ _,
        hi.mono ((ball_subset_ball (min_le_left _ _)).trans hb)⟩
  set r := sSup A with hr
  have hr0 : 0 < r := hε.trans_le (le_csSup hbdd hεA)
  have hi : InjOn P (ball 0 r) := fun x hx y hy he =>
    by
    obtain ⟨ρ, hρ, hlt⟩ :=
      exists_lt_of_lt_csSup ⟨ε, hεA⟩
        (max_lt (mem_ball_zero_iff.1 hx) (mem_ball_zero_iff.1 hy))
    exact
      hρ.2 (mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt hlt))
        (mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt hlt)) he
  have hr1 : r < 1 :=
    lt_of_le_of_ne (csSup_le ⟨ε, hεA⟩ fun ρ hρ => hρ.1) fun he => hni (he ▸ hi)
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hni' : ¬InjOn P (closedBall 0 r) := fun hc =>
    by
    obtain ⟨t, ht, hit⟩ :=
      hc.exists_mem_nhdsSet (isCompact_closedBall _ _)
        (fun x hx =>
          (h.diff.differentiableAt (isOpen_ball.mem_nhds (hsub hx))).continuousAt)
        fun x hx =>
        by
        obtain ⟨V, hV, h0, hi⟩ := h.inj_near (mem_ball_zero_iff.1 (hsub hx))
        exact ⟨V, hV.mem_nhds h0, hi⟩
    obtain ⟨O, hO, hO1, hO2⟩ := mem_nhdsSet_iff_exists.1 ht
    obtain ⟨δ, hδ, h1⟩ :=
      (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hO hO1
    rw [thickening_closedBall hδ hr0.le] at h1
    have h2 : min (δ + r) 1 ∈ A :=
      ⟨min_le_right _ _,
        hit.mono ((ball_subset_ball (min_le_left _ _)).trans (h1.trans hO2))⟩
    exact absurd (le_csSup hbdd h2) (not_le.2 (lt_min (by linarith) hr1))
  unfold InjOn at hni'
  push Not at hni'
  obtain ⟨u, hu, v, hv, he, hne⟩ := hni'
  rw [mem_closedBall_zero_iff] at hu hv
  exact
    ⟨r, u, v, hr0, hr1, on_circle h hU hr0 hr1 hi hu hv hne he,
      on_circle h hU hr0 hr1 hi hv hu hne.symm he.symm, hne, he, hi⟩

/-- from `u` to `0` to `v` -/
noncomputable def vee (u v : ℂ) (t : ℝ) : ℂ :=
  ((max (1 - 2 * t) 0 : ℝ) : ℂ) * u + ((max (2 * t - 1) 0 : ℝ) : ℂ) * v

lemma vee_cont (u v : ℂ) : Continuous (vee u v) := by unfold vee; fun_prop
lemma vee_l (u v : ℂ) {t : ℝ} (ht : t ≤ 1 / 2) : vee u v t = ((1 - 2 * t : ℝ) : ℂ) * u := by
  rw [vee, max_eq_left (by linarith), max_eq_right (by linarith)]; simp
lemma vee_r (u v : ℂ) {t : ℝ} (ht : 1 / 2 ≤ t) : vee u v t = ((2 * t - 1 : ℝ) : ℂ) * v := by
  rw [vee, max_eq_right (by linarith), max_eq_left (by linarith)]; simp

lemma vee_norm {u v : ℂ} {r : ℝ} (hu : ‖u‖ = r) (hv : ‖v‖ = r) (t : ℝ) :
    ‖vee u v t‖ = |1 - 2 * t| * r :=
  by
  rcases le_total t (1 / 2) with h | h
  · rw [vee_l u v h, norm_mul, norm_real, hu, Real.norm_eq_abs]
  · rw [vee_r u v h, norm_mul, norm_real, hv, Real.norm_eq_abs, abs_sub_comm]

lemma vee_inj {u v : ℂ} {r : ℝ} (hr : 0 < r) (hu : ‖u‖ = r) (hv : ‖v‖ = r) (hne : u ≠ v) :
    Injective (vee u v) :=
  by
  have key : ∀ s t : ℝ, s ≤ 1 / 2 → 1 / 2 ≤ t → vee u v s = vee u v t → s = t :=
    fun s t hs ht h => by
    have h1 := congrArg norm h
    rw [vee_norm hu hv, vee_norm hu hv] at h1
    have h2 := mul_right_cancel₀ hr.ne' h1
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at h2
    have h3 : 2 * t - 1 = 1 - 2 * s := by linarith
    rw [vee_l u v hs, vee_r u v ht, h3] at h
    by_contra hst
    have h4 : ((1 - 2 * s : ℝ) : ℂ) ≠ 0 := fun h5 =>
      by
      have h6 : 1 - 2 * s = 0 := by exact_mod_cast h5
      exact hst (by linarith)
    exact hne (mul_left_cancel₀ h4 h)
  intro s t h
  rcases le_total s (1 / 2) with hs | hs <;> rcases le_total t (1 / 2) with ht | ht
  · have h1 := congrArg norm h
    rw [vee_norm hu hv, vee_norm hu hv] at h1
    have h2 := mul_right_cancel₀ hr.ne' h1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h2; linarith
  · exact key s t hs ht h
  · exact (key t s ht hs h.symm).symm
  · have h1 := congrArg norm h
    rw [vee_norm hu hv, vee_norm hu hv] at h1
    have h2 := mul_right_cancel₀ hr.ne' h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h2; linarith

/-- the hull hypothesis of `Ident.RiemannMapping` -/
def Hull (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ x ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ x) → x ∈ U

/-- the component of an inner point of the image of the unit circle is bounded -/
lemma comp_bdd (σ : ℂ ≃ₜ ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    Bornology.IsBounded (connectedComponentIn (σ '' sphere 0 1)ᶜ (σ x)) :=
  by
  have h1 : σ x ∈ (σ '' sphere 0 1)ᶜ := by
    rw [mem_compl_iff, σ.injective.mem_set_image, mem_sphere_zero_iff_norm]; exact hx.ne
  rcases
    QcCompo.dich isPreconnected_connectedComponentIn (f := σ.symm)
      σ.symm.continuous.continuousOn
      (fun y hy h2 =>
        (connectedComponentIn_subset _ _ hy : y ∈ (σ '' sphere 0 1)ᶜ)
          ⟨_, mem_sphere_zero_iff_norm.2 h2, σ.apply_symm_apply y⟩) with
    h | h
  · refine
      ((isCompact_closedBall (0 : ℂ) 1).image σ.continuous).isBounded.subset fun y hy =>
        ⟨_, mem_closedBall_zero_iff.2 (h y hy).le, σ.apply_symm_apply y⟩
  · have := h _ (mem_connectedComponentIn h1)
    rw [σ.symm_apply_apply] at this; linarith

/--
the universal covering of a domain that contains the hulls of its compact subsets is injective
-/
theorem cover_inj (hS : Annul.Schoenflies) (h : Univ U P) (hU : IsOpen U) (hh : Hull U) :
    InjOn P (ball 0 1) := by
  by_contra hni
  obtain ⟨r, u, v, hr0, hr1, hu, hv, hne, he, hi⟩ := first_touch h hU hni
  set γ := vee u v with hγ
  have hγc : Continuous γ := vee_cont u v
  have hγr : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ r := fun t ht =>
    by
    rw [hγ, vee_norm hu hv]
    have : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    nlinarith
  have hγr' : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < r := fun t ht =>
    by
    rw [hγ, vee_norm hu hv]
    have : |1 - 2 * t| < 1 := abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    nlinarith
  have hγb : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht =>
    mem_ball_zero_iff.2 ((hγr t ht).trans_lt hr1)
  have g0 : γ 0 = u := by rw [hγ, vee_l u v (by norm_num)]; simp
  have g1 : γ 1 = v := by rw [hγ, vee_r u v (by norm_num)]; norm_num
  have hγi : Injective γ := vee_inj hr0 hu hv hne
  have hJc : ContinuousOn (fun t => P (γ t)) (Icc 0 1) :=
    h.diff.continuousOn.comp hγc.continuousOn hγb
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hJi : InjOn (fun t => P (γ t)) (Ico 0 1) :=
    by
    have key : ∀ t ∈ Ioo (0 : ℝ) 1, P (γ 0) ≠ P (γ t) := fun t ht h1 =>
      (hγr' t ht).ne
        (on_circle h hU hr0 hr1 hi (hγr t ⟨ht.1.le, ht.2.le⟩) (hγr 0 h00)
          (fun h2 => ht.1.ne' (hγi h2)) h1.symm)
    intro s hs t ht h1
    rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
    · rfl
    · exact absurd h1 (key t ⟨ht0, ht.2⟩)
    · exact absurd h1.symm (key s ⟨hs0, hs.2⟩)
    · exact
        hγi
          (hi (mem_ball_zero_iff.2 (hγr' s ⟨hs0, hs.2⟩))
            (mem_ball_zero_iff.2 (hγr' t ⟨ht0, ht.2⟩)) h1)
  obtain ⟨σ, hσ⟩ := hS (fun t => P (γ t)) hJc (by rw [g0, g1, he]) hJi
  have hJU : σ '' sphere 0 1 ⊆ U := by rw [hσ]; rintro _ ⟨t, ht, rfl⟩; exact h.maps (hγb t ht)
  have hσU : MapsTo σ (closedBall 0 1) U := fun x hx =>
    by
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h1 | h1
    · refine hh _ hJU ((isCompact_sphere _ _).image σ.continuous) _ ?_ (comp_bdd σ h1)
      rw [σ.injective.mem_set_image, mem_sphere_zero_iff_norm]; exact h1.ne
    · exact hJU ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩
  have hJs : ∀ t ∈ Icc (0 : ℝ) 1, σ.symm (P (γ t)) ∈ closedBall (0 : ℂ) 1 := fun t ht =>
    by
    obtain ⟨x, hx, hxe⟩ : P (γ t) ∈ σ '' sphere 0 1 := by rw [hσ]; exact ⟨t, ht, rfl⟩
    rw [← hxe, σ.symm_apply_apply]; exact sphere_subset_closedBall hx
  obtain ⟨G, k1, -, k3, k4⟩ :=
    h.lift_convex hU (convex_closedBall (0 : ℂ) 1) σ.continuous.continuousOn hσU (hJs 0 h00)
      (a := γ 0) (mem_ball_zero_iff.1 (hγb 0 h00)) (σ.apply_symm_apply _).symm
  have h2 :=
    lift_eq (S := Icc (0 : ℝ) 1) isPreconnected_Icc (q := P) (f := γ) (g := fun t =>
      G (σ.symm (P (γ t)))) hγc.continuousOn
      (k1.comp (σ.symm.continuous.comp_continuousOn hJc) hJs)
      (fun t ht => h.inj_near (mem_ball_zero_iff.1 (hγb t ht)))
      (fun t ht => by rw [k3 _ (hJs t ht), σ.apply_symm_apply]) h00 k4.symm 1 h11
  have h3 : P (γ 1) = P (γ 0) := by rw [g0, g1, he]
  beta_reduce  at h2
  rw [h3, k4] at h2
  exact one_ne_zero (hγi h2)

/-- **The Riemann mapping theorem** in the form `Ident.RiemannMapping` -/
theorem riemannMapping (hPU : PlaneUnif) (hS : Annul.Schoenflies) :
    Ident.RiemannMapping := fun U hU hUc hne hh a ha =>
  by
  have hn : Uᶜ.Nontrivial :=
    by
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hne
    by_contra hc
    rw [not_nontrivial_iff] at hc
    have h1 : ∀ y, y ≠ x → y ∈ U := fun y hy => by_contra fun h => hy (hc h hx)
    have h2 := comp_bdd (Homeomorph.addRight x) (x := 0) (by simp)
    have h3 : (Homeomorph.addRight x) 0 = x := by simp
    have h4 : x ∉ (Homeomorph.addRight x) '' sphere 0 1 :=
      by
      rintro ⟨y, hy, hyx⟩
      have h5 : y + x = x := hyx
      have h6 : y = 0 := by simpa using h5
      rw [h6] at hy; simp at hy
    rw [h3] at h2
    exact
      hx
        (hh _ (fun y hy => h1 y (by rintro rfl; exact h4 hy))
          ((isCompact_sphere _ _).image (Homeomorph.continuous _)) x h4 h2)
  obtain ⟨P₀, hP₀⟩ := hPU U hU ⟨⟨a, ha⟩, hUc⟩ hn
  obtain ⟨b, hb, hba⟩ := hP₀.surj hU hUc a ha
  have hb1 := mem_ball_zero_iff.1 hb
  have hP := univ_mob hP₀ hb1
  set P : ℂ → ℂ := fun z => P₀ (mob b z) with hPdef
  have hi := cover_inj hS hP hU hh
  have h1 :
    ∀ x ∈ U,
      invFunOn P (ball 0 1) x ∈ ball (0 : ℂ) 1 ∧ P (invFunOn P (ball 0 1) x) = x :=
    fun x hx => by
    have := hP.surj hU hUc x hx
    exact ⟨invFunOn_mem this, invFunOn_eq this⟩
  refine
    ⟨P, invFunOn P (ball 0 1), hP.diff, hP.maps, fun x hx => ?_, fun x hx =>
      (h1 x hx).1, fun z hz => hi.leftInvOn_invFunOn hz, fun x hx => (h1 x hx).2, by
      rw [hPdef]; beta_reduce; rw [mob_zero, hba]⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨s, s1, s2, s3, -⟩ :=
    hP.disk_section hr hb (mem_ball_zero_iff.1 (h1 x hx).1)
      (by rw [(h1 x hx).2]; exact mem_ball_self hr)
  refine
    DifferentiableAt.differentiableWithinAt
      ((s1.differentiableAt (ball_mem_nhds x hr)).congr_of_eventuallyEq ?_)
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact hi (h1 y (hb hy)).1 (s2 hy) ((h1 y (hb hy)).2.trans (s3 y hy).symm)

end MLC.Unif
