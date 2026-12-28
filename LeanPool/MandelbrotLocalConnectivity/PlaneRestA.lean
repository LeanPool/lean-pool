/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ContainB
public import LeanPool.MandelbrotLocalConnectivity.CoverH
public import LeanPool.MandelbrotLocalConnectivity.OuterB
public import LeanPool.MandelbrotLocalConnectivity.PrimModel
public import LeanPool.MandelbrotLocalConnectivity.Pseudo
public import LeanPool.MandelbrotLocalConnectivity.CoverFacts

/-! ## 1. Riemann maps of bounded domains with connected complement -/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.PlaneRest
open MLC.Annul MLC.CoverFacts
open MLC.ArmLoop (wind wind_eq wind_const)
open MLC.Delay (RiemannMap)

lemma exists_rm' (hRM : Ident.RiemannMapping) {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (hUb : Bornology.IsBounded U) (hUf : IsPreconnected Uᶜ) {a : ℂ}
    (ha : a ∈ U) : ∃ φ, RiemannMap φ U a :=
  by
  have hne : U ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hUb)
  obtain ⟨ψ, χ, h1, h2, -, h4, h5, h6, h7⟩ :=
    hRM U hUo hUc hne
      (fun K hK _ x hx hb => by
        by_contra hxU
        have h :=
          hUf.subset_connectedComponentIn (show x ∈ Uᶜ from hxU) (compl_subset_compl.2 hK)
        exact
          NormedSpace.unbounded_univ ℝ ℂ
            (by rw [← union_compl_self U]; exact hUb.union (hb.subset h)))
      a ha
  exact
    ⟨ψ, h1, fun a ha b hb h => by rw [← h5 a ha, h, h5 b hb],
      Subset.antisymm (image_subset_iff.2 h2) fun z hz => ⟨χ z, h4 hz, h6 z hz⟩, h7⟩

/-- **`Pseudo.DiskChart`** from the Riemann mapping theorem -/
theorem diskChart (hRM : Ident.RiemannMapping) : Pseudo.DiskChart :=
  by
  intro V hV hb x hx
  obtain ⟨φ, H⟩ := exists_rm' hRM hV.1 hV.2.1.isPreconnected hb hV.2.2 hx
  obtain ⟨χ, R⟩ := H.inv
  let e : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := φ, invFun := χ, source := ball 0 1, target := V
      map_source' := fun z hz => H.image ▸ mem_image_of_mem φ hz
      map_target' := R.maps
      left_inv' := R.left
      right_inv' := R.right
      open_source := isOpen_ball
      open_target := hV.1
      continuousOn_toFun := H.diff.continuousOn
      continuousOn_invFun := R.diff.continuousOn }
  have hu :
    (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).target = e.source :=
    rfl
  refine ⟨OpenPartialHomeomorph.univUnitBall.trans' e hu, rfl, rfl, ?_⟩
  change φ (OpenPartialHomeomorph.univUnitBall (0 : ℂ)) = x
  rw [OpenPartialHomeomorph.univUnitBall_apply_zero, H.zero]

lemma cont_inv {K : Set ℂ} (hK : IsCompact K) {G : ℂ → ℂ} (hG : ContinuousOn G K)
    (hi : InjOn G K) : ContinuousOn (invFunOn G K) (G '' K) :=
  by
  refine
    continuousOn_iff_isClosed.2 fun C hC =>
      ⟨G '' (K ∩ C),
        ((hK.inter_right hC).image_of_continuousOn (hG.mono inter_subset_left)).isClosed,
        ?_⟩
  ext w; constructor
  · rintro ⟨h, t, ht, rfl⟩
    have h : invFunOn G K (G t) ∈ C := h
    rw [hi.leftInvOn_invFunOn ht] at h; exact ⟨⟨t, ⟨ht, h⟩, rfl⟩, t, ht, rfl⟩
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    exact ⟨by change invFunOn G K (G t) ∈ C; rw [hi.leftInvOn_invFunOn ht.1]; exact ht.2, h⟩

/--
**A Riemann map of a Jordan domain extends to a homeomorphism of the closed disk onto the closure**
-/
lemma exists_ext' (hRM : Ident.RiemannMapping) (hC : Caratheodory) {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUb : Bornology.IsBounded U)
    (hUf : IsPreconnected Uᶜ) (hJ : JordanBdry U) {a : ℂ} (ha : a ∈ U) :
    ∃ g : ℂ → ℂ,
      ContinuousOn g (closedBall 0 1) ∧
        InjOn g (closedBall 0 1) ∧
          DifferentiableOn ℂ g (ball 0 1) ∧
            g 0 = a ∧
              g '' ball 0 1 = U ∧
                g '' sphere 0 1 = frontier U ∧ g '' closedBall 0 1 = closure U :=
  by
  obtain ⟨φ, H⟩ := exists_rm' hRM hUo hUc hUb hUf ha
  obtain ⟨g, g1, g2, g3⟩ := hC φ U a H hUb hJ
  have h1 : g '' ball 0 1 = U := by rw [g3.image_eq, H.image]
  have h2 : g '' closedBall 0 1 = closure U :=
    by
    refine
      Subset.antisymm ?_
        (closure_minimal (by rw [← h1]; exact image_mono ball_subset_closedBall)
          ((isCompact_closedBall _ _).image_of_continuousOn g1).isClosed)
    rw [← closure_ball (0 : ℂ) one_ne_zero, ← h1]
    exact ContinuousOn.image_closure (by rwa [closure_ball _ one_ne_zero])
  refine
    ⟨g, g1, g2, H.diff.congr g3, by rw [g3 (mem_ball_self one_pos), H.zero], h1, ?_, h2⟩
  rw [hUo.frontier_eq, ← h2, ← h1, ← g2.image_sdiff_subset ball_subset_closedBall,
    closedBall_sdiff_ball]

/-! ## 2. Simple closed curves -/

/-- the sides of a simple closed curve in the coordinate of the Schoenflies theorem -/
lemma sides (hS : Schoenflies) {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1)
    (hi : InjOn J (Ico 0 1)) :
    ∃ g : ℂ ≃ₜ ℂ,
      g '' sphere 0 1 = J '' Icc 0 1 ∧
        (∀ q : ℂ, ‖q‖ ≠ 1 → ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ g q) ∧
          (∀ q : ℂ, 1 < ‖q‖ → wind J (g q) = 0) ∧
            (∀ q : ℂ, ‖q‖ < 1 → wind J (g q) = wind J (g 0)) ∧ wind J (g 0) ≠ 0 :=
  by
  obtain ⟨g, hg⟩ := hS J hJ h01 hi
  have hoff : ∀ q : ℂ, ‖q‖ ≠ 1 → ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ g q := fun q hq t ht he =>
    by
    obtain ⟨y, hy, hy'⟩ : J t ∈ g '' sphere 0 1 := hg ▸ mem_image_of_mem J ht
    rw [he] at hy'
    rw [g.injective hy', mem_sphere_zero_iff_norm] at hy; exact hq hy
  set u : ℝ → ℂ := fun t => g.symm (J t) with hu
  have huc : ContinuousOn u (Icc 0 1) := g.symm.continuous.comp_continuousOn hJ
  have hun : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1 := fun t ht =>
    by
    obtain ⟨y, hy, hy'⟩ : J t ∈ g '' sphere 0 1 := hg ▸ mem_image_of_mem J ht
    rw [hu]; simp only [← hy', g.symm_apply_apply]; exact mem_sphere_zero_iff_norm.1 hy
  have hw0 : wind u 0 ≠ 0 :=
    ContainB.wind_circle_ne huc (fun s hs t ht h => hi hs ht (g.symm.injective h)) hun
  have hw :=
    Contain.wind_homeo g (J := u) huc (z := 0)
      (fun t ht h => by have := hun t ht; rw [h, norm_zero] at this; exact zero_ne_one this)
      hw0
  have he : (fun t => g (u t)) = J := funext fun t => g.apply_symm_apply _
  rw [he] at hw
  have hside := Contain.side_eq hJ h01 g hg (hoff 0 (by simp)) hw
  refine ⟨g, hg, hoff, fun q hq => ?_, fun q hq => ?_, hw⟩
  · by_contra h
    obtain ⟨y, hy, hy'⟩ : g q ∈ g '' closedBall 0 1 := hside ▸ Or.inr h
    rw [g.injective hy', mem_closedBall_zero_iff] at hy; linarith
  · refine
      wind_const hJ h01
        (((convex_ball (0 : ℂ) 1).isPreconnected).image g g.continuous.continuousOn) ?_
        (mem_image_of_mem g (by simpa using hq))
        (mem_image_of_mem g (mem_ball_self one_pos))
    rintro _ ⟨q', hq', rfl⟩ t ht
    exact hoff q' (ne_of_lt (by simpa using hq')) t ht

lemma out_conn : IsPreconnected {q : ℂ | 1 ≤ ‖q‖} :=
  by
  have : closure {q : ℂ | 1 < ‖q‖} = {q : ℂ | 1 ≤ ‖q‖} :=
    by
    refine
      Subset.antisymm
        (closure_minimal (fun q (hq : 1 < ‖q‖) => (le_of_lt hq : 1 ≤ ‖q‖))
          (isClosed_le continuous_const continuous_norm))
        fun q hq => ?_
    have hq : 1 ≤ ‖q‖ := hq
    have h4 : Tendsto (fun s : ℝ => (s : ℂ) * q) (𝓝[>] 1) (𝓝 q) :=
      by
      have : Tendsto (fun s : ℝ => (s : ℂ) * q) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * q)) :=
        (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * q).tendsto 1
      rw [ofReal_one, one_mul] at this; exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : 1 < s := hs
    change 1 < ‖(s : ℂ) * q‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; nlinarith
  rw [← this]; exact Contain.isPreconnected_out.closure

/--
**`OuterB.JordanRiemann`** from the Riemann mapping theorem, Carathéodory's theorem and the
Schoenflies theorem
-/
theorem jordanRiemann (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hS : Schoenflies) :
    OuterB.JordanRiemann := by
  intro J hJ h01 hi z₀ hz hw
  obtain ⟨g, hg, hoff, h1, h2, h3⟩ := sides hS hJ h01 hi
  have hb : ∀ z : ℂ, (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z) → wind J z ≠ 0 → z ∈ g '' ball 0 1 :=
    fun z hz hw => by
    refine ⟨g.symm z, ?_, g.apply_symm_apply z⟩
    rw [mem_ball_zero_iff]; by_contra! hc
    rcases hc.eq_or_lt with h | h
    · obtain ⟨t, ht, he⟩ : z ∈ J '' Icc 0 1 :=
        hg ▸ ⟨g.symm z, by simpa using h.symm, g.apply_symm_apply z⟩
      exact hz t ht he
    · have := h1 _ h; rw [g.apply_symm_apply] at this; exact hw this
  have hfr : frontier (g '' ball 0 1) = J '' Icc 0 1 := by
    rw [← g.image_frontier, frontier_ball _ one_ne_zero, hg]
  have hcpl : (g '' ball 0 1)ᶜ = g '' {q : ℂ | 1 ≤ ‖q‖} := by
    rw [← image_compl_eq g.bijective]; congr 1; ext q; simp
  obtain ⟨G, g1, g2, g3, g4, g5, g6, -⟩ :=
    exists_ext' hRM hC (g.isOpenMap _ isOpen_ball)
      ((convex_ball (0 : ℂ) 1).isPreconnected.image g g.continuous.continuousOn)
      (((isCompact_closedBall (0 : ℂ) 1).image g.continuous).isBounded.subset
        (image_mono ball_subset_closedBall))
      (by rw [hcpl]; exact out_conn.image g g.continuous.continuousOn)
      ⟨fun u => g u, g.continuous.comp continuous_subtype_val,
        g.injective.comp Subtype.val_injective, by rw [hfr, ← hg]; ext w; simp [mem_range]⟩
      (hb z₀ hz hw)
  refine ⟨G, g1, g2, g3, g4, ?_, by rw [g6, hfr]⟩
  rw [g5]
  refine Subset.antisymm ?_ fun z hz => hb z hz.1 hz.2
  rintro _ ⟨q, hq, rfl⟩
  have hq : ‖q‖ < 1 := mem_ball_zero_iff.1 hq
  exact ⟨hoff q hq.ne, by rw [h2 q hq]; exact h3⟩

/-- a simple closed curve in the unit circle winds once about `0` -/
lemma wind_circle {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) (h01 : u 0 = u 1)
    (hi : InjOn u (Ico 0 1)) (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = 1) :
    wind u 0 = 1 ∨ wind u 0 = -1 :=
  by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, u t ≠ 0 := fun t ht h0 => by
    have := hn t ht; rw [h0, norm_zero] at this; exact zero_ne_one this
  obtain ⟨n, hN⟩ := OuterB.wind_int hu h01 hoff
  have hne := ContainB.wind_circle_ne hu hi hn
  obtain ⟨L, h1, h2⟩ := ArmLoop.exists_log_path hu (q := 0) hoff
  have h3 := wind_eq h1 h2
  simp only [sub_zero] at h2
  have hre : ∀ t ∈ Icc (0 : ℝ) 1, (L t).re = 0 := fun t ht => by
    have := hn t ht
    rwa [← h2 t ht, Complex.norm_exp, Real.exp_eq_one_iff] at this
  have hp := Real.pi_pos
  have h4 : (L 1).im - (L 0).im = 2 * π * n := by
    have := congrArg Complex.im h3
    rw [hN] at this
    simpa using this
  have hn0 : n ≠ 0 := fun h =>
    hne
      (by rw [hN, h, Int.cast_zero])
        -- a value one turn after the start is not taken before the end
  have key :
    ∀ e : ℝ,
      (e = 1 ∨ e = -1) →
        (L 0).im + 2 * π * e ∈ uIcc (L 0).im (L 1).im → (L 0).im + 2 * π * e = (L 1).im :=
    fun e he hm =>
    by
    obtain ⟨t, ht, e1⟩ :=
      intermediate_value_uIcc (f := fun t => (L t).im)
        (by rw [uIcc_of_le zero_le_one]; exact continuous_im.comp_continuousOn h1) hm
    rw [uIcc_of_le zero_le_one] at ht
    beta_reduce  at e1
    have h5 : L t = L 0 + 2 * π * e * I :=
      Complex.ext (by simp [hre t ht, hre 0 h00]) (by simp [e1])
    have h6 : u t = u 0 := by
      rw [← h2 t ht, ← h2 0 h00, h5, exp_add]
      rcases he with rfl | rfl
      · rw [ofReal_one, mul_one, exp_two_pi_mul_I, mul_one]
      · rw [show (2 * π * ((-1 : ℝ) : ℂ) * I : ℂ) = -(2 * π * I) by push_cast; ring,
          exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
    rcases ht.2.lt_or_eq with h7 | h7
    · have := hi ⟨ht.1, h7⟩ ⟨le_rfl, one_pos⟩ h6
      rw [this] at e1
      rcases he with rfl | rfl <;> · exfalso; linarith
    · rw [← e1, h7]
  rcases lt_or_gt_of_ne hn0 with h | h
  · right
    have h' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    have h5 := key (-1) (Or.inr rfl) (by rw [mem_uIcc]; right; constructor <;> nlinarith)
    have h6 : (n : ℝ) = -1 :=
      by
      have : 2 * π * ((n : ℝ) + 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity); linarith
    rw [hN]; exact_mod_cast h6
  · left
    have h' : (1 : ℝ) ≤ n := by exact_mod_cast h
    have h5 := key 1 (Or.inl rfl) (by rw [mem_uIcc]; left; constructor <;> nlinarith)
    have h6 : (n : ℝ) = 1 :=
      by
      have : 2 * π * ((n : ℝ) - 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity); linarith
    rw [hN]; exact_mod_cast h6

/-- **`ArmLoop.JordanIndex`**, the Jordan curve theorem with winding numbers -/
theorem jordanIndex (hRM : Ident.RiemannMapping) (hC : Caratheodory) (hS : Schoenflies) :
    ArmLoop.JordanIndex := by
  intro J hJ h01 hi
  obtain ⟨g, hg, hoff, h1, h2, h3⟩ := sides hS hJ h01 hi
  obtain ⟨G, g1, g2, g3, g4, -, g6⟩ :=
    jordanRiemann hRM hC hS J hJ h01 hi (g 0) (hoff 0 (by simp)) h3
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hsub : (sphere (0 : ℂ) 1) ⊆ closedBall 0 1 := sphere_subset_closedBall
  set v : ℝ → ℂ := fun t => invFunOn G (closedBall 0 1) (J t) with hv
  have hJm : MapsTo J (Icc 0 1) (G '' closedBall 0 1) :=
    fun t ht => image_mono hsub (g6 ▸ mem_image_of_mem J ht)
  have hvc : ContinuousOn v (Icc 0 1) := (cont_inv (isCompact_closedBall _ _) g1 g2).comp hJ hJm
  have hGv : ∀ t ∈ Icc (0 : ℝ) 1, G (v t) = J t := fun t ht => invFunOn_eq (hJm ht)
  have hvn : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ = 1 := fun t ht => by
    obtain ⟨y, hy, he⟩ : J t ∈ G '' sphere 0 1 := g6 ▸ mem_image_of_mem J ht
    have : v t = y := by simp only [hv]; rw [← he]; exact g2.leftInvOn_invFunOn (hsub hy)
    rw [this]; simpa using hy
  have hv_inj : InjOn v (Ico 0 1) := fun s hs t ht h => hi hs ht (by
    rw [← hGv s (Ico_subset_Icc_self hs), ← hGv t (Ico_subset_Icc_self ht)]
    exact congrArg G h)
  have hvw := wind_circle hvc (by simp only [hv]; rw [h01]) hv_inj hvn
  -- `G u - G 0 = u k(u)`
  have hkc : ContinuousOn (dslope G 0) (closedBall 0 1) := fun u hu => by
    rcases eq_or_ne u 0 with rfl | h
    · have hG0 := g3.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      exact (continuousAt_dslope_same.2 hG0).continuousWithinAt
    · exact ((continuousWithinAt_dslope_of_ne h).2 (g1 u hu))
  have hk0 : ∀ u ∈ closedBall (0 : ℂ) 1, dslope G 0 u ≠ 0 := fun u hu h => by
    rcases eq_or_ne u 0 with rfl | hne
    · rw [dslope_same] at h
      exact Koebe.deriv_ne_zero_of_injOn isOpen_ball g3 (g2.mono ball_subset_closedBall)
        (mem_ball_self one_pos) h
    · rw [dslope_of_ne _ hne, slope_def_field, div_eq_zero_iff] at h
      rcases h with h | h
      · exact hne (g2 hu h00 (sub_eq_zero.1 h))
      · exact hne (by simpa using h)
  have hku : ∀ u, G u - G 0 = u * dslope G 0 u := fun u => by
    have := sub_smul_dslope G 0 u
    rw [sub_zero, smul_eq_mul] at this
    exact this.symm
  obtain ⟨M, m1, m2⟩ : ∃ M : ℂ → ℂ, ContinuousOn M (closedBall 0 1) ∧
      ∀ u ∈ closedBall (0 : ℂ) 1, exp (M u) = dslope G 0 u := by
    obtain ⟨F, f1, f2, -⟩ := ex_lift (convex_closedBall (0 : ℂ) 1) hkc hk0 h00 (ex_lo (hk0 0 h00))
    exact ⟨fun u => -(2 * π * I) * F u, continuousOn_const.mul f1, f2⟩
  obtain ⟨L, l1, l2⟩ := ArmLoop.exists_log_path hvc (q := 0) fun t ht h0 => by
    have := hvn t ht
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hvm : MapsTo v (Icc 0 1) (closedBall 0 1) := fun t ht => by
    rw [mem_closedBall_zero_iff, hvn t ht]
  have e1 := wind_eq l1 l2
  have e2 := wind_eq (J := J) (q := g 0) (L := fun t => L t + M (v t))
    (l1.add (m1.comp hvc hvm)) fun t ht => by
      rw [exp_add, l2 t ht, m2 _ (hvm ht), sub_zero, ← hku, hGv t ht, g4]
  have hv01 : v 1 = v 0 := by simp only [hv]; rw [h01]
  beta_reduce at e2
  rw [hv01] at e2
  have hw : wind J (g 0) = wind v 0 := mul_left_cancel₀ two_pi_I_ne_zero (by rw [← e1, ← e2]; ring)
  refine ⟨wind J (g 0), by rw [hw]; exact hvw, fun q hq => ?_⟩
  rcases lt_trichotomy ‖g.symm q‖ 1 with h | h | h
  · right; have := h2 _ h; rwa [g.apply_symm_apply] at this
  · obtain ⟨t, ht, he⟩ : q ∈ J '' Icc 0 1 := hg ▸ ⟨g.symm q, by simpa using h, g.apply_symm_apply q⟩
    exact absurd he (hq t ht)
  · left; have := h1 _ h; rwa [g.apply_symm_apply] at this

/-! ## 3. Two arcs with common ends in a full compact set -/

/-- a parametrization of the union of two arcs with common ends as a simple closed curve -/
lemma two_arcs {x z : ℂ} {A B : Set ℂ} (hxz : x ≠ z) (hA : Prim.Arc x z A)
    (hB : Prim.Arc x z B) (hAB : A ∩ B = { x, z }) :
    ∃ J : ℝ → ℂ,
      ContinuousOn J (Icc 0 1) ∧ J 0 = J 1 ∧ InjOn J (Ico 0 1) ∧ J '' Icc 0 1 = A ∪ B :=
  by
  -- arcs parametrized by `[0, 1]`
  have par :
    ∀ {x z : ℂ} {A : Set ℂ},
      x ≠ z →
        Prim.Arc x z A →
          ∃ γ : ℝ → ℂ,
            ContinuousOn γ (Icc 0 1) ∧
              InjOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = z ∧ γ '' Icc 0 1 = A :=
    by
    rintro x z A hxz ⟨γ, a, b, hab, h1, h2, h3, h4, h5⟩
    have hab' : a < b := lt_of_le_of_ne hab fun h => hxz (by rw [← h3, ← h4, h])
    have hd : 0 < b - a := by linarith
    have hm : MapsTo (fun t : ℝ => a + t * (b - a)) (Icc 0 1) (Icc a b) := fun t ht =>
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    refine
      ⟨fun t => γ (a + t * (b - a)), h1.comp (by fun_prop) hm, fun s hs t ht h => ?_, by
        simp [h3], by simp [h4], ?_⟩
    · have := h2 (hm hs) (hm ht) h
      exact mul_right_cancel₀ hd.ne' (add_left_cancel this)
    · rw [← h5]; ext w; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, hm ht, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact
          ⟨(s - a) / (b - a),
            ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_le_one hd).2 (by linarith [hs.2])⟩,
            by beta_reduce; rw [div_mul_cancel₀ _ hd.ne']; congr 1; ring⟩
  obtain ⟨α, a1, a2, a3, a4, a5⟩ := par hxz hA
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := par hxz.symm hB.symm
  have m1 : ∀ t : ℝ, t ∈ Icc (0 : ℝ) (1 / 2) → 2 * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m2 : ∀ t : ℝ, t ∈ Icc (1 / 2 : ℝ) 1 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set J : ℝ → ℂ := fun t => if t ≤ 1 / 2 then α (2 * t) else β (2 * t - 1) with hJ
  have j1 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), J t = α (2 * t) := fun t ht => ite_eq_left ht.2
  have j2 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, J t = β (2 * t - 1) := fun t ht =>
    by
    rcases ht.1.eq_or_lt with h | h
    · rw [j1 t ⟨by linarith [ht.1], h.symm.le⟩, ← h]; norm_num [a4, b3]
    · exact ite_eq_right (not_le.2 h)
  have hU : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have cross :
    ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      ∀ t ∈ Icc (1 / 2 : ℝ) 1, J s = J t → s = t ∨ (s = 0 ∧ t = 1) :=
    fun s hs t ht h => by
    rw [j1 s hs, j2 t ht] at h
    have h1 : α (2 * s) ∈ A ∩ B :=
      ⟨a5 ▸ mem_image_of_mem α (m1 s hs), h ▸ b5 ▸ mem_image_of_mem β (m2 t ht)⟩
    rw [hAB] at h1
    rcases h1 with h1 | h1
    · right
      have e1 := a2 (m1 s hs) (left_mem_Icc.2 zero_le_one) (h1.trans a3.symm)
      have e2 :=
        b2 (m2 t ht) (right_mem_Icc.2 zero_le_one) ((h.symm.trans h1).trans b4.symm)
      constructor <;> linarith
    · left
      have h1 : α (2 * s) = z := h1
      have e1 := a2 (m1 s hs) (right_mem_Icc.2 zero_le_one) (h1.trans a4.symm)
      have e2 := b2 (m2 t ht) (left_mem_Icc.2 zero_le_one) ((h.symm.trans h1).trans b3.symm)
      linarith
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (a1.comp (by fun_prop) m1).congr j1
    · exact (b1.comp (by fun_prop) m2).congr j2
  · rw [j1 0 (by norm_num), j2 1 (by norm_num)]; norm_num [a3, b4]
  · intro s hs t ht h
    rcases le_total s (1 / 2) with k | k <;> rcases le_total t (1 / 2) with k' | k'
    · rw [j1 s ⟨hs.1, k⟩, j1 t ⟨ht.1, k'⟩] at h;
      linarith [a2 (m1 s ⟨hs.1, k⟩) (m1 t ⟨ht.1, k'⟩) h]
    · rcases cross s ⟨hs.1, k⟩ t ⟨k', ht.2.le⟩ h with e | e
      · exact e
      · exact absurd e.2 ht.2.ne
    · rcases cross t ⟨ht.1, k'⟩ s ⟨k, hs.2.le⟩ h.symm with e | e
      · exact e.symm
      · exact absurd e.2 hs.2.ne
    · rw [j2 s ⟨k, hs.2.le⟩, j2 t ⟨k', ht.2.le⟩] at h;
      linarith [b2 (m2 s ⟨k, hs.2.le⟩) (m2 t ⟨k', ht.2.le⟩) h]
  · rw [hU, image_union]; congr 1
    · rw [← a5]; ext w; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, m1 t ht, (j1 t ht).symm⟩
      · rintro ⟨s, hs, rfl⟩
        have : s / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨_, this, by rw [j1 _ this]; congr 1; ring⟩
    · rw [← b5]; ext w; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, m2 t ht, (j2 t ht).symm⟩
      · rintro ⟨s, hs, rfl⟩
        have : (s + 1) / 2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨_, this, by rw [j2 _ this]; congr 1; ring⟩

/-- **`Prim.JordanFact`** from the Schoenflies theorem -/
theorem jordanFact (hS : Schoenflies) : Prim.JordanFact :=
  by
  intro K hK hKf x z A B hxz hA hB hAB hABK
  obtain ⟨J, h1, h2, h3, h4⟩ := two_arcs hxz hA hB hAB
  obtain ⟨g, hg⟩ := hS J h1 h2 h3
  rw [h4] at hg
  have hb : g '' ball 0 1 ⊆ K := by
    by_contra hc
    obtain ⟨_, ⟨q, hq, rfl⟩, hqK⟩ := not_subset.1 hc
    have hcl : g ⁻¹' Kᶜ ⊆ ball 0 1 :=
      by
      have hpc : IsPreconnected (g ⁻¹' Kᶜ) := by
        rw [show g ⁻¹' Kᶜ = g.symm '' Kᶜ from (g.symm.image_eq_preimage_symm _).symm];
        exact hKf.image _ g.symm.continuous.continuousOn
      have hs : ∀ w ∈ g ⁻¹' Kᶜ, ‖w‖ ≠ 1 := fun w hw h =>
        hw (hABK (hg ▸ mem_image_of_mem g (mem_sphere_zero_iff_norm.2 h)))
      refine hpc.subset_of_closure_inter_subset isOpen_ball ⟨q, hqK, hq⟩ fun w hw => ?_
      have := closure_ball_subset_closedBall hw.1
      rw [mem_closedBall_zero_iff] at this
      exact mem_ball_zero_iff.2 (lt_of_le_of_ne this (hs w hw.2))
    have hbd : Bornology.IsBounded Kᶜ :=
      by
      refine
        ((isCompact_closedBall (0 : ℂ) 1).image g.continuous).isBounded.subset fun w hw =>
          ⟨g.symm w, ball_subset_closedBall (hcl ?_), g.apply_symm_apply w⟩
      rw [mem_preimage, g.apply_symm_apply]; exact hw
    exact
      NormedSpace.unbounded_univ ℝ ℂ
        (by rw [← union_compl_self K]; exact hK.isBounded.union hbd)
  have hbi : g '' ball 0 1 ⊆ interior K := interior_maximal hb (g.isOpenMap _ isOpen_ball)
  have h0 : g 0 ∈ g '' ball 0 1 := mem_image_of_mem g (mem_ball_self one_pos)
  refine ⟨_, ⟨g 0, hbi h0, rfl⟩, ?_⟩
  rw [← hg]
  refine
    Subset.trans ?_
      (closure_mono
        (((convex_ball (0 : ℂ) 1).isPreconnected.image g
              g.continuous.continuousOn).subset_connectedComponentIn
          h0 hbi))
  rw [← g.image_closure, closure_ball _ one_ne_zero];
  exact image_mono sphere_subset_closedBall

end MLC.PlaneRest
