/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SiblingRayC
public import LeanPool.MandelbrotLocalConnectivity.SiblingRayD

/-!
# The sector of the critical value without the arm of `D₁` is simply connected

The field `simply` of `SibRays.Plane` at an actual center, from the Riemann mapping theorem
`Ident.RiemannMapping` (ACCEPTED, used before). Connectedness is dynamical: a component of `Sec ∖
Γ` that contains no
external ray lies in the interior of `K_c` and its frontier lies in `Γ`; then it contains a
boundary point of `D₁`, or its frontier is one point.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SibRay
open MLC.ArmLoop (Dyn Rays ex norm_ex ex_zero)
open MLC.ArmLoop.Rays (exp_ray_norm exp_ray_zero)

/-- a domain whose complement is a union of connected unbounded sets is simply connected -/
lemma simply_of (hRM : Ident.RiemannMapping) {U : Set ℂ} (hO : IsOpen U)
    (hP : IsPreconnected U) {a x₀ : ℂ} (ha : a ∈ U) (hx₀ : x₀ ∉ U)
    (hu :
      ∀ x ∉ U, ∃ S : Set ℂ, x ∈ S ∧ IsPreconnected S ∧ S ⊆ Uᶜ ∧ ¬Bornology.IsBounded S) :
    IsSimplyConnected U :=
  by
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, -⟩ :=
    hRM U hO hP (fun h => hx₀ (h ▸ mem_univ _))
      (fun K hK _ x hx hb => by
        by_contra hxU
        obtain ⟨S, s1, s2, s3, s4⟩ := hu x hxU
        exact
          s4
            (hb.subset
              (s2.subset_connectedComponentIn s1 (s3.trans (compl_subset_compl.2 hK)))))
      a ha
  have e1 : IsSimplyConnected (ball (0 : ℂ) 1) :=
    by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) 1))
  have e2 : ball (0 : ℂ) 1 ≃ₜ U :=
    { toFun := fun z => ⟨ψ z, h2 z.property⟩
      invFun := fun z => ⟨χ z, h4 z.property⟩
      left_inv := fun z => Subtype.ext (h5 z z.property)
      right_inv := fun z => Subtype.ext (h6 z z.property)
      continuous_toFun := (h1.continuousOn.domRestrict).subtype_mk _
      continuous_invFun := (h3.continuousOn.domRestrict).subtype_mk _ }
  exact (e2.toHomotopyEquiv.simplyConnectedSpace_iff).1 e1

variable {C p : ℝ} (G : Rays C p)

lemma ray_conn (a : ℝ) : IsPreconnected (G.Ray a) :=
  by
  have h1 : G.Ray a = (fun s : ℝ => G.ψ (exp (s + 2 * π * a * I))) '' Ici 0 :=
    by
    ext z; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
  rw [h1]
  exact
    isPreconnected_Ici.image _
      (G.ψ_cont.comp (by fun_prop) fun s hs => by
        rw [mem_ofPred_eq, exp_ray_norm]
        exact Real.one_le_exp hs)

variable (Cen : SibRays.Center G.c G.n G.ψ (fun i => G.β i)) {a b : ℝ} (hc : G.Cons 1 a b)
  (hw : G.w 1 ∈ G.Sec a b)
include Cen

lemma ray_unbdd (a : ℝ) : ¬Bornology.IsBounded (G.Ray a) := fun h =>
  by
  have h1 : Tendsto (fun s : ℝ => G.ψ (exp (s + 2 * π * a * I))) atTop (Bornology.cobounded ℂ) :=
      Cen.φ_infty.comp (by
    rw [← tendsto_norm_atTop_iff_cobounded]; simp only [exp_ray_norm];
        exact Real.tendsto_exp_atTop)
  obtain ⟨s, h2, h3⟩ :=
    ((h1.eventually (Bornology.isBounded_def.1 h)).and (eventually_ge_atTop 0)).exists
  exact h2 ⟨s, h3, rfl⟩

lemma ext_K {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    G.ψ (exp (s + 2 * π * θ * I)) ∉ SibRays.K G.c :=
  by
  have : G.ψ (exp (s + 2 * π * θ * I)) ∈ (SibRays.K G.c)ᶜ := by
    rw [← Cen.φ_image];
    exact
      ⟨_, by rw [mem_ofPred_eq, exp_ray_norm]; exact Real.one_lt_exp_iff.2 hs,
        rfl⟩
  exact this

omit Cen in
lemma β_K {i : ℤ} {z : ℂ} (hz : ‖z‖ ≤ 1) : G.β i z ∈ SibRays.K G.c := by
  rw [K_eq]; exact ArmWire.Gr_β G.toDyn (dyn_Gr G.toDyn) i hz

omit Cen in
include hc hw in
lemma ball_sec {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : G.β 1 z ∈ G.Sec a b :=
  by
  have h1 : IsPreconnected (segment ℝ (0 : ℂ) z) := (convex_segment _ _).isPreconnected
  refine
    part_mem G (i := 1) hc h1
      ((convex_closedBall (0 : ℂ) 1).segment_subset (by simp)
        (mem_closedBall_zero_iff.2 hz))
      (fun u hu h => ?_) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (by rw [G.β_zero]; exact hw)
  have hu1 :=
    G.β_inj 1
      ((convex_closedBall (0 : ℂ) 1).segment_subset (by simp) (mem_closedBall_zero_iff.2 hz)
        hu)
      (by simp) h
  obtain ⟨t, s, ht, hs, hts, he⟩ := hu
  rw [hu1, smul_zero, zero_add, Complex.real_smul] at he
  have h2 := congrArg norm he
  rw [norm_mul, norm_real, Real.norm_of_nonneg hs, norm_one] at h2
  have h3 : s = 1 := by nlinarith [norm_nonneg z]
  rw [h3, ofReal_one, one_mul] at he
  exact hz1 he

include hc hw in
/-- the sector without the arm is connected -/
theorem slit_conn (hsec : ∀ θ s : ℝ, 0 ≤ s → G.ψ (exp (s + 2 * π * θ * I)) ∈ G.Sec a b → ∃ θ' ∈
    Ioo a b, ex θ' = ex θ) : IsPreconnected (G.Sec a b \ SibRays.Gam (G.β 1)) := by
  set U := G.Sec a b \ SibRays.Gam (G.β 1) with hU
  have hGc : IsCompact (SibRays.Gam (G.β 1)) := isCompact_Icc.image_of_continuousOn ((G.β_cont
      1).comp continuous_ofReal.continuousOn fun r hr => by
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hr.1]; exact hr.2)
  have hSo : IsOpen (G.Sec a b) := ((OuterB.Ray_closed G a).union (OuterB.Ray_closed G
      b)).isOpen_compl.connectedComponentIn
  have hUo : IsOpen U := hSo.sdiff hGc.isClosed
  have hreal : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → ‖(r : ℂ)‖ ≤ 1 :=
      fun hr => by rw [norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
  have hGK : SibRays.Gam (G.β 1) ⊆ SibRays.K G.c := by rintro _ ⟨r, hr, rfl⟩; exact β_K G (hreal hr)
  have hKc : IsClosed (SibRays.K G.c) := by
    rw [K_eq]
    exact isClosed_eq (Delay.Gr_continuous G.c) continuous_const
  have hKb : ∀ z ∈ SibRays.K G.c, ‖z‖ ≤ 1 + ‖G.c‖ :=
    fun z hz => by rw [K_eq] at hz; exact Centers.norm_le_of_Gr' hz
  -- the rays between
  set E : Set ℂ := (fun x : ℝ × ℝ => G.ψ (exp (x.1 + 2 * π * x.2 * I))) '' (Ioi 0 ×ˢ Ioo a b)
      with hE
  have hEc : IsPreconnected E := ((convex_Ioi _).prod (convex_Ioo _ _)).isPreconnected.image _
    (G.ψ_cont.comp (by fun_prop) fun x hx => by
      rw [mem_ofPred_eq, exp_ray_norm]
      exact Real.one_le_exp (le_of_lt hx.1))
  have hEU : E ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨pt_mem G hc hx.2 (le_of_lt hx.1), fun h => ext_K G Cen hx.1 x.2 (hGK h)⟩
  have hEK : ∀ z ∈ G.Sec a b, z ∉ SibRays.K G.c → z ∈ E := fun z hz hzK => by
    obtain ⟨w, hw1, rfl⟩ : z ∈ G.ψ '' {w | 1 < ‖w‖} := by rw [Cen.φ_image]; exact hzK
    obtain ⟨t, ht⟩ := SibRays.polar w
    have hw0 : 0 < ‖w‖ := one_pos.trans hw1
    have e1 : ∀ t : ℝ, exp ((Real.log ‖w‖ : ℝ) + 2 * π * t * I) = (‖w‖ : ℝ) * ex t :=
        fun t => by rw [ArmLoop.exp_ray, Real.exp_log hw0]
    have e2 : w = exp ((Real.log ‖w‖ : ℝ) + 2 * π * t * I) := by rw [e1]; exact ht.trans (by
        rw [SibRays.e, ex]; congr 2; ring)
    obtain ⟨θ', h1, h2⟩ := hsec t _ (Real.log_pos hw1).le ((congrArg (fun u => G.ψ u ∈ G.Sec a b)
        e2).mp hz)
    exact ⟨(Real.log ‖w‖, θ'), ⟨Real.log_pos hw1, h1⟩, congrArg G.ψ ((e1 θ').trans ((congrArg (fun
        u => ((‖w‖ : ℝ) : ℂ) * u) h2).trans ((e1 t).symm.trans e2.symm)))⟩
  have hα : G.β 1 1 ∉ G.Sec a b := fun h => connectedComponentIn_subset _ _ h (Or.inl ⟨0, le_rfl,
      by rw [exp_ray_zero, hc.land_a]⟩)
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [hc.lt], by linarith [hc.lt]⟩
  have he : G.ψ (exp ((1 : ℝ) + 2 * π * ((a + b) / 2 : ℝ) * I)) ∈ E := ⟨(1, (a + b) / 2),
      ⟨mem_Ioi.2 one_pos, hmid⟩, rfl⟩
  suffices h : ∀ z ∈ U, G.ψ (exp ((1 : ℝ) + 2 * π * ((a + b) / 2 : ℝ) * I)) ∈ connectedComponentIn
      U z by
    have h1 : U ⊆ connectedComponentIn U (G.ψ (exp ((1 : ℝ) + 2 * π * ((a + b) / 2 : ℝ) * I))) :=
        fun z hz => by
      rw [← connectedComponentIn_eq (h z hz)]; exact mem_connectedComponentIn hz
    rw [h1.antisymm (connectedComponentIn_subset _ _)]; exact isPreconnected_connectedComponentIn
  intro z hz
  by_contra hcon
  set V := connectedComponentIn U z with hV
  have hVo : IsOpen V := hUo.connectedComponentIn
  have hVU : V ⊆ U := connectedComponentIn_subset _ _
  have hzV : z ∈ V := mem_connectedComponentIn hz
  have hVE : ∀ y ∈ V, y ∉ E := fun y hy hyE => hcon (by
    rw [hV, connectedComponentIn_eq hy]; exact hEc.subset_connectedComponentIn hyE hEU he)
  have hVK : V ⊆ SibRays.K G.c := fun y hy => by
    by_contra h; exact hVE y hy (hEK y (hVU hy).1 h)
  -- the frontier of `V` is in `Γ`
  have hfr : ∀ y ∈ closure V, y ∉ V → y ∈ SibRays.Gam (G.β 1) := fun y hy hyV => by
    by_contra hyG
    have hyS : y ∉ G.Sec a b := fun h => hyV (SibRays.closure_comp hy ⟨h, hyG⟩)
    have hycut : y ∈ G.Ray a ∪ G.Ray b := by
      by_contra h; exact hyS (SibRays.closure_comp (closure_mono (hVU.trans sdiff_subset) hy) h)
    have hyK : y ∈ SibRays.K G.c := closure_minimal hVK hKc hy
    have key : ∀ x : ℝ, G.ψ (ex x) = G.β 1 1 → y ∉ G.Ray x := fun x hx => by
      rintro ⟨s, hs, rfl⟩
      rcases hs.eq_or_lt with h | h
      · rw [← h, exp_ray_zero, hx] at hyG; exact hyG ⟨1, by simp, by simp⟩
      · exact ext_K G Cen h x hyK
    exact hycut.elim (key a hc.land_a) (key b hc.land_b)
  by_cases hD : ∃ y ∈ V, y ∈ G.β 1 '' ball 0 1
  · obtain ⟨_, hy, u, hu, rfl⟩ := hD
    rw [mem_ball_zero_iff] at hu
    set Q : Set ℂ := slitPlane ∩ closedBall 0 1 with hQ
    have hQc : IsPreconnected Q := ((starConvex_one_slitPlane.inter ((convex_closedBall (0 : ℂ)
        1).starConvex (by simp))).isPathConnected ⟨one_mem_slitPlane, by
        simp⟩).isConnected.isPreconnected
    have hQn : ∀ q ∈ Q, ∀ r : ℝ, r ∈ Icc (0 : ℝ) 1 → -q ≠ r := fun q hq r hr h => by
      have h1 : q = ((-r : ℝ) : ℂ) := by push_cast; linear_combination -h
      have h2 := hq.1
      rw [h1, Complex.ofReal_mem_slitPlane] at h2
      linarith [hr.1]
    have hsub : (fun q => G.β 1 (-q)) '' Q ⊆ U := by
      rintro _ ⟨q, hq, rfl⟩
      have hq1 : ‖-q‖ ≤ 1 := by rw [norm_neg]; exact mem_closedBall_zero_iff.1 hq.2
      refine ⟨ball_sec G hc hw hq1 fun h => hQn q hq 1 (by simp) (by rw [h]; simp), ?_⟩
      rintro ⟨r, hr, h⟩
      exact hQn q hq r hr (G.β_inj 1 (mem_closedBall_zero_iff.2 hq1) (mem_closedBall_zero_iff.2
          (hreal hr)) h.symm)
    have hcu : IsPreconnected ((fun q => G.β 1 (-q)) '' Q) := hQc.image _ ((G.β_cont 1).comp (by
        fun_prop) fun q hq => by
      rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.1 hq.2)
    have hu2 : -u ∈ Q := by
      refine ⟨?_, by rw [mem_closedBall_zero_iff, norm_neg]; exact hu.le⟩
      by_contra h
      rw [mem_slitPlane_iff, not_or, neg_re, neg_im, not_lt, not_not, neg_eq_zero] at h
      have h1 : u = ((u.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h.2])
      have h2 := Complex.re_le_norm u
      exact (hVU hy).2 ⟨u.re, ⟨by linarith [h.1], by linarith⟩, by simp only []; rw [← h1]⟩
    have h1 := hcu.subset_connectedComponentIn (x := G.β 1 u) ⟨-u, hu2, by simp only [neg_neg]⟩ hsub
    rw [← connectedComponentIn_eq hy] at h1
    have h2 : G.β 1 (-1) ∈ V := h1 ⟨1, ⟨one_mem_slitPlane, by simp⟩, rfl⟩
    have h3 := (ArmWire.β_frontier G.toDyn (dyn_Gr G.toDyn) 1 (b₀ := -1) (by simp)).2
    rw [← K_eq] at h3
    exact h3 (interior_maximal hVK hVo h2)
  · push Not at hD
    have hDo : IsOpen (G.β 1 '' ball 0 1) := by
      have h1 := β_img G.toDyn 1
      rw [Nat.cast_one] at h1
      rw [h1]; exact isOpen_interior.connectedComponentIn
    have h1 : closure V ∩ {G.β 1 1}ᶜ ⊆ V := by
      rintro y ⟨hy, hy1⟩
      by_contra hyV
      obtain ⟨r, hr, rfl⟩ := hfr y hy hyV
      have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h => hy1 (by rw [h]; simp)
      obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hy _ hDo ⟨r, by rw
          [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1]; exact hr1, rfl⟩
      exact hD x hx2 hx1
    have h2 : ({G.β 1 1}ᶜ : Set ℂ) ⊆ V := (isConnected_compl_singleton_of_one_lt_rank (by simp)
        _).isPreconnected.subset_of_closure_inter_subset hVo
      ⟨z, fun h => hα (by rw [← mem_singleton_iff.1 h]; exact (hVU hzV).1), hzV⟩ h1
    set x : ℝ := ‖G.β 1 1‖ + ‖G.c‖ + 2 with hx
    have hxn : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 : (x : ℂ) ∈ V := h2 fun h => by
      have := congrArg norm (mem_singleton_iff.1 h); rw [hxn] at this; linarith [norm_nonneg G.c]
    have h4 := hKb _ (hVK h3)
    rw [hxn] at h4; linarith [norm_nonneg (G.β 1 1)]

include hc hw in
/-- **the sector without the arm is simply connected** -/
theorem slit_simply (hRM : Ident.RiemannMapping)
    (hsec :
      ∀ θ s : ℝ,
        0 ≤ s → G.ψ (exp (s + 2 * π * θ * I)) ∈ G.Sec a b → ∃ θ' ∈ Ioo a b, ex θ' = ex θ) :
    IsSimplyConnected (G.Sec a b \ SibRays.Gam (G.β 1)) :=
  by
  have hGc : IsCompact (SibRays.Gam (G.β 1)) :=
    isCompact_Icc.image_of_continuousOn
      ((G.β_cont 1).comp continuous_ofReal.continuousOn fun r hr => by
        rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hr.1]; exact hr.2)
  have hGp : IsPreconnected (SibRays.Gam (G.β 1)) :=
    isPreconnected_Icc.image _
      ((G.β_cont 1).comp continuous_ofReal.continuousOn fun r hr => by
        rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hr.1]; exact hr.2)
  have hSo : IsOpen (G.Sec a b) :=
    ((OuterB.Ray_closed G a).union
        (OuterB.Ray_closed G b)).isOpen_compl.connectedComponentIn
  have hαa : G.β 1 1 ∈ G.Ray a := ⟨0, le_rfl, by rw [exp_ray_zero, hc.land_a]⟩
  have hαb : G.β 1 1 ∈ G.Ray b := ⟨0, le_rfl, by rw [exp_ray_zero, hc.land_b]⟩
  have hαG : G.β 1 1 ∈ SibRays.Gam (G.β 1) := ⟨1, by simp, by simp⟩
  have hcutS : G.Ray a ∪ G.Ray b ⊆ (G.Sec a b)ᶜ := fun z hz h =>
    connectedComponentIn_subset _ _ h hz
  have hcutP : IsPreconnected (G.Ray a ∪ G.Ray b) :=
    (ray_conn G a).union _ hαa hαb (ray_conn G b)
  have hcutc : IsClosed (G.Ray a ∪ G.Ray b) :=
    (OuterB.Ray_closed G a).union (OuterB.Ray_closed G b)
  have hub : ¬Bornology.IsBounded (G.Ray a) := ray_unbdd G Cen a
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [hc.lt], by linarith [hc.lt]⟩
  have hq :
    G.ψ (exp ((1 : ℝ) + 2 * π * ((a + b) / 2 : ℝ) * I)) ∈ G.Sec a b \ SibRays.Gam (G.β 1) :=
    ⟨pt_mem G hc hmid zero_le_one, by
      rintro ⟨r, hr, h⟩
      refine ext_K G Cen one_pos ((a + b) / 2) ?_
      rw [← h]; exact β_K G (by rw [norm_real, Real.norm_of_nonneg hr.1]; exact hr.2)⟩
  refine
    simply_of hRM (hSo.sdiff hGc.isClosed) (slit_conn G Cen hc hw hsec) hq (x₀ := G.β 1 1)
      (fun h => h.2 hαG) fun x hx => ?_
  by_cases h1 : x ∈ SibRays.Gam (G.β 1) ∪ (G.Ray a ∪ G.Ray b)
  · exact
      ⟨_, h1, hGp.union _ hαG (Or.inl hαa) hcutP, fun z hz h =>
        hz.elim h.2 fun h2 => hcutS h2 h.1, fun h =>
        hub (h.subset fun z hz => Or.inr (Or.inl hz))⟩
  · rw [mem_union, not_or] at h1
    have hxS : x ∉ G.Sec a b := fun h => hx ⟨h, h1.1⟩
    set W := connectedComponentIn (G.Ray a ∪ G.Ray b)ᶜ x with hW
    have hWo : IsOpen W := hcutc.isOpen_compl.connectedComponentIn
    have hxW : x ∈ W := mem_connectedComponentIn h1.2
    have hWS : ∀ y ∈ W, y ∉ G.Sec a b := fun y hy h => hxS (by
      rw [ArmLoop.Rays.Sec, connectedComponentIn_eq h, ← connectedComponentIn_eq hy];
          exact hxW)
          -- the closure of `W` meets the rays
    obtain ⟨y, hy1, hy2⟩ : ∃ y ∈ closure W, y ∈ G.Ray a ∪ G.Ray b :=
      by
      by_contra hcon
      push Not at hcon
      have h2 : IsClosed W :=
        isClosed_of_closure_subset fun y hy => SibRays.closure_comp hy (hcon y hy)
      have h3 : W = univ := (IsClopen.eq_univ ⟨h2, hWo⟩ ⟨x, hxW⟩)
      exact hWS _ (h3 ▸ mem_univ _) hq.1
    have h2 : IsPreconnected (insert y W) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hy1 subset_closure)
    refine
      ⟨insert y W ∪ (G.Ray a ∪ G.Ray b), Or.inl (mem_insert_of_mem _ hxW),
        h2.union y (mem_insert _ _) hy2 hcutP, ?_, fun h =>
        hub (h.subset fun z hz => Or.inr (Or.inl hz))⟩
    rintro z ((rfl | hz) | hz) h
    · exact hcutS hy2 h.1
    · exact hWS z hz h.1
    · exact hcutS hz h.1

end MLC.SibRay
