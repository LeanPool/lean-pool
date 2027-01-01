/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulD

/-! chunk E: `LoopBound` for the loop length -/

public section

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace MLC.Annul
open MLC.Harnack MLC.ArmLoop MLC.Cusp

variable {K E : Set ℂ} {φ Θ : ℂ → ℂ}

lemma ext_conn (r : ℝ) : IsPreconnected {w : ℂ | Real.exp r < ‖w‖} :=
  by
  have h1 : {w : ℂ | Real.exp r < ‖w‖} = exp '' {z : ℂ | r < z.re} :=
    by
    ext w; constructor
    · intro hw
      have h0 : 0 < ‖w‖ := (Real.exp_pos r).trans hw
      exact
        ⟨log w, by rw [mem_ofPred_eq, log_re]; exact (Real.lt_log_iff_exp_lt h0).2 hw,
          exp_log (norm_pos_iff.1 h0)⟩
    · rintro ⟨z, hz, rfl⟩; rw [mem_ofPred_eq, Complex.norm_exp]; exact Real.exp_lt_exp.2 hz
  rw [h1]
  exact (convex_halfSpace_re_gt r).isPreconnected.image _ continuous_exp.continuousOn

lemma core_wind_out (X : Ext K φ Θ) {r : ℝ} (hr : 0 < r) {e : ℂ} (he : e ∉ K)
    (h : Real.exp r < ‖Θ e‖) : wind (core φ r) e = 0 :=
  by
  have hr1 : 1 < Real.exp r := Real.one_lt_exp_iff.2 hr
  obtain ⟨B', hB'⟩ :=
    (isCompact_Icc.image_of_continuousOn
          (core_cont X hr).continuousOn).isBounded.exists_norm_le
      (E := ℂ) (s := core φ r '' Icc 0 1)
  have h1 : ∀ᶠ u in Bornology.cobounded ℂ, Real.exp r < ‖Θ u‖ :=
    (tendsto_norm_cobounded_atTop.comp X.Θ_inf).eventually (eventually_gt_atTop _)
  obtain ⟨p, hp1, hp2, hp3⟩ :=
    (h1.and
        ((tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop B')).and
          ((tendsto_norm_cobounded_atTop.comp X.φ_inf).eventually
            (eventually_gt_atTop B')))).exists
  have hbig : ∃ w : ℂ, Real.exp r < ‖w‖ ∧ B' < ‖φ w‖ :=
    by
    obtain ⟨w, h2, h3⟩ :=
      (((tendsto_norm_cobounded_atTop (E := ℂ)).eventually
              (eventually_gt_atTop (Real.exp r))).and
          ((tendsto_norm_cobounded_atTop.comp X.φ_inf).eventually
            (eventually_gt_atTop B'))).exists
    exact ⟨w, h2, h3⟩
  obtain ⟨w, hw, hwB⟩ := hbig
  rw [←
    wind_far (core_cont X hr).continuousOn (core_closed r) (q := φ w) fun t ht =>
      (hB' _ (mem_image_of_mem _ ht)).trans_lt hwB]
  have hsub : {w : ℂ | Real.exp r < ‖w‖} ⊆ {w | 1 < ‖w‖} := fun w hw => hr1.trans hw
  refine
    wind_const (core_cont X hr).continuousOn (core_closed r)
      ((ext_conn r).image φ (X.φ_diff.continuousOn.mono hsub)) ?_ ⟨Θ e, h, X.φ_Θ e he⟩
      (mem_image_of_mem _ hw)
  rintro _ ⟨v, hv, rfl⟩ t - h2
  have hv : Real.exp r < ‖v‖ := hv
  have := X.inj' (by rw [norm_core_exp]; exact hr1) (hr1.trans hv) h2
  rw [← this, norm_core_exp] at hv; exact lt_irrefl _ hv

lemma core_encl (X : Ext K φ Θ) {ρ r : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hKE : Disjoint K E)
    (hE : ∀ ζ ∈ vstrip ρ, φ (exp ζ) ∉ E) : Encl K E (core φ r) :=
  by
  have hm : ∀ t : ℝ, (r + t * (2 * π * I) : ℂ) ∈ vstrip ρ := fun t =>
    by
    change (r + t * (2 * π * I) : ℂ).re ∈ Ioo 0 ρ
    simpa using ⟨hr, hrρ⟩
  refine
    ⟨(core_cont X hr).continuousOn, core_closed r, core_inj X hr, fun t _ h =>
      h.elim (core_notMem X hr t) (hE _ (hm t)), fun x hx => Or.inl (core_wind X hr hx),
      fun e he => ?_⟩
  have heK : e ∉ K := fun h => Set.disjoint_left.1 hKE h he
  refine core_wind_out X hr heK ?_
  by_contra! hc
  have h1 := X.Θ_norm e heK
  have h0 : Θ e ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
  refine hE (log (Θ e)) ?_ (by rw [exp_log h0, X.φ_Θ e heK]; exact he)
  change (log (Θ e)).re ∈ Ioo 0 ρ
  rw [log_re]
  exact ⟨Real.log_pos h1, ((Real.log_le_iff_le_exp (one_pos.trans h1)).2 hc).trans_lt hrρ⟩

lemma hasDerivAt_line (r t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (r + t * (2 * π * I) : ℂ))
      (exp (r + t * (2 * π * I)) * (2 * π * I)) t :=
  by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := ofRealCLM.hasDerivAt
  have h3 := (h1.mul_const (2 * π * I : ℂ)).const_add (r : ℂ)
  rw [one_mul] at h3
  exact HasDerivAt.comp t (Complex.hasDerivAt_exp _) h3

lemma core_deriv (X : Ext K φ Θ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (core φ r) d t :=
  by
  have hn : 1 < ‖exp (r + t * (2 * π * I))‖ := by rw [norm_core_exp]; exact Real.one_lt_exp_iff.2 hr
  obtain ⟨d, h1, h2⟩ := X.strict hn
  have h5 :=
    HasDerivAt.comp (h := fun t : ℝ => exp (r + t * (2 * π * I) : ℂ)) t h2.hasDerivAt
      (hasDerivAt_line r t)
  exact ⟨_, mul_ne_zero h1 (mul_ne_zero (exp_ne_zero _) two_pi_I_ne_zero), h5⟩

lemma core_contDiff (X : Ext K φ Θ) {r : ℝ} (hr : 0 < r) : ContDiff ℝ 1 (core φ r) :=
  by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hw : 1 < ‖exp (r + t * (2 * π * I))‖ := by rw [norm_core_exp]; exact Real.one_lt_exp_iff.2 hr
  have h1 : ContDiffAt ℂ 1 φ (exp (r + t * (2 * π * I))) :=
    (X.φ_diff.analyticAt (Ext.isOpen_ext.mem_nhds hw)).contDiffAt
  have h2 : ContDiff ℝ 1 (fun t : ℝ => exp (r + t * (2 * π * I) : ℂ)) :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
      (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const))
  exact (h1.restrict_scalars ℝ).comp t h2.contDiffAt

lemma core_pw (X : Ext K φ Θ) {r : ℝ} (hr : 0 < r) : PwSmooth (core φ r) :=
  by
  refine
    ⟨(core_cont X hr).continuousOn, ∅, fun a b _ hab _ _ =>
      ⟨(core_contDiff X hr).contDiffOn, fun t ht => ?_⟩⟩
  obtain ⟨d, h1, h2⟩ := core_deriv X hr t
  rw [h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]; exact h1

lemma core_len (X : Ext K φ Θ) {P : ℂ → ℂ} (hY : IsOpen (K ∪ E)ᶜ)
    (hYc : IsPreconnected (K ∪ E)ᶜ) (hP : Univ (K ∪ E)ᶜ P) {r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, core φ r t ∈ (K ∪ E)ᶜ) : len (K ∪ E)ᶜ (core φ r) ≠ ⊤ :=
  by
  have hc :
    ContinuousOn (fun t => lam (K ∪ E)ᶜ (core φ r t) * ‖deriv (core φ r) t‖) (Icc 0 1) :=
    by
    refine
      ContinuousOn.mul (fun t ht => ?_)
        (((core_contDiff X hr).continuous_deriv le_rfl).norm.continuousOn)
    obtain ⟨z, hz, hPz⟩ := hP.surj hY hYc _ (h t ht)
    have h1 := (hP.lam_cont hY hz).1
    rw [hPz] at h1
    exact
      (ContinuousAt.comp (g := lam (K ∪ E)ᶜ) h1
          (core_cont X hr).continuousAt).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  refine
    ne_top_of_le_ne_top (b := ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal B) (by simp)
      (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB _ (mem_image_of_mem _ ht)))

/-- `ℂ \ (K ∪ E)` is a domain. -/
lemma isConnected_Y (X : Ext K φ Θ) (hE : E.Finite) (hKE : Disjoint K E) :
    IsConnected (K ∪ E)ᶜ := by
  classical
  set S : Finset ℂ := insert 0 (hE.toFinset.image fun e => (Θ e)⁻¹) with hS
  have h := MLC.FinOrb.isConnected_ball_diff S one_pos
  have hin : ∀ z ∈ ball (0 : ℂ) 1 \ (S : Set ℂ), 1 < ‖z⁻¹‖ := fun z hz =>
    by
    have hz0 : z ≠ 0 := fun h => hz.2 (by rw [h, hS]; simp)
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).2 (mem_ball1.1 hz.1)
  have he : (fun z : ℂ => φ z⁻¹) '' (ball (0 : ℂ) 1 \ S) = (K ∪ E)ᶜ :=
    by
    ext u; constructor
    · rintro ⟨z, hz, rfl⟩ hu
      rcases hu with hu | hu
      · exact X.φ_notMem _ (hin z hz) hu
      · refine hz.2 ?_
        rw [hS, Finset.coe_insert, Finset.coe_image]
        exact Or.inr ⟨_, by simpa using hu, by simp only [X.Θ_φ _ (hin z hz), inv_inv]⟩
    · intro hu
      have huK : u ∉ K := fun h => hu (Or.inl h)
      have h1 := X.Θ_norm u huK
      refine
        ⟨(Θ u)⁻¹,
          ⟨mem_ball1.2 (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1), fun h2 => ?_⟩, by
          simp only [inv_inv, X.φ_Θ u huK]⟩
      rw [hS, Finset.coe_insert, Finset.coe_image] at h2
      rcases h2 with h2 | ⟨e, he, h2⟩
      · rw [inv_eq_zero] at h2; rw [h2, norm_zero] at h1; linarith
      · have he : e ∈ E := by simpa using he
        have heK : e ∉ K := fun h => Set.disjoint_left.1 hKE h he
        have h3 := inv_injective h2
        have : e = u := by rw [← X.φ_Θ e heK, h3, X.φ_Θ u huK]
        exact hu (Or.inr (this ▸ he))
  rw [← he]
  refine
    h.image _
      (X.φ_diff.continuousOn.comp
        (continuousOn_inv₀.mono fun z hz h0 => hz.2 (by rw [h0, hS]; simp)) fun z hz =>
        hin z hz)

/-- **The annulus of Definition 3.2.** For a full continuum `K` and a finite set `E` outside `K`,
every number above the loop length is realized by a strip around `K`. -/
theorem loopBound (hU : MLC.FinOrb.CuspUniformization) (hS : Schoenflies) (hJI : JordanIndex)
    (hR : ExtRiemann) (hKc : IsCompact K)
    (hKn : IsConnected K) (hKf : IsPreconnected Kᶜ) (hKt : K.Nontrivial) (X : Ext K φ Θ)
        (hE : E.Finite) (hKE : Disjoint K E) {V : Set ℂ} (hV : IsOpen V)
    (hKV : K ⊆ V) : MLC.Bound.LoopBound K E V Θ (loopLen K E) := by
  refine ⟨loopLen_nonneg K E, fun L' hL' => ?_⟩
  have hL0 : 0 < L' := (loopLen_nonneg K E).trans_lt hL'
  obtain ⟨x, hx⟩ := hKn.nonempty
  rcases E.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · -- the complement of `K` is itself an annulus
    have H : Eqv (Ioi 0) 1 (fun ζ => ζ) := ⟨one_pos, isOpen_Ioi, ordConnected_Ioi,
        continuousOn_id, fun ζ hζ => hζ.1, fun ζ _ N hN => by simpa using hN, fun ζ _ => rfl⟩
    have h1 : ∀ s : ℂ, 0 < s.re → 1 < ‖exp s‖ :=
      fun s hs => by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hs
    obtain ⟨-, h2⟩ := strip_of_collar (E := ∅) X hKc.isClosed (Or.inr (Or.inl rfl)) (q :=
        fun s => φ (exp s))
      (X.φ_diff.comp differentiable_exp.differentiableOn fun s hs => h1 s hs)
          (fun s hs => by rw [union_empty]; exact X.φ_notMem _ (h1 s hs))
      (fun s _ => by have := exp_add_int_I s 1; rw [Int.cast_one, one_mul] at this; simp only
          [this]) H fun ζ _ => rfl
    obtain ⟨g, hg⟩ := h2 (2 * π ^ 2 / L') (by positivity) Ioo_subset_Ioi_self V hV hKV
    exact ⟨_, g, hg⟩
  have hY : IsOpen (K ∪ E)ᶜ := (hKc.isClosed.union hE.isClosed).isOpen_compl
  have hYc := isConnected_Y X hE hKE
  have hxw : x ≠ w := fun h => Set.disjoint_left.1 hKE hx (h ▸ hw)
  obtain ⟨p, hp⟩ := hU _ w hY hYc (fun h => h (Or.inr hw)) (by
    have h1 : (K ∪ E \ {w})ᶜ ∈ 𝓝 w := (hKc.isClosed.union (hE.subset
        sdiff_subset).isClosed).isOpen_compl.mem_nhds (by
      rintro (h | h)
      · exact Set.disjoint_left.1 hKE h hw
      · exact h.2 rfl)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z h2 h3
    rintro (h | h)
    · exact h2 (Or.inl h)
    · exact h2 (Or.inr ⟨h, h3⟩)) ⟨x, hxw, fun h => h (Or.inl hx)⟩
  have hP := hp.toCov.univ UpperHalfPlane.I
  set P := MLC.FinOrb.disk p UpperHalfPlane.I
  -- a collar that avoids `E`
  obtain ⟨ρ, hρ, hfar⟩ := X.far hE.isClosed.isOpen_compl fun y hy h => Set.disjoint_left.1 hKE hy h
  have hEρ : ∀ ζ ∈ vstrip ρ, φ (exp ζ) ∉ E := fun ζ hζ => hfar _ (one_lt_exp_of hζ) (exp_lt_of hζ)
  obtain ⟨T, S, Φ, C⟩ := exists_core X hY hYc.isPreconnected hP hρ hEρ
  -- a short curve
  obtain ⟨γ, hγ, hγl⟩ : ∃ γ, Around K E γ ∧ len (K ∪ E)ᶜ γ < ENNReal.ofReal L' := by
    have hρ2 : 0 < ρ / 2 := by positivity
    have he := core_encl X hρ2 (by linarith) hKE hEρ
    have h1 : (⨅ γ ∈ {γ | Around K E γ}, len (K ∪ E)ᶜ γ) ≠ ⊤ := ne_top_of_le_ne_top (core_len X hY
        hYc.isPreconnected hP hρ2 he.avoid)
      (iInf₂_le (core φ (ρ / 2)) ⟨core_pw X hρ2, he.closed, he.avoid, _, he, FreeHtpy.refl he.cont
          he.avoid he.closed⟩)
    have h2 : (⨅ γ ∈ {γ | Around K E γ}, len (K ∪ E)ᶜ γ) < ENNReal.ofReal L' :=
        (ENNReal.lt_ofReal_iff_toReal_lt h1).2 hL'
    obtain ⟨γ, h3⟩ := iInf_lt_iff.1 h2
    obtain ⟨h4, h5⟩ := iInf_lt_iff.1 h3
    exact ⟨γ, h4, h5⟩
  obtain ⟨J, hJ, hγJ⟩ := hγ.htpy
  obtain ⟨r₀, hr₀, hcore⟩ := hJ.htpy_core hS hJI hR hKc hKn hKf hKt X
  set r := min ρ r₀ / 2 with hr
  have hm : 0 < min ρ r₀ := lt_min hρ hr₀
  have hr0 : 0 < r := by positivity
  have hrρ : r < ρ := by have := min_le_left ρ r₀; linarith
  have hrr : r < r₀ := by have := min_le_right ρ r₀; linarith
  have hmem : ∀ t : ℝ, (r + t * (2 * π * I) : ℂ) ∈ vstrip ρ := fun t => by
    change (r + t * (2 * π * I) : ℂ).re ∈ Ioo 0 ρ
    simpa using ⟨hr0, hrρ⟩
  -- the lift of the core curve
  have hcl : Continuous fun t : ℝ => (r + t * (2 * π * I) : ℂ) := continuous_const.add
      (continuous_ofReal.mul continuous_const)
  have hδc : Continuous fun t : ℝ => Φ (r + t * (2 * π * I)) := C.cont.comp_continuous hcl hmem
  have hδT : Φ (r + (1 : ℝ) * (2 * π * I)) = T (Φ (r + (0 : ℝ) * (2 * π * I))) := by
    rw [← C.eqv _ (hmem 0)]; congr 1; push_cast; ring
  -- a point that is moved by at most `L'`
  have move : ∀ {R : ℂ → ℂ}, DifferentiableOn ℂ R (ball 0 1) → MapsTo R (ball 0 1) (ball 0 1)
      → (∀ z ∈ ball (0 : ℂ) 1, P (R z) = P z) →
      ∀ {b δ : ℝ → ℂ}, FreeHtpy (K ∪ E)ᶜ J b → ContinuousOn δ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1,
          ‖δ t‖ < 1) → (∀ t ∈ Icc (0 : ℝ) 1, P (δ t) = b t) →
      δ 1 = R (δ 0) → ∃ y ∈ ball (0 : ℂ) 1, dd y (R y) ≤ L' := by
    intro R hR1 hR2 hR3 b δ hb k1 k2 k3 k4
    obtain ⟨δ₁, l1, l2, l3, l4⟩ := hb.symm.deck hP hY hR1.continuousOn hR2 hR3 k1 k2 k3 k4
    obtain ⟨δ₂, m1, m2, m3, m4⟩ := hγJ.symm.deck hP hY hR1.continuousOn hR2 hR3 l1 l2 l3 l4
    have h5 := (dd_le_len hP hY hγ.smooth m1 m2 m3).trans hγl.le
    rw [m4] at h5
    exact ⟨δ₂ 0, mem_ball1.2 (m2 0 z0), (ENNReal.ofReal_le_ofReal_iff hL0.le).1 h5⟩
  have hyT : ∃ y ∈ ball (0 : ℂ) 1, dd y (T y) ≤ L' := by
    rcases hcore r hr0 hrr with h1 | h1
    · exact move C.aut.diff C.aut.maps C.deckT h1 hδc.continuousOn (fun t _ => mem_ball1.1 (C.maps
        (hmem t))) (fun t _ => C.lift _ (hmem t)) hδT
    · obtain ⟨y, hy, hd⟩ := move C.aut.diff' C.aut.maps' C.deckS h1 (δ := fun t => Φ (r + (1 - t :
        ℝ) * (2 * π * I)))
        (hδc.comp (continuous_const.sub continuous_id)).continuousOn (fun t _ => mem_ball1.1
            (C.maps (hmem _))) (fun t _ => C.lift _ (hmem _)) (by
          simp only [sub_self, sub_zero]
          rw [hδT, C.aut.left _ (C.maps (hmem 0))])
      exact ⟨S y, C.aut.maps' hy, by rw [C.aut.right y hy, dd_comm]; exact hd⟩
  obtain ⟨y, hy, hd⟩ := hyT
  exact C.annulus X hKc.isClosed hL0 hy hd hV hKV

end MLC.Annul
