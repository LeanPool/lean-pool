/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CaraC
public import LeanPool.MandelbrotLocalConnectivity.Lemniscate
public import TauCeti.Analysis.Complex.Conformal.Crosscut.Path
public import TauCeti.Analysis.Complex.Conformal.Crosscut.Image
public import TauCeti.Analysis.Complex.Conformal.Crosscut.Inside
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import TauCeti.Topology.Path.Puncture
public import TauCeti.Analysis.Complex.Conformal.Crosscut.Basic
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
public import TauCeti.Analysis.Complex.Conformal.ShortCrosscut
public import TauCeti.Analysis.Contour.Winding.Separation
public import TauCeti.Analysis.Normed.Module.Ball.Cut
public import TauCeti.Topology.MetricSpace.Cut
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# The components of the interior of a locally connected plane set are Jordan domains

Let `K` be compact with connected complement and locally connected boundary, and `U` a component
of the interior of `K`. Then `U` is a Jordan domain (`comp_chart`), in the form of a Riemann map
that is
continuous and injective on the closed disk. (Torhorst's theorem for full sets.) The boundary of
`U` is not assumed to be locally connected; this is part of the conclusion.
* `ext_of_front`: **Carathéodory's continuity theorem with a larger boundary set**: a univalent
  map of the disk with bounded image extends continuously if a compact, locally connected set `J`,
  disjoint from the
  image, contains the boundary of the image. (Tau Ceti has the case `J = ∂ f(𝔻)`; the proof is the
  same.)
* `circle_inj`: injectivity on the circle, if every disk with boundary in the closure of `U` that
  meets `U` along its boundary is in `U`.
* `comp_chart_of_lc`: the same conclusion for `K` full, compact, connected and locally connected
  (`front_lc`: then the boundary of `K` is locally connected).
* `riemann`: the Riemann mapping theorem in the form `Ident.RiemannMapping`, from Tau Ceti,
  without hypotheses.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.ParaJ
open MLC.Delay MLC.Annul

/-! ## 1. The extension -/

section
variable {f : ℂ → ℂ} {c ζ : ℂ} {r ρ : ℝ} {J : Set ℂ}

/-- the small set that encloses the image of a crosscut, with the ends joined in `J` -/
lemma small_encl (hζ : dist ζ c = r) (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hinj : InjOn f (ball c r)) (hb : Bornology.IsBounded (f '' ball c r))
    (hJ : IsCompact J) (hJl : TauCeti.IsUniformlyLocallyConnected J)
    (hJf : frontier (f '' ball c r) ⊆ J) (hJd : Disjoint (f '' ball c r) J) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) :
    ∃ ρ ∈ Ioo 0 R,
      ρ < 2 * r ∧
        ∃ K : Set ℂ,
          IsCompact K ∧
            f '' (ball c r ∩ sphere ζ ρ) ⊆ K ∧
              K ⊆ closure (f '' (ball c r ∩ sphere ζ ρ)) ∪ J ∧
                (∀ z ∈ ball c r ∩ sphere ζ ρ, IsPreconnected (K \ {f z})) ∧ diam K ≤ ε :=
  by
  obtain ⟨δ, hδ, hjoin⟩ := hJl.exists_isConnected_diam_le (half_pos hε)
  obtain ⟨κ, hκ, hκε, hκδ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ ε / 2 ∧ κ < δ :=
    ⟨min (ε / 2) (δ / 2), by positivity, min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨ρ, hρ, hfin, hcr, -⟩ :=
    TauCeti.exists_diam_image_ball_inter_sphere_le_and_circleImageLength_ne_top (ζ := ζ) hf
      (TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
        (fun _ hz => hf.differentiableAt (isOpen_ball.mem_nhds hz))
        measurableSet_ball.nullMeasurableSet hinj hb)
      hκ (lt_min hR (by linarith : (0 : ℝ) < 2 * r))
  have hρr : ρ < 2 * r := hρ.2.trans_le (min_le_right _ _)
  obtain ⟨u, v, γ, hγ, -, -, hu, hv, hγs, -⟩ :=
    TauCeti.exists_path_range_eq_closure_image_ball_inter_sphere_of_injOn hζ hρ.1 hρr hf
      hinj hfin
  have hdγ : diam (range γ) ≤ κ := by rwa [hγ, diam_closure]
  have hγb : Bornology.IsBounded (range γ) := (isCompact_range γ.continuous).isBounded
  obtain ⟨C, hCs, hCc, huC, hvC, hCb, hCd⟩ :=
    hjoin u (hJf hu) v (hJf hv)
      ((dist_le_diam_of_mem hγb ⟨0, γ.source⟩ ⟨1, γ.target⟩).trans_lt (hdγ.trans_lt hκδ))
  have hCJ : closure C ⊆ J := hJ.isClosed.closure_subset_iff.2 hCs
  refine
    ⟨ρ, ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩, hρr, range γ ∪ closure C,
      (isCompact_range γ.continuous).union hCb.isCompact_closure,
      (hγ ▸ subset_closure).trans subset_union_left,
      union_subset (hγ.le.trans subset_union_left) (hCJ.trans subset_union_right),
      fun z hz => ?_, ?_⟩
  · have hfz : f z ∉ J := disjoint_left.1 hJd (mem_image_of_mem f hz.1)
    obtain ⟨t, ht⟩ : f z ∈ range γ := hγ ▸ subset_closure (mem_image_of_mem f hz)
    rw [← ht] at hfz ⊢
    have ht0 : t ≠ 0 := by rintro rfl; rw [γ.source] at hfz; exact hfz (hJf hu)
    have ht1 : t ≠ 1 := by rintro rfl; rw [γ.target] at hfz; exact hfz (hJf hv)
    refine
      γ.isPreconnected_range_union_sdiff_singleton (fun s hst => ?_)
        hCc.isPreconnected.closure
        ⟨0, unitInterval.pos_iff_ne_zero.2 ht0, by simpa using subset_closure huC⟩
        ⟨1, unitInterval.lt_one_iff_ne_one.2 ht1, by simpa using subset_closure hvC⟩
        fun h => hfz (hCJ h)
    rcases hγs hst with h | ⟨-, h⟩ | ⟨-, h⟩
    exacts [h, absurd h ht1, absurd h ht0]
  · calc
      diam (range γ ∪ closure C) ≤ diam (range γ) + diam (closure C) :=
        diam_union' ⟨u, ⟨0, γ.source⟩, subset_closure huC⟩
      _ ≤ ε / 2 + ε / 2 := by rw [diam_closure]; exact add_le_add (hdγ.trans hκε) hCd
      _ = ε := add_halves ε

/-- one of the two sides of the crosscut is enclosed -/
lemma one_side {U : Set ℂ} (hUo : IsOpen U) (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (hAc : IsPreconnected (U ∩ ball ζ ρ))
    (hBc : IsPreconnected (U \ closedBall ζ ρ)) (hJd : Disjoint (f '' U) J) {K : Set ℂ}
    (hK : IsClosed K) (hKb : Bornology.IsBounded K) (hγK : f '' (U ∩ sphere ζ ρ) ⊆ K)
    (hKs : K ⊆ closure (f '' (U ∩ sphere ζ ρ)) ∪ J) {z₀ : ℂ} (hz₀ : z₀ ∈ U ∩ sphere ζ ρ)
    (hKp : IsPreconnected (K \ {f z₀})) :
    f '' (U ∩ ball ζ ρ) ⊆ TauCeti.filledHull K ∨
      f '' (U \ closedBall ζ ρ) ⊆ TauCeti.filledHull K :=
  by
  -- the two sides do not meet `K`
  have hdis : ∀ V ⊆ U, Disjoint V (U ∩ sphere ζ ρ) → Disjoint (f '' V) K := fun V hV h =>
    ((TauCeti.disjoint_image_of_subset_closure_image_inter_sphere_union_frontier_image hUo
              hf hinj hV h subset_union_left).union_right
          (hJd.mono_left (image_mono hV))).mono_right
      hKs
  have hn : Disjoint (f '' (U ∩ ball ζ ρ)) K :=
    hdis _ inter_subset_left TauCeti.disjoint_inter_ball_inter_sphere
  have hfa : Disjoint (f '' (U \ closedBall ζ ρ)) K :=
    hdis _ sdiff_subset TauCeti.disjoint_sdiff_closedBall_inter_sphere
  set v := deriv f z₀ * (z₀ - ζ)
  obtain ⟨η, hη, h1, h2⟩ :=
    TauCeti.exists_pos_forall_mem_image_inter_ball_and_image_sdiff_closedBall hf hUo hinj
      hz₀ hρ
  obtain ⟨h3, h4⟩ :=
    TauCeti.mem_closure_image_inter_sphere_inter_setOf_im_pos_and_mem_closure_inter_setOf_im_neg
      hf hUo hinj hz₀ hρ
  have hseg : ∀ t ∈ Icc (-(η / 2)) (η / 2), v * t + f z₀ ∈ K → t = 0 :=
    by
    intro t ht hKt
    by_contra ht0
    rcases lt_or_gt_of_ne ht0 with h | h
    · exact disjoint_left.1 hn (h1 t ⟨by linarith [ht.1], h⟩) hKt
    · exact disjoint_left.1 hfa (h2 t ⟨h, by linarith [ht.2]⟩) hKt
  have key :=
    TauCeti.Contour.mem_filledHull_or_mem_filledHull_of_isPreconnected_sdiff_singleton (K :=
      K) (v := v) (z₀ := f z₀) (a := -(η / 2)) (b := η / 2) (s := 0) hK hKb
      ⟨by linarith, by linarith⟩ (by simpa using hseg) (by simpa using hKp)
      (by simpa using closure_mono (inter_subset_inter_left _ hγK) h3)
      (by simpa using closure_mono (inter_subset_inter_left _ hγK) h4)
  rcases key with h | h
  · exact
      Or.inl
        ((hAc.image f (hf.continuousOn.mono inter_subset_left)).subset_filledHull hn
          ⟨_, h1 (-(η / 2)) ⟨by linarith, by linarith⟩, by simpa using h⟩)
  · exact
      Or.inr
        ((hBc.image f (hf.continuousOn.mono sdiff_subset)).subset_filledHull hfa
          ⟨_, h2 (η / 2) ⟨by linarith, by linarith⟩, h⟩)

/-- the images of the small sides are small -/
lemma small_side (hζ : dist ζ c = r) (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hinj : InjOn f (ball c r)) (hb : Bornology.IsBounded (f '' ball c r))
    (hJ : IsCompact J) (hJl : TauCeti.IsUniformlyLocallyConnected J)
    (hJf : frontier (f '' ball c r) ⊆ J) (hJd : Disjoint (f '' ball c r) J) {ε : ℝ}
    (hε : 0 < ε) : ∃ ρ > 0, diam (f '' (ball c r ∩ ball ζ ρ)) ≤ ε :=
  by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hc' : c + ((r / 2 : ℝ) : ℂ) ∈ ball c r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real,
      Real.norm_of_nonneg (by linarith)];
    linarith
  have hne : c ≠ c + ((r / 2 : ℝ) : ℂ) := by simp [hr.ne']
  have hζb : ζ ∉ ball c r := by simp [mem_ball, hζ]
  obtain ⟨d, hd, ρ₀, hρ₀, hfar⟩ :=
    TauCeti.exists_pos_forall_le_diam_image_sdiff_closedBall (f := f) (s := ball c r) (x :=
      ζ)
      (by
        rw [closedBall_zero, sdiff_singleton_eq_self hζb]
        exact
          ⟨_, mem_image_of_mem f hc, _, mem_image_of_mem f hc', fun h =>
            hne (hinj hc hc' h)⟩)
      hb
  obtain ⟨ρ, hρ, hρr, K, hK, h1, h2, h3, h4⟩ :=
    small_encl hζ hr hf hinj hb hJ hJl hJf hJd (lt_min hε (half_pos hd)) hρ₀
  refine ⟨ρ, hρ.1, ?_⟩
  obtain ⟨z, hz⟩ := TauCeti.nonempty_ball_inter_sphere hζ hρ.1 hρr
  have hAc :=
    (TauCeti.isConnected_ball_inter_ball hr hρ.1
        (by rw [dist_comm, hζ]; linarith [hρ.1] : dist c ζ < r + ρ)).isPreconnected
  have hBc := (TauCeti.isConnected_ball_diff_closedBall hζ hρ.1 hρr).isPreconnected
  rcases
    one_side isOpen_ball hρ.1 hf hinj hAc hBc hJd hK.isClosed hK.isBounded h1 h2 hz
      (h3 z hz) with
    h | h
  · exact
      (TauCeti.diam_le_diam_of_subset_filledHull hK.isBounded h).trans
        (h4.trans (min_le_left _ _))
  · have h5 :=
      (hfar ρ hρ.2.le).trans (TauCeti.diam_le_diam_of_subset_filledHull hK.isBounded h)
    linarith [h4.trans (min_le_right _ _)]

/--
**Carathéodory's continuity theorem**, for a compact, locally connected set `J` that contains the
boundary of the image and is disjoint from the image.
-/
theorem ext_of_front (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hinj : InjOn f (ball c r)) (hb : Bornology.IsBounded (f '' ball c r))
    (hJ : IsCompact J) (hJl : LocallyConnectedSpace J) (hJf : frontier (f '' ball c r) ⊆ J)
    (hJd : Disjoint (f '' ball c r) J) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall c r) ∧ EqOn g f (ball c r) :=
  by
  have h :=
    TauCeti.exists_continuousOn_closure_eqOn_of_forall_exists (U := ball c r)
      hf.continuousOn fun w hw ε hε =>
      by
      rw [frontier_ball c hr.ne'] at hw
      obtain ⟨ρ, hρ, h1⟩ :=
        small_side hw hr hf hinj hb hJ hJ.isUniformlyLocallyConnected hJf hJd hε
      exact
        ⟨ρ, hρ, fun x hx y hy =>
          (dist_le_diam_of_mem (hb.subset (image_mono inter_subset_left))
                (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans
            h1⟩
  rwa [closure_ball c hr.ne'] at h

end

/-! ## 2. Injectivity on the circle -/

section
variable {φ g : ℂ → ℂ} {U : Set ℂ} {w : ℂ}

/--
the closed disks with boundary in the closure of `U` that meets `U` have their interior in `U`
-/
def DiskSub (U : Set ℂ) : Prop :=
  ∀ τ : ℂ ≃ₜ ℂ,
    τ '' sphere 0 1 ⊆ closure U → (τ '' sphere 0 1 ∩ U).Nonempty → τ '' ball 0 1 ⊆ U

theorem circle_inj (hS : Annul.Schoenflies) (hdk : DiskSub U) (H : RiemannMap φ U w)
    (hg : ContinuousOn g (closedBall 0 1)) (he : EqOn g φ (ball 0 1)) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : g u = g v) : u = v :=
  by
  by_contra hne
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  set γ := Unif.vee u v with hγ
  have hγn : ∀ t, ‖γ t‖ = |1 - 2 * t| := fun t => by rw [hγ, Unif.vee_norm hu hv, mul_one]
  have hγi : Injective γ := Unif.vee_inj one_pos hu hv hne
  have hγc : Continuous γ := Unif.vee_cont u v
  have hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : ℂ) 1 := fun t ht => by
    rw [mem_closedBall_zero_iff, hγn];
    exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hγb : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < 1 := fun t ht => by
    rw [hγn]
    exact abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have g0 : γ 0 = u := by rw [hγ, Unif.vee_l u v (by norm_num)]; simp
  have g1 : γ 1 = v := by rw [hγ, Unif.vee_r u v (by norm_num)]; norm_num
  have huU := (Cara.bd_front H hg he hu).2
  obtain ⟨τ, hτ⟩ :=
    hS (fun t => g (γ t)) (hg.comp hγc.continuousOn hγm) (by rw [g0, g1, huv])
      (by
        have key : ∀ t ∈ Ioo (0 : ℝ) 1, g (γ 0) ≠ g (γ t) := fun t ht h1 =>
          huU (by rw [← g0, h1]; exact Cara.g_mem H he (hγb t ht))
        intro s hs t ht h1
        rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
        · rfl
        · exact absurd h1 (key t ⟨ht0, ht.2⟩)
        · exact absurd h1.symm (key s ⟨hs0, hs.2⟩)
        · have e1 := mem_ball_zero_iff.2 (hγb s ⟨hs0, hs.2⟩)
          have e2 := mem_ball_zero_iff.2 (hγb t ⟨ht0, ht.2⟩)
          beta_reduce  at h1
          rw [he e1, he e2] at h1
          exact hγi (H.inj e1 e2 h1))
  have hτ' : τ '' sphere 0 1 = g '' Cara.Rd u v := by rw [hτ, ← Cara.vee_image, image_image]
  have hD : τ '' ball 0 1 ⊆ U :=
    by
    refine
      hdk τ ?_ ⟨g (γ (1 / 2)), ?_, Cara.g_mem H he (hγb _ (by constructor <;> norm_num))⟩
    · rw [hτ]; rintro _ ⟨t, ht, rfl⟩
      rcases (mem_closedBall_zero_iff.1 (hγm t ht)).lt_or_eq with h | h
      · exact subset_closure (Cara.g_mem H he h)
      · exact (Cara.bd_front H hg he h).1
    · rw [hτ];
      exact
        ⟨1 / 2, by constructor <;> norm_num, rfl⟩
          -- the angle
  obtain ⟨β, hβ, hβv⟩ := Cara.exists_arg (ζ := v / u) (by rw [norm_div, hu, hv, div_one])
  have hvβ : v = exp (β * I) * u := by rw [hβv, div_mul_cancel₀ _ hu0]
  have hβ0 : 0 < β := lt_of_le_of_ne hβ.1 fun h => hne (by rw [hvβ, ← h]; simp)
  have huβ : u = exp ((2 * π - β : ℝ) * I) * v :=
    by
    rw [hvβ, ← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, sub_add_cancel]
    push_cast; rw [exp_two_pi_mul_I, one_mul]
  have hgd : DifferentiableOn ℂ g (ball 0 1) := H.diff.congr he
  have hend : ∀ x, g 0 = x → x ∉ U → False := fun x h1 h2 =>
    h2
      (h1 ▸ Cara.g_mem H he (by simp))
        -- a point of the disk
  have h1 : τ 0 ∈ U := hD ⟨0, by simp, rfl⟩
  have h2 := Cara.φ_iv H h1
  have h3 := Cara.iv_mem H h1
  have h4 : g (Cara.iv φ (τ 0)) = τ 0 := by rw [he h3, h2]
  have h5 : ‖τ.symm (g (Cara.iv φ (τ 0)))‖ < 1 := by rw [h4, τ.symm_apply_apply]; simp
  rcases Cara.ball_cover hu hvβ h3 with h | h | h
  · have h6 : g (Cara.iv φ (τ 0)) ∈ τ '' sphere 0 1 := by rw [hτ']; exact ⟨_, h, rfl⟩
    obtain ⟨y, hy, h7⟩ := h6
    rw [← h7, τ.symm_apply_apply, mem_sphere_zero_iff_norm.1 hy] at h5; exact lt_irrefl _ h5
  · exact
      hend _
        (Cara.rot_zero hg hgd hu hβ0
          (Cara.arc_const H hg he hu hv huv.symm hτ' hD hβ.2 hvβ ⟨_, h, h5⟩))
        huU
  · exact
      hend _
        (Cara.rot_zero hg hgd hv (by linarith [hβ.2])
          (Cara.arc_const H hg he hv hu huv (by rw [hτ', Cara.Rd_symm]) hD (by linarith) huβ
            ⟨_, h, h5⟩))
        (Cara.bd_front H hg he hv).2

end

/-! ## 3. The components of the interior -/

section
variable {K U : Set ℂ} {x : ℂ}

/-- the closure of a component of an open set has no other points in the open set -/
lemma comp_front {O : Set ℂ} (hO : IsOpen O) {y : ℂ}
    (hy : y ∈ closure (connectedComponentIn O x)) (hyO : y ∈ O) :
    y ∈ connectedComponentIn O x :=
  by
  obtain ⟨z, h1, h2⟩ :=
    mem_closure_iff.1 hy _ hO.connectedComponentIn (mem_connectedComponentIn hyO)
  rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h1];
  exact mem_connectedComponentIn hyO

lemma unbdd_compl (hK : IsCompact K) : ¬Bornology.IsBounded Kᶜ := fun h =>
  NormedSpace.unbounded_univ ℝ ℂ (by rw [← union_compl_self K]; exact hK.isBounded.union h)

/-- a bounded open set with boundary in a full compact set `K` is in the interior of `K` -/
lemma sub_int (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) {V : Set ℂ} (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hVf : frontier V ⊆ K) : V ⊆ interior K :=
  interior_maximal
    ((TauCeti.subset_filledHull_of_frontier_subset hVb hVf).trans
      (TauCeti.filledHull_eq_self hKc (unbdd_compl hK)).le)
    hV

/-- **The components of the interior of a full compact set are simply connected.** -/
theorem comp_sc (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) (hx : x ∈ interior K) :
    IsSimplyConnected (connectedComponentIn (interior K) x) :=
  by
  set U := connectedComponentIn (interior K) x with hU
  have hUo : IsOpen U := isOpen_interior.connectedComponentIn
  have hUi : U ⊆ interior K := connectedComponentIn_subset _ _
  refine
    TauCeti.isSimplyConnected_of_filledHull_subset hUo
      ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩ fun a ha => ?_
  by_contra haU
  obtain ⟨V, hVo, haV, hVc, hVU⟩ :=
    hUo.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
      (Metric.isCompact_of_isClosed_isBounded hUo.isClosed_compl.connectedComponentIn
        (TauCeti.mem_filledHull_iff.1 ha))
  have haV' : a ∈ V := haV (mem_connectedComponentIn haU)
  have hfr : frontier V ⊆ U := fun z hz => by by_contra h; exact disjoint_left.1 hVU hz h
  have hVi : V ⊆ interior K :=
    sub_int hK hKc hVo (hVc.isBounded.subset subset_closure)
      (hfr.trans (hUi.trans interior_subset))
        -- the component of `a` is in `V`, so it is closed
  set U' := connectedComponentIn (interior K) a with hU'
  have ha' : a ∈ U' := mem_connectedComponentIn (hVi haV')
  have h1 : U' ⊆ V := by
    by_contra h
    obtain ⟨y, hy, hyV⟩ := not_subset.1 h
    obtain ⟨z, hz, hzf⟩ :=
      isPreconnected_connectedComponentIn.inter_frontier_nonempty (S := U') (V := V)
        ⟨a, ha', haV'⟩ ⟨y, hy, hyV⟩
    refine haU ?_
    have e1 := connectedComponentIn_eq hz; have e2 := connectedComponentIn_eq (hfr hzf)
    rw [hU, e2, ← e1]; exact ha'
  have h2 : IsClosed U' :=
    isClosed_of_closure_subset fun y hy =>
      comp_front isOpen_interior hy
        (by
          have h3 := closure_mono h1 hy
          rw [closure_eq_self_union_frontier] at h3
          exact h3.elim (fun h => hVi h) fun h => hUi (hfr h))
  have h3 : U' = univ :=
    IsClopen.eq_univ ⟨h2, isOpen_interior.connectedComponentIn⟩ ⟨a, ha'⟩
  exact
    NormedSpace.unbounded_univ ℝ ℂ (h3 ▸ (hVc.isBounded.subset subset_closure).subset h1)

/--
**Torhorst's theorem for full sets.** If `K` is compact with connected complement and locally
connected boundary, the components of its interior are Jordan domains.
-/
theorem comp_chart (hS : Annul.Schoenflies) (hK : IsCompact K) (hKc : IsPreconnected Kᶜ)
    (hlc : LocallyConnectedSpace (frontier K)) (hx : x ∈ interior K) :
    ∃ Ψ : ℂ → ℂ,
      ContinuousOn Ψ (closedBall 0 1) ∧
        InjOn Ψ (closedBall 0 1) ∧
          DifferentiableOn ℂ Ψ (ball 0 1) ∧
            Ψ '' ball 0 1 = connectedComponentIn (interior K) x ∧
              Ψ 0 = x ∧ Ψ '' sphere 0 1 = frontier (connectedComponentIn (interior K) x) :=
  by
  have hsc := comp_sc hK hKc hx
  set U := connectedComponentIn (interior K) x with hU
  have hUo : IsOpen U := isOpen_interior.connectedComponentIn
  have hUi : U ⊆ interior K := connectedComponentIn_subset _ _
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hUb : Bornology.IsBounded U := hK.isBounded.subset (hUi.trans interior_subset)
  have hcl : closure U ⊆ K := closure_minimal (hUi.trans interior_subset) hK.isClosed
  have hfr : frontier U ⊆ frontier K := fun y hy =>
    by
    rw [hUo.frontier_eq] at hy
    rw [hK.isClosed.frontier_eq]
    exact ⟨hcl hy.1, fun h => hy.2 (comp_front isOpen_interior hy.1 h)⟩
  have hdj : Disjoint U (frontier K) :=
    disjoint_left.2 fun y hy h =>
      h.2
        (hUi hy)
          -- the Riemann map
  obtain ⟨φ, hφ⟩ :=
    TauCeti.exists_isNormalizedRiemannMapOn hUo hsc
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hUb)) hxU
  have hd := DifferentiableOn.invFunOn hφ.differentiableOn hUo hφ.injOn
  rw [hφ.image_eq] at hd
  have hbij : BijOn (invFunOn φ U) (ball 0 1) U :=
    BijOn.symm hφ.bijOn.invOn_invFunOn.symm hφ.bijOn
  have h0 : invFunOn φ U 0 = x :=
    hφ.injOn (hbij.mapsTo (mem_ball_self one_pos)) hxU (by
      rw [hφ.map_base]
      exact hφ.bijOn.surjOn.rightInvOn_invFunOn (mem_ball_self one_pos))
  have H : RiemannMap (invFunOn φ U) U x := ⟨hd, hbij.injOn, hbij.image_eq, h0⟩
  obtain ⟨g, hg, he⟩ :=
    ext_of_front one_pos hd hbij.injOn (by rwa [hbij.image_eq])
      (hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset) hlc
      (by rwa [hbij.image_eq]) (by rwa [hbij.image_eq])
  have hdk : DiskSub U := fun τ h1 h2 =>
    by
    have hDo : IsOpen (τ '' ball 0 1) := τ.isOpenMap _ isOpen_ball
    have hDc : closure (τ '' ball 0 1) = τ '' closedBall 0 1 := by
      rw [← τ.image_closure, closure_ball _ one_ne_zero]
    have hDf : frontier (τ '' ball 0 1) = τ '' sphere 0 1 := by
      rw [← τ.image_frontier, frontier_ball _ one_ne_zero]
    have hDi :=
      sub_int hK hKc hDo
        ((((isCompact_closedBall (0 : ℂ) 1).image τ.continuous).isBounded).subset
          (image_mono ball_subset_closedBall))
        (by rw [hDf]; exact h1.trans hcl)
    obtain ⟨y, hy, hyU⟩ := h2
    obtain ⟨z, hzU, hzD⟩ :=
      mem_closure_iff.1
        (by rw [hDc]; exact image_mono sphere_subset_closedBall hy :
          y ∈ closure (τ '' ball 0 1))
        U hUo hyU
    rw [hU, connectedComponentIn_eq hzU]
    exact
      ((convex_ball _ _).isPreconnected.image _
            τ.continuous.continuousOn).subset_connectedComponentIn
        hzD hDi
  have hsp : ∀ u ∈ closedBall (0 : ℂ) 1, u ∉ ball (0 : ℂ) 1 → ‖u‖ = 1 := fun u hu h =>
    le_antisymm (mem_closedBall_zero_iff.1 hu)
      (not_lt.1 fun h' => h (mem_ball_zero_iff.2 h'))
  have hgi : g '' ball 0 1 = U := by rw [he.image_eq, hbij.image_eq]
  refine
    ⟨g, hg, fun u hu v hv huv => ?_, hd.congr he, hgi, by
      rw [he (mem_ball_self one_pos), h0], ?_⟩
  · by_cases h1 : u ∈ ball (0 : ℂ) 1 <;> by_cases h2 : v ∈ ball (0 : ℂ) 1
    · rw [he h1, he h2] at huv; exact hbij.injOn h1 h2 huv
    · exact
        absurd (huv ▸ hgi ▸ mem_image_of_mem g h1) (Cara.bd_front H hg he (hsp v hv h2)).2
    · exact
        absurd (huv.symm ▸ hgi ▸ mem_image_of_mem g h2)
          (Cara.bd_front H hg he (hsp u hu h1)).2
    · exact circle_inj hS hdk H hg he (hsp u hu h1) (hsp v hv h2) huv
  · rw [hUo.frontier_eq]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩; exact Cara.bd_front H hg he (mem_sphere_zero_iff_norm.1 hu)
    · rintro ⟨h1, h2⟩
      have h3 : closure U ⊆ g '' closedBall 0 1 :=
        closure_minimal (hgi ▸ image_mono ball_subset_closedBall)
          ((isCompact_closedBall _ _).image_of_continuousOn hg).isClosed
      obtain ⟨u, hu, rfl⟩ := h3 h1
      exact
        ⟨u, mem_sphere_zero_iff_norm.2 (hsp u hu fun h => h2 (hgi ▸ mem_image_of_mem g h)),
          rfl⟩

/-! ## 4. The Riemann mapping theorem, and locally connected full continua -/

/-- **The Riemann mapping theorem**, in the form used in this project, from Tau Ceti. -/
theorem riemann : Ident.RiemannMapping := fun U hUo hUc hU hh a ha =>
  by
  have hsc : IsSimplyConnected U :=
    by
    refine TauCeti.isSimplyConnected_of_filledHull_subset hUo ⟨⟨a, ha⟩, hUc⟩ fun b hb => ?_
    by_contra hbU
    obtain ⟨V, -, hbV, hVc, hVU⟩ :=
      hUo.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
        (Metric.isCompact_of_isClosed_isBounded hUo.isClosed_compl.connectedComponentIn
          (TauCeti.mem_filledHull_iff.1 hb))
    have hfr : frontier V ⊆ U := fun z hz => by by_contra h; exact disjoint_left.1 hVU hz h
    exact
      hbU
        (hh _ hfr (hVc.of_isClosed_subset isClosed_frontier frontier_subset_closure) b
          (fun h => hbU (hfr h))
          (TauCeti.mem_filledHull_iff.1
            (TauCeti.subset_filledHull_of_frontier_subset
              (hVc.isBounded.subset subset_closure) subset_rfl
              (hbV (mem_connectedComponentIn hbU)))))
  obtain ⟨φ, hφ⟩ := TauCeti.exists_isNormalizedRiemannMapOn hUo hsc hU ha
  have hd := DifferentiableOn.invFunOn hφ.differentiableOn hUo hφ.injOn
  rw [hφ.image_eq] at hd
  have hbij : BijOn (invFunOn φ U) (ball 0 1) U :=
    BijOn.symm hφ.bijOn.invOn_invFunOn.symm hφ.bijOn
  have hr : ∀ z ∈ ball (0 : ℂ) 1, φ (invFunOn φ U z) = z := fun z hz =>
    hφ.bijOn.surjOn.rightInvOn_invFunOn hz
  exact
    ⟨invFunOn φ U, φ, hd, hbij.mapsTo, hφ.differentiableOn, hφ.bijOn.mapsTo, hr, fun y hy =>
      hφ.injOn.leftInvOn_invFunOn hy,
      hφ.injOn (hbij.mapsTo (mem_ball_self one_pos)) ha
        (by rw [hφ.map_base]; exact hr 0 (mem_ball_self one_pos))⟩

end

end MLC.ParaJ
