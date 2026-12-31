/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PrimitiveSize
public import LeanPool.MandelbrotLocalConnectivity.QSmallA
public import LeanPool.MandelbrotLocalConnectivity.BoettC
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-! # The size of primitive copies, from nearby maps over `∂M` only

`hyperbolic_diameter` with the input `near` for `y ∈ ∂M` (`hyperbolic_diameterB`).
* `frontier_conn`: **`∂M` is connected.** Near it the complement of `M` is `{0 < G < t}`, the
  image of a round annulus;
* `Rel`: `x` and `y` are at bounded distance, uniformly in the copy. By `Within.transB` it is an
  equivalence relation, so by connectedness and compactness of `∂M` one radius `ρ` serves for all
  of `∂M`;
* `max_frontier`: the maximum over `M` of the norm of a continuous injection `M → ℂ` is on `∂M`,
  by invariance of domain. This is applied to the tuning map followed by the inverse Riemann map.
  `SizeBase.holo` is not used.
-/

@[expose] public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.Ly
open MLC.Btt MLC.FinOrb

/-! ## The boundary of `M` -/

lemma frontier_sub : frontier M ⊆ M := isClosed_M.frontier_subset

lemma isCompact_frontier : IsCompact (frontier M) :=
  isCompact_M.of_isClosed_subset isClosed_frontier frontier_sub

/-- **The boundary of `M` is connected.** -/
theorem frontier_conn : IsPreconnected (frontier M) :=
  by
  refine isPreconnected_closed_iff.2 fun A B hA hB hAB hA1 hB1 => ?_
  by_contra hcon
  have hd : Disjoint (frontier M ∩ A) (frontier M ∩ B) :=
    Set.disjoint_left.2 fun x h1 h2 => hcon ⟨x, h1.1, h1.2, h2.2⟩
  obtain ⟨V, W, hV, hW, hAV, hBW, hVW⟩ :=
    SeparatedNhds.of_isCompact_isCompact (isCompact_frontier.inter_right hA)
      (isCompact_frontier.inter_right hB) hd
  have hMVW : frontier M ⊆ V ∪ W := fun x hx =>
    (hAB hx).elim (fun h => Or.inl (hAV ⟨hx, h⟩)) fun h => Or.inr (hBW ⟨hx, h⟩)
  have hG : ∀ {c : ℂ}, c ∉ M → 0 < Gr c 0 := fun {c} hc =>
    lt_of_le_of_ne (Gr_nonneg _ _) fun h =>
      hc
        (mem_M_of_Gr h.symm)
          -- the exterior points with small `G` are in `V ∪ W`
  obtain ⟨t, ht, htVW⟩ : ∃ t : ℝ, 0 < t ∧ ∀ c ∉ M, Gr c 0 < t → c ∈ V ∪ W :=
    by
    have hK : IsCompact ({c | Gr c 0 ≤ 1} \ ((V ∪ W) ∪ interior M)) :=
      (Metric.isCompact_of_isClosed_isBounded (isClosed_le Gr0_cont continuous_const)
            (isBounded_iff_forall_norm_le.2
              ⟨2 + 2 * Real.exp (2 * 1), fun c hc =>
                bdd_of_Gr (by have : Gr c 0 ≤ 1 := hc; linarith)⟩)).diff
        ((hV.union hW).union isOpen_interior)
    rcases ({c | Gr c 0 ≤ 1} \ ((V ∪ W) ∪ interior M)).eq_empty_or_nonempty with h | h
    · exact
        ⟨1, one_pos, fun c hc h1 =>
          (sdiff_eq_empty.1 h (show Gr c 0 ≤ 1 from h1.le)).resolve_right fun h2 =>
            hc (interior_subset h2)⟩
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h Gr0_cont.continuousOn
      have h1 : 0 < Gr x 0 :=
        hG fun h2 =>
          hx.2
            (by
              by_cases h3 : x ∈ interior M
              · exact Or.inr h3
              · exact Or.inl (hMVW ⟨subset_closure h2, h3⟩))
      refine ⟨min 1 (Gr x 0), lt_min one_pos h1, fun c hc h2 => ?_⟩
      by_contra h3
      have h4 : Gr x 0 ≤ Gr c 0 :=
        hmin
          ⟨(h2.trans_le (min_le_left _ _)).le, fun h5 =>
            h5.elim h3 fun h5 => hc (interior_subset h5)⟩
      linarith [h2.trans_le (min_le_right _ _)]
        -- they form a connected set
  have hL : IsPreconnected {c | c ∉ M ∧ Gr c 0 < t} :=
    by
    have h1 : {c | c ∉ M ∧ Gr c 0 < t} = Phi '' {w | ‖w - 0‖ ∈ Ioo 1 (Real.exp (2 * t))} :=
      by
      ext c
      constructor
      · rintro ⟨hc, h2⟩
        refine ⟨Wm c, ?_, Wm_bij.injOn.leftInvOn_invFunOn hc⟩
        have h3 := (Wm_spec hc).1
        change ‖Wm c - 0‖ ∈ Ioo 1 (Real.exp (2 * t))
        rw [sub_zero]
        exact ⟨h3, by rw [← Real.log_lt_iff_lt_exp (one_pos.trans h3), Wm_log hc]; linarith⟩
      · rintro ⟨w, ⟨h2, h3⟩, rfl⟩
        rw [sub_zero] at h2 h3
        refine ⟨(Phi_mem h2).1, ?_⟩
        have := Phi_Gr h2
        rw [← Real.log_lt_iff_lt_exp (one_pos.trans h2)] at h3
        linarith
    rw [h1]
    refine
      (QcCompo.shell_conn 0 isPreconnected_Ioo fun r hr => by linarith [hr.1]).image _
        (extMap.diff.continuousOn.mono fun w hw => ?_)
    have : ‖w - 0‖ ∈ Ioo 1 (Real.exp (2 * t)) := hw
    rw [sub_zero] at this;
    exact
      this.1
        -- and they come near every point of `∂M`
  have hnear :
    ∀ O : Set ℂ,
      IsOpen O → (frontier M ∩ O).Nonempty → ({c | c ∉ M ∧ Gr c 0 < t} ∩ O).Nonempty :=
    fun O hO ⟨x, hx, hxO⟩ =>
    by
    have h1 : x ∈ closure Mᶜ := by rw [← frontier_compl] at hx; exact hx.1
    have h2 : {c | Gr c 0 < t} ∈ 𝓝 x :=
      (isOpen_lt Gr0_cont continuous_const).mem_nhds
        (by change Gr x 0 < t; rw [Gr_M (frontier_sub hx)]; exact ht)
    obtain ⟨c, ⟨h3, h4⟩, h5⟩ := mem_closure_iff_nhds.1 h1 _ (inter_mem (hO.mem_nhds hxO) h2)
    exact ⟨c, ⟨h5, h4⟩, h3⟩
  have hA2 : (frontier M ∩ V).Nonempty :=
    let ⟨x, hx⟩ := hA1;
    ⟨x, hx.1, hAV hx⟩
  have hB2 : (frontier M ∩ W).Nonempty :=
    let ⟨x, hx⟩ := hB1;
    ⟨x, hx.1, hBW hx⟩
  obtain ⟨x, hx, hx'⟩ :=
    hL V W hV hW (fun c hc => htVW c hc.1 hc.2) (hnear V hV hA2) (hnear W hW hB2)
  exact hVW.le_bot hx'

/-! ## The maximum principle for injections -/

/--
**The norm of a continuous injection of `M` into the plane is maximal at a point of `∂M`.**
-/
theorem max_frontier {φ : M → ℂ} (hφ : Continuous φ) (hi : Function.Injective φ) {ρ : ℝ}
    (hb : ∀ y : M, (y : ℂ) ∈ frontier M → ‖φ y‖ ≤ ρ) (y : M) : ‖φ y‖ ≤ ρ := by
  classical
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨y, mem_univ y⟩ hφ.norm.continuousOn
  have hm : ∀ y, ‖φ y‖ ≤ ‖φ m‖ := fun y => hm (mem_univ y)
  refine (hm y).trans (hb m ⟨subset_closure m.property, fun hmi => ?_⟩)
  let ψ : ℂ → ℂ := fun z => if h : z ∈ M then φ ⟨z, h⟩ else 0
  have hψ : ∀ x : M, ψ x = φ x := fun x => by simp only [ψ]; rw [dite_eq_left x.property]
  have hc : ContinuousOn ψ (interior M) :=
    by
    have h1 : ContinuousOn ψ M :=
      by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hφ.congr fun x => (hψ x).symm
    exact h1.mono interior_subset
  have hinj : InjOn ψ (interior M) := fun a ha b hb e =>
    by
    have h1 := hψ ⟨a, interior_subset ha⟩
    have h2 := hψ ⟨b, interior_subset hb⟩
    exact congrArg Subtype.val (hi (h1.symm.trans (Eq.trans e h2)))
  have hO : IsOpen (ψ '' interior M) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_interior hc hinj rfl
  have hsub : ψ '' interior M ⊆ closedBall 0 ‖φ m‖ :=
    by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff]; exact (hψ ⟨z, interior_subset hz⟩).symm ▸ hm _
  have h1 := interior_maximal hsub hO ⟨m, hmi, hψ m⟩
  rw [interior_closedBall', mem_ball_zero_iff] at h1
  exact lt_irrefl _ h1

/-! ## Bounded distance, uniformly in the copy -/

variable {T : TuningData} {Ω : List T.P → T.P → Set ℂ} {B : List T.P → T.P → ℂ → ℂ} {L : ℝ}

/-- `Within.trans`, from `SizeBase` -/
lemma transB (I : SizeBase T Ω B L) {ρ σ : ℝ} (hρ : ρ < 1) (hσ : σ < 1) {x y z : M}
    (h1 : Within T Ω ρ y x) (h2 : Within T Ω σ y z) :
    Within T Ω (1 - (1 - ρ) * (1 - σ) / 2) x z :=
  by
  intro w i hi ω' hω'
  obtain ⟨ω, hω⟩ := I.riemann w i hi _ (I.copy_sub w i hi y)
  obtain ⟨t, ht, htx⟩ := h1 w i hi ω hω
  obtain ⟨s, hs, hsz⟩ := h2 w i hi ω hω
  obtain ⟨s', h3, h4⟩ := hω.switch hω' (ht.trans_lt hρ) htx (hs.trans_lt hσ)
  refine ⟨s', h4.trans ?_, h3.trans hsz⟩
  have : (1 - ρ) * (1 - σ) ≤ (1 - ‖t‖) * (1 - ‖s‖) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-- in all copies the images of `x` and `y` are at bounded distance -/
def Rel (T : TuningData) (Ω : List T.P → T.P → Set ℂ) (x y : M) : Prop := ∃ ρ < 1, Within T Ω ρ x y

lemma Rel.symm (I : SizeBase T Ω B L) {x y : M} (h : Rel T Ω x y) : Rel T Ω y x :=
  let ⟨_, h1, h2⟩ := h; ⟨_, lt_one_comb h1 one_pos, transB I h1 one_pos h2 (Within.refl x)⟩

lemma Rel.trans (I : SizeBase T Ω B L) {x y z : M} (h : Rel T Ω x y) (h' : Rel T Ω y z) :
    Rel T Ω x z :=
  let ⟨_, h1, h2⟩ := h.symm I;
  let ⟨_, h3, h4⟩ := h';
  ⟨_, lt_one_comb h1 h3, transB I h1 h3 h2 h4⟩

/--
**[Jas26a, Lemma 10.1] from `near` over `∂M`**: every primitive copy has bounded hyperbolic
diameter in `Ω`.
-/
theorem hyperbolic_diameterB (I : SizeBase T Ω B L)
    (hN :
      ∀ y : M,
        (y : ℂ) ∈ frontier M →
          ∃ V ∈ 𝓝 y,
            ∀ w i,
              ¬T.satellite i →
                ∀ ω,
                  Unif ω (Ω w i) (T.comp (w ++ [i]) y : M) →
                    ∀ y' ∈ V, ∃ t : ℂ, ‖t‖ ≤ 1 / 2 ∧ ω t = (T.comp (w ++ [i]) y' : M)) :
    ∃ ρ < 1, 0 ≤ ρ ∧ ∀ x y : M, Within T Ω ρ x y :=
  by
  have hnear :
    ∀ y : M, (y : ℂ) ∈ frontier M → ∃ V ∈ 𝓝 y, ∀ y' ∈ V, Within T Ω (1 / 2) y y' :=
    fun y hy =>
    let ⟨V, hV, h⟩ := hN y hy;
    ⟨V, hV, fun y' hy' w i hi ω hω => h w i hi ω hω y' hy'⟩
  let Y : Set M := {y | (y : ℂ) ∈ frontier M}
  have hYimg : Subtype.val '' Y = frontier M := by
    ext z; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hz => ⟨⟨z, frontier_sub hz⟩, hz, rfl⟩⟩
  have hYcomp : IsCompact Y :=
    Topology.IsInducing.subtypeVal.isCompact_iff.2 (hYimg ▸ isCompact_frontier)
  have hYconn : IsPreconnected Y :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.1 (hYimg ▸ frontier_conn)
  have hhalf : (1 / 2 : ℝ) < 1 := by
    norm_num
      -- the base point
  obtain ⟨y₀, hy₀⟩ : Y.Nonempty :=
    by
    obtain ⟨z, hz⟩ : ∃ z, z ∉ M := ⟨3, fun h => absurd (M_bdd h) (by norm_num)⟩
    obtain ⟨x, hx⟩ :=
      nonempty_frontier_iff.2 ⟨⟨0, zero_mem_M⟩, fun h => hz (h ▸ mem_univ z)⟩
    exact ⟨⟨x, frontier_sub hx⟩, hx⟩
  have hrel : ∀ y ∈ Y, Rel T Ω y₀ y := fun y hy =>
    by
    refine
      hYconn.induction₂ (Rel T Ω) (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans I h')
        (fun _ _ _ _ h => h.symm I) hy₀ hy
    obtain ⟨V, hV, h⟩ := hnear x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds hV] with y' hy' using
      ⟨_, hhalf, h y' hy'⟩
        -- one radius for all of `∂M`
  obtain ⟨ρ, hρ1, hρ0, hρ⟩ : ∃ ρ < 1, 0 ≤ ρ ∧ ∀ y ∈ Y, Within T Ω ρ y₀ y :=
    by
    refine
      hYcomp.induction_on (p := fun s => ∃ ρ < 1, 0 ≤ ρ ∧ ∀ y ∈ s, Within T Ω ρ y₀ y)
        ⟨0, one_pos, le_rfl, fun _ h => h.elim⟩
        (fun s s' hs ⟨ρ, h1, h2, h3⟩ => ⟨ρ, h1, h2, fun y hy => h3 y (hs hy)⟩)
        (fun s s' ⟨ρ, h1, h2, h3⟩ ⟨σ, k1, k2, k3⟩ =>
          ⟨max ρ σ, max_lt h1 k1, h2.trans (le_max_left _ _), fun y hy =>
            hy.elim (fun h => (h3 y h).mono (le_max_left _ _)) fun h =>
              (k3 y h).mono (le_max_right _ _)⟩)
        fun x hx => ?_
    obtain ⟨V, hV, h⟩ := hnear x hx
    obtain ⟨σ, h1, h2⟩ := (hrel x hx).symm I
    exact
      ⟨V, mem_nhdsWithin_of_mem_nhds hV, _, max_lt one_pos (lt_one_comb h1 hhalf),
        le_max_left _ _, fun y hy =>
        (transB I h1 hhalf h2 (h y hy)).mono (le_max_right _ _)⟩
        -- the interior of `M`, by the maximum principle
  have hall : ∀ y : M, Within T Ω ρ y₀ y := fun y w i hi ω hω =>
    by
    obtain ⟨g, hgd, hgm, hgl, hgr⟩ := hω.exists_inv
    have hsub := I.copy_sub w i hi
    refine
      ⟨g (T.comp (w ++ [i]) y : M),
        max_frontier (φ := fun y => g (T.comp (w ++ [i]) y : M)) ?_ ?_ (fun x hx => ?_) y,
        hgr _ (hsub y)⟩
    · exact
        hgd.continuousOn.comp_continuous (continuous_subtypeVal.comp (T.continuous_comp _))
          hsub
    · intro a b e
      have h1 := congrArg ω e
      rw [hgr _ (hsub a), hgr _ (hsub b)] at h1
      exact T.comp_injective _ (Subtype.ext h1)
    · obtain ⟨t, h1, h2⟩ := hρ x hx w i hi ω hω
      rw [← h2, hgl t (mem_ball_zero_iff.2 (h1.trans_lt hρ1))]; exact h1
  exact
    ⟨_, lt_one_comb hρ1 hρ1, by nlinarith, fun x y => transB I hρ1 hρ1 (hall x) (hall y)⟩

end MLC.Ly
