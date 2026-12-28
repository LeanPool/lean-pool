/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.McLF
public import LeanPool.MandelbrotLocalConnectivity.McMB
public import LeanPool.MandelbrotLocalConnectivity.LitRenF

/-! # `McM71` and `almost` ([McM94], Theorems 7.1 and 7.3)

`E = K₁ ∩ K₂`, `Uc x`, `Vc x` the components of `U₁ ∩ U₂` and `V₁ ∩ V₂` that contain a point `x ∈
E`.
* `restr`: `g : Uc x → Vc x` is proper, and `Uc x` is relatively compact in `Vc x`; both are
  simply connected (`sc_comp_inter`).
* `mcM71 : Primitive.McM71`: if both critical points are `0 ∈ E`, this restriction is
  quadratic-like, so `McM.mcm511` applies to both maps.
* `one_pt`: if the critical point of the first map is not in `U₂`, the restriction is bijective
  and its inverse is a strict contraction: `E` is one repelling fixed point.
* `img_ql`: `f^i(K)` is the filled Julia set of a quadratic-like restriction of `f^n` with
  critical point `s(0)`, `s` the inverse of `f^(n-i)`.
* `almost`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.McL
open MLC.HC MLC.Lit MLC.LitRen

/--
**The components of the intersection of two simply connected plane domains are simply connected.**
-/
theorem sc_comp_inter {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B)
    (sA : IsSimplyConnected A) (sB : IsSimplyConnected B) {x : ℂ} (hx : x ∈ A ∩ B) :
    IsSimplyConnected (connectedComponentIn (A ∩ B) x) :=
  by
  set W := connectedComponentIn (A ∩ B) x with hW
  have hWo : IsOpen W := (hA.inter hB).connectedComponentIn
  have hWi : W ⊆ A ∩ B := connectedComponentIn_subset _ _
  have hhull : TauCeti.filledHull W ⊆ A ∩ B :=
    subset_inter
      ((TauCeti.filledHull_mono (hWi.trans inter_subset_left)).trans
        (sA.filledHull_subset hA))
      ((TauCeti.filledHull_mono (hWi.trans inter_subset_right)).trans
        (sB.filledHull_subset hB))
  refine
    TauCeti.isSimplyConnected_of_filledHull_subset hWo
      ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩ fun a ha => ?_
  by_contra haW
  obtain ⟨N, hNo, haN, hNc, hNW⟩ :=
    hWo.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
      (Metric.isCompact_of_isClosed_isBounded hWo.isClosed_compl.connectedComponentIn
        (TauCeti.mem_filledHull_iff.1 ha))
  have haN' : a ∈ N := haN (mem_connectedComponentIn haW)
  have hfr : frontier N ⊆ W := fun z hz => by by_contra h; exact disjoint_left.1 hNW hz h
  have hNi : N ⊆ A ∩ B :=
    (TauCeti.subset_filledHull_of_frontier_subset (hNc.isBounded.subset subset_closure)
          hfr).trans
      hhull
  set W' := connectedComponentIn (A ∩ B) a with hW'
  have ha' : a ∈ W' :=
    mem_connectedComponentIn
      (hNi haN')
        -- the component of `a` is in `N`, so it is closed
  have h1 : W' ⊆ N := by
    by_contra h
    obtain ⟨y, hy, hyN⟩ := not_subset.1 h
    obtain ⟨z, hz, hzf⟩ :=
      isPreconnected_connectedComponentIn.inter_frontier_nonempty (S := W') (V := N)
        ⟨a, ha', haN'⟩ ⟨y, hy, hyN⟩
    have e1 := connectedComponentIn_eq hz; have e2 := connectedComponentIn_eq (hfr hzf)
    exact haW (by rw [hW, e2, ← e1]; exact ha')
  have h2 : closure W' ⊆ A ∩ B :=
    (closure_mono h1).trans
      (by rw [closure_eq_self_union_frontier]; exact union_subset hNi (hfr.trans hWi))
  have h3 : IsClosed W' := isClosed_of_closure_subset fun z hz => comp_rel_closed hz (h2 hz)
  have h4 : W' = univ := IsClopen.eq_univ ⟨h3, (hA.inter hB).connectedComponentIn⟩ ⟨a, ha'⟩
  exact
    NormedSpace.unbounded_univ ℝ ℂ ((hNc.isBounded.subset subset_closure).subset (h4 ▸ h1))

variable {g : ℂ → ℂ} {U₁ V₁ U₂ V₂ : Set ℂ} {e₁ e₂ x : ℂ}

/-- a proper open map onto a connected set -/
lemma onto_of_proper {D S : Set ℂ} (hg : Continuous g) (ho : IsOpenMap g) (hD : IsOpen D)
    (hne : D.Nonempty) (hm : MapsTo g D S) (hS : IsOpen S) (hSc : IsPreconnected S)
    (hp : ∀ A ⊆ S, IsCompact A → IsCompact (D ∩ g ⁻¹' A)) : S ⊆ g '' D :=
  by
  obtain ⟨d, hd⟩ := hne
  refine hSc.subset_of_closure_inter_subset (ho _ hD) ⟨g d, hm hd, mem_image_of_mem g hd⟩ ?_
  rintro t ⟨ht, htS⟩
  obtain ⟨ε, hε, h2⟩ := nhds_basis_closedBall.mem_iff.1 (hS.mem_nhds htS)
  have h5 := ((hp _ h2 (isCompact_closedBall _ _)).image hg).isClosed
  have h6 : t ∈ closure (g '' (D ∩ g ⁻¹' closedBall t ε)) :=
    by
    rw [mem_closure_iff_nhds] at ht ⊢
    intro N hN
    obtain ⟨_, hx, z, hz, rfl⟩ := ht _ (inter_mem hN (closedBall_mem_nhds t hε))
    exact ⟨g z, hx.1, z, ⟨hz, hx.2⟩, rfl⟩
  rw [h5.closure_eq] at h6
  exact image_mono inter_subset_left h6

/-- **The restriction to the component.** -/
theorem restr (h₁ : QE g U₁ V₁ e₁) (h₂ : QE g U₂ V₂ e₂) (hg : Continuous g)
    (hE : IsPreconnected (Kf g U₁ ∩ Kf g U₂)) (hx : x ∈ Kf g U₁ ∩ Kf g U₂) :
    let U' := connectedComponentIn (U₁ ∩ U₂) x;
    let V' := connectedComponentIn (V₁ ∩ V₂) x
    Kf g U₁ ∩ Kf g U₂ ⊆ U' ∧
      MapsTo g U' V' ∧
        IsCompact (closure U') ∧
          closure U' ⊆ V' ∧ ∀ A ⊆ V', IsCompact A → IsCompact (U' ∩ g ⁻¹' A) :=
  by
  intro U' V'
  have hEU : Kf g U₁ ∩ Kf g U₂ ⊆ U' :=
    hE.subset_connectedComponentIn hx fun z hz => ⟨hz.1 0, hz.2 0⟩
  have hU' : U' ⊆ U₁ ∩ U₂ := connectedComponentIn_subset _ _
  have hV' : V' ⊆ V₁ ∩ V₂ := connectedComponentIn_subset _ _
  have hcl : closure U' ⊆ V₁ ∩ V₂ :=
    subset_inter ((closure_mono (hU'.trans inter_subset_left)).trans h₁.2.2)
      ((closure_mono (hU'.trans inter_subset_right)).trans h₂.2.2)
  have hclV : closure U' ⊆ V' :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (hEU hx)) hcl
  refine
    ⟨hEU, ?_,
      h₁.2.1.of_isClosed_subset isClosed_closure
        (closure_mono (hU'.trans inter_subset_left)),
      hclV, fun A hA hAc => ?_⟩
  · have h3 : g x ∈ V' := hclV (subset_closure (hEU ⟨Kf_maps hx.1, Kf_maps hx.2⟩))
    have h4 : g '' U' ⊆ V' :=
      by
      have h5 :=
        (isPreconnected_connectedComponentIn (x := x) (F := U₁ ∩ U₂)).image g
          hg.continuousOn
      have h6 :=
        h5.subset_connectedComponentIn (F := V₁ ∩ V₂) (mem_image_of_mem g (hEU hx))
          (by rintro _ ⟨z, hz, rfl⟩; exact ⟨QE.mapsTo h₁ (hU' hz).1, QE.mapsTo h₂ (hU' hz).2⟩)
      rwa [← connectedComponentIn_eq h3] at h6
    exact mapsTo_iff_image_subset.2 h4
  · have e : U' ∩ g ⁻¹' A = closure U' ∩ ((U₁ ∩ g ⁻¹' A) ∩ (U₂ ∩ g ⁻¹' A)) :=
      by
      ext z
      exact
        ⟨fun hz => ⟨subset_closure hz.1, ⟨(hU' hz.1).1, hz.2⟩, (hU' hz.1).2, hz.2⟩,
          fun hz => ⟨comp_rel_closed hz.1 ⟨hz.2.1.1, hz.2.2.1⟩, hz.2.1.2⟩⟩
    rw [e]
    exact
      ((QE.proper h₁ (hA.trans (hV'.trans inter_subset_left)) hAc).inter
            (QE.proper h₂ (hA.trans (hV'.trans inter_subset_right)) hAc)).inter_left
        isClosed_closure

lemma ql_qe {U V : Set ℂ} (h : QL g U V) : QE g U V 0 := h

/--
**[McM94, Theorem 7.1]**: PROVED, without hypotheses. Two quadratic-like restrictions of `f_c^p`
with critical point `0` in both filled Julia sets have the same filled Julia set.
-/
theorem mcM71 : Primitive.McM71 :=
  by
  intro p c E V E' V' hp h h' h0 _ h0'
  have hg := Pseudo.f_iter_diff c p
  have ho := isOpenMap_iter c p
  have hc := inter_conn (ql_qe h) (ql_qe h') hg ho h0 h0'
  obtain ⟨r1, r2, r3, r4, r5⟩ := restr (ql_qe h) (ql_qe h') hg.continuous hc ⟨h0, h0'⟩
  have t := Lit.topQL h
  have hU' : connectedComponentIn (E ∩ E') (0 : ℂ) ⊆ E ∩ E' :=
    connectedComponentIn_subset _ _
  have hV' : connectedComponentIn (V ∩ V') (0 : ℂ) ⊆ V ∩ V' :=
    connectedComponentIn_subset _ _
  have hoU := QE.opU (ql_qe h); have hoU' := QE.opU (ql_qe h');
  have hoV := QE.opV (ql_qe h); have hoV' := QE.opV (ql_qe h')
  have key :
    QL (f c)^[p] (connectedComponentIn (E ∩ E') 0) (connectedComponentIn (V ∩ V') 0) :=
    by
    refine
      ql_of_top ParaJ.riemann hp
        ⟨(hoU.inter hoU').connectedComponentIn, (hoV.inter hoV').connectedComponentIn,
          sc_comp_inter hoU hoU' (QE.scU (ql_qe h)) (QE.scU (ql_qe h')) ⟨h0 0, h0' 0⟩,
          sc_comp_inter hoV hoV' (QE.scV (ql_qe h)) (QE.scV (ql_qe h'))
            ⟨QE.sub (ql_qe h) (h0 0), QE.sub (ql_qe h') (h0' 0)⟩,
          r3, r4, r2, r5, r1 ⟨h0, h0'⟩, fun z hz hd =>
          t.2.2.2.2.2.2.2.2.2.1 z (hU' hz).1 hd, fun v hv => ?_⟩
    exact
      (encard_le_encard (inter_subset_inter_left _ (hU'.trans inter_subset_left))).trans
        (t.2.2.2.2.2.2.2.2.2.2 v (hV' hv).1)
  rw [← McM.mcm511 _ _ _ _ _ h key (hU'.trans inter_subset_left), ←
    McM.mcm511 _ _ _ _ _ h' key (hU'.trans inter_subset_right)]

/-! ## No critical point: one repelling fixed point -/

/-- `|a - b|² / ((1 - |a|²)(1 - |b|²))`, a function of the hyperbolic distance -/
def Dh (a b : ℂ) : ℝ := ‖a - b‖ ^ 2 / ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2))

lemma Dh_cont {P : Set ℂ} (hPb : P ⊆ ball 0 1) :
    ContinuousOn (fun z : ℂ × ℂ => Dh z.1 z.2) (P ×ˢ P) :=
  by
  have h1 : Continuous fun z : ℂ × ℂ => ‖z.1 - z.2‖ ^ 2 :=
    (continuous_fst.sub continuous_snd).norm.pow 2
  have h2 : Continuous fun z : ℂ × ℂ => (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2) :=
    (continuous_const.sub (continuous_fst.norm.pow 2)).mul
      (continuous_const.sub (continuous_snd.norm.pow 2))
  exact
    h1.continuousOn.div h2.continuousOn fun z hz =>
      (mul_pos (Pick.pos (mem_ball_zero_iff.1 (hPb hz.1)))
          (Pick.pos (mem_ball_zero_iff.1 (hPb hz.2)))).ne'

lemma Dh_nonneg {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 0 ≤ Dh a b :=
  div_nonneg (sq_nonneg _) (mul_pos (Pick.pos ha) (Pick.pos hb)).le

/-- a map of the disk into the disk of radius `ρ < 1` is a strict contraction -/
lemma Dh_contr {τ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hd : DifferentiableOn ℂ τ (ball 0 1)) (hm : ∀ t ∈ ball (0 : ℂ) 1, ‖τ t‖ ≤ ρ) {u v : ℂ}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : Dh (τ u) (τ v) ≤ ρ ^ 2 * Dh u v :=
  by
  have mu := hm u (mem_ball_zero_iff.2 hu); have mv := hm v (mem_ball_zero_iff.2 hv)
  have hρC : ‖(ρ : ℂ)⁻¹‖ = ρ⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have h2 :=
    Pick.pick' (f := fun z => (ρ : ℂ)⁻¹ * τ z) (hd.const_mul _)
      (fun z hz => by
        rw [norm_mul, hρC, inv_mul_le_iff₀ hρ, mul_one]
        exact hm z (mem_ball_zero_iff.2 hz))
      hu hv
  simp only [← mul_sub, norm_mul, hρC, mul_pow] at h2
  have p1 := Pick.pos (mu.trans_lt hρ1); have p2 := Pick.pos (mv.trans_lt hρ1);
  have p3 := Pick.pos hu; have p4 := Pick.pos hv
  unfold Dh
  have nv := norm_nonneg (τ v)
  generalize ‖τ u - τ v‖ = d at *
  generalize ‖τ u‖ = a at *
  generalize ‖τ v‖ = b at *
  generalize ‖u - v‖ = d' at *
  generalize 1 - ‖u‖ ^ 2 = x at *
  generalize 1 - ‖v‖ ^ 2 = y at *
  have q1 : ∀ w : ℝ, 1 - ρ⁻¹ ^ 2 * w ^ 2 ≤ 1 - w ^ 2 := fun w =>
    by
    have : 1 ≤ ρ⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hρ).2 hρ1.le)
    nlinarith [sq_nonneg w]
  have q2 : 0 ≤ 1 - ρ⁻¹ ^ 2 * b ^ 2 :=
    by
    have h4 : ρ⁻¹ * b ≤ 1 := by rw [inv_mul_le_iff₀ hρ, mul_one]; exact mv
    rw [← mul_pow]; exact sub_nonneg.2 (pow_le_one₀ (by positivity) h4)
  have h4 :=
    h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul (q1 a) (q1 b) q2 p1.le) (sq_nonneg d'))
  rw [mul_div_assoc', div_le_div_iff₀ (mul_pos p1 p2) (mul_pos p3 p4)]
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ρ)
  have h6 : ρ ^ 2 * (ρ⁻¹ ^ 2 * d ^ 2 * (x * y)) = d ^ 2 * (x * y) := by field_simp
  linarith

/--
a compact set that is contained in its image under a map of the disk into a smaller disk is a point
-/
lemma contr {τ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hd : DifferentiableOn ℂ τ (ball 0 1)) (hm : ∀ t ∈ ball (0 : ℂ) 1, ‖τ t‖ ≤ ρ)
    {P : Set ℂ} (hP : IsCompact P) (hPb : P ⊆ ball 0 1) (hs : ∀ p ∈ P, ∃ p' ∈ P, τ p' = p) :
    P.Subsingleton := by
  intro a ha b hb
  have hn : ∀ u ∈ P, ‖u‖ < 1 := fun u hu => mem_ball_zero_iff.1 (hPb hu)
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hmax⟩ :=
    (hP.prod hP).exists_isMaxOn ⟨(a, b), ha, hb⟩ (Dh_cont hPb)
  simp only at hu hv
  obtain ⟨u', hu', rfl⟩ := hs u hu
  obtain ⟨v', hv', rfl⟩ := hs v hv
  have h1 := Dh_contr hρ hρ1 hd hm (hn _ hu') (hn _ hv')
  have h2 : Dh u' v' ≤ Dh (τ u') (τ v') := isMaxOn_iff.1 hmax (u', v') ⟨hu', hv'⟩
  have h0 := Dh_nonneg (hn _ hu') (hn _ hv')
  have h5 : ρ ^ 2 < 1 := pow_lt_one₀ hρ.le hρ1 two_ne_zero
  have h3 : Dh (τ u') (τ v') ≤ 0 := by nlinarith
  have h4 : Dh a b ≤ 0 := (isMaxOn_iff.1 hmax (a, b) ⟨ha, hb⟩).trans h3
  rw [Dh, div_le_iff₀ (mul_pos (Pick.pos (hn a ha)) (Pick.pos (hn b hb))), zero_mul] at h4
  have h6 : ‖a - b‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 h6)

/--
**If the critical point of the first map is outside of `U₂`, the intersection is one repelling
fixed point.**
-/
theorem one_pt (h₁ : QE g U₁ V₁ e₁) (h₂ : QE g U₂ V₂ e₂) (hg : Differentiable ℂ g)
    (ho : IsOpenMap g) (hE : IsPreconnected (Kf g U₁ ∩ Kf g U₂))
    (hx : x ∈ Kf g U₁ ∩ Kf g U₂) (he : e₁ ∉ U₂) : g x = x ∧ 1 < ‖deriv g x‖ :=
  by
  obtain ⟨r1, r2, r3, r4, r5⟩ := restr h₁ h₂ hg.continuous hE hx
  have r6 :=
    sc_comp_inter (QE.opV h₁) (QE.opV h₂) (QE.scV h₁) (QE.scV h₂) (x := x)
      ⟨QE.sub h₁ (hx.1 0), QE.sub h₂ (hx.2 0)⟩
  have hUo : IsOpen (connectedComponentIn (U₁ ∩ U₂) x) :=
    ((QE.opU h₁).inter (QE.opU h₂)).connectedComponentIn
  have hVo : IsOpen (connectedComponentIn (V₁ ∩ V₂) x) :=
    ((QE.opV h₁).inter (QE.opV h₂)).connectedComponentIn
  have hU' : connectedComponentIn (U₁ ∩ U₂) x ⊆ U₁ ∩ U₂ := connectedComponentIn_subset _ _
  have hV' : connectedComponentIn (V₁ ∩ V₂) x ⊆ V₁ ∩ V₂ := connectedComponentIn_subset _ _
  have hrel :
    ∀ z ∈ closure (connectedComponentIn (U₁ ∩ U₂) x),
      g z ∈ V₁ ∩ V₂ → z ∈ connectedComponentIn (U₁ ∩ U₂) x :=
    fun z hz hz' =>
    comp_rel_closed hz
      ⟨QE.closed h₁ hg.continuous (closure_mono (hU'.trans inter_subset_left) hz) hz'.1,
        QE.closed h₂ hg.continuous (closure_mono (hU'.trans inter_subset_right) hz) hz'.2⟩
  set U' := connectedComponentIn (U₁ ∩ U₂) x with hU'd
  set V' := connectedComponentIn (V₁ ∩ V₂) x with hV'd
  have hxU : x ∈ U' := r1 hx
  have hEm : ∀ y ∈ Kf g U₁ ∩ Kf g U₂, g y ∈ Kf g U₁ ∩ Kf g U₂ := fun y hy =>
    ⟨Kf_maps hy.1, Kf_maps hy.2⟩
  have hon : V' ⊆ g '' U' :=
    onto_of_proper hg.continuous ho hUo ⟨x, hxU⟩ r2 hVo
      r6.isPathConnected.isConnected.isPreconnected r5
  have hcv : g e₁ ∉ V' := fun h1 =>
    by
    obtain ⟨u, hu, hue⟩ := hon h1
    exact he (QE.crit h₁ (hU' hu).1 hue ▸ (hU' hu).2)
  have hVne : V' ≠ univ := fun h1 => hcv (h1 ▸ mem_univ _)
  obtain ⟨φ, hφ⟩ := riem ParaJ.riemann hVo r6 hVne (r2 hxU)
  obtain ⟨χ, hχ, hχm, hl, hr⟩ := hφ.exists_inv
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hφV : MapsTo φ (ball 0 1) V' := fun t ht => hφ.image ▸ mem_image_of_mem _ ht
  obtain ⟨H, H1, H2, H3, H4⟩ :=
    QE.lift h₁ hφ.diff (fun t ht => (hV' (hφV ht)).1) (fun t ht h1 => hcv (h1 ▸ hφV ht))
      (hU' hxU).1 hφ.zero.symm
  have hHU : H '' ball 0 1 ⊆ U' :=
    by
    refine
      ((convex_ball (0 : ℂ) 1).isPreconnected.image H
            H1.continuousOn).subset_of_closure_inter_subset
        hUo ⟨x, ⟨0, b0, H4⟩, hxU⟩ ?_
    rintro _ ⟨hz, t, ht, rfl⟩
    exact hrel _ hz (by rw [H3 t ht]; exact hV' (hφV ht))
  have hHm : MapsTo H (ball 0 1) U' := fun t ht =>
    hHU
      (mem_image_of_mem _ ht)
        -- `H ∘ χ` is the inverse of `g` on `U'`
  have hHo : IsOpen (H '' ball 0 1) :=
    by
    have h1 : InjOn H (ball 0 1) := fun a ha b hb hab =>
      hφ.inj ha hb (by rw [← H3 a ha, hab, H3 b hb])
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    have h2 := (H1.analyticAt (isOpen_ball.mem_nhds ht)).hasStrictDerivAt
    rw [← h2.map_nhds_eq (Koebe.deriv_ne_zero_of_injOn isOpen_ball H1 h1 ht)]
    exact image_mem_map (isOpen_ball.mem_nhds ht)
  have hinv : ∀ y ∈ U', H (χ (g y)) = y :=
    by
    have h1 : ∀ y ∈ H '' ball 0 1, H (χ (g y)) = y := by
      rintro _ ⟨t, ht, rfl⟩
      rw [H3 t ht, hl t ht]
    have h2 : ContinuousOn (fun y => H (χ (g y))) U' :=
      H1.continuousOn.comp (hχ.continuousOn.comp hg.continuous.continuousOn r2) fun y hy =>
        hχm (r2 hy)
    have h3 : U' ⊆ H '' ball 0 1 :=
      by
      refine
        isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hHo
          ⟨x, hxU, 0, b0, H4⟩ ?_
      rintro y ⟨hy, hyU⟩
      refine ⟨χ (g y), hχm (r2 hyU), ?_⟩
      have h4 : Tendsto (fun y => H (χ (g y))) (𝓝[H '' ball 0 1] y) (𝓝 (H (χ (g y)))) :=
        (h2 y hyU).mono_left (nhdsWithin_mono _ hHU)
      have : (𝓝[H '' ball 0 1] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
      exact
        tendsto_nhds_unique
          (h4.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using h1 w hw))
          (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact fun y hy =>
      h1 y
        (h3 hy)
          -- the contraction
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z ∈ closure U', ‖χ z‖ ≤ ρ :=
    by
    obtain ⟨z, hz, hmax⟩ :=
      r3.exists_isMaxOn ⟨x, subset_closure hxU⟩ ((hχ.continuousOn.mono r4).norm)
    exact
      ⟨max (1 / 2) ‖χ z‖, lt_max_of_lt_left (by norm_num),
        max_lt (by norm_num) (mem_ball_zero_iff.1 (hχm (r4 hz))), fun w hw =>
        (isMaxOn_iff.1 hmax w hw).trans (le_max_right _ _)⟩
  have hUV : U' ⊆ V' := subset_closure.trans r4
  set τ : ℂ → ℂ := fun t => χ (H t) with hτ
  have hτd : DifferentiableOn ℂ τ (ball 0 1) := hχ.comp H1 fun t ht => hUV (hHm ht)
  have hτρ : ∀ t ∈ ball (0 : ℂ) 1, ‖τ t‖ ≤ ρ := fun t ht => hρ _ (subset_closure (hHm ht))
  have hEc : IsCompact (Kf g U₁ ∩ Kf g U₂) :=
    (QE.compact h₁ hg.continuous).inter (QE.compact h₂ hg.continuous)
  have hsub :=
    contr hρ0 hρ1 hτd hτρ (hEc.image_of_continuousOn (hχ.continuousOn.mono (r1.trans hUV)))
      (by rintro _ ⟨y, hy, rfl⟩; exact hχm (hUV (r1 hy)))
      (by
         rintro _ ⟨y, hy, rfl⟩
         refine ⟨χ (g y), ⟨g y, hEm y hy, rfl⟩, ?_⟩
         simp only [hτ]
         rw [hinv y (r1 hy)])
  have hgx : g x = x :=
    by
    have h1 := hsub ⟨g x, hEm x hx, rfl⟩ ⟨x, hx, rfl⟩
    rw [← hr _ (r2 hxU), h1, hr _ (hUV hxU)]
  refine ⟨hgx, ?_⟩
  have h0 : τ 0 = 0 := by simp only [hτ]; rw [H4, ← hgx, ← hφ.zero, hl 0 b0]
  have h1 : ‖deriv τ 0‖ ≤ ρ :=
    by
    have :=
      norm_deriv_le_div_of_mapsTo_ball (R₂ := ρ) hτd
        (fun t ht => by rw [h0, mem_closedBall_zero_iff]; exact hτρ t ht) one_pos
    rwa [div_one] at this
  have hb := isOpen_ball.mem_nhds b0
  have dφ : HasDerivAt φ (deriv φ 0) 0 := (hφ.diff.differentiableAt hb).hasDerivAt
  have dH : HasDerivAt H (deriv H 0) 0 := (H1.differentiableAt hb).hasDerivAt
  have dτ : HasDerivAt τ (deriv τ 0) 0 := (hτd.differentiableAt hb).hasDerivAt
  have dg : HasDerivAt g (deriv g x) (H 0) := by rw [H4]; exact (hg x).hasDerivAt
  have nφ := Koebe.deriv_ne_zero_of_injOn isOpen_ball hφ.diff hφ.inj b0
  have e1 : deriv g x * deriv H 0 = deriv φ 0 :=
    ((dg.comp 0 dH).congr_of_eventuallyEq (f₁ := φ)
              (by filter_upwards [hb] with t ht using (H3 t ht).symm)).unique
          dφ |>.symm ▸
      rfl
  have e2 : deriv φ 0 * deriv τ 0 = deriv H 0 :=
    by
    have d1 : HasDerivAt (fun t => φ (τ t)) (deriv φ 0 * deriv τ 0) 0 :=
      HasDerivAt.comp 0 (by rw [h0]; exact dφ) dτ
    exact
      (d1.congr_of_eventuallyEq (f₁ := H)
            (by filter_upwards [hb] with t ht using (hr _ (hUV (hHm ht))).symm)).unique
        dH
  have e3 : deriv g x * deriv τ 0 = 1 :=
    by
    rw [← e2] at e1
    exact mul_left_cancel₀ nφ (by linear_combination e1)
  have e4 : ‖deriv g x‖ * ‖deriv τ 0‖ = 1 := by rw [← norm_mul, e3, norm_one]
  by_contra! h2
  nlinarith [norm_nonneg (deriv τ 0), norm_nonneg (deriv g x)]

/-! ## The images of a small filled Julia set -/

/-- in a quadratic-like map the critical point is the only zero of the derivative -/
lemma QE.deriv_iff {U V : Set ℂ} {e : ℂ} (h : QE g U V e) (hg : Differentiable ℂ g) {z : ℂ}
    (hz : z ∈ U) : deriv g z = 0 ↔ z = e :=
  by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  rw [← h1.image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have d1 := (h1.diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have n1 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h1.diff h1.inj ht
  have ht2 := sq_mem_ball ht
  have n2 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h2.diff h2.inj ht2
  have d2 := (h2.diff.differentiableAt (isOpen_ball.mem_nhds ht2)).hasDerivAt
  have d3 : HasDerivAt (fun s => g (ψ s)) (deriv g (ψ t) * deriv ψ t) t :=
    (hg (ψ t)).hasDerivAt.comp t d1
  have d4 : HasDerivAt (fun s => φ (s ^ 2)) (deriv φ (t ^ 2) * (2 * t)) t :=
    HasDerivAt.comp (h := fun s : ℂ => s ^ 2) t d2 (by simpa using hasDerivAt_pow 2 t)
  have e1 :=
    (d3.congr_of_eventuallyEq (f₁ := fun s => φ (s ^ 2))
          (by
            filter_upwards [isOpen_ball.mem_nhds ht] with s hs using (h3 s hs).symm)).unique
      d4
  rw [← h1.zero]
  constructor
  · intro h4
    rw [h4, zero_mul] at e1
    have h5 : t = 0 := by simpa using (mul_eq_zero.1 e1.symm).resolve_left n2
    rw [h5]
  · intro h4
    have h5 := h1.inj ht b0 h4
    rw [h5, mul_zero, mul_zero] at e1
    rw [h5]; rw [h5] at n1
    exact (mul_eq_zero.1 e1).resolve_right n1

/--
**`f^i(K)` is the filled Julia set of a quadratic-like restriction of `f^n`**, whose critical
point `e` satisfies `f^(n-i)(e) = 0`.
-/
theorem img_ql {c : ℂ} {n : ℕ} {U V : Set ℂ} (hn : 0 < n) (h : TopQL c n U V)
    (h0 : (0 : ℂ) ∈ Kf (f c)^[n] U) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∃ U' V' e,
      QE (f c)^[n] U' V' e ∧
        Kf (f c)^[n] U' = (f c)^[i] '' Kf (f c)^[n] U ∧
          (f c)^[n - i] e = 0 ∧ e ∈ Kf (f c)^[n] U' :=
  by
  have hql := ql_of_top ParaJ.riemann hn h
  have hon : ∀ v ∈ V, ∃ u ∈ U, (f c)^[n] u = v := fun v hv => by
    rw [← Primitive.ql_image hql] at hv; exact hv
  have hUV := hql.subset
  have hFm := hql.mapsTo
  have hsp := split_iter (c := c) hin
  have hcm := comm_iter (c := c) (p := n) i
  set F := (f c)^[n] with hF
  set r := (f c)^[n - i] with hr
  have hrd : Differentiable ℂ r := Pseudo.f_iter_diff c _
  have hWo : IsOpen ((f c)^[i] '' U) := isOpenMap_iter c i U h.1
  have hinj : InjOn r ((f c)^[i] '' U) :=
    by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
    rw [hsp, hsp] at he
    rcases (show v = u ∨ v = -u from top_pm hn h hu hv he) with h1 | h1
    · rw [h1]
    · rw [h1, Pseudo.f_iter_even c u hi]
        -- the inverse `s` of `r`
  set s := Function.invFunOn r ((f c)^[i] '' U) with hs
  have hsr : ∀ w ∈ (f c)^[i] '' U, s (r w) = w := fun w hw => hinj.leftInvOn_invFunOn hw
  have hsF : ∀ u ∈ U, s (F u) = (f c)^[i] u := fun u hu => by
    rw [← hsp]
    exact hsr _ ⟨u, hu, rfl⟩
  have hsm : ∀ v ∈ V, s v ∈ (f c)^[i] '' U := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := hon v hv; rw [hsF u hu]; exact ⟨u, hu, rfl⟩
  have hrs : ∀ v ∈ V, r (s v) = v := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := hon v hv
    rw [hsF u hu]; exact hsp u
  have hsd : DifferentiableOn ℂ s V := fun v hv =>
    by
    have h1 :=
      Chart.hasDerivAt_invFunOn hWo hrd.differentiableOn hinj (hsm v hv)
        (Koebe.deriv_ne_zero_of_injOn hWo hrd.differentiableOn hinj (hsm v hv))
    rw [hrs v hv] at h1
    exact h1.differentiableAt.differentiableWithinAt
  have hsi : InjOn s V := fun a ha b hb e => by rw [← hrs a ha, e, hrs b hb]
  have hsV : s '' V = (f c)^[i] '' U :=
    by
    refine Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact hsm v hv) ?_
    rintro _ ⟨u, hu, rfl⟩;
    exact
      ⟨F u, hFm hu, hsF u hu⟩
        -- `F ∘ s = s ∘ F` on `U`
  have hcomm : ∀ u ∈ U, F (s u) = s (F u) := fun u hu =>
    by
    obtain ⟨w, hw, rfl⟩ := hon u (hUV hu)
    rw [hsF w hw, hcm, hsF _ hu]
  have hcU : closure (s '' U) ⊆ s '' closure U :=
    closure_minimal (image_mono subset_closure)
      (hql.2.1.image_of_continuousOn (hsd.continuousOn.mono hql.2.2)).isClosed
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := hql
  have hψm : MapsTo ψ (ball 0 1) U := fun t ht => h1.image ▸ mem_image_of_mem _ ht
  have hφm : MapsTo φ (ball 0 1) V := fun t ht => h2.image ▸ mem_image_of_mem _ ht
  have h0U : (0 : ℂ) ∈ U := h0 0
  have hKf : Kf F (s '' U) = (f c)^[i] '' Kf F U :=
    by
    ext z; constructor
    · intro hz
      obtain ⟨u, hu, hzu⟩ := hz 0
      obtain ⟨w, hw, rfl⟩ := hon u (hUV hu)
      have hzw : (f c)^[i] w = z := by rw [← hsF w hw]; exact hzu
      refine ⟨w, fun k => ?_, hzw⟩
      rcases k with _ | k
      · exact hw
      · obtain ⟨u', hu', hk⟩ := hz k
        have h6 : r (F^[k] z) = F^[k] (r z) :=
          (Function.Commute.iterate_right
              (show Function.Commute r F from
                (Function.Commute.refl (f c)).iterate_iterate _ _)
              k)
            z
        rw [Function.iterate_succ_apply, ← hsp w, hzw, ← h6, ← hk, hrs u' (hUV hu')]
        exact hu'
    · rintro ⟨w, hw, rfl⟩ k
      have h6 : F^[k] ((f c)^[i] w) = (f c)^[i] (F^[k] w) :=
        (Function.Commute.iterate_left
            (show Function.Commute F (f c)^[i] from
              (Function.Commute.refl (f c)).iterate_iterate _ _)
            k)
          w
      rw [h6, ← hsF _ (hw k), ← Function.iterate_succ_apply' F]
      exact mem_image_of_mem s (hw (k + 1))
  refine
    ⟨s '' U, s '' V, s 0,
      ⟨⟨fun t => s (ψ t), fun t => s (φ t), ?_, ?_, fun t ht => ?_⟩, ?_, ?_⟩, hKf,
      hrs 0 (hUV h0U), ?_⟩
  · exact
      ⟨hsd.comp h1.diff fun t ht => hUV (hψm ht), fun a ha b hb e =>
        h1.inj ha hb (hsi (hUV (hψm ha)) (hUV (hψm hb)) e), by rw [← h1.image, image_image],
        by simp only [h1.zero]⟩
  · exact
      ⟨hsd.comp h2.diff hφm, fun a ha b hb e => h2.inj ha hb (hsi (hφm ha) (hφm hb) e), by
        rw [← h2.image, image_image], by simp only [h2.zero]; exact (hcomm 0 h0U).symm⟩
  · simp only; rw [hcomm _ (hψm ht), h3 t ht]
  · exact
      (h4.image_of_continuousOn (hsd.continuousOn.mono h5)).of_isClosed_subset
        isClosed_closure hcU
  · exact hcU.trans (image_mono h5)
  · rw [hKf]
    obtain ⟨u, hu, hu0⟩ := K_surj ParaJ.riemann hn h h0
    exact ⟨u, hu, by rw [← hsF u (hu 0)]; exact congrArg s hu0⟩

lemma deriv_three {A B C : ℂ → ℂ} {z : ℂ} (hA : Differentiable ℂ A)
    (hB : HasDerivAt B 0 (C z)) (hC : Differentiable ℂ C) :
    deriv (fun w => A (B (C w))) z = 0 :=
  by
  have h1 : HasDerivAt (fun w => B (C w)) (0 * deriv C z) z := hB.comp z (hC z).hasDerivAt
  have h2 : HasDerivAt (fun w => A (B (C w))) (deriv A (B (C z)) * (0 * deriv C z)) z :=
    (hA _).hasDerivAt.comp z h1
  rw [h2.deriv]; ring

/-- the critical points of two different images are different -/
lemma crit_ne {c : ℂ} {n : ℕ} {U V : Set ℂ} (h : TopQL c n U V) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ n) {e : ℂ} (h1 : (f c)^[n - i] e = 0)
    (h2 : (f c)^[n - j] e = 0) : False :=
  by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  have h3 : (f c)^[j - i] 0 = 0 := by
    rw [show q + 1 - i = (j - i) + (q + 1 - j) by omega, Function.iterate_add_apply,
      h2] at h1;
    exact h1
  obtain ⟨m, hm⟩ : ∃ m, j - i = m + 1 := ⟨j - i - 1, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, q = l + 1 + m := ⟨q - m - 1, by omega⟩
  have h4 : (f c)^[m] c = 0 := by
    rw [hm, Function.iterate_succ_apply, show f c 0 = c by simp [f]] at h3; exact h3
  refine G_deriv h ?_
  have h7 : HasDerivAt (f c) 0 ((f c)^[m] ((0 : ℂ) + c)) :=
    by
    rw [zero_add, h4]
    have h8 : HasDerivAt (fun z : ℂ => z ^ 2 + c) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ)).add_const c
    exact h8
  have h10 : LitRen.G c q = fun w => (f c)^[l] (f c ((f c)^[m] (w + c))) :=
    by
    funext w
    simp only [LitRen.G]
    rw [hl, Function.iterate_add_apply, Function.iterate_succ_apply]
  rw [h10]
  exact
    deriv_three (Pseudo.f_iter_diff c l) h7
      ((Pseudo.f_iter_diff c m).comp (differentiable_id.add_const c))

/-- **[McM94, Theorem 7.3]**: PROVED, without hypotheses. Two different images `f^i(K)`, `f^j(K)`
of a small filled Julia set meet at most in one point, a repelling fixed point of `f^n`. -/
theorem almost (c : ℂ) (n : ℕ) (U V : Set ℂ) (hn : 0 < n) (h : TopQL c n U V) (hK : IsConnected
    (Kf (f c)^[n] U)) :
    ∀ i j, i ≤ n → j ≤ n → (f c)^[i] '' Kf (f c)^[n] U ≠ (f c)^[j] '' Kf (f c)^[n] U →
      ∀ x ∈ (f c)^[i] '' Kf (f c)^[n] U ∩ (f c)^[j] '' Kf (f c)^[n] U, (f c)^[n] x =
          x ∧ 1 < ‖deriv (f c)^[n] x‖ := by
  have h0 := zero_mem_Kf ParaJ.riemann hn h hK
  have hg := Pseudo.f_iter_diff c n
  have ho := isOpenMap_iter c n
  -- `i = 0` is `i = n`
  have hz : (f c)^[0] '' Kf (f c)^[n] U = (f c)^[n] '' Kf (f c)^[n] U := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩; obtain ⟨v, hv, hvu⟩ := K_surj ParaJ.riemann hn h hu; exact ⟨v, hv, hvu⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, Kf_maps hu, rfl⟩
  have hidx : ∀ i ≤ n, ∃ i', 1 ≤ i' ∧ i' ≤ n ∧ (f c)^[i] '' Kf (f c)^[n] U = (f c)^[i']
      '' Kf (f c)^[n] U := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact ⟨n, hn, le_rfl, hz⟩
    · exact ⟨i, h1, hi, rfl⟩
  intro i j hi hj hne x hx
  obtain ⟨i', hi1, hi2, hi3⟩ := hidx i hi
  obtain ⟨j', hj1, hj2, hj3⟩ := hidx j hj
  rw [hi3, hj3] at hne hx
  obtain ⟨U₁, V₁, e₁, q1, k1, z1, m1⟩ := img_ql hn h h0 hi1 hi2
  obtain ⟨U₂, V₂, e₂, q2, k2, z2, m2⟩ := img_ql hn h h0 hj1 hj2
  rw [← k1, ← k2] at hx
  refine one_pt q1 q2 hg ho (inter_conn q1 q2 hg ho m1 m2) hx fun he => ?_
  have h1 : e₁ = e₂ := (QE.deriv_iff q2 hg he).1 ((QE.deriv_iff q1 hg (m1 0)).2 rfl)
  rcases lt_trichotomy i' j' with h2 | h2 | h2
  · exact crit_ne h hi1 h2 hj2 z1 (h1 ▸ z2)
  · exact hne (by rw [h2])
  · exact crit_ne h hj1 h2 hi2 z2 (h1 ▸ z1)

end MLC.McL
