/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtG

/-! # One bush: the rings around the holes

Package B4 of `notes-review/PartB-blueprint.md`, 7.8 and 7.13. `V` is the funnel of `Y (j + 1)`;
`s : 𝔻 → gg⁻¹(V)` is the Riemann map of the component that contains `Yt ι (Y j)`.

* `Cap`: this disk, with a ring `A` around the hole; `cap_ne`, `cap_eq`: it exists, for `j ≠ k`
  (degree 1) and for `j = k` (degree 2);
* `cap_lift`: `ι` of the ring lifts to the strip of `Y j`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof

noncomputable section
namespace MLC.Pt

/--
the component of the preimage of the funnel of `Y (j + 1)` around `Yt ι (Y j)`, in a Riemann
coordinate, with a ring around the hole
-/
structure Cap {q : ℕ} (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (v : ℂ)
    (ι : ℂ → ℂ) (j : ZMod q) (m : ℝ) (s A : ℂ → ℂ) (K₀ : Set ℂ) (x₀ : ℂ) : Prop where
  pos : 0 < m
  self : Self s
  inj : InjOn s (ball 0 1)
  val : ∀ ξ ∈ ball (0 : ℂ) 1, gg v (s ξ) ∈ D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1) / 8)
  cont : Cont K₀
  sub : K₀ ⊆ ball 0 1
  mem : ∀ ξ ∈ ball (0 : ℂ) 1, ξ ∈ K₀ ↔ s ξ ∈ Yt ι (Y j)
  pt : x₀ ∈ K₀
  holo : DifferentiableOn ℂ A (S m)
  maps : MapsTo A (S m) (ball 0 1 \ K₀)
  per : ∀ z ∈ S m, A (z + 1) = A z
  wnd : wind (cv A (m / 2)) x₀ = -1

lemma cont_image {W Q : Set ℂ} (hW : IsOpen W) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f W)
    (hi : InjOn f W) (hQ : Cont Q) (hQW : Q ⊆ W) (hZ : f '' W = ball 0 1) : Cont (f '' Q) :=
  ⟨hQ.cpt.image_of_continuousOn (hf.continuousOn.mono hQW),
    hQ.conn.image _ (hf.continuousOn.mono hQW),
    full_image hW hf hi hQ.cpt hQW hQ.full (Z := ball 0 1) (hZ ▸ image_mono hQW) hZ.ge
      (Sides.compl_ball 0 one_pos) isBounded_ball,
    hQ.ntr.image_of_injOn (hi.mono hQW)⟩

namespace Wd
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y : ZMod q → Set ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q}
  {ι e : ℂ → ℂ} (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e)
include H

/-- a logarithm of `P j - y` for `y` in the hole -/
lemma hole_log {j : ZMod q} {y : ℂ} (hy : y ∈ Y j) :
    ∃ M : ℂ → ℂ,
      ContinuousOn M (S (h j)) ∧
        (∀ z ∈ S (h j), exp (M z) = P j z - y) ∧
          ∀ z ∈ S (h j), M (z + 1) = M z - 2 * π * I :=
  by
  have A := H.bd.af_in hER j
  have hne : (ball 0 1 \ ⋃ j, Y j : Set ℂ).Nonempty := ⟨_, A.maps (Funnel.mid_mem A.h_pos)⟩
  have C := FunnelFacts.AC_of (H.bd.inner j) H.bd.holes.isOpen ⟨hne, H.bd.holes.preconn hER⟩
  have hc := H.bd.ycont j
  obtain ⟨φ, Θ, E⟩ := hER _ hc.cpt hc.conn hc.full hc.ntr
  have hd : Disjoint (Y j) (ball 0 1 \ ⋃ j, Y j) :=
    disjoint_left.2 fun x h1 h2 => h2.2 (mem_iUnion.2 ⟨j, h1⟩)
  obtain ⟨F, f1, f2, f3⟩ := FunnelFacts.AC_turn C E hd (H.bd.hole_nhd hER j) hy
  exact
    ⟨fun z => -(2 * π * I) * F z, continuousOn_const.mul f1, f2, fun z hz => by
      simp only [f3 z hz]; ring⟩

/-- `ι` of a cap lifts to the strip of `Y j` -/
lemma cap_lift {j : ZMod q} {m : ℝ} {s A : ℂ → ℂ} {K₀ : Set ℂ} {x₀ : ℂ}
    (C : Cap Y h P v ι j m s A K₀ x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℂ → ℂ,
      DifferentiableOn ℂ Λ (S m) ∧
        MapsTo Λ (S m) (S (h j)) ∧
          (∀ z ∈ S m, P j (Λ z) = ι (s (A z))) ∧
            (∀ z ∈ S m, Λ (z + 1) = Λ z + 1) ∧
              ∀ ζ ∈ S (h j),
                ε ≤ ζ.im →
                  (∀ ξ ∈ ball (0 : ℂ) 1 \ K₀, ι (s ξ) ≠ P j ζ) →
                    ∃ z ∈ S m, z.im = m / 2 ∧ (Λ z).im ≤ ζ.im :=
  by
  have F := H.bd.af_in hER j
  have hne : (ball 0 1 \ ⋃ j, Y j : Set ℂ).Nonempty := ⟨_, F.maps (Funnel.mid_mem F.h_pos)⟩
  have B := FunnelFacts.AC_of (H.bd.inner j) H.bd.holes.isOpen ⟨hne, H.bd.holes.preconn hER⟩
  have hd : Disjoint (Y j) (ball 0 1 \ ⋃ j, Y j) :=
    disjoint_left.2 fun x h1 h2 => h2.2 (mem_iUnion.2 ⟨j, h1⟩)
  have hf : DifferentiableOn ℂ (fun ξ => ι (s ξ)) (ball 0 1) :=
    H.ι_holo.comp C.self.1 C.self.2
  have hfm : MapsTo (fun ξ => ι (s ξ)) (ball 0 1 \ K₀) (ball 0 1 \ ⋃ j, Y j) := fun ξ hξ =>
    ⟨H.ι_maps (C.self.2 hξ.1), fun h1 =>
      by
      obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      have h2 : s ξ ∈ Yt ι (Y n) := ⟨C.self.lt (mem_ball1.1 hξ.1), hn⟩
      have h3 := H.bd.hole_fn hER (H.gg_Yt h2) ((H.vd_disk (j + 1)).2.1 (C.val ξ hξ.1))
      rw [← add_right_cancel (Option.some.inj h3)] at h2
      exact hξ.2 ((C.mem ξ hξ.1).2 h2)⟩
  have x1 := C.sub C.pt
  have hsx := (C.mem x₀ x1).1 C.pt
  have hsN : s x₀ ∈ Xt v X ∪ e '' S (1 / K) := .inl (H.Yt_sub j hsx)
  have hderiv : deriv (fun ξ => ι (s ξ)) x₀ ≠ 0 :=
    by
    have k1 := (H.ι_holo.differentiableAt (isOpen_ball.mem_nhds (C.self.2 x1))).hasDerivAt
    have k2 := (C.self.1.differentiableAt (isOpen_ball.mem_nhds x1)).hasDerivAt
    have k3 : deriv (fun ξ => ι (s ξ)) x₀ = _ := (k1.comp x₀ k2).deriv
    rw [k3]
    exact
      mul_ne_zero
        (Koebe.deriv_ne_zero_of_injOn H.N_open (H.ι_holo.mono H.N_sub) H.ι_inj hsN)
        (Koebe.deriv_ne_zero_of_injOn isOpen_ball C.self.1 C.inj x1)
  have hy : m / 2 ∈ Ioo 0 m := ⟨by linarith [C.pos], by linarith [C.pos]⟩
  obtain ⟨L, l1, l2, l3, l4, l5⟩ :=
    turn_in hER B F (H.bd.ycont j) hd (H.bd.hole_nhd hER j) H.bd.holes.isOpen C.cont C.sub
      hf hfm (fun ξ hξ => ((C.mem ξ (C.sub hξ)).1 hξ).2) C.pt
      (fun ξ hξ h1 =>
        C.inj (mem_ball1.2 hξ) x1
          (H.inj_X hsx.1 (C.self.lt hξ) (H.holes j hsx.2) (Eq.symm h1)).symm)
      hderiv (cv_cont C.holo.continuousOn hy).continuousOn (cv_loop C.per hy)
      (fun t _ => ⟨mem_ball1.1 (C.maps (line_mem hy t)).1, (C.maps (line_mem hy t)).2⟩)
      C.wnd hε
  obtain ⟨Λ, a1, a2, a3, a4, a5⟩ :=
    ring_lift F C.pos (B := fun z => ι (s (A z))) (hf.comp C.holo fun z hz => (C.maps hz).1)
      (fun z hz => hfm (C.maps hz)) (fun z hz => by simp only [C.per z hz]) l1 l2 l3 l4
  exact ⟨Λ, a1, a2, a3, a4, fun ζ hζ h1 h2 => a5 ζ (l5 ζ hζ h1 h2)⟩

/-- **degree one**: the cap for `j ≠ k` -/
lemma cap_ne {j : ZMod q} (hj : j ≠ k) :
    ∃ (s A : ℂ → ℂ) (K₀ : Set ℂ) (x₀ : ℂ),
      Cap Y h P v ι j (3 * h (j + 1) / 8) s A K₀ x₀ ∧
        (∀ z ∈ S (3 * h (j + 1) / 8), gg v (s (A z)) = P (j + 1) z) ∧
          Yt ι (Y j) ⊆ s '' ball 0 1 ∧
            (∀ x,
                ‖x‖ < 1 →
                  gg v x ∈ D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1) / 8) →
                    x ∈ s '' ball 0 1 ∨ -x ∈ s '' ball 0 1) ∧
              ∀ x ∈ s '' ball 0 1, -x ∉ s '' ball 0 1 :=
  by
  have F := H.bd.af_in hER (j + 1)
  have hh := F.h_pos
  set V := D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1) / 8) with hV
  have hs : S (3 * h (j + 1) / 8) ⊆ S (h (j + 1)) := S_mono (by linarith)
  have hm : ((3 * h (j + 1) / 16 : ℝ) * I : ℂ) ∈ S (3 * h (j + 1) / 8) := by
    change 0 < (_ : ℂ).im ∧ (_ : ℂ).im < _; simp; constructor <;> linarith
  obtain ⟨β, χ, s, b1, b2, b3, b4, b5, b6, -, s1, s2, s3⟩ :=
    H.sec hj (t := P (j + 1) ((3 * h (j + 1) / 16 : ℝ) * I)) (.inr ⟨_, hm, rfl⟩)
  have χi : InjOn χ V := fun x hx y hy e => by rw [← b6 x hx, e, b6 y hy]
  have βi : InjOn β (ball 0 1) := fun x hx y hy e => by rw [← b5 x hx, e, b5 y hy]
  have χV : χ '' V = ball 0 1 :=
    Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact b4 hx) fun ξ hξ =>
      ⟨β ξ, b2 hξ, b5 ξ hξ⟩
  have YV : Y (j + 1) ⊆ V := subset_union_left
  have sP : MapsTo (P (j + 1)) (S (3 * h (j + 1) / 8)) V := fun z hz =>
    .inr (mem_image_of_mem _ hz)
  have si : InjOn s (ball 0 1) := fun x hx y hy e =>
    βi hx hy (by rw [← s2 x hx, e, s2 y hy])
  obtain ⟨y, hy⟩ := (H.bd.holes.conn (j + 1)).nonempty
  have ho : 3 * h (j + 1) / 8 / 2 ∈ Ioo 0 (3 * h (j + 1) / 8) := ⟨by linarith, by linarith⟩
  have ho' : 3 * h (j + 1) / 8 / 2 ∈ Ioo 0 (h (j + 1)) := ⟨by linarith, by linarith⟩
  have hav : ∀ z ∈ S (3 * h (j + 1) / 8), χ (P (j + 1) z) ∉ χ '' Y (j + 1) :=
    by
    rintro z hz ⟨x, hx, h1⟩
    exact (F.maps (hs hz)).2 (mem_iUnion.2 ⟨j + 1, χi (YV hx) (sP hz) h1 ▸ hx⟩)
  have hA : DifferentiableOn ℂ (fun z => χ (P (j + 1) z)) (S (3 * h (j + 1) / 8)) :=
    b3.comp (F.diff.mono hs) sP
  have hAp : ∀ z ∈ S (3 * h (j + 1) / 8), χ (P (j + 1) (z + 1)) = χ (P (j + 1) z) :=
    fun z hz => by rw [F.period z (hs hz)]
  refine
    ⟨s, fun z => χ (P (j + 1) z), χ '' Y (j + 1), χ y,
      ⟨by linarith, s1, si, fun ξ hξ => by rw [s2 ξ hξ]; exact b2 hξ,
        cont_image (H.vd_disk (j + 1)).1.1 b3 χi (H.bd.ycont (j + 1)) YV χV, ?_, fun ξ hξ =>
        ?_, mem_image_of_mem _ hy, hA, fun z hz => ⟨b4 (sP hz), hav z hz⟩, hAp, ?_⟩,
      fun z hz => by rw [s2 _ (b4 (sP hz)), b6 _ (sP hz)], ?_, fun x hx hxV => ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact b4 (YV hx)
  · rw [s3]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, h1⟩; exact ⟨x, hx, si (b4 (YV hx)) hξ h1⟩
  · have yb := b4 (YV hy)
    have k1 :=
      wind_comp b1 (mem_ball1.1 yb) (fun x hx e => βi (mem_ball1.2 hx) yb e)
        (Koebe.deriv_ne_zero_of_injOn isOpen_ball b1 βi yb) (c :=
        cv (fun z => χ (P (j + 1) z)) (3 * h (j + 1) / 8 / 2))
        (cv_cont hA.continuousOn ho).continuousOn
        (fun t _ =>
          ⟨mem_ball1.1 (b4 (sP (line_mem ho t))), fun e =>
            hav _ (line_mem ho t) ⟨y, hy, e.symm⟩⟩)
        (cv_loop hAp ho)
    rw [← k1, b6 y (YV hy)]
    obtain ⟨M, m1, m2, m3⟩ := H.hole_log hy
    refine
      wind_of (L := fun t : ℝ => M (t + (3 * h (j + 1) / 8 / 2 : ℝ) * I))
        (cv_cont m1 ho').continuousOn (fun t _ => ?_) ?_
    · rw [m2 _ (line_mem ho' t)]; simp only [cv]; rw [b6 _ (sP (line_mem ho t))]
    · have := m3 _ (line_mem ho' 0)
      rw [show
          ((1 : ℝ) : ℂ) + (3 * h (j + 1) / 8 / 2 : ℝ) * I =
            ((0 : ℝ) : ℂ) + (3 * h (j + 1) / 8 / 2 : ℝ) * I + 1
          by push_cast; ring,
        this];
      ring
  · rw [s3]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, b4 (YV hx), rfl⟩
  · rcases H.gg_eq hx (s1.lt (mem_ball1.1 (b4 hxV))) (by rw [s2 _ (b4 hxV), b6 _ hxV]) with
      e | e
    · exact .inl ⟨_, b4 hxV, e.symm⟩
    · exact .inr ⟨_, b4 hxV, (neg_eq_iff_eq_neg.2 e).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    have e1 : x' = x := βi hx' hx (by rw [← s2 x' hx', e, gg_neg, s2 x hx])
    rw [e1] at e
    have e2 : s x = 0 := self_eq_neg.1 e
    have e3 := s2 x hx
    rw [e2, gg_zero] at e3
    exact
      hj
        (add_right_cancel
          (Option.some.inj
            (H.bd.hole_fn hER H.crit ((H.vd_disk (j + 1)).2.1 (e3 ▸ b2 hx)))))

/-- **degree two**: the cap for `j = k`, for a given lift `l` of the ring -/
lemma cap_eq {pr : ℂ → ℂ} (h1 : Self pr) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) {l : ℂ → ℂ}
    (hl : l ∈ Lfs p (P (k + 1)) (h (k + 1))) :
    ∃ (s A : ℂ → ℂ) (K₀ : Set ℂ) (x₀ : ℂ),
      Cap Y h P v ι k (3 * h (k + 1) / 16) s A K₀ x₀ ∧
        ∀ z ∈ S (3 * h (k + 1) / 16), s (A z) = pr (l (2 * z)) :=
  by
  have F := H.bd.af_in hER (k + 1)
  have hh := F.h_pos
  obtain ⟨hd, hF, hb⟩ := H.vd_disk (k + 1)
  set V := D (Y (k + 1)) (P (k + 1)) (3 * h (k + 1) / 8) with hV
  have YV : Y (k + 1) ⊆ V := subset_union_left
  have vV : v ∈ V := YV H.crit
  obtain ⟨β, χ, b1, b2, b3, b4, b5, b6, b7⟩ :=
    riem_disk hd (Metric.isBounded_ball.subset hb) vV
  have χv : χ v = 0 := by rw [← b7]; exact b5 0 (mem_ball_self one_pos)
  have βi : InjOn β (ball 0 1) := fun x hx y hy e => by rw [← b5 x hx, e, b5 y hy]
  have bl : ∀ {ξ : ℂ}, ξ ∈ ball (0 : ℂ) 1 → ξ ^ 2 ∈ ball (0 : ℂ) 1 := fun hξ =>
    mem_ball1.2 (sq_lt (mem_ball1.1 hξ))
  have βl : ∀ ζ ∈ ball (0 : ℂ) 1, ‖β ζ‖ < 1 := fun ζ hζ =>
    mem_ball1.1
      (hb (b2 hζ))
        -- the odd root
  set f : ℂ → ℂ := fun ζ => mob (-v) (β ζ) with hf
  have f1 : DifferentiableOn ℂ f (ball 0 1) :=
    (differentiableOn_mob (norm_neg_lt H.v_lt)).comp b1 (b2.mono_right hb)
  have f0 : f 0 = 0 := by simp only [hf, b7]; simp [mob]
  have fi : InjOn f (ball 0 1) := fun x hx y hy e =>
    βi hx hy
      (by
        have := congrArg (mob v) e
        simp only [hf] at this
        rwa [mob_neg_mob H.v_lt (βl x hx), mob_neg_mob H.v_lt (βl y hy)] at this)
  have b00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨g, g1, g2⟩ :=
    exists_root (f := dslope f 0)
      ((differentiableOn_dslope (isOpen_ball.mem_nhds b00)).2 f1) fun z hz h0 =>
      by
      rcases eq_or_ne z 0 with rfl | hne
      · rw [dslope_same] at h0; exact Koebe.deriv_ne_zero_of_injOn isOpen_ball f1 fi b00 h0
      · rw [dslope_of_ne _ hne, slope_def_field, f0, sub_zero, sub_zero,
          div_eq_zero_iff] at h0
        exact hne (fi hz b00 ((h0.resolve_right hne).trans f0.symm))
  set s : ℂ → ℂ := fun ξ => ξ * g (ξ ^ 2) with hs
  have s2 : ∀ ξ ∈ ball (0 : ℂ) 1, s ξ ^ 2 = mob (-v) (β (ξ ^ 2)) := fun ξ hξ =>
    by
    have k1 : ξ ^ 2 * dslope f 0 (ξ ^ 2) = f (ξ ^ 2) := by
      have := sub_smul_dslope f 0 (ξ ^ 2); rwa [f0, sub_zero, sub_zero, smul_eq_mul] at this
    simp only [hs]; rw [mul_pow, g2 _ (bl hξ), k1]
  have sl : ∀ ξ ∈ ball (0 : ℂ) 1, ‖s ξ‖ < 1 := fun ξ hξ =>
    H.root_lt (βl _ (bl hξ)) (s2 ξ hξ)
  have s1 : Self s :=
    ⟨differentiableOn_id.mul (g1.comp (by fun_prop) fun ξ hξ => bl hξ), fun ξ hξ =>
      mem_ball1.2 (sl ξ hξ)⟩
  have s3 : ∀ ξ ∈ ball (0 : ℂ) 1, gg v (s ξ) = β (ξ ^ 2) := fun ξ hξ =>
    (H.gg_root (sl ξ hξ) (βl _ (bl hξ))).2 (s2 ξ hξ)
  have sn : ∀ ξ, s (-ξ) = -s ξ := fun ξ => by simp only [hs, neg_sq]; ring
  have s0 : s 0 = 0 := by simp [hs]
  have sz : ∀ ξ ∈ ball (0 : ℂ) 1, s ξ = 0 → ξ = 0 := fun ξ hξ h0 =>
    by
    have := s3 ξ hξ; rw [h0, gg_zero, ← b7] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (βi b00 (bl hξ) this).symm
  have si : InjOn s (ball 0 1) := fun x hx y hy e =>
    by
    have k1 : x ^ 2 = y ^ 2 := βi (bl hx) (bl hy) (by rw [← s3 x hx, e, s3 y hy])
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 k1 with k2 | k2
    · exact k2
    · rw [k2, sn] at e
      have := sz y hy (neg_eq_self.1 e)
      rw [k2, this, neg_zero]
        -- its image
  have sv : ∀ x, ‖x‖ < 1 → gg v x ∈ V → x ∈ s '' ball 0 1 := fun x hx hxV =>
    by
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, ξ ^ 2 = χ (gg v x) := IsAlgClosed.exists_pow_nat_eq _ two_pos
    have hξb : ξ ∈ ball (0 : ℂ) 1 :=
      mem_ball1.2
        (by
          have := mem_ball1.1 (b4 hxV); rw [← hξ, norm_pow] at this
          by_contra! h1; linarith [one_le_pow₀ (n := 2) h1])
    rcases H.gg_eq hx (sl ξ hξb) (by rw [s3 ξ hξb, hξ, b6 _ hxV]) with k1 | k1
    · exact ⟨ξ, hξb, k1.symm⟩
    · exact ⟨-ξ, by rwa [mem_ball1, norm_neg, ← mem_ball1], by rw [sn, k1]⟩
  set σ := Function.invFunOn s (ball 0 1) with hσ
  have σ1 : ∀ ξ ∈ ball (0 : ℂ) 1, σ (s ξ) = ξ := fun ξ hξ => si.leftInvOn_invFunOn hξ
  have σ2 : ∀ x ∈ s '' ball 0 1, σ x ∈ ball (0 : ℂ) 1 ∧ s (σ x) = x := by
    rintro _ ⟨ξ, hξ, rfl⟩; rw [σ1 ξ hξ]; exact ⟨hξ, rfl⟩
  have σh := inv_holo s1.1 si isOpen_ball
  have σi : InjOn σ (s '' ball 0 1) := fun x hx y hy e => by
    rw [← (σ2 x hx).2, e, (σ2 y hy).2]
  have σV : σ '' (s '' ball 0 1) = ball 0 1 :=
    Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact (σ2 x hx).1) fun ξ hξ =>
      ⟨s ξ, mem_image_of_mem _ hξ, σ1 ξ hξ⟩
  have Ys : Yt ι (Y k) ⊆ s '' ball 0 1 := fun x hx =>
    sv x hx.1
      (YV (H.gg_Yt hx))
        -- the ring
  have dS : ∀ {z : ℂ}, z ∈ S (3 * h (k + 1) / 16) → 2 * z ∈ S (3 * h (k + 1) / 8) :=
    fun {z} hz => by
    have h1 := hz.1; have h2 := hz.2
    change 0 < (_ : ℂ).im ∧ (_ : ℂ).im < _
    rw [show (2 * z).im = 2 * z.im by simp]; constructor <;> linarith
  have hS : S (3 * h (k + 1) / 8) ⊆ S (h (k + 1)) := S_mono (by linarith)
  set B : ℂ → ℂ := fun z => pr (l (2 * z)) with hB
  have Bl : ∀ z ∈ S (3 * h (k + 1) / 16), ‖l (2 * z)‖ < 1 := fun z hz =>
    hl.1.lt (hS (dS hz))
  have B1 : ∀ z ∈ S (3 * h (k + 1) / 16), gg v (B z) = P (k + 1) (2 * z) := fun z hz => by
    simp only [hB]; rw [h3 _ (Bl z hz), hl.2 _ (hS (dS hz))]
  have PV : ∀ z ∈ S (3 * h (k + 1) / 16), P (k + 1) (2 * z) ∈ V := fun z hz =>
    .inr ⟨_, dS hz, rfl⟩
  have Bs : ∀ z ∈ S (3 * h (k + 1) / 16), B z ∈ s '' ball 0 1 := fun z hz =>
    sv _ (h1.lt (Bl z hz)) (by rw [B1 z hz]; exact PV z hz)
  have Bh : DifferentiableOn ℂ B (S (3 * h (k + 1) / 16)) :=
    h1.1.comp (hl.1.1.comp (by fun_prop) fun z hz => hS (dS hz)) fun z hz =>
      mem_ball1.2 (Bl z hz)
  have Bp : ∀ z ∈ S (3 * h (k + 1) / 16), B (z + 1) = B z := fun z hz =>
    by
    have k0 := hS (dS hz)
    have k1 : 2 * z + 1 ∈ S (h (k + 1)) := by simpa using add_int_S k0 1
    simp only [hB]
    rw [show 2 * (z + 1) = 2 * z + 1 + 1 by ring, H.pr_turn h1 h3 hl _ k1,
      H.pr_turn h1 h3 hl _ k0, neg_neg]
  have AS : ∀ z ∈ S (3 * h (k + 1) / 16), σ (B z) ^ 2 = χ (P (k + 1) (2 * z)) := fun z hz =>
    by
    have k1 := σ2 _ (Bs z hz)
    rw [← b5 _ (bl k1.1), ← s3 _ k1.1, k1.2, B1 z hz]
  have Ah : DifferentiableOn ℂ (fun z => σ (B z)) (S (3 * h (k + 1) / 16)) := σh.comp Bh Bs
  have hy : 3 * h (k + 1) / 16 / 2 ∈ Ioo 0 (3 * h (k + 1) / 16) :=
    ⟨by linarith, by linarith⟩
  have ho : 2 * (3 * h (k + 1) / 16 / 2) ∈ Ioo 0 (h (k + 1)) := ⟨by linarith, by linarith⟩
  have eq2 :
    ∀ t : ℝ,
      2 * ((t : ℂ) + (3 * h (k + 1) / 16 / 2 : ℝ) * I) =
        ((2 * t : ℝ) : ℂ) + (2 * (3 * h (k + 1) / 16 / 2) : ℝ) * I :=
    fun t => by push_cast; ring
  have Pv : ∀ z ∈ S (h (k + 1)), P (k + 1) z ≠ v := fun z hz e =>
    (F.maps hz).2 (mem_iUnion.2 ⟨k + 1, e ▸ H.crit⟩)
  have cA := cv_cont Ah.continuousOn hy
  have An0 : ∀ z ∈ S (3 * h (k + 1) / 16), σ (B z) ≠ 0 := fun z hz e =>
    by
    have := AS z hz; rw [e, zero_pow two_ne_zero, ← χv] at this
    exact Pv _ (hS (dS hz)) (by rw [← b6 _ (PV z hz), ← this, b6 v vV])
  refine
    ⟨s, fun z => σ (B z), σ '' Yt ι (Y k), 0,
      ⟨by linarith, s1, si, fun ξ hξ => by rw [s3 ξ hξ]; exact b2 (bl hξ),
        cont_image (inj_open s1.1 si isOpen_ball) σh σi (H.pre_cont k) Ys σV, ?_,
        fun ξ hξ => ?_, ?_, Ah, fun z hz => ⟨(σ2 _ (Bs z hz)).1, ?_⟩, fun z hz => by
        simp only [Bp z hz], ?_⟩,
      fun z hz => (σ2 _ (Bs z hz)).2⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (σ2 x (Ys hx)).1
  · constructor
    · rintro ⟨x, hx, rfl⟩; rwa [(σ2 x (Ys hx)).2]
    · intro hx; exact ⟨_, hx, σ1 ξ hξ⟩
  · refine ⟨0, ⟨by simp, H.ι_crit⟩, ?_⟩
    have := σ1 0 b00; rwa [s0] at this
  · rintro ⟨x, hx, k1⟩
    rw [σi (Ys hx) (Bs z hz) k1] at hx
    have k2 := H.gg_Yt hx
    rw [B1 z hz] at k2
    exact (F.maps (hS (dS hz))).2 (mem_iUnion.2 ⟨_, k2⟩)
  · have k1 :=
      wind_mul cA.continuousOn cA.continuousOn (fun t _ => An0 _ (line_mem hy t))
        (fun t _ => An0 _ (line_mem hy t))
    have k2 :=
      wind_comp b1 (x₀ := 0) (by simp) (fun x hx e => βi (mem_ball1.2 hx) b00 e)
        (Koebe.deriv_ne_zero_of_injOn isOpen_ball b1 βi b00) (c := fun t =>
        cv (fun z => σ (B z)) (3 * h (k + 1) / 16 / 2) t *
          cv (fun z => σ (B z)) (3 * h (k + 1) / 16 / 2) t)
        (cA.mul cA).continuousOn
        (fun t _ =>
          ⟨by have := sq_lt (mem_ball1.1 (σ2 _ (Bs _ (line_mem hy t))).1); rwa [sq] at this,
            mul_ne_zero (An0 _ (line_mem hy t)) (An0 _ (line_mem hy t))⟩)
        (by
          have :
            cv (fun z => σ (B z)) (3 * h (k + 1) / 16 / 2) 0 =
              cv (fun z => σ (B z)) (3 * h (k + 1) / 16 / 2) 1 :=
            cv_loop (fun z hz => by simp only [Bp z hz]) hy
          rw [this])
    obtain ⟨M, m1, m2, m3⟩ := H.hole_log H.crit
    have k3 :
      wind
          (fun t =>
            β
              (cv (fun z => σ (B z)) (3 * h (k + 1) / 16 / 2) t *
                cv (fun z => σ (B z)) (3 * h (k + 1) / 16 / 2) t))
          (β 0) =
        -2 :=
      by
      rw [b7]
      refine
        wind_of (L := fun t : ℝ => M ((2 * t : ℝ) + (2 * (3 * h (k + 1) / 16 / 2) : ℝ) * I))
          ((cv_cont m1 ho).comp (continuous_const.mul continuous_id)).continuousOn
          (fun t _ => ?_) ?_
      · rw [m2 _ (line_mem ho (2 * t)), ← eq2]
        simp only [cv]
        rw [← sq, AS _ (line_mem hy t), b6 _ (PV _ (line_mem hy t))]
      · have q0 := line_mem ho (2 * 0); have q1 := line_mem ho (2 * 0 + 1)
        have r0 := m3 _ q0
        rw [show
            ((2 * 0 : ℝ) : ℂ) + (2 * (3 * h (k + 1) / 16 / 2) : ℝ) * I + 1 =
              ((2 * 0 + 1 : ℝ) : ℂ) + (2 * (3 * h (k + 1) / 16 / 2) : ℝ) * I
            by push_cast; ring] at r0
        have r1 := m3 _ q1
        rw [show
            ((2 * 0 + 1 : ℝ) : ℂ) + (2 * (3 * h (k + 1) / 16 / 2) : ℝ) * I + 1 =
              ((2 * 1 : ℝ) : ℂ) + (2 * (3 * h (k + 1) / 16 / 2) : ℝ) * I
            by push_cast; ring] at r1
        rw [r1, r0]; ring
    rw [k2, k1, ← two_mul] at k3
    linear_combination k3 / 2

end Wd

end MLC.Pt
