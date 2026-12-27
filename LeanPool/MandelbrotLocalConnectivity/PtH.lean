/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtG
public import LeanPool.MandelbrotLocalConnectivity.UzD

/-! # One bush: the contraction

Package B4 of `notes-review/PartB-blueprint.md`, 7.12, in the form of `PartB-blueprint-check.md`,
section 3.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof

noncomputable section
namespace MLC.Pt

lemma collar_mono {K : Set ℂ} {ρ : ℂ → ℂ} {H H' : ℝ} (C : Collar K ρ H) (h : H' ≤ H) :
    Collar K ρ H' :=
  ⟨C.compact, C.conn, C.cont.mono (S_mono h), fun O hO ho =>
    C.opn O (hO.trans (S_mono h)) ho, fun z hz => C.period z (S_mono h hz), fun z hz w hw =>
    C.inj z (S_mono h hz) w (S_mono h hw), fun z hz => C.avoid z (S_mono h hz),
    fun t t0 ht => C.nhd t t0 (ht.trans_le h), fun O hO hK => by
    obtain ⟨ε, h1, h2⟩ := C.low O hO hK; exact ⟨ε, h1, fun z hz => h2 z (S_mono h hz)⟩⟩

/-- vertical distances in a strip -/
lemma vert {h : ℝ} (hh : 0 < h) {l : ℂ → ℂ} (hl : Sb h l) :
    dd (l ((h / 2 : ℝ) * I)) (l ((h / 16 : ℝ) * I)) ≤
      Real.log (4 / Real.sin (π / 16)) :=
  by
  have hz : ((h / 16 : ℝ) * I : ℂ) ∈ S h := by
    change 0 < (_ : ℂ).im ∧ (_ : ℂ).im < h; simp; constructor <;> linarith
  have hw : ((h / 2 : ℝ) * I : ℂ) ∈ S h := mid_mem' hh (by simp)
  rw [dd_comm, dd_sb hh hl hz hw]
  have h1 :=
    near_mid hh hz (k := Real.sin (π / 16))
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
      (by
        have : π * ((h / 16 : ℝ) * I : ℂ).im / h = π / 16 := by simp; field_simp
        rw [this])
  convert h1 using 3
  simp

namespace Wd
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y : ZMod q → Set ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q}
  {ι e : ℂ → ℂ} (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e)
include H

/--
in the Riemann coordinate of the funnel, centered at height `h / 16`, the hole is not near the
circle
-/
lemma hole_in {j : ZMod q} {β χ : ℂ → ℂ}
    (b3 : DifferentiableOn ℂ χ (D (Y j) (P j) (3 * h j / 8)))
    (b4 : MapsTo χ (D (Y j) (P j) (3 * h j / 8)) (ball 0 1))
    (b5 : ∀ z ∈ ball (0 : ℂ) 1, χ (β z) = z)
    (b6 : ∀ x ∈ D (Y j) (P j) (3 * h j / 8), β (χ x) = x)
    (b7 : β 0 = P j ((h j / 16 : ℝ) * I)) {y : ℂ} (hy : y ∈ Y j) :
    ‖χ y‖ ≤ 1 / (1 + 1 / 2 * Real.exp (-(2 * π / (1 / (8 * K))))) :=
  by
  have hK := H.Kpos
  have hh := (H.bd.inner j).pos
  have hhK := H.high j
  have e8 : 1 / (8 * K) = 1 / K / 8 := by field_simp
  have k0 : 0 < 1 / K := by positivity
  set V := D (Y j) (P j) (3 * h j / 8) with hV
  have C :=
    collar_map (collar_mono (H.bd.inner j).collar (H' := 3 * h j / 8) (by linarith)) (W :=
      V) (f := χ) (H.vd_disk j).1.1 subset_union_left
      (fun z hz => .inr (mem_image_of_mem _ hz)) b3
      (fun x hx y hy e => by rw [← b6 x hx, e, b6 y hy])
  have Cd : DifferentiableOn ℂ (fun z => χ (P j z)) (S (3 * h j / 8)) :=
    b3.comp ((H.bd.inner j).holo.mono (S_mono (by linarith))) fun z hz =>
      .inr (mem_image_of_mem _ hz)
  have hm :=
    C.modGE Cd (a := h j / 8) (b := h j / 4) (by linarith) (by linarith) (L :=
      D (χ '' Y j) (fun z => χ (P j z)) (h j / 8)) D_subset_Dc
  have hzt : ((h j / 16 : ℝ) * I : ℂ) ∈ S (h j / 8) := by
    change 0 < (_ : ℂ).im ∧ (_ : ℂ).im < _; simp; constructor <;> linarith
  have m0 : (0 : ℂ) ∈ D (χ '' Y j) (fun z => χ (P j z)) (h j / 8) :=
    .inr ⟨_, hzt, by simp only [← b7]; exact b5 0 (mem_ball_self one_pos)⟩
  have m1 : χ y ∈ D (χ '' Y j) (fun z => χ (P j z)) (h j / 8) :=
    .inl (mem_image_of_mem _ hy)
  have hsub : D (χ '' Y j) (fun z => χ (P j z)) (h j / 4) ⊆ ball 0 1 :=
    by
    rintro _ (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact b4 (.inl hx)
    · exact b4 (.inr ⟨z, S_mono (by linarith) hz, rfl⟩)
  set c := 1 / 2 * Real.exp (-(2 * π / (1 / (8 * K)))) with hc
  have c0 : 0 < c := by positivity
  rcases eq_or_ne (χ y) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have n0 := norm_pos_iff.2 h0
  have n1 := mem_ball1.1 (hsub (D_mono (by linarith) m1))
  have n0' : (‖χ y‖ : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have est :=
    circle_estimate (isBounded_ball.subset hsub) (D_mono (by linarith))
      (C.isConnected_D (by linarith) (by linarith)).isPreconnected (by linarith) hm (x :=
      χ y) (y := χ y / ‖χ y‖) m1
      (fun h1 => by
        have := mem_ball1.1 (hsub h1)
        rw [norm_div, Complex.norm_real, norm_norm, div_self n0.ne'] at this;
        exact lt_irrefl _ this)
  have e1 : ‖χ y / ‖χ y‖ - χ y‖ = 1 - ‖χ y‖ := by
    rw [show χ y / (‖χ y‖ : ℂ) - χ y = ((1 - ‖χ y‖ : ℝ) : ℂ) * (χ y / ‖χ y‖)
        by push_cast; field_simp,
      norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, div_self n0.ne',
      mul_one, Real.norm_of_nonneg (by linarith)]
  have e2 : ‖χ y‖ ≤ diam (D (χ '' Y j) (fun z => χ (P j z)) (h j / 8)) :=
    by
    have :=
      Metric.dist_le_diam_of_mem (isBounded_ball.subset ((D_mono (by linarith)).trans hsub))
        m1 m0
    rwa [dist_zero_right] at this
  have e3 : c ≤ 1 / 2 * Real.exp (-(2 * π / (h j / 4 - h j / 8))) := by
    rw [hc]; gcongr
    rw [e8]; linarith
  rw [e1] at est
  have e4 : c * ‖χ y‖ ≤ 1 - ‖χ y‖ := (mul_le_mul e3 e2 n0.le (by positivity)).trans est
  rw [le_div_iff₀ (by linarith)]; linarith

/-- the disk without the preimages of the holes -/
lemma exists_pT :
    ∃ pT : ℂ → ℂ,
      Univ (ball 0 1 \ ⋃ j, Yt ι (Y j)) pT ∧
        IsOpen (ball 0 1 \ ⋃ j, Yt ι (Y j)) ∧ IsPreconnected (ball 0 1 \ ⋃ j, Yt ι (Y j)) :=
  by
  have HY : Holes (ball 0 1) fun j => Yt ι (Y j) :=
    ⟨H.bd.holes.two_le, H.bd.holes.unif, fun j => (H.pre_cont j).cpt, fun j =>
      (H.pre_cont j).conn, fun j => (H.pre_cont j).ntr, fun j => (H.pre_cont j).full,
      fun j x hx => mem_ball1.2 hx.1, fun i j hij =>
      disjoint_left.2 fun x h1 h2 => disjoint_left.1 (H.bd.holes.disj i j hij) h1.2 h2.2⟩
  have hc := HY.preconn hER
  have ha : a ∈ ball (0 : ℂ) 1 \ ⋃ j, Yt ι (Y j) :=
    ⟨mem_ball1.2 H.a_lt, fun h1 =>
      by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      have h2 := hj.2
      rw [H.a_zero, ← H.base] at h2
      exact H.p_ne (by simp) j h2⟩
  obtain ⟨pT, hp⟩ :=
    Uz.planeUnif _ HY.isOpen ⟨⟨a, ha⟩, hc⟩
      ((H.pre_cont 0).ntr.mono fun x hx h => h.2 (mem_iUnion.2 ⟨0, hx⟩))
  exact ⟨pT, hp, HY.isOpen, hc⟩

/-- the turn about the critical value moves a point of the hull by a bounded amount -/
lemma exists_turn {C : ℝ}
    (hC :
      ∀ x y,
        ‖x‖ < 1 →
          ‖y‖ < 1 → (∀ e, x ∉ Fn Y h P h₀ P₀ e) → (∀ e, y ∉ Fn Y h P h₀ P₀ e) → Nr p C x y)
    {pr : ℂ → ℂ} (h1 : Self pr) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) {u : ℂ}
    (hu : u ∈ Hull h P h₀ P₀ p) :
    ∃ σ : ℂ → ℂ,
      Self σ ∧
        (∀ z, ‖z‖ < 1 → p (σ z) = p z ∧ pr (σ z) = -pr z) ∧ dd u (σ u) ≤ 2 * C + π * K :=
  by
  set j := k + 1 with hj
  have A := H.bd.af_in hER j
  have hh := A.h_pos
  have hK := H.Kpos
  have hzi : ((h j / 2 : ℝ) * I : ℂ).im = h j / 2 := by simp
  set z : ℂ := (h j / 2 : ℝ) * I with hz
  have hzS := mid_mem' hh hzi
  have hz1 : z + 1 ∈ S (h j) := by simpa using add_int_S hzS 1
  have tb := (A.maps hzS).1
  obtain ⟨w, w1, w2, w3⟩ :=
    hC (p u) (P j z) (mem_ball1.1 (H.bd.univ.maps (mem_ball1.2 hu.1)).1) (mem_ball1.1 tb)
      (H.bd.hull_fn hER hu) (fun f => H.bd.mid_fn hER (e := some j) hzi) u hu.1 rfl
  obtain ⟨l, hl, l3⟩ := exists_lf A H.bd.univ hzS w1 w2
  have w'1 := hl.1.lt hz1
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ :=
    transfer H.bd.univ H.bd.univ w1 w'1 (by rw [hl.2 _ hz1, A.period _ hzS, w2])
  have hsg : ∀ z ∈ ball (0 : ℂ) 1, pr (σ z) = -pr z :=
    by
    have h0 : ∀ z ∈ ball (0 : ℂ) 1, pr z ≠ 0 := fun z hz h0 =>
      H.p_ne (mem_ball1.1 hz) (k + 1)
        (by rw [← h3 z (mem_ball1.1 hz), h0, gg_zero]; exact H.crit)
    have hw := H.pr_turn h1 h3 hl z hzS
    rw [l3, ← s4] at hw
    rcases
      root_eq (convex_ball (0 : ℂ) 1).isPreconnected (f := fun z => pr (σ z)) (g := pr)
        (h1.1.continuousOn.comp s1.continuousOn s2) h1.1.continuousOn
        (fun z hz => h0 _ (s2 hz))
        (fun z hz => by
          have e1 := h3 _ (mem_ball1.1 (s2 hz));
          rw [s3 z (mem_ball1.1 hz), ← h3 z (mem_ball1.1 hz)] at e1
          rcases H.gg_eq (h1.lt (mem_ball1.1 (s2 hz))) (h1.lt (mem_ball1.1 hz)) e1 with h2 |
            h2
          · simp only [h2]
          · simp only [h2]; ring) with
      h2 | h2
    · exact
        absurd ((h2 w (mem_ball1.2 w1)).symm.trans hw) fun e =>
          h0 w (mem_ball1.2 w1) (self_eq_neg.1 e)
    · exact h2
  refine ⟨σ, ⟨s1, s2⟩, fun z hz => ⟨s3 z hz, hsg z (mem_ball1.2 hz)⟩, ?_⟩
  have su := mem_ball1.1 (s2 (mem_ball1.2 hu.1));
  have sw := mem_ball1.1 (s2 (mem_ball1.2 w1))
  have k1 := dd_tri hu.1 w1 su
  have k2 := dd_tri w1 sw su
  have k3 := s5 w u w1 hu.1
  rw [dd_comm w u] at k3
  have k4 := turn_dist hh hl.1 hzi 1
  rw [Int.cast_one, l3] at k4
  rw [s4, k4] at k2
  rw [s4] at k3
  have k5 : π / h j ≤ π * K := by
    have := H.high j
    rw [div_le_iff₀ hK] at this
    rw [div_le_iff₀ hh]; nlinarith [Real.pi_pos]
  simp only [Int.cast_one, abs_one, mul_one] at k2
  linarith

end Wd

/-- **[Blueprint, 7.12]** the return map contracts on the hull -/
theorem contr (b : ℕ) (K : ℝ) (hK : 0 < K) : ∃ θ < 1, 0 ≤ θ ∧ ∀ (q : ℕ) [NeZero q] (X : Set ℂ)
    (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ)
    (R : ℂ → ℂ)
    (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ), q ≤ b → Wd K X Y h P h₀ P₀ p hX R v a k ι e → ∀ pr G : ℂ
        → ℂ, Self pr → pr 0 = a → (∀ u, ‖u‖ < 1 → gg v (pr u) = p u) → Self G → G 0 = 0 → (∀ u,
        ‖u‖ < 1 → p (G u) = ι (pr u)) →
      ∀ u ∈ Hull h P h₀ P₀ p, Ctr G θ u := by
  obtain ⟨δ, δ0, C, C1, hC⟩ := consts b K hK
  set ρ := 1 / (1 + 1 / 2 * Real.exp (-(2 * π / (1 / (8 * K))))) with hρ
  have e0 := Real.exp_pos (-(2 * π / (1 / (8 * K))))
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
  set B := Real.log (4 / Real.sin (π / 16)) with hB
  obtain ⟨θ, t1, t0, ht⟩ := omit_pt (3 * C + π * K + 2 * B + (2 * C + π * K) + Real.log ((1 + ρ)
      / (1 - ρ)))
  refine ⟨θ, t1, t0, fun q _ X Y h P h₀ P₀ p hX R v a k ι e hqb H pr G h1 h2 h3 g1 g2 g3 u hu => ?_⟩
  obtain ⟨-, -, hN⟩ := hC q X Y h P h₀ P₀ p hX R v a k ι e hqb H
  have : Fact (1 < q) := ⟨H.bd.holes.two_le⟩
  set j := k + 1 with hj
  have hjk : j ≠ k := fun h => one_ne_zero (α := ZMod q) (by simp [hj] at h)
  set i := j + 1 with hi
  have A := H.bd.af_in hER i
  have hh := A.h_pos
  have hzi : ((h i / 2 : ℝ) * I : ℂ).im = h i / 2 := by simp
  have hzS := mid_mem' hh hzi
  have hz'S : ((h i / 16 : ℝ) * I : ℂ) ∈ S (3 * h i / 8) :=
    by change 0 < (_ : ℂ).im ∧ (_ : ℂ).im < _; simp; constructor <;> linarith
  have hz'h : ((h i / 16 : ℝ) * I : ℂ) ∈ S (h i) := S_mono (by linarith) hz'S
  obtain ⟨β, χ, s, b1, b2, b3, b4, b5, b6, b7, s1, s2, s3⟩ := H.sec hjk (t := P i ((h i / 16 : ℝ)
      * I)) (.inr ⟨_, hz'S, rfl⟩)
  -- a point near `u` over the center of the second disk
  obtain ⟨w, w1, w2, w3⟩ := hN (p u) (P i ((h i / 2 : ℝ) * I)) (mem_ball1.1 (H.bd.univ.maps
      (mem_ball1.2 hu.1)).1) (mem_ball1.1 (A.maps hzS).1) (H.bd.hull_fn hER hu) (fun f =>
      H.bd.mid_fn hER (e := some i) hzi) u hu.1 rfl
  obtain ⟨l, hl, l3⟩ := exists_lf A H.bd.univ hzS w1 w2
  have w'1 := hl.1.lt hz'h
  have w'2 : dd u (l ((h i / 16 : ℝ) * I)) ≤ C + B := (dd_tri hu.1 w1 w'1).trans (add_le_add w3
      (by rw [← l3]; exact vert hh hl.1))
  have s0 := s2 0 (mem_ball_self one_pos)
  have hC0 : 0 ≤ C := by linarith
  have B0 : 0 ≤ B := (dd_nonneg (hl.1.lt hzS) w'1).trans (vert hh hl.1)
  have pK : 0 ≤ π * K := by positivity
  obtain ⟨w₂, y1, y2, y3⟩ : ∃ w₂ : ℂ, ‖w₂‖ < 1 ∧ pr w₂ = -s 0 ∧ dd u w₂ ≤ C + B + (2 * C + π * K)
      := by
    have e1 : gg v (pr (l ((h i / 16 : ℝ) * I))) = gg v (s 0) := by rw [h3 _ w'1, hl.2 _ hz'h, s0,
        b7]
    rcases H.gg_eq (h1.lt w'1) (s1.lt (by simp)) e1 with h4 | h4
    · obtain ⟨σ, σ1, σ2, σ3⟩ := H.exists_turn hN h1 h3 hu
      refine ⟨σ (l ((h i / 16 : ℝ) * I)), σ1.lt w'1, by rw [(σ2 _ w'1).2, h4], (dd_tri hu.1 (σ1.lt
          hu.1) (σ1.lt w'1)).trans ?_⟩
      have := σ1.dd hu.1 w'1; linarith
    · exact ⟨_, w'1, h4, by linarith⟩
  -- the inclusion upstairs
  obtain ⟨pT, hT, oT, cT⟩ := H.exists_pT
  have prT : MapsTo pr (ball 0 1) (ball 0 1 \ ⋃ j, Yt ι (Y j)) := fun x hx => ⟨h1.2 hx,
      fun h4 => (H.pr_Y h1 h3 (mem_ball1.1 hx)).2 (by
    obtain ⟨m, hm⟩ := mem_iUnion.1 h4; exact mem_iUnion.2 ⟨m, hm.2⟩)⟩
  obtain ⟨o, o1, o2⟩ := hT.surj oT cT _ (prT (mem_ball_self one_pos))
  obtain ⟨J, J1, J2, J3, J4⟩ := hT.lift pr h1.1 prT 0 (mem_ball_self one_pos) o o1 o2
  have sT : MapsTo (fun x => -s x) (ball 0 1) (ball 0 1 \ ⋃ j, Yt ι (Y j)) :=
      fun x hx => ⟨by rw [mem_ball1, norm_neg]; exact s1.lt (mem_ball1.1 hx), fun h4 => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 h4
    have h5 := H.gg_Yt hm
    rw [Wd.gg_neg, s2 x hx] at h5
    have h6 := H.bd.hole_fn hER h5 ((H.vd_disk i).2.1 (b2 hx))
    have h7 : i = m + 1 := Option.some.inj h6
    have h8 : m = j := (add_right_cancel h7).symm
    rw [h8, s3] at hm
    obtain ⟨y, hy, h9⟩ := hm
    have hyb := b4 (.inl hy : y ∈ D (Y i) (P i) (3 * h i / 8))
    have h10 : gg v (s (χ y)) = gg v (s x) := by rw [show s (χ y) = -s x from h9, Wd.gg_neg]
    rw [s2 _ hyb, s2 x hx] at h10
    have h11 : χ y = x := by rw [← b5 _ hyb, h10, b5 x hx]
    have h9 : s (χ y) = -s x := h9
    rw [h11] at h9
    have h12 : s x = 0 := self_eq_neg.1 h9
    have h13 := s2 x hx
    rw [h12, Wd.gg_zero] at h13
    have h14 := H.bd.hole_fn hER H.crit ((H.vd_disk i).2.1 (h13 ▸ b2 hx))
    exact hjk (add_right_cancel (Option.some.inj h14))⟩
  obtain ⟨ψ, ψ1, ψ2, ψ3, ψ4⟩ := hT.lift (fun x => -s x) s1.1.neg sT 0 (mem_ball_self one_pos)
      (J w₂) (J2 (mem_ball1.2 y1)) (by rw [J3 _ (mem_ball1.2 y1), y2])
  -- the omitted point
  obtain ⟨y, hy⟩ := (H.bd.holes.conn i).nonempty
  have hω := H.hole_in b3 b4 b5 b6 b7 hy
  have hωb := b4 (.inl hy : y ∈ D (Y i) (P i) (3 * h i / 8))
  have Jself : Self J := ⟨J1, J2⟩
  have hom : ∀ x, ‖x‖ < 1 → J x ≠ ψ (χ y) := fun x hx h4 => by
    have h5 := congrArg pT h4
    rw [J3 x (mem_ball1.2 hx), ψ3 _ hωb] at h5
    have h6 := congrArg (gg v) h5
    rw [Wd.gg_neg, h3 x hx, s2 _ hωb, b6 _ (.inl hy)] at h6
    exact H.p_ne hx i (h6 ▸ hy)
  have hdist : dd (J u) (ψ (χ y)) ≤ 3 * C + π * K + 2 * B + (2 * C + π * K) + Real.log ((1 + ρ)
      / (1 - ρ)) := by
    have k1 := dd_tri (Jself.lt hu.1) (Jself.lt y1) (mem_ball1.1 (ψ2 hωb))
    have k2 := Jself.dd hu.1 y1
    have k3 := dd_map ψ1 ψ2 (a := 0) (b := χ y) (by simp) (mem_ball1.1 hωb)
    rw [ψ4] at k3
    have k4 : dd 0 (χ y) ≤ Real.log ((1 + ρ) / (1 - ρ)) := by
      have := mem_ball1.1 hωb
      rw [dd, pd_zero]
      refine Real.log_le_log (div_pos (by positivity) (by linarith)) ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith
  have hJ := ht J (ψ (χ y)) u Jself (mem_ball1.1 (ψ2 hωb)) hom hu.1 hdist
  -- the lift of `ι`
  have ιT : MapsTo ι (ball 0 1 \ ⋃ j, Yt ι (Y j)) (ball 0 1 \ ⋃ j, Y j) := fun x hx => ⟨H.ι_maps
      hx.1, fun h4 => hx.2 (by
    obtain ⟨m, hm⟩ := mem_iUnion.1 h4; exact mem_iUnion.2 ⟨m, mem_ball1.1 hx.1, hm⟩)⟩
  obtain ⟨T, T1, T2, T3, T4⟩ := H.bd.univ.lift (fun x => ι (pT x)) (H.ι_holo.comp hT.diff fun x hx
      => (hT.maps hx).1) (fun x hx => ιT (hT.maps hx)) o o1 0 (mem_ball_self one_pos) (by
    simp only [o2, h2, H.a_zero, H.base])
  have hG : EqOn (fun x => T (J x)) G (ball 0 1) := H.bd.univ.lift_unique (T1.comp J1 J2)
      g1.1 (T2.comp J2) (fun z hz => by
    simp only [T3 _ (J2 hz), J3 z hz, g3 z (mem_ball1.1 hz)]) (mem_ball_self one_pos)
        (by simp only [J4, T4, g2])
  have hc := hJ.post t0 Jself ⟨T1, T2⟩ hu.1
  have hev : (fun x => T (J x)) =ᶠ[𝓝 u] G := hG.eventuallyEq_of_mem (isOpen_ball.mem_nhds
      (mem_ball1.2 hu.1))
  rw [Ctr, hev.deriv_eq, hev.eq_of_nhds] at hc
  exact hc

end MLC.Pt
