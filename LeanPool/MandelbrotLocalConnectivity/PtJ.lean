/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtI
public import LeanPool.MandelbrotLocalConnectivity.PtH

/-! # One bush: the lines, the base point, and the theorem

Package B4 of `notes-review/PartB-blueprint.md`: 7.8, 7.13 and `OneBush'` in the normal form `Wd`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof

noncomputable section
namespace MLC.Pt

/-! ## 1. Strips that follow each other -/

/-- `G` takes the lifted strip `l` to the lifted strip `l'`: `z ↦ z + d` goes to `ζ ↦ ζ + 1`
-/
def Foll (G l l' : ℂ → ℂ) (h h' : ℝ) (d : ℕ) : Prop :=
  ∀ z ∈ S h, ∃ ζ ∈ S h', l' ζ = G (l z) ∧ l' (ζ + 1) = G (l (z + d))

/-- two lifts that agree at one point -/
lemma lift_thr {Ω : Set ℂ} {P p : ℂ → ℂ} {h' m : ℝ} (hp : Univ Ω p) (hm : 0 < m)
    {Λ M l' : ℂ → ℂ} (h1 : DifferentiableOn ℂ Λ (S m)) (h2 : MapsTo Λ (S m) (S h'))
    (M1 : DifferentiableOn ℂ M (S m)) (he : ∀ z ∈ S m, p (M z) = P (Λ z))
    (hl : l' ∈ Lfs p P h') {z₀ : ℂ} (hz : z₀ ∈ S m) (h0 : l' (Λ z₀) = M z₀) :
    ∀ z ∈ S m, l' (Λ z) = M z :=
  by
  have k1 : MapsTo (ds m) (ball 0 1) (S m) := fun u hu => ds_mem hm hu
  have k2 : MapsTo l' (S h') (ball 0 1) := fun z hz => mem_ball1.2 (hl.1.lt hz)
  have key :=
    hp.lift_unique (F := fun u => l' (Λ (ds m u))) (G := fun u => M (ds m u))
      (hl.1.1.comp (h1.comp (ds_diff m) k1) (h2.comp k1)) (M1.comp (ds_diff m) k1)
      ((k2.comp h2).comp k1) (fun u hu => by simp only [hl.2 _ (h2 (k1 hu)), he _ (k1 hu)])
      (cs_mem hm hz) (by simp only [ds_cs hm hz, h0])
  intro z hz
  have := key (cs_mem hm hz)
  simpa only [ds_cs hm hz] using this

/-- `Foll` has to be checked on an open set only -/
lemma foll_ext {G l l' : ℂ → ℂ} {h h' : ℝ} {d : ℕ} (hG : Self G) (hl : Sb h l)
    (hl' : Sb h' l') {W : Set ℂ} (hW : IsOpen W) (hWS : W ⊆ S h) (hne : W.Nonempty)
    (hf : ∀ z ∈ W, ∃ ζ ∈ S h', l' ζ = G (l z) ∧ l' (ζ + 1) = G (l (z + d))) :
    Foll G l l' h h' d :=
  by
  set τ := Function.invFunOn l' (S h') with hτ
  have ad : MapsTo (fun z : ℂ => z + d) (S h) (S h) := fun z hz => by
    simpa using add_int_S hz (d : ℤ)
  have ad1 : MapsTo (fun z : ℂ => z + 1) (S h') (S h') := fun z hz => by
    simpa using add_int_S hz 1
  have lm : MapsTo l (S h) (ball 0 1) := fun z hz => mem_ball1.2 (hl.lt hz)
  have hGl : DifferentiableOn ℂ (fun z => G (l z)) (S h) := hG.1.comp hl.1 lm
  have Gm : MapsTo (fun z => G (l z)) (S h) (l' '' S h') := fun z hz => by
    rw [hl'.2.2]
    exact hG.2 (lm hz)
  have τh : DifferentiableOn ℂ τ (l' '' S h') := inv_holo hl'.1 hl'.2.1 (isOpen_S h')
  have τ1 : ∀ y ∈ l' '' S h', τ y ∈ S h' ∧ l' (τ y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have F1 : DifferentiableOn ℂ (fun z => G (l (z + d))) (S h) := hGl.comp (by fun_prop) ad
  have F2 : DifferentiableOn ℂ (fun z => l' (τ (G (l z)) + 1)) (S h) :=
    hl'.1.comp ((τh.comp hGl Gm).add_const 1) fun z hz => ad1 (τ1 _ (Gm hz)).1
  obtain ⟨w, hw⟩ := hne
  have hev : (fun z => l' (τ (G (l z)) + 1)) =ᶠ[𝓝 w] fun z => G (l (z + d)) :=
    by
    filter_upwards [hW.mem_nhds hw] with z hz
    obtain ⟨ζ, h1, h2, h3⟩ := hf z hz
    have k1 := τ1 _ (Gm (hWS hz))
    rw [show τ (G (l z)) = ζ from hl'.2.1 k1.1 h1 (k1.2.trans h2.symm), h3]
  have key :=
    (F2.analyticOnNhd (isOpen_S h)).eqOn_of_preconnected_of_eventuallyEq
      (F1.analyticOnNhd (isOpen_S h)) (convex_S h).isPreconnected (hWS hw) hev
  exact fun z hz => ⟨_, (τ1 _ (Gm hz)).1, (τ1 _ (Gm hz)).2, key hz⟩

/-- then the middle line of one goes near the middle line of the other -/
lemma foll_near {G l l' : ℂ → ℂ} {h h' C B : ℝ} {d : ℕ} (hG : Self G) (hh : 0 < h)
    (hl : Sb h l) (hf : Foll G l l' h h' d) (hd : π / h * d ≤ C)
    (hB : ∀ z ∈ S h', dd (l' z) (l' (z + 1)) ≤ C → dd (l' z) (l' (z.re + h' / 2 * I)) ≤ B) :
    ∀ e ∈ line l h, ∃ e' ∈ line l' h', dd (G e) e' ≤ B :=
  by
  rintro _ ⟨z, hz, rfl⟩
  have hzS := mid_mem' hh hz
  obtain ⟨ζ, h1, h2, h3⟩ := hf z hzS
  refine ⟨_, ⟨ζ.re + h' / 2 * I, by simp, rfl⟩, ?_⟩
  rw [← h2]
  refine hB ζ h1 ?_
  rw [h2, h3]
  have hzd : z + d ∈ S h := by simpa using add_int_S hzS (d : ℤ)
  have k1 := turn_dist hh hl hz (d : ℤ)
  have k2 := hG.dd (hl.lt hzS) (hl.lt hzd)
  simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] at k1
  linarith

/--
the lift `l` of the strip of `Y (j + 1)` ends, after `pr`, at `Yt ι (Y j)` (not at the other
component of the preimage)
-/
def Ends {q : ℕ} (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (v : ℂ)
    (ι pr l : ℂ → ℂ) (j : ZMod q) : Prop :=
  ∃ Q ⊆ {x : ℂ | ‖x‖ < 1 ∧ gg v x ∈ D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1) / 8)},
    IsPreconnected Q ∧ (Q ∩ Yt ι (Y j)).Nonempty ∧ ∃ z ∈ S (3 * h (j + 1) / 8), pr (l z) ∈ Q

namespace Wd
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y : ZMod q → Set ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q}
  {ι e : ℂ → ℂ} (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e)
include H

/-! ## 2. The lines -/

/-- the strip of `Y (j + 1)` goes to the strip of `Y j` -/
lemma foll_hole {j : ZMod q} {m : ℝ} {s A : ℂ → ℂ} {K₀ : Set ℂ} {x₀ : ℂ}
    (C : Cap Y h P v ι j m s A K₀ x₀) {pr G : ℂ → ℂ} (g1 : Self G)
    (g3 : ∀ u, ‖u‖ < 1 → p (G u) = ι (pr u)) {l : ℂ → ℂ}
    (hl : l ∈ Lfs p (P (j + 1)) (h (j + 1))) {d : ℕ} (hd : 0 < d)
    (hm : ∀ z ∈ S m, (d : ℂ) * z ∈ S (h (j + 1)))
    (hs : ∀ z ∈ S m, s (A z) = pr (l (d * z))) :
    ∃ l' ∈ Lfs p (P j) (h j), Foll G l l' (h (j + 1)) (h j) d :=
  by
  obtain ⟨Λ, a1, a2, a3, a4, -⟩ := H.cap_lift C one_pos
  have lm : ∀ z ∈ S m, ‖l (d * z)‖ < 1 := fun z hz => hl.1.lt (hm z hz)
  have hz := mid_mem' C.pos (z := (m / 2 : ℝ) * I) (by simp)
  set z₀ : ℂ := (m / 2 : ℝ) * I
  have he : ∀ z ∈ S m, p (G (l (d * z))) = P j (Λ z) := fun z hz => by
    rw [g3 _ (lm z hz), a3 z hz, hs z hz]
  obtain ⟨l', hl', h0⟩ :=
    exists_lf (H.bd.af_in hER j) H.bd.univ (a2 hz) (g1.lt (lm _ hz)) (he _ hz)
  have key :=
    lift_thr H.bd.univ C.pos a1 a2 (M := fun z => G (l (d * z)))
      (g1.1.comp (hl.1.1.comp (by fun_prop) hm) fun z hz => mem_ball1.2 (lm z hz)) he hl' hz
      h0
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have dv : ∀ w : ℂ, (d : ℂ) * (w / d) = w := fun w => mul_div_cancel₀ _ hd0
  refine
    ⟨l', hl',
      foll_ext g1 hl.1 hl'.1 (W := (fun w : ℂ => w / d) ⁻¹' S m)
        ((isOpen_S m).preimage (by fun_prop)) (fun w hw => by simpa only [dv] using hm _ hw)
        ⟨d * z₀, by change (d : ℂ) * z₀ / d ∈ S m; rwa [mul_div_cancel_left₀ _ hd0]⟩
        fun w hw => ?_⟩
  have hw : w / d ∈ S m := hw
  have hw1 : w / d + 1 ∈ S m := by simpa using add_int_S hw 1
  refine ⟨_, a2 hw, by rw [key _ hw]; simp only [dv], ?_⟩
  rw [← a4 _ hw, key _ hw1]
  simp only [mul_add, dv, mul_one]

/-- for `j ≠ k` a lift that ends at `Yt ι (Y j)` is the lift in the cap -/
lemma cap_sign {j : ZMod q} (hj : j ≠ k) {pr : ℂ → ℂ} (h1 : Self pr)
    (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) {l : ℂ → ℂ}
    (hl : l ∈ Lfs p (P (j + 1)) (h (j + 1))) (hE : Ends Y h P v ι pr l j) :
    ∃ (s A : ℂ → ℂ) (K₀ : Set ℂ) (x₀ : ℂ),
      Cap Y h P v ι j (3 * h (j + 1) / 8) s A K₀ x₀ ∧
        ∀ z ∈ S (3 * h (j + 1) / 8), s (A z) = pr (l z) :=
  by
  obtain ⟨s, A, K₀, x₀, C, c1, c2, c3, c4⟩ := H.cap_ne hj
  have F := H.bd.af_in hER (j + 1)
  have hh := F.h_pos
  have hS : S (3 * h (j + 1) / 8) ⊆ S (h (j + 1)) := S_mono (by linarith)
  refine ⟨s, A, K₀, x₀, C, ?_⟩
  obtain ⟨Q, Q1, Q2, ⟨y, y1, y2⟩, z₀, z1, z2⟩ := hE
  have oU := inj_open C.self.1 C.inj isOpen_ball
  have hQ : Q ⊆ s '' ball 0 1 :=
    Q2.subset_left_of_subset_union oU (oU.preimage continuous_neg)
      (disjoint_left.2 fun x hx hx' => c4 x hx hx') (fun x hx => c3 x (Q1 hx).1 (Q1 hx).2)
      ⟨y, y1, c2 y2⟩
  have lm : ∀ z ∈ S (3 * h (j + 1) / 8), ‖l z‖ < 1 := fun z hz => hl.1.lt (hS hz)
  have Am := fun z hz => (C.maps (x := z) hz).1
  have hgg : ∀ z ∈ S (3 * h (j + 1) / 8), gg v (s (A z)) = gg v (pr (l z)) := fun z hz => by
    rw [c1 z hz, h3 _ (lm z hz), hl.2 z (hS hz)]
  rcases
    root_eq (convex_S _).isPreconnected (f := fun z => s (A z)) (g := fun z => pr (l z))
      (C.self.1.continuousOn.comp C.holo.continuousOn Am)
      (h1.1.continuousOn.comp (hl.1.1.continuousOn.mono hS) fun z hz =>
        mem_ball1.2 (lm z hz))
      (fun z hz h0 => by
        have h0 : s (A z) = 0 := h0
        have := c1 z hz; rw [h0, gg_zero] at this
        have h5 :=
          H.bd.hole_fn hER H.crit ((H.vd_disk (j + 1)).2.1 (.inr ⟨z, hz, this.symm⟩))
        exact hj (add_right_cancel (Option.some.inj h5)))
      (fun z hz =>
        by
        rcases H.gg_eq (C.self.lt (mem_ball1.1 (Am z hz))) (h1.lt (lm z hz)) (hgg z hz) with
          h2 | h2
        · simp only [h2]
        · simp only [h2]; ring) with
    h4 | h4
  · exact h4
  · exact absurd (h4 z₀ z1 ▸ mem_image_of_mem s (Am z₀ z1)) (c4 _ (hQ z2))

/-- the outer strip goes to the outer strip -/
lemma foll_out {pr G : ℂ → ℂ} (h1 : Self pr) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) (g1 : Self G)
    (g3 : ∀ u, ‖u‖ < 1 → p (G u) = ι (pr u)) {l : ℂ → ℂ} (hl : l ∈ Lfs p P₀ h₀) :
    ∃ l' ∈ Lfs p P₀ h₀, Foll G l l' h₀ h₀ 2 := by
  obtain ⟨T, b1, b2, b3, b4, -⟩ := H.out_lift one_pos
  have Q := H.aX hER
  have F := H.bd.af_out hER
  have hh := Q.h_pos
  have lb : ∀ w ∈ S h₀, ‖l w‖ < 1 := fun w hw => hl.1.lt hw
  -- the translation by `2` does not change the lift
  have two : ∀ w ∈ S h₀, pr (l (w + 2)) = pr (l w) := by
    have ad : MapsTo (fun w : ℂ => w + 1) (S h₀) (S h₀) := fun w hw => by simpa using add_int_S hw 1
    have lm : MapsTo l (S h₀) (ball 0 1) := fun w hw => mem_ball1.2 (lb w hw)
    have k1 : ContinuousOn (fun w => pr (l w)) (S h₀) := h1.1.continuousOn.comp
        hl.1.1.continuousOn lm
    have k2 := root_eq (convex_S h₀).isPreconnected (f := fun w => pr (l (w + 1))) (g :=
        fun w => pr (l w)) (k1.comp (by fun_prop) ad) k1 (fun w hw h0 => by
      have h0 : pr (l (w + 1)) = 0 := h0
      have := h3 _ (lb _ (ad hw)); rw [h0, gg_zero] at this
      exact H.p_ne (lb _ (ad hw)) _ (this ▸ H.crit)) fun w hw => by
        have e1 : gg v (pr (l (w + 1))) = gg v (pr (l w)) := by rw [h3 _ (lb _ (ad hw)),
            h3 _ (lb w hw), hl.2 _ (ad hw), hl.2 w hw, F.period w hw]
        rcases H.gg_eq (h1.lt (lb _ (ad hw))) (h1.lt (lb w hw)) e1 with h2 | h2
        · simp only [h2]
        · simp only [h2]; ring
    intro w hw
    rw [show w + 2 = w + 1 + 1 by ring]
    rcases k2 with k2 | k2
    · exact (k2 _ (ad hw)).trans (k2 w hw)
    · exact (k2 _ (ad hw)).trans (by rw [k2 w hw, neg_neg])
  have dS : ∀ {z : ℂ}, z ∈ S (hX / 4) → 2 * z ∈ S (hX / 2) := fun {z} hz => by
    have h1 := hz.1; have h2 := hz.2
    change 0 < (_ : ℂ).im ∧ (_ : ℂ).im < _
    rw [show (2 * z).im = 2 * z.im by simp]; constructor <;> linarith
  have dS' : ∀ {z : ℂ}, z ∈ S (hX / 4) → 2 * z ∈ S hX := fun {z} hz => half_sub hh (dS hz)
  set M : ℂ → ℂ := fun z => l (T (2 * z)) with hM
  set A : ℂ → ℂ := fun z => pr (M z) with hA
  have hm : 0 < hX / 4 := by linarith
  have M0 : ∀ z ∈ S (hX / 4), ‖M z‖ < 1 := fun z hz => lb _ (b2 (dS' hz))
  have M1 : DifferentiableOn ℂ M (S (hX / 4)) := hl.1.1.comp (b1.comp (by fun_prop)
      fun z hz => dS' hz) fun z hz => b2 (dS' hz)
  have M2 : ∀ z ∈ S (hX / 4), p (M z) = R (2 * z) := fun z hz => by rw [hM, hl.2 _ (b2 (dS' hz)),
      b3 _ (dS' hz)]
  have A1 : DifferentiableOn ℂ A (S (hX / 4)) := h1.1.comp M1 fun z hz => mem_ball1.2 (M0 z hz)
  have A0 : ∀ z ∈ S (hX / 4), ‖A z‖ < 1 := fun z hz => h1.lt (M0 z hz)
  have A2 : ∀ z ∈ S (hX / 4), gg v (A z) = R (2 * z) := fun z hz => by rw [hA, h3 _ (M0 z hz),
      M2 z hz]
  have Tp : ∀ z ∈ S (hX / 4), T (2 * (z + 1)) = T (2 * z) + 2 := fun z hz => by
    have := equi_int b4 2 _ (dS' hz)
    rw [show 2 * (z + 1) = 2 * z + ((2 : ℤ) : ℂ) by push_cast; ring, this]; norm_num
  have Ap : ∀ z ∈ S (hX / 4), A (z + 1) = A z := fun z hz => by simp only [hA, hM]; rw [Tp z hz,
      two _ (b2 (dS' hz))]
  have An : ∀ z ∈ S (hX / 4), A z ≠ 0 := fun z hz h0 => by
    have := A2 z hz; rw [h0, gg_zero] at this
    exact (Q.maps (dS' hz)).2 (this ▸ H.holes _ H.crit)
  have ιX : ∀ z ∈ S (hX / 4), ι (A z) ∉ X := fun z hz h => (Q.maps (dS' hz)).2 (A2 z hz ▸ H.ι_sub
      _ (A0 z hz) h)
  have hy : hX / 4 / 2 ∈ Ioo 0 (hX / 4) := ⟨by linarith, by linarith⟩
  have ho : 2 * (hX / 4 / 2) ∈ Ioo 0 hX := ⟨by linarith, by linarith⟩
  have cA := cv_cont A1.continuousOn hy
  have cp := cv_loop Ap hy
  have b00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have wA : wind (cv A (hX / 4 / 2)) 0 = 1 := by
    have mi : InjOn (mob v) (ball 0 1) := fun x hx y hy e => by
      have := congrArg (mob (-v)) e
      rwa [mob_mob_neg H.v_lt (mem_ball1.1 hx), mob_mob_neg H.v_lt (mem_ball1.1 hy)] at this
    have mh := differentiableOn_mob H.v_lt
    have k1 := wind_mul cA.continuousOn cA.continuousOn (fun t _ => An _ (line_mem hy t))
        (fun t _ => An _ (line_mem hy t))
    have k2 := wind_comp mh (x₀ := 0) (by simp) (fun x hx e => mi (mem_ball1.2 hx) b00 e)
        (Koebe.deriv_ne_zero_of_injOn isOpen_ball mh mi b00) (c := fun t => cv A (hX / 4 / 2)
        t * cv A (hX / 4 / 2) t)
      (cA.mul cA).continuousOn (fun t _ => ⟨by
        have := sq_lt (A0 _ (line_mem hy t)); rwa [sq] at this, mul_ne_zero (An _ (line_mem hy t))
            (An _ (line_mem hy t))⟩) (by rw [cp])
    obtain ⟨N, m1, m2, m3⟩ := outer_log Q H.ring.inj H.cont.cpt H.sub (H.holes _ H.crit)
    have k3 : wind (fun t => mob v (cv A (hX / 4 / 2) t * cv A (hX / 4 / 2) t)) (mob v 0) = 2 := by
      rw [mob_zero]
      refine wind_of (L := fun t : ℝ => N ((2 * t : ℝ) + (2 * (hX / 4 / 2) : ℝ) * I))
          ((cv_cont m1 ho).comp (continuous_const.mul continuous_id)).continuousOn (fun t _ => ?_)
          ?_
      · rw [m2 _ (line_mem ho (2 * t))]
        have := A2 _ (line_mem hy t)
        rw [gg, sq] at this
        rw [show ((2 * t : ℝ) : ℂ) + (2 * (hX / 4 / 2) : ℝ) * I = 2 * (t + (hX / 4 / 2 : ℝ) * I)
            by push_cast; ring, ← this]; rfl
      · have q0 := line_mem ho (2 * 0); have q1 := line_mem ho (2 * 0 + 1)
        have r0 := m3 _ q0
        rw [show ((2 * 0 : ℝ) : ℂ) + (2 * (hX / 4 / 2) : ℝ) * I + 1 = ((2 * 0 + 1 : ℝ) : ℂ)
            + (2 * (hX / 4 / 2) : ℝ) * I by push_cast; ring] at r0
        have r1 := m3 _ q1
        rw [show ((2 * 0 + 1 : ℝ) : ℂ) + (2 * (hX / 4 / 2) : ℝ) * I + 1 = ((2 * 1 : ℝ) : ℂ)
            + (2 * (hX / 4 / 2) : ℝ) * I by push_cast; ring] at r1
        rw [r1, r0]; ring
    rw [k2, k1, ← two_mul] at k3
    linear_combination k3 / 2
  have ιA : DifferentiableOn ℂ (fun z => ι (A z)) (S (hX / 4)) := H.ι_holo.comp A1 fun z hz =>
      mem_ball1.2 (A0 z hz)
  have ιb : ∀ z ∈ S (hX / 4), ‖ι (A z)‖ < 1 := fun z hz => mem_ball1.1 (H.ι_maps (mem_ball1.2 (A0
      z hz)))
  have wc : wind (cv (fun z => ι (A z)) (hX / 4 / 2)) (ι 0) = 1 := by
    rw [← wA]
    exact wind_comp H.ι_holo (by simp) (fun x hx e => (H.inj_X (by simp) hx (H.holes _ H.ι_crit)
        e.symm).symm) (Koebe.deriv_ne_zero_of_injOn H.N_open (H.ι_holo.mono H.N_sub)
        H.ι_inj (.inl (H.Yt_sub k H.crit_mem))) (c := cv A (hX / 4 / 2))
      cA.continuousOn (fun t _ => ⟨A0 _ (line_mem hy t), An _ (line_mem hy t)⟩) cp
  obtain ⟨L, l1, l2, l3, l4, -⟩ := turn_out hER F H.bd.outer.inj H.bd.ycpt (iUnion_subset H.holes)
      H.cont H.sub (mem_iUnion.2 ⟨k, H.ι_crit⟩) (cv_cont ιA.continuousOn hy).continuousOn (cv_loop
      (fun z hz => by simp only [Ap z hz]) hy)
    (fun t _ => ⟨ιb _ (line_mem hy t), ιX _ (line_mem hy t)⟩) wc one_pos
  obtain ⟨Λ, a1, a2, a3, a4, -⟩ := ring_lift F hm (B := fun z => ι (A z)) ιA (fun z hz =>
      ⟨mem_ball1.2 (ιb z hz), fun h => ιX z hz (iUnion_subset H.holes h)⟩) (fun z hz => by simp
      only [Ap z hz]) l1 l2 l3 l4
  have hz := mid_mem' hm (z := (hX / 4 / 2 : ℝ) * I) (by simp)
  set z₀ : ℂ := (hX / 4 / 2 : ℝ) * I
  have he : ∀ z ∈ S (hX / 4), p (G (M z)) = P₀ (Λ z) := fun z hz => by rw [g3 _ (M0 z hz), a3 z hz]
  obtain ⟨l', hl', h0⟩ := exists_lf F H.bd.univ (a2 hz) (g1.lt (M0 _ hz)) (he _ hz)
  have key := lift_thr H.bd.univ hm a1 a2 (M := fun z => G (M z)) (g1.1.comp M1 fun z hz =>
      mem_ball1.2 (M0 z hz)) he hl' hz h0
  have Ti : InjOn (fun z => T (2 * z)) (S (hX / 4)) := fun z hz w hw e => by
    have e : T (2 * z) = T (2 * w) := e
    obtain ⟨n, hn⟩ := H.ring.inj _ (dS hz) _ (dS hw) (by rw [← b3 _ (dS' hz), e, b3 _ (dS' hw)])
    rw [hn, equi_int b4 n _ (dS' hz)] at e
    have hn0 : (n : ℂ) = 0 := by linear_combination -e
    rw [hn0, add_zero] at hn
    exact (mul_left_cancel₀ two_ne_zero hn).symm
  refine ⟨l', hl', foll_ext g1 hl.1 hl'.1 (W := (fun z => T (2 * z)) '' S (hX / 4))
      (inj_open (b1.comp (by fun_prop) fun z hz => dS' hz) Ti (isOpen_S _))
      (by rintro _ ⟨z, hz, rfl⟩; exact b2 (dS' hz)) ⟨_, mem_image_of_mem _ hz⟩ ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : z + 1 ∈ S (hX / 4) := by simpa using add_int_S hz 1
  refine ⟨_, a2 hz, key z hz, ?_⟩
  rw [← a4 z hz, key _ hz1]
  simp only [hM]; rw [Tp z hz]; norm_num

/-! ## 3. The base point -/

lemma half_ne {i j : ZMod q} (h : i = j + 1) : j ≠ i := by
  have : Fact (1 < q) := ⟨H.bd.holes.two_le⟩
  rintro rfl
  exact one_ne_zero (α := ZMod q) (by simp at h)

lemma zero_Y : (0 : ℂ) ∉ ⋃ j, Y j := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact H.p_ne (u := 0) (by simp) j (by rwa [H.base])

/-- **[Blueprint, 7.8]** the base point is not low in a funnel -/
lemma base_low {κ C : ℝ}
    (hκ :
      ∀ h,
        0 < h →
          h ≤ C →
            ∀ q,
              Sb h q →
                ∀ z ∈ S h, dd (q z) (q (z + 1)) ≤ π * (6 * K) → κ ≤ Real.sin (π * z.im / h))
    (hC : ∀ e, allh h h₀ e ≤ C) {f : Option (ZMod q)} {ζ : ℂ} (hζ : ζ ∈ S (allh h h₀ f / 2))
    (h0 : allP P P₀ f ζ = 0) : κ ≤ Real.sin (π * ζ.im / allh h h₀ f) :=
  by
  have hK := H.Kpos
  have hh := H.bd.hpos f
  have low :
    ∀ {m : ℝ},
      1 / (6 * K) ≤ m →
        ∀ {Λ : ℂ → ℂ},
          DifferentiableOn ℂ Λ (S m) →
            MapsTo Λ (S m) (S (allh h h₀ f)) →
              (∀ z ∈ S m, Λ (z + 1) = Λ z + 1) →
                (∃ z ∈ S m, z.im = m / 2 ∧ (Λ z).im ≤ ζ.im) →
                  κ ≤ Real.sin (π * ζ.im / allh h h₀ f) :=
    by
    rintro m hm Λ a1 a2 a4 ⟨z, z1, z2, z3⟩
    have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
    have k1 := equi_move hm0 a1 a2 a4 (sb_cs hh) z2 1
    simp only [Int.cast_one, abs_one, mul_one] at k1
    have k2 : π / m ≤ π * (6 * K) :=
      by
      rw [div_le_iff₀ (by positivity)] at hm
      rw [div_le_iff₀ hm0]; nlinarith [Real.pi_pos]
    refine
      (hκ _ hh (hC f) _ (sb_cs hh) _ (a2 z1) (k1.trans k2)).trans
        (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_)
    · have : 0 ≤ π * (Λ z).im / allh h h₀ f :=
        div_nonneg (mul_nonneg Real.pi_pos.le (a2 z1).1.le) hh.le
      linarith [Real.pi_pos]
    · rw [div_le_iff₀ hh]; nlinarith [hζ.2, Real.pi_pos]
    · gcongr
  rcases f with _ | j
  · obtain ⟨Λ, a1, a2, a3, a4, a5⟩ := H.out_lift hζ.1
    refine low (H.ringh.trans' ?_) a1 a2 a4 (a5 ζ (half_sub hh hζ) le_rfl ?_)
    · gcongr; linarith
    · rw [show P₀ ζ = 0 from h0]; exact H.zero
  · have h0 : P j ζ = 0 := h0
    have omit' :
      ∀ {m : ℝ} {s A : ℂ → ℂ} {K₀ : Set ℂ} {x₀ : ℂ},
        Cap Y h P v ι j m s A K₀ x₀ → ∀ ξ ∈ ball (0 : ℂ) 1 \ K₀, ι (s ξ) ≠ P j ζ :=
      fun {m s A K₀ x₀} C ξ hξ e1 =>
      by
      have e2 :=
        H.inj_X H.a_lt (C.self.lt (mem_ball1.1 hξ.1)) (by rw [H.a_zero]; exact H.zero)
          (by rw [H.a_zero, e1, h0])
      have e3 := (H.vd_disk (j + 1)).2.1 (C.val ξ hξ.1)
      rw [← e2, H.gg_a] at e3
      obtain ⟨w, w1, w2⟩ := fn_out e3 H.zero_Y
      have := (H.bd.closed_embed hER (e := some j) hζ.1 hζ.2.le w1 (h0.trans w2.symm)).1
      exact H.half_ne rfl (Option.some.inj this)
    have hj := H.high (j + 1)
    have e6 : 1 / (6 * K) = 1 / K / 6 := by field_simp
    have k0 : 0 < 1 / K := by positivity
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨pr, h1, -, h3⟩ := H.exists_pr
      have F := H.bd.af_in hER (j + 1)
      have hz := Funnel.mid_mem F.h_pos
      have hne : (ball 0 1 \ ⋃ j, Y j : Set ℂ).Nonempty := ⟨_, F.maps hz⟩
      obtain ⟨u, u1, u2⟩ :=
        H.bd.univ.surj H.bd.holes.isOpen (H.bd.holes.preconn hER) _ (F.maps hz)
      obtain ⟨l, hl, -⟩ := exists_lf F H.bd.univ hz (mem_ball1.1 u1) u2
      obtain ⟨s, A, K₀, x₀, C, -⟩ := H.cap_eq h1 h3 hl
      obtain ⟨Λ, a1, a2, a3, a4, a5⟩ := H.cap_lift C hζ.1
      exact low (by rw [e6]; linarith) a1 a2 a4 (a5 ζ (half_sub hh hζ) le_rfl (omit' C))
    · obtain ⟨s, A, K₀, x₀, C, -⟩ := H.cap_ne hjk
      obtain ⟨Λ, a1, a2, a3, a4, a5⟩ := H.cap_lift C hζ.1
      exact low (by rw [e6]; linarith) a1 a2 a4 (a5 ζ (half_sub hh hζ) le_rfl (omit' C))

end Wd

/-! ## 4. The theorem -/

/--
**One bush** (`OneBush'` of the blueprint, in the normal form `Wd`), with all constants from `b`
and `K`: sizes and heights; the base point is near the hull and not near the holes; the return map
`G` contracts on the hull and takes middle lines near middle lines. (A bush has `q ≥ 2` petals,
each with one bush of the next level: `H.bd.holes.two_le`, `Pt.two_le_q`; so `q = 1` does not
occur.)
-/
theorem oneBush (b : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ C θ : ℝ,
      0 < C ∧
        0 ≤ θ ∧
          θ < 1 ∧
            ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ)
              (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ)
              (k : ZMod q) (ι e : ℂ → ℂ),
              q ≤ b →
                Wd K X Y h P h₀ P₀ p hX R v a k ι e →
                  (∀ j, 1 / C ≤ diam (Y j) ∧ h j ≤ C) ∧
                    h₀ ≤ C ∧
                      (∃ o ∈ Hull h P h₀ P₀ p, dd 0 o ≤ C) ∧
                        ball 0 (1 / C) ⊆ ball 0 1 \ ⋃ j, Y j ∧
                          ∃ G pr : ℂ → ℂ,
                            Self G ∧
                              G 0 = 0 ∧
                                Self pr ∧
                                  pr 0 = a ∧
                                    (∀ u,
                                        ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) ∧
                                      (∀ u ∈ Hull h P h₀ P₀ p, Ctr G θ u) ∧
                                        (∀ j,
                                            ∀ l ∈ Lfs p (P (j + 1)) (h (j + 1)),
                                              (j ≠ k → Ends Y h P v ι pr l j) →
                                                ∃ l' ∈ Lfs p (P j) (h j),
                                                  Foll G l l' (h (j + 1)) (h j)
                                                      (if j = k then 2 else 1) ∧
                                                    ∀ e ∈ line l (h (j + 1)),
                                                      ∃ e' ∈ line l' (h j),
                                                        dd (G e) e' ≤ C) ∧
                                          ∀ l ∈ Lfs p P₀ h₀,
                                            ∃ l' ∈ Lfs p P₀ h₀,
                                              Foll G l l' h₀ h₀ 2 ∧
                                                ∀ e ∈ line l h₀,
                                                  ∃ e' ∈ line l' h₀, dd (G e) e' ≤ C :=
  by
  obtain ⟨δ, δ0, C₀, C1, hC⟩ := consts b K hK
  obtain ⟨θ, t1, t0, ht⟩ := contr b K hK
  obtain ⟨κ, κ0, hκ⟩ := mid_sin (π * (6 * K)) C₀
  obtain ⟨B, hB⟩ := mid (2 * (π * K)) C₀
  have pK : 0 < π * K := by positivity
  set τ := min (1 / (4 * K)) (κ / (π * K)) with hτ
  have τ0 : 0 < τ := lt_min (by positivity) (by positivity)
  set r := 1 / 2 * Real.exp (-(2 * π / τ)) * δ with hr
  have r0 : 0 < r := by positivity
  have i1 : 0 < 1 / δ := by positivity
  have i2 : 0 < 1 / r := by positivity
  set A := Real.log (4 / κ) with hA
  set C := C₀ + |A| + |B| + 1 / δ + 1 / r with hCd
  have a1 := abs_nonneg A; have a2 := abs_nonneg B
  have C0 : 0 < C := by linarith
  refine ⟨C, θ, C0, t0, t1, fun q _ X Y h P h₀ P₀ p hX R v a k ι e hqb H => ?_⟩
  obtain ⟨c1, c2, -⟩ := hC q X Y h P h₀ P₀ p hX R v a k ι e hqb H
  have hup : ∀ f, allh h h₀ f ≤ C₀ := fun f => (c2 f).2
  have low :
    ∀ {f : Option (ZMod q)} {ζ : ℂ},
      ζ ∈ S (allh h h₀ f / 2) → allP P P₀ f ζ = 0 → κ ≤ Real.sin (π * ζ.im / allh h h₀ f) :=
    fun hζ h0 => H.base_low hκ hup hζ h0
  have turn : ∀ (f : Option (ZMod q)) (d : ℕ), d ≤ 2 → π / allh h h₀ f * d ≤ 2 * (π * K) :=
    fun f d hd => by
    have hh := H.bd.hpos f
    have k1 : π / allh h h₀ f ≤ π * K :=
      by
      have := (c2 f).1
      rw [div_le_iff₀ hK] at this
      rw [div_le_iff₀ hh]; nlinarith [Real.pi_pos]
    have k2 : (d : ℝ) ≤ 2 := by exact_mod_cast hd
    calc
      _ ≤ π * K * 2 := mul_le_mul k1 k2 (Nat.cast_nonneg _) pK.le
      _ = _ := by ring
  have near :
    ∀ (f : Option (ZMod q)) {l' : ℂ → ℂ},
      Sb (allh h h₀ f) l' →
        ∀ z ∈ S (allh h h₀ f),
          dd (l' z) (l' (z + 1)) ≤ 2 * (π * K) →
            dd (l' z) (l' (z.re + (allh h h₀ f : ℝ) / 2 * I)) ≤ C :=
    fun f l' hl' z hz hd =>
    (hB _ (H.bd.hpos f) (hup f) l' hl' z hz hd).trans (by linarith [le_abs_self B])
  refine
    ⟨fun j => ⟨?_, (hup (some j)).trans (by linarith)⟩, (hup none).trans (by linarith), ?_,
      ?_, ?_⟩
  · refine le_trans ?_ (c1 j)
    rw [div_le_iff₀ C0]
    have : δ * (1 / δ) = 1 := by field_simp
    nlinarith
  · -- the base point
    by_cases h0 : ∃ f, (0 : ℂ) ∈ Fn Y h P h₀ P₀ f
    · obtain ⟨f, hf⟩ := h0
      obtain ⟨ζ, z1, z2⟩ := fn_out hf H.zero_Y
      have hh := H.bd.hpos f
      have z3 := half_sub hh z1
      obtain ⟨l, hl, l0⟩ :=
        exists_lf ((H.bd.sys hER).af f) H.bd.univ z3 (u := 0) (by simp) (by rw [H.base, z2])
      refine
        ⟨l (ζ.re + (allh h h₀ f : ℝ) / 2 * I), H.bd.line_hull hER hl ⟨_, by simp, rfl⟩, ?_⟩
      rw [← l0, dd_sb hh hl.1 z3 (by constructor <;> simp <;> linarith)]
      exact (near_mid hh z3 κ0 (low z1 z2)).trans (by linarith [le_abs_self A])
    · push Not at h0
      exact ⟨0, H.bd.fn_hull (by simp) (by rwa [H.base]), by rw [dd_self]; exact C0.le⟩
  · -- the ball
    intro x hx
    have hxC : ‖x‖ < 1 / C := by simpa using hx
    have hC1 : 1 / C ≤ 1 := by rw [div_le_one C0]; linarith
    refine ⟨mem_ball1.2 (hxC.trans_le hC1), fun h1 => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    have hh := H.bd.hpos (some j)
    obtain ⟨t, t0, t1, t2, t3⟩ :
      ∃ t, τ ≤ t ∧ 0 < t ∧ t < h j / 2 ∧ (0 : ℂ) ∉ D (Y j) (P j) t :=
      by
      by_cases h0 : (0 : ℂ) ∈ Fn Y h P h₀ P₀ (some j)
      · obtain ⟨ζ, z1, z2⟩ := fn_out h0 H.zero_Y
        have hs := low z1 z2
        have h5 : 0 ≤ π * ζ.im / allh h h₀ (some j) :=
          div_nonneg (mul_nonneg Real.pi_pos.le z1.1.le) hh.le
        refine ⟨ζ.im, (min_le_right _ _).trans ?_, z1.1, z1.2, ?_⟩
        · have h6 := hs.trans (Real.sin_le h5)
          have h7 := (c2 (some j)).1
          rw [le_div_iff₀ hh] at h6
          rw [div_le_iff₀ hK] at h7
          rw [div_le_iff₀ pK]
          nlinarith [mul_le_mul_of_nonneg_left h7 κ0.le,
            mul_le_mul_of_nonneg_right h6 hK.le]
        · rintro (h8 | ⟨w, w1, w2⟩)
          · exact H.zero_Y (mem_iUnion.2 ⟨j, h8⟩)
          · obtain ⟨-, n, hn⟩ :=
              H.bd.closed_embed hER (e := some j) (f := some j) z1.1 z1.2.le (w := w)
                ⟨w1.1, w1.2.trans z1.2⟩ (z2.trans w2.symm)
            have := w1.2; rw [hn] at this; simp at this
      · have h7 := (c2 (some j)).1
        have e4 : 1 / (4 * K) = 1 / K / 4 := by field_simp
        have h7 : 1 / K ≤ h j := h7
        have hh : 0 < h j := hh
        exact
          ⟨h j / 4, (min_le_left _ _).trans (by rw [e4]; linarith), by linarith, by
            linarith, fun h8 => h0 (D_mono (by linarith) h8)⟩
    have h1 := hole_dist (H.bd.inner j) t1 t2 hj t3
    rw [zero_sub, norm_neg] at h1
    have h2 : r ≤ 1 / 2 * Real.exp (-(2 * π / t)) * diam (Y j) :=
      by
      rw [hr]
      refine mul_le_mul ?_ (c1 j) δ0.le (by positivity)
      gcongr
    have h3 : 1 / C ≤ r := by
      rw [div_le_iff₀ C0]
      have : r * (1 / r) = 1 := by field_simp
      nlinarith
    linarith
  · obtain ⟨pr, p1, p2, p3⟩ := H.exists_pr
    obtain ⟨G, g1, g2, g3⟩ := H.exists_G p1 p2 p3
    refine
      ⟨G, pr, g1, g2, p1, p2, fun u hu => ⟨p3 u hu, g3 u hu⟩,
        ht q X Y h P h₀ P₀ p hX R v a k ι e hqb H pr G p1 p2 p3 g1 g2 g3, fun j l hl hE =>
        ?_, fun l hl => ?_⟩
    · have hh : 0 < h (j + 1) := H.bd.hpos (some (j + 1))
      obtain ⟨l', hl', hf⟩ :
        ∃ l' ∈ Lfs p (P j) (h j), Foll G l l' (h (j + 1)) (h j) (if j = k then 2 else 1) :=
        by
        by_cases hj : j = k
        · subst hj
          obtain ⟨s, A, K₀, x₀, Ca, hs⟩ := H.cap_eq p1 p3 hl
          rw [ite_eq_left rfl]
          refine H.foll_hole Ca g1 g3 hl two_pos (fun z hz => ?_) (fun z hz => ?_)
          · have h1 := hz.1; have h2 := hz.2
            change 0 < (_ : ℂ).im ∧ (_ : ℂ).im < _
            rw [show (((2 : ℕ) : ℂ) * z).im = 2 * z.im by simp]
            constructor <;> linarith
          · rw [hs z hz]
            norm_num
        · obtain ⟨s, A, K₀, x₀, Ca, hs⟩ := H.cap_sign hj p1 p3 hl (hE hj)
          rw [ite_eq_right hj]
          exact
            H.foll_hole Ca g1 g3 hl one_pos
              (fun z hz => by rw [Nat.cast_one, one_mul]; exact S_mono (by linarith) hz)
              fun z hz => by rw [hs z hz, Nat.cast_one, one_mul]
      exact
        ⟨l', hl', hf,
          foll_near g1 hh hl.1 hf (turn (some (j + 1)) _ (by split_ifs <;> norm_num))
            (near (some j) hl'.1)⟩
    · obtain ⟨l', hl', hf⟩ := H.foll_out p1 p3 g1 g3 hl
      exact
        ⟨l', hl', hf,
          foll_near g1 (H.bd.hpos none) hl.1 hf (turn none 2 le_rfl) (near none hl'.1)⟩

end MLC.Pt
