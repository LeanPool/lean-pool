/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuS
public import LeanPool.MandelbrotLocalConnectivity.BuE
public import LeanPool.MandelbrotLocalConnectivity.PtZG
public import LeanPool.MandelbrotLocalConnectivity.PwB

/-! # Paths of bounded hyperbolic length class, II: the upper end of the disk

`p` = the universal covering of the disk less some holes in the continuum `X`, `E` = the
coordinate of the ring around `X`, from `X` up. Two points `a`, `b` at bounded distance from `0`
in the disk of `p`, both over the disk `{height < t / 2}`, are joined by a path over the disk
`{height < t}` of bounded length in this smaller disk:
`push`. The path is moved down, `Im z ↦ min (Im z) (t / 2)` in the ring. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re

noncomputable section
namespace MLC.Bus

lemma le_dd {z : ℂ} (hz : ‖z‖ < 1) : ‖z‖ ≤ dd 0 z := by
  have h0 := norm_nonneg z
  rw [← Real.exp_le_exp, exp_dd_zero hz, Pick.E]
  have h1 := Real.add_one_le_exp (-‖z‖)
  have h2 : Real.exp ‖z‖ * Real.exp (-‖z‖) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos ‖z‖
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- a map of the disk to a strip moves the points of a smaller disk by a bounded amount -/
lemma strip_move {H : ℝ} (hH : 0 < H) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (S H)) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : ‖f z - f 0‖ ≤ H :=
  by
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball1.2 (by linarith)
  have h :=
    borelCaratheodory_zero (f := fun z => I * (f z - f 0)) (M := H) (R := 1) hH
      (by fun_prop)
      (fun w hw => by
        have h1 := (hm hw).1;
        have h2 := (hm (mem_ball_self one_pos : (0 : ℂ) ∈ ball (0 : ℂ) 1)).2
        simp only [mem_ofPred_eq, mul_re, I_re, I_im, sub_im, zero_mul, one_mul, zero_sub];
        linarith)
      one_pos hz' (by simp)
  rw [norm_mul, norm_I, one_mul] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg z]

/-- the map that moves the ring down -/
def dn (s : ℝ) (z : ℂ) : ℂ := z.re + (min z.im s : ℝ) * I

lemma dn_im (s : ℝ) (z : ℂ) : (dn s z).im = min z.im s := by simp [dn]
lemma dn_re (s : ℝ) (z : ℂ) : (dn s z).re = z.re := by simp [dn]
lemma dn_id {s : ℝ} {z : ℂ} (h : z.im ≤ s) : dn s z = z := by apply Complex.ext <;> simp [dn, h]
lemma dn_add (s : ℝ) (z : ℂ) (n : ℤ) : dn s (z + n) = dn s z + n := by
  apply Complex.ext <;> simp [dn]

/--
bounded distance in a strip, for points at bounded heights and bounded horizontal distance
-/
lemma sd_bdd {τ x₀ a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : b < τ) :
    ∃ D : ℝ,
      ∀ z w : ℂ, z.im ∈ Icc a b → w.im ∈ Icc a b → |z.re - w.re| ≤ x₀ → sd τ z w ≤ D :=
  by
  set Q : Set (ℂ × ℂ) :=
    ((fun q : ℝ × ℝ => (q.2 * I : ℂ)) '' (Icc 0 0 ×ˢ Icc a b)) ×ˢ
      ((fun q : ℝ × ℝ => (q.1 + q.2 * I : ℂ)) '' (Icc (-x₀) x₀ ×ˢ Icc a b)) with
    hQ
  have cQ : IsCompact Q :=
    ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).prod
      ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop))
  have mS : ∀ {z : ℂ}, z.im ∈ Icc a b → z ∈ S τ := fun h =>
    ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have sQ : Q ⊆ S τ ×ˢ S τ :=
    by
    rintro ⟨_, _⟩ ⟨⟨q, hq, rfl⟩, ⟨q', hq', rfl⟩⟩
    exact ⟨mS (by simpa using hq.2), mS (by simpa using hq'.2)⟩
  have cc := (cs_diff hτ).continuousOn
  have hc : ContinuousOn (fun x : ℂ × ℂ => sd τ x.1 x.2) Q :=
    by
    have h1 : ContinuousOn (fun x : ℂ × ℂ => cs τ x.1) (S τ ×ˢ S τ) :=
      cc.comp continuousOn_fst fun x hx => (mem_prod.1 hx).1
    have h2 : ContinuousOn (fun x : ℂ × ℂ => cs τ x.2) (S τ ×ˢ S τ) :=
      cc.comp continuousOn_snd fun x hx => (mem_prod.1 hx).2
    exact
      (ContinuousOn.comp dd_continuousOn (h1.prodMk h2) fun x hx =>
            ⟨cs_mem hτ (mem_prod.1 hx).1, cs_mem hτ (mem_prod.1 hx).2⟩).mono
        sQ
  obtain ⟨D, hD⟩ := cQ.bddAbove_image hc
  refine
    ⟨D, fun z w hz hw hzw => ?_⟩
      -- translation
  have tr : ∀ {u v : ℂ} (r : ℝ), u ∈ S τ → v ∈ S τ → sd τ (u + r) (v + r) ≤ sd τ u v :=
    fun {u v} r hu hv =>
    hol_sd hτ hτ (Φ := fun z => z + r) (by fun_prop)
      (fun z hz => ⟨by simpa using hz.1, by simpa using hz.2⟩) hu hv
  have e1 : ((z.im : ℂ) * I) + (z.re : ℝ) = z := by apply Complex.ext <;> simp
  have e2 : (((w.re - z.re : ℝ) : ℂ) + w.im * I) + (z.re : ℝ) = w := by
    apply Complex.ext <;> simp
  have h1 :=
    tr (u := (z.im : ℂ) * I) (v := ((w.re - z.re : ℝ) : ℂ) + w.im * I) z.re
      (mS (by simpa using hz)) (mS (by simpa using hw))
  rw [e1, e2] at h1
  refine
    h1.trans
      (hD
        ⟨(_, _), ⟨⟨(0, z.im), ⟨by simp, hz⟩, rfl⟩, ⟨(w.re - z.re, w.im), ⟨?_, hw⟩, rfl⟩⟩,
          rfl⟩)
  rw [abs_sub_comm] at hzw; exact abs_le.1 hzw

/-- the universal covering and the ring of one disk -/
structure Ecv (X Ω : Set ℂ) (p E : ℂ → ℂ) (H : ℝ) : Prop where
  univ : Univ Ω p
  opn : IsOpen Ω
  sub : Ω ⊆ ball 0 1
  co : ball 0 1 \ X ⊆ Ω
  ac : AC X (ball 0 1 \ X) E H
  col : Collar X E H
  xsub : X ⊆ ball 0 1

section
variable {X Ω : Set ℂ} {p E : ℂ → ℂ} {H : ℝ} (V : Ecv X Ω p E H)
include V

/-- the lifts of the ring to the universal covering -/
lemma Ecv.rl {z₀ u : ℂ} (hz : z₀ ∈ S H) (hu : ‖u‖ < 1) (he : p u = E z₀) :
    ∃ lam : ℂ → ℂ,
      DifferentiableOn ℂ lam (S H) ∧
        MapsTo lam (S H) (ball 0 1) ∧ (∀ z ∈ S H, p (lam z) = E z) ∧ lam z₀ = u :=
  by
  have hh := V.ac.h_pos
  obtain ⟨F, f1, f2, f3, f4⟩ :=
    V.univ.lift (fun x => E (ds H x)) (V.ac.diff.comp (ds_diff H) fun x hx => ds_mem hh hx)
      (fun x hx => V.co (V.ac.maps (ds_mem hh hx))) (cs H z₀) (cs_mem hh hz) u
      (mem_ball1.2 hu) (by rw [ds_cs hh hz, he])
  exact
    ⟨fun z => F (cs H z), f1.comp (cs_diff hh) fun z hz => cs_mem hh hz, fun z hz =>
      f2 (cs_mem hh hz), fun z hz => by rw [f3 _ (cs_mem hh hz), ds_cs hh hz], f4⟩

lemma Ecv.rl_eq {l₁ l₂ : ℂ → ℂ} (h1 : ContinuousOn l₁ (S H)) (h2 : ContinuousOn l₂ (S H))
    (h3 : MapsTo l₁ (S H) (ball 0 1)) (h4 : ∀ z ∈ S H, p (l₁ z) = p (l₂ z)) {z₀ : ℂ}
    (hz : z₀ ∈ S H) (h0 : l₁ z₀ = l₂ z₀) : ∀ z ∈ S H, l₁ z = l₂ z :=
  lift_eq (convex_S H).isPreconnected h1 h2
    (fun _ hz => V.univ.inj_near (mem_ball1.1 (h3 hz))) h4 hz h0

/-- the point `x'` over the disk `{height ≤ s}` to which `x` is moved -/
def Mv (X : Set ℂ) (p E : ℂ → ℂ) (H s : ℝ) (x x' : ℂ) : Prop :=
  (p x ∈ D X E s ∧ x' = x) ∨
    ∃ lam : ℂ → ℂ,
      DifferentiableOn ℂ lam (S H) ∧
        MapsTo lam (S H) (ball 0 1) ∧
          (∀ z ∈ S H, p (lam z) = E z) ∧ ∃ w ∈ S H, lam w = x ∧ x' = lam (dn s w)

lemma Ecv.mv_ex (s : ℝ) {x : ℂ} (hx : ‖x‖ < 1) : ∃ x', Mv X p E H s x x' :=
  by
  by_cases h : p x ∈ D X E s
  · exact ⟨x, .inl ⟨h, rfl⟩⟩
  · obtain ⟨z, hz, e⟩ :=
      V.ac.surj (p x) ⟨V.sub (V.univ.maps (mem_ball1.2 hx)), fun h' => h (.inl h')⟩
    obtain ⟨lam, l1, l2, l3, l4⟩ := V.rl hz hx e.symm
    exact ⟨_, .inr ⟨lam, l1, l2, l3, z, hz, l4, rfl⟩⟩

omit V in
lemma dn_S {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ S H) : dn s z ∈ S H :=
  ⟨by rw [dn_im]; exact lt_min hz.1 hs, by rw [dn_im]; exact (min_le_left _ _).trans_lt hz.2⟩

/-- the new position does not depend on the lift -/
lemma Ecv.mv_uq {s : ℝ} (hs : 0 < s) (hsH : s ≤ H) {x x' w : ℂ} (h : Mv X p E H s x x')
    {lam : ℂ → ℂ} (l1 : DifferentiableOn ℂ lam (S H)) (_l2 : MapsTo lam (S H) (ball 0 1))
    (l3 : ∀ z ∈ S H, p (lam z) = E z) (hw : w ∈ S H) (e : lam w = x) : x' = lam (dn s w) :=
  by
  rcases h with ⟨h1, rfl⟩ | ⟨lam', a1, a2, a3, w', hw', e', rfl⟩
  · rw [← e, l3 w hw] at h1
    rcases h1 with h1 | ⟨z, hz, h1⟩
    · exact absurd h1 (V.col.avoid w hw)
    · obtain ⟨n, hn⟩ := V.col.inj z (S_mono hsH hz) w hw h1
      have : w.im ≤ s := by rw [hn]; simpa using hz.2.le
      rw [dn_id this, e]
  · have h1 : E w = E w' := by rw [← l3 w hw, e, ← e', a3 w' hw']
    obtain ⟨n, hn⟩ := V.col.inj w hw w' hw' h1
    have per : ∀ z ∈ S H, E (z + n) = E z := fun z hz => Pw.per_int V.ac.period n z hz
    have :=
      V.rl_eq (l₁ := fun z => lam' (z + n)) (l₂ := lam)
        (a1.continuousOn.comp (by fun_prop) fun _ hz => add_int_S hz n) l1.continuousOn
        (fun _ hz => a2 (add_int_S hz n))
        (fun z hz => by rw [a3 _ (add_int_S hz n), l3 z hz, per z hz]) hw
        (by rw [← hn, e', e])
    rw [← this _ (dn_S hs hw), hn, dn_add]

omit V in
/-- **a bounded part of the disk over a lower disk.** `a`, `b` are joined over the disk of height
`t`; near the holes nothing changes -/
theorem push {K Cx t : ℝ} (hK : 0 < K) (ht : 0 < t) (C : ℝ) : ∃ L ≥ (0 : ℝ), ∀ (X Ω : Set ℂ)
    (p E : ℂ → ℂ) (H : ℝ), Ecv X Ω p E H → H ≤ Cx → t < H → 1 / K ≤ diam X → ∀ (Φ : ℂ → ℂ)
    (O : Set ℂ), DifferentiableOn ℂ Φ (ball 0 1) →
    (∀ x, ‖x‖ < 1 → p x ∈ D X E t → (dd 0 x ≤ C + 1 ∨ ∃ z ∈ S H, t / 8 ≤ z.im ∧ p x = E z)
        → Φ x ∈ O) →
    ∀ a b, ‖a‖ < 1 → ‖b‖ < 1 → dd 0 a ≤ C → dd 0 b ≤ C → p a ∈ D X E (t / 2) → p b ∈ D X E (t / 2)
        → Br Φ O L a b := by
  -- the constants
  set d := 1 / 2 * Real.exp (-(2 * π / (t / 4))) * (1 / K) with hd
  have d0 : 0 < d := by positivity
  set s := min (d / 5) (1 / 2) with hs
  have s0 : 0 < s := lt_min (by positivity) (by norm_num)
  have s1 : s ≤ 1 / 2 := min_le_right _ _
  have sd4 : 4 * s < d := by have := min_le_left (d / 5) (1 / 2 : ℝ); linarith
  obtain ⟨L₁, L10, hL₁⟩ := br_of (s / 4) (ε := s / 4) (by positivity)
  obtain ⟨D₁, hD₁⟩ := sd_bdd (τ := 7 * t / 8) (x₀ := Cx) (a := t / 8) (b := 3 * t / 8)
      (by positivity) (by positivity) (by linarith)
  obtain ⟨L₂, L20, hL₂⟩ := br_of D₁ one_pos
  obtain ⟨k, hk⟩ := br_chain C (c₀ := s / 4) (by positivity)
  refine ⟨k * max L₁ L₂, by positivity, fun X Ω p E H V hH htH hX Φ O hΦ hO a b ha hb hac hbc hpa
      hpb => ?_⟩
  have h2 : t / 2 ≤ H := by linarith
  refine hk Φ O (Mv X p E H (t / 2)) (max L₁ L₂) (le_max_of_le_left L10) (fun x hx => V.mv_ex _
      hx) ?_ a b a b ha hb hac hbc (.inl ⟨hpa, rfl⟩) (.inl ⟨hpb, rfl⟩)
  intro x y x' y' hx hy hxc hyc hxy mx my
  have hx' : ‖-x‖ < 1 := by rwa [norm_neg]
  -- the disk around `x`
  have mm : Self (mob x) := ⟨differentiableOn_mob hx, mapsTo_mob hx⟩
  have hsz : ∀ z : ℂ, ‖z‖ < 1 → ‖(s : ℂ) * z‖ < s :=
    fun z hz => by rw [norm_mul, norm_real, Real.norm_of_nonneg s0.le]; nlinarith
  have sB : Self fun z : ℂ => (s : ℂ) * z := ⟨by fun_prop, fun z hz => mem_ball1.2 ((hsz z
      (mem_ball1.1 hz)).trans (by linarith))⟩
  have pl : ∀ z, ‖z‖ < 1 → ‖p z‖ < 1 := fun z hz => mem_ball1.1 (V.sub (V.univ.maps (mem_ball1.2
      hz)))
  have rep : ∀ z, ‖z‖ < 1 → dd x z < s → ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ mob x (s * ζ) = z ∧ ‖ζ‖ ≤ dd x z / s
      := fun z hz h => by
    have h1 := norm_mob_lt hx' hz
    have h3 := le_dd h1
    rw [← dd_mob] at h3
    have sc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 s0.ne'
    have h4 : ‖mob (-x) z / s‖ ≤ dd x z / s := by rw [norm_div,
            norm_real, Real.norm_of_nonneg s0.le]; exact div_le_div_of_nonneg_right h3 s0.le
    exact ⟨mob (-x) z / s, h4.trans_lt ((div_lt_one s0).2 h), by rw [mul_div_cancel₀ _ sc,
        mob_neg_mob hx hz], h4⟩
  set A : ℂ → ℂ := fun ζ => mob x (s * ζ) with hA
  have sA : Self A := mm.comp sB
  have A0 : A 0 = x := by simp only [A, mul_zero, mob_zero]
  have pA : DifferentiableOn ℂ (fun ζ => p (A ζ)) (ball 0 1) := V.univ.diff.comp sA.1 sA.2
  -- the image of the disk is small
  have small : ∀ ζ ζ' : ℂ, ‖ζ‖ < 1 → ‖ζ'‖ < 1 → ‖p (A ζ) - p (A ζ')‖ < d := by
    have h1 : ∀ ζ : ℂ, ‖ζ‖ < 1 → ‖p (A ζ) - p x‖ ≤ 2 * s := fun ζ hζ => by
      have g1 : DifferentiableOn ℂ (fun w => p (mob x w)) (ball 0 1) := V.univ.diff.comp mm.1 mm.2
      have g2 : MapsTo (fun w => p (mob x w)) (ball 0 1) (ball (p (mob x 0)) 2) := fun w hw => by
        rw [mob_zero, mem_ball, dist_eq_norm]
        exact (norm_sub_le _ _).trans_lt (by linarith [pl _ (mm.lt (mem_ball1.1 hw)), pl x hx])
      have h2 := hsz ζ hζ
      have h3 := dist_le_div_mul_dist_of_mapsTo_ball g1 (g2.mono_right ball_subset_closedBall)
          (mem_ball1.2 (h2.trans (by linarith)) : (s : ℂ) * ζ ∈ ball (0 : ℂ) 1)
      rw [mob_zero, dist_eq_norm, dist_zero_right] at h3
      exact h3.trans (by rw [div_one]; linarith)
    intro ζ ζ' h h'
    have e : p (A ζ) - p (A ζ') = (p (A ζ) - p x) - (p (A ζ') - p x) := by ring
    rw [e]; exact (norm_sub_le _ _).trans_lt (by linarith [h1 ζ h, h1 ζ' h'])
  obtain ⟨ζy, y1, y2, y3⟩ := rep y hy (hxy.trans_lt (by linarith))
  have y4 : ‖ζy‖ ≤ 1 / 4 := y3.trans (by rw [div_le_iff₀ s0]; linarith)
  by_cases hc : ∀ ζ, ‖ζ‖ < 1 → p (A ζ) ∈ D X E (t / 2)
  · -- nothing is moved
    have low : ∀ {u u' : ℂ}, Mv X p E H (t / 2) u u' → p u ∈ D X E (t / 2) → u' = u := fun {u u'}
        hu hp => by
      rcases hu with ⟨-, h⟩ | ⟨lam, l1, l2, l3, w, hw, rfl, rfl⟩
      · exact h
      · exact (V.mv_uq (by positivity) h2 (.inl ⟨hp, rfl⟩) l1 l2 l3 hw rfl).symm
    have ex := low mx (by have := hc 0 (by simp); rwa [A0] at this)
    have ey := low my (by have := hc ζy y1; simp only [A] at this; rwa [y2] at this)
    rw [ex, ey]
    have hl : Self (fun z : ℂ => z) := ⟨differentiableOn_id, fun _ h => h⟩
    refine (hL₁ Φ O hΦ _ hl x y hx hy hxy fun z hz hz' => ?_).le (le_max_left _ _)
    obtain ⟨ζ, z1, z2, -⟩ := rep z hz (hz'.trans (by linarith))
    refine hO z hz (D_mono (show t / 2 ≤ t by linarith)
      (by have := hc ζ z1; simp only [A] at this; rwa [z2] at this)) (.inl ?_)
    have := dd_tri (a := 0) (by simp) hx hz
    linarith
  · -- everything is in the ring
    push Not at hc
    obtain ⟨ζ₀, q1, q2⟩ := hc
    obtain ⟨Cs, hCs⟩ := Pt.collar_shift V.col (t := t / 4) (by positivity) (by linarith)
    have hi : ∀ ζ, ‖ζ‖ < 1 → p (A ζ) ∉ Dc X E (t / 4) := fun ζ hζ h => by
      have h1 := Pt.collar_dist Cs (V.ac.diff.comp (by fun_prop) fun z hz => ⟨by simp; linarith
          [show 0 < z.im from hz.1], by simp; linarith [show z.im < H - t / 4 from hz.2]⟩) (t :=
          t / 4) (by positivity) (by linarith) h (y := p (A ζ₀)) (by
        rw [hCs _ (by positivity) (by linarith), show t / 4 + t / 4 = t / 2 by ring]; exact q2)
      have h3 : diam X ≤ diam (Dc X E (t / 4)) := diam_mono subset_union_left Cs.compact.isBounded
      have h4 : d ≤ 1 / 2 * Real.exp (-(2 * π / (t / 4))) * diam (Dc X E (t / 4)) :=
          by rw [hd]; gcongr; exact hX.trans h3
      exact absurd (small ζ₀ ζ q1 hζ) (not_lt.2 (h4.trans h1))
    have hh := V.ac.h_pos
    have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have mR : MapsTo (fun ζ => p (A ζ)) (ball 0 1) (ball 0 1 \ X) := fun ζ hζ => ⟨mem_ball1.2 (pl
        _ (sA.lt (mem_ball1.1 hζ))), fun h => hi ζ (mem_ball1.1 hζ) (.inl h)⟩
    obtain ⟨z₀, hz₀, ez⟩ := V.ac.surj _ (mR b0)
    obtain ⟨g, g1, g2, g3, g4⟩ := V.ac.lift (ball 0 1) (convex_ball _ _) _ pA.continuousOn mR 0 b0
        z₀ hz₀ ez
    have gd : DifferentiableOn ℂ g (ball 0 1) := Harnack.differentiableOn_of_lift isOpen_ball pA
        g1 g3 fun ζ hζ => ⟨_, V.ac.deriv_ne _ (g2 hζ), V.ac.strict (g2 hζ)⟩
    have gi : ∀ ζ, ‖ζ‖ < 1 → t / 4 < (g ζ).im := fun ζ hζ => by
      by_contra! h
      exact hi ζ hζ (.inr ⟨g ζ, ⟨(g2 (mem_ball1.2 hζ)).1, h⟩, g3 ζ (mem_ball1.2 hζ)⟩)
    obtain ⟨lam, l1, l2, l3, l4⟩ := V.rl (z₀ := g 0) (u := x) (g2 b0) hx (by rw [g3 0 b0, A0])
    have lg : ∀ ζ ∈ ball (0 : ℂ) 1, lam (g ζ) = A ζ := lift_eq (q := p) (convex_ball _
        _).isPreconnected (l1.continuousOn.comp g1 g2) sA.1.continuousOn (fun ζ hζ =>
        V.univ.inj_near (mem_ball1.1 (l2 (g2 hζ)))) (fun ζ hζ => by rw [l3 _ (g2 hζ), g3 ζ hζ])
        b0 (by rw [l4, A0])
    have ex := V.mv_uq (by positivity) h2 mx l1 l2 l3 (g2 b0) l4
    have ey := V.mv_uq (by positivity) h2 my l1 l2 l3 (g2 (mem_ball1.2 y1))
        (by rw [lg _ (mem_ball1.2 y1)]; exact y2)
    have mv := strip_move hh gd g2 y4
    -- the strip `t / 8 < Im z < t`
    set c : ℂ := (t / 8 : ℝ) * I with hc
    have τ0 : 0 < 7 * t / 8 := by positivity
    have c1 : ∀ z : ℂ, (z + c).im = z.im + t / 8 := fun z => by simp [c]
    have cS : ∀ z ∈ S (7 * t / 8), z + c ∈ S H := fun z hz => ⟨by rw [c1]; linarith [hz.1],
        by rw [c1]; linarith [hz.2]⟩
    set Q : ℂ → ℂ := fun x => lam (ds (7 * t / 8) x + c) with hQ
    have sQ : Self Q := ⟨l1.comp ((ds_diff _).add_const c) fun x hx => cS _ (ds_mem τ0 hx),
        fun x hx => l2 (cS _ (ds_mem τ0 hx))⟩
    have pos : ∀ ζ, ‖ζ‖ < 1 → (dn (t / 2) (g ζ) - c).im ∈ Icc (t / 8) (3 * t / 8) := fun ζ hζ => by
      have e : (dn (t / 2) (g ζ) - c).im = min (g ζ).im (t / 2) - t / 8 :=
          by rw [sub_im, dn_im]; simp [c]
      rw [e]; exact ⟨by have := le_min (gi ζ hζ).le (show t / 4 ≤ t / 2 by linarith); linarith,
          by have := min_le_right (g ζ).im (t / 2); linarith⟩
    have inS : ∀ {z : ℂ}, z.im ∈ Icc (t / 8) (3 * t / 8) → z ∈ S (7 * t / 8) := fun h => ⟨by
        linarith [h.1], by linarith [h.2]⟩
    have b0' : ‖(0 : ℂ)‖ < 1 := by simp
    have D1 := hD₁ _ _ (pos 0 b0') (pos ζy y1) (by
      have e : (dn (t / 2) (g 0) - c).re - (dn (t / 2) (g ζy) - c).re = -((g ζy - g 0).re) :=
          by simp only [sub_re, dn_re]; ring
      rw [e, abs_neg]; exact (abs_re_le_norm _).trans (mv.trans hH))
    have fin := hL₂ Φ O hΦ Q sQ (cs (7 * t / 8) (dn (t / 2) (g 0) - c)) (cs (7 * t / 8)
        (dn (t / 2) (g ζy) - c)) (cs_lt τ0 (inS (pos 0 b0'))) (cs_lt τ0 (inS (pos ζy y1)))
        D1 fun z hz _ => by
      have h5 := ds_mem τ0 (mem_ball1.2 hz)
      have h6 : (ds (7 * t / 8) z + c).im < t := by rw [c1]; linarith [h5.2]
      have h7 : t / 8 ≤ (ds (7 * t / 8) z + c).im := by rw [c1]; linarith [h5.1]
      exact hO _ (sQ.lt hz) (.inr ⟨_, ⟨by linarith, h6⟩, (l3 _ (cS _ h5)).symm⟩) (.inr ⟨_,
          cS _ h5, h7, l3 _ (cS _ h5)⟩)
    simp only [Q, ds_cs τ0 (inS (pos 0 b0')), ds_cs τ0 (inS (pos ζy y1)), sub_add_cancel] at fin
    rw [ex, ey]; exact fin.le (le_max_right _ _)

end

end MLC.Bus
