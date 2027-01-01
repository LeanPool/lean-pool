/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtF
public import LeanPool.MandelbrotLocalConnectivity.ParaJE
public import LeanPool.MandelbrotLocalConnectivity.Lemniscate

/-! # One bush: the return map of the disk contracts on the hull

Package B4 of `notes-review/PartB-blueprint.md`, 7.11 and 7.12. The degree 2 map is `gg v x = mob
v (x ^ 2)`, so lifts are square roots and a turn about the critical value is a change of sign.

* `Wd.exists_pr`, `Wd.exists_G`: the covering `pr` of the complement of `gg⁻¹(⋃ Y)` over `p`, and
  `G` with `p ∘ G = ι ∘ pr`;
* `Wd.sec`: the preimage of a funnel without critical value is two disks `± s(𝔻)`;
* `Wd.pr_turn`: over the ring around the critical value the lift changes its sign;
* `equi_le`, `Wd.h₀_ge`, `consts`: heights, and the constants. The contraction is in `PtH`. -/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof

noncomputable section
namespace MLC.Pt

theorem hER : Annul.ExtRiemann := MLC.extRiemann ParaJ.riemann

/-- the Riemann map of a disk -/
lemma riem_disk {V : Set ℂ} (h : IsDisk V) (hb : Bornology.IsBounded V) {t : ℂ}
    (ht : t ∈ V) :
    ∃ ψ χ : ℂ → ℂ,
      DifferentiableOn ℂ ψ (ball 0 1) ∧
        MapsTo ψ (ball 0 1) V ∧
          DifferentiableOn ℂ χ V ∧
            MapsTo χ V (ball 0 1) ∧
              (∀ z ∈ ball (0 : ℂ) 1, χ (ψ z) = z) ∧ (∀ x ∈ V, ψ (χ x) = x) ∧ ψ 0 = t :=
  by
  have hun : ¬Bornology.IsBounded Vᶜ := fun h1 =>
    NormedSpace.unbounded_univ ℂ ℂ (by rw [← union_compl_self V]; exact hb.union h1)
  refine
    ParaJ.riemann V h.1 h.2.1.isPreconnected
      (fun e => NormedSpace.unbounded_univ ℂ ℂ (e ▸ hb)) (fun K hK _ x hx hB => ?_) t ht
  by_contra hxV
  exact hun (hB.subset (h.2.2.subset_connectedComponentIn hxV (compl_subset_compl.2 hK)))

/-- square roots on the disk -/
lemma exists_root {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, s z ^ 2 = f z :=
  by
  obtain ⟨l, -, h1, h2⟩ := Koebe.exists_log hf h0
  have hf0 := h0 0 (mem_ball_self one_pos)
  refine ⟨fun z => exp ((l z + log (f 0)) / 2), ?_, fun z hz => ?_⟩
  · have : DifferentiableOn ℂ l (ball 0 1) := fun z hz =>
      (h1 z hz).differentiableAt.differentiableWithinAt
    exact ((this.add_const _).div_const 2).cexp
  · rw [← exp_natCast_mul]; push_cast
    rw [mul_div_cancel₀ _ two_ne_zero, exp_add, h2 z hz, exp_log hf0, div_mul_cancel₀ _ hf0]

lemma sq_near {x : ℂ} (hx : x ≠ 0) : ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn (fun y : ℂ => y ^ 2) V :=
  by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine
    ⟨ball x ‖x‖, isOpen_ball, mem_ball_self h0, fun y hy z hz h =>
      (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right fun e => ?_⟩
  rw [mem_ball, dist_eq_norm] at hy hz
  have h1 := norm_add_le (y - x) (z - x)
  rw [e, show -z - x + (z - x) = -(2 * x) by ring, norm_neg, norm_mul] at h1
  rw [e] at hy; norm_num at h1; linarith

/-- square roots on a connected set differ by a constant sign -/
lemma root_eq {T : Type*} [TopologicalSpace T] {C : Set T} (hC : IsPreconnected C)
    {f g : T → ℂ} (hf : ContinuousOn f C) (hg : ContinuousOn g C) (h0 : ∀ x ∈ C, f x ≠ 0)
    (h : ∀ x ∈ C, f x ^ 2 = g x ^ 2) : (∀ x ∈ C, f x = g x) ∨ ∀ x ∈ C, f x = -g x :=
  by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact .inl fun x hx => absurd hx (notMem_empty x)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h x hx) with e | e
  · exact .inl (lift_eq hC hf hg (fun t ht => sq_near (h0 t ht)) h hx e)
  · exact
      .inr
        (lift_eq hC hf hg.neg (fun t ht => sq_near (h0 t ht))
          (fun t ht => by rw [h t ht]; simp) hx e)

namespace Wd
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y : ZMod q → Set ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q}
  {ι e : ℂ → ℂ} (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e)
include H

/-! ## 1. The maps `pr` and `G` -/

lemma gg_root {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : gg v x = y ↔ x ^ 2 = mob (-v) y := by
  constructor
  · rintro rfl; rw [gg, mob_mob_neg H.v_lt (sq_lt hx)]
  · intro h; rw [gg, h, mob_neg_mob H.v_lt hy]

lemma root_ne {y : ℂ} (hy : ‖y‖ < 1) (hv : y ≠ v) : mob (-v) y ≠ 0 := fun h => hv (by
  have := congrArg (mob v) h; rwa [mob_neg_mob H.v_lt hy, mob_zero] at this)

lemma root_lt {x y : ℂ} (hy : ‖y‖ < 1) (h : x ^ 2 = mob (-v) y) : ‖x‖ < 1 := by
  have := norm_mob_lt (norm_neg_lt H.v_lt) hy
  rw [← h, norm_pow] at this
  by_contra! h1; linarith [one_le_pow₀ (n := 2) h1]

/-- lifts of a map of the disk through the double map -/
lemma lift_gg {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (hv : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ v) :
    ∃ s : ℂ → ℂ, Self s ∧ ∀ z ∈ ball (0 : ℂ) 1, gg v (s z) = f z :=
  by
  obtain ⟨s, s1, s2⟩ :=
    exists_root ((differentiableOn_mob (norm_neg_lt H.v_lt)).comp hf hm) fun z hz =>
      H.root_ne (mem_ball1.1 (hm hz)) (hv z hz)
  have s3 : ∀ z ∈ ball (0 : ℂ) 1, ‖s z‖ < 1 := fun z hz =>
    H.root_lt (mem_ball1.1 (hm hz)) (s2 z hz)
  exact
    ⟨s, ⟨s1, fun z hz => mem_ball1.2 (s3 z hz)⟩, fun z hz =>
      (H.gg_root (s3 z hz) (mem_ball1.1 (hm hz))).2 (s2 z hz)⟩

lemma p_ne {u : ℂ} (hu : ‖u‖ < 1) (j : ZMod q) : p u ∉ Y j := fun h =>
  (H.bd.univ.maps (mem_ball1.2 hu)).2 (mem_iUnion.2 ⟨j, h⟩)

lemma exists_pr : ∃ pr : ℂ → ℂ, Self pr ∧ pr 0 = a ∧ ∀ u, ‖u‖ < 1 → gg v (pr u) = p u :=
  by
  obtain ⟨s, s1, s2⟩ :=
    H.lift_gg H.bd.univ.diff (fun u hu => (H.bd.univ.maps hu).1) fun u hu h =>
      H.p_ne (mem_ball1.1 hu) (k + 1) (h ▸ H.crit)
  have h0 := s2 0 (mem_ball_self one_pos)
  replace h0 : gg v (s 0) = gg v a := by rw [h0, H.base, H.gg_a]
  rcases H.gg_eq (s1.lt (by simp)) H.a_lt h0 with h1 | h1
  · exact ⟨s, s1, h1, fun u hu => s2 u (mem_ball1.2 hu)⟩
  · exact
      ⟨fun u => -s u,
        ⟨s1.1.neg, fun u hu => by rw [mem_ball1, norm_neg]; exact mem_ball1.1 (s1.2 hu)⟩, by
        simp only [h1, neg_neg], fun u hu => by rw [gg_neg]; exact s2 u (mem_ball1.2 hu)⟩

lemma pr_Y {pr : ℂ → ℂ} (h1 : Self pr) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) {u : ℂ}
    (hu : ‖u‖ < 1) : ι (pr u) ∈ ball (0 : ℂ) 1 \ ⋃ j, Y j :=
  by
  refine ⟨H.ι_maps (h1.2 (mem_ball1.2 hu)), fun h => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact H.p_ne hu (j + 1) (h3 u hu ▸ H.gg_Yt ⟨h1.lt hu, hj⟩)

lemma exists_G {pr : ℂ → ℂ} (h1 : Self pr) (h2 : pr 0 = a)
    (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) :
    ∃ G : ℂ → ℂ, Self G ∧ G 0 = 0 ∧ ∀ u, ‖u‖ < 1 → p (G u) = ι (pr u) :=
  by
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    H.bd.univ.lift (fun u => ι (pr u)) (H.ι_holo.comp h1.1 h1.2)
      (fun u hu => H.pr_Y h1 h3 (mem_ball1.1 hu)) 0 (mem_ball_self one_pos) 0
      (mem_ball_self one_pos) (by simp only [h2, H.base, H.a_zero])
  exact ⟨G, ⟨g1, g2⟩, g4, fun u hu => g3 u (mem_ball1.2 hu)⟩

/-! ## 2. The funnels -/

/-- a smaller funnel, with a collar outside -/
lemma vd_disk (j : ZMod q) :
    IsDisk (D (Y j) (P j) (3 * h j / 8)) ∧
      D (Y j) (P j) (3 * h j / 8) ⊆ Fn Y h P h₀ P₀ (some j) ∧
        D (Y j) (P j) (3 * h j / 8) ⊆ ball 0 1 :=
  by
  have hh := (H.bd.inner j).pos
  have h1 : D (Y j) (P j) (3 * h j / 8) ⊆ Fn Y h P h₀ P₀ (some j) := D_mono (by linarith)
  refine
    ⟨(H.bd.inner j).collar.isDisk (by linarith) (by linarith), h1,
      h1.trans (union_subset (H.bd.holes.sub j) ?_)⟩
  rintro _ ⟨z, hz, rfl⟩;
  exact ((H.bd.af_in hER j).maps (half_sub (H.bd.hpos (some j)) hz)).1

/-- **The preimage of a funnel without critical value** is two disks `± s(𝔻)`, and `Yt ι (Y j)` is
in the first one. -/
lemma sec {j : ZMod q} (hj : j ≠ k) {t : ℂ} (ht : t ∈ D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1)
    / 8)) : ∃ β χ s : ℂ → ℂ, DifferentiableOn ℂ β (ball 0 1) ∧ MapsTo β (ball 0 1) (D (Y (j + 1))
    (P (j + 1)) (3 * h (j + 1) / 8)) ∧
    DifferentiableOn ℂ χ (D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1) / 8)) ∧ MapsTo χ (D (Y (j + 1))
        (P (j + 1)) (3 * h (j + 1) / 8)) (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, χ (β z) = z) ∧
    (∀ x ∈ D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1) / 8), β (χ x) = x) ∧ β 0 = t ∧ Self s ∧ (∀ z ∈
        ball (0 : ℂ) 1, gg v (s z) = β z) ∧ Yt ι (Y j) = (fun y => s (χ y)) '' Y (j + 1) := by
  obtain ⟨hd, hF, hb⟩ := H.vd_disk (j + 1)
  set V := D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1) / 8) with hV
  obtain ⟨β, χ, b1, b2, b3, b4, b5, b6, b7⟩ := riem_disk hd (Metric.isBounded_ball.subset hb) ht
  have hv : v ∉ V := fun h1 => hj (by
    have := H.bd.hole_fn hER H.crit (hF h1)
    exact add_right_cancel (Option.some.inj this))
  obtain ⟨s, s1, s2⟩ := H.lift_gg b1 (b2.mono_right hb) fun z hz e => hv (e ▸ b2 hz)
  have YV : Y (j + 1) ⊆ V := subset_union_left
  -- `Yt` lies in one of the two disks
  have gV : ContinuousOn (fun x => χ (gg v x)) (Yt ι (Y j)) := b3.continuousOn.comp
      (H.gg_holo.continuousOn.mono fun x hx => mem_ball1.2 hx.1) fun x hx => YV (H.gg_Yt hx)
  have key : ∀ x ∈ Yt ι (Y j), gg v (s (χ (gg v x))) = gg v x := fun x hx => by rw [s2 _ (b4 (YV
      (H.gg_Yt hx))), b6 _ (YV (H.gg_Yt hx))]
  have hne : ∀ x ∈ Yt ι (Y j), x ≠ 0 := fun x hx h0 => hj (by
    have h1 := H.gg_Yt hx
    rw [h0, gg_zero] at h1
    exact add_right_cancel (Option.some.inj (H.bd.hole_fn hER H.crit (.inl h1 : v ∈ Fn Y h P h₀ P₀
        (some (j + 1))))))
  have hsg := root_eq (H.pre_cont j).conn.isPreconnected (f := fun x => x) (g := fun x => s (χ (gg
      v x))) continuousOn_id (s1.1.continuousOn.comp gV fun x hx => b4 (YV (H.gg_Yt hx)))
      hne fun x hx => by
    have h1 := s1.lt (mem_ball1.1 (b4 (YV (H.gg_Yt hx))))
    rcases H.gg_eq h1 hx.1 (key x hx) with h2 | h2
    · simp only [h2]
    · simp only [h2]; ring
  -- the choice of the sign
  obtain ⟨s', c1, c2, c3⟩ : ∃ s' : ℂ → ℂ, Self s' ∧ (∀ z ∈ ball (0 : ℂ) 1, gg v (s' z) = β z)
      ∧ ∀ x ∈ Yt ι (Y j), x = s' (χ (gg v x)) := by
    rcases hsg with h1 | h1
    · exact ⟨s, s1, s2, h1⟩
    · refine ⟨fun z => -s z, ⟨s1.1.neg, ?_⟩, ?_, h1⟩
      · intro u hu
        rw [mem_ball1, norm_neg]
        exact mem_ball1.1 (s1.2 hu)
      · intro z hz
        rw [gg_neg]
        exact s2 z hz
  refine ⟨β, χ, s', b1, b2, b3, b4, b5, b6, b7, c1, c2, Subset.antisymm (fun x hx => ⟨_,
      H.gg_Yt hx, (c3 x hx).symm⟩) ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← H.step j] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simp only [← c3 x hx]; exact hx

/-! ## 3. The turn about the critical value -/

/-- over a curve of `F_{k+1}` the lift changes its sign -/
lemma pr_turn {pr : ℂ → ℂ} (h1 : Self pr) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u)
    {l : ℂ → ℂ} (hl : l ∈ Lfs p (P (k + 1)) (h (k + 1))) :
    ∀ z ∈ S (h (k + 1)), pr (l (z + 1)) = -pr (l z) :=
  by
  set j := k + 1 with hj
  have A := H.bd.af_in hER j
  have hh := A.h_pos
  have hne : (ball 0 1 \ ⋃ j, Y j : Set ℂ).Nonempty := ⟨_, A.maps (Funnel.mid_mem hh)⟩
  have C := FunnelFacts.AC_of (H.bd.inner j) H.bd.holes.isOpen ⟨hne, H.bd.holes.preconn hER⟩
  have hc := H.bd.ycont j
  obtain ⟨φ, Θ, E⟩ := hER _ hc.cpt hc.conn hc.full hc.ntr
  have hd : Disjoint (Y j) (ball 0 1 \ ⋃ j, Y j) :=
    disjoint_left.2 fun x h1 h2 => h2.2 (mem_iUnion.2 ⟨j, h1⟩)
  obtain ⟨F, f1, f2, f3⟩ := FunnelFacts.AC_turn C E hd (H.bd.hole_nhd hER j) H.crit
  have f2 : ∀ z ∈ S (h j), exp (-(2 * π * I) * F z) = P j z - v := f2
  have Pm : ∀ z ∈ S (h j), P j z ∈ ball (0 : ℂ) 1 := fun z hz =>
    (A.maps hz).1
      -- `mob (-v) y = (y - v) / (1 - conj v * y)`
  have dn : ∀ y ∈ ball (0 : ℂ) 1, 1 + conj (-v) * y ≠ 0 := fun y hy =>
    mob_den (norm_neg_lt H.v_lt) (mem_ball1.1 hy)
  obtain ⟨m, -, m1, m2⟩ :=
    Koebe.exists_log (q := fun y => (1 + conj (-v) * y)⁻¹)
      (fun y hy =>
        ((by fun_prop : DifferentiableAt ℂ (fun y => 1 + conj (-v) * y) y).inv
            (dn y hy)).differentiableWithinAt)
      fun y hy => inv_ne_zero (dn y hy)
  simp only [mul_zero, add_zero, inv_one, div_one] at m2
  set g : ℂ → ℂ := fun z => exp ((-(2 * π * I) * F z + m (P j z)) / 2) with hg
  have g1 : ContinuousOn g (S (h j)) :=
    by
    have : ContinuousOn m (ball 0 1) := fun y hy =>
      (m1 y hy).continuousAt.continuousWithinAt
    exact
      (((continuousOn_const.mul f1).add (this.comp A.diff.continuousOn Pm)).div_const
          2).cexp
  have g2 : ∀ z ∈ S (h j), g z ^ 2 = mob (-v) (P j z) := fun z hz =>
    by
    simp only [hg]; rw [← exp_natCast_mul]; push_cast
    rw [mul_div_cancel₀ _ two_ne_zero, exp_add, f2 z hz, m2 _ (Pm z hz), mob,
      div_eq_mul_inv, sub_eq_add_neg]
  have g3 : ∀ z ∈ S (h j), g (z + 1) = -g z := fun z hz => by
    simp only [hg]
    rw [f3 z hz, A.period z hz,
      show
        (-(2 * π * I) * (F z + 1) + m (P j z)) / 2 =
          (-(2 * π * I) * F z + m (P j z)) / 2 + -(π * I)
        by ring,
      exp_add, Complex.exp_neg, exp_pi_mul_I];
    norm_num
  have ad : ∀ z ∈ S (h j), z + 1 ∈ S (h j) := fun z hz => by simpa using add_int_S hz 1
  have lm : MapsTo l (S (h j)) (ball 0 1) := fun z hz => mem_ball1.2 (hl.1.lt hz)
  have e1 : ∀ z ∈ S (h j), pr (l z) ^ 2 = mob (-v) (P j z) := fun z hz =>
    (H.gg_root (h1.lt (hl.1.lt hz)) (mem_ball1.1 (Pm z hz))).1
      ((h3 _ (hl.1.lt hz)).trans (hl.2 z hz))
  rcases
    root_eq (convex_S (h j)).isPreconnected (f := fun z => pr (l z)) (g := g)
      (h1.1.continuousOn.comp hl.1.1.continuousOn lm) g1
      (fun z hz h0 => by
        have := e1 z hz; have h0 : pr (l z) = 0 := h0; rw [h0, zero_pow two_ne_zero] at this
        exact
          H.root_ne (mem_ball1.1 (Pm z hz))
            (fun e' => (A.maps hz).2 (mem_iUnion.2 ⟨j, e' ▸ H.crit⟩)) this.symm)
      (fun z hz => by rw [e1 z hz, g2 z hz]) with
    h4 | h4
  · intro z hz; rw [h4 _ (ad z hz), h4 z hz, g3 z hz]
  · intro z hz; rw [h4 _ (ad z hz), h4 z hz, g3 z hz]

end Wd

/-! ## 4. Equivariant maps of strips -/

lemma sb_cs {h : ℝ} (hh : 0 < h) : Sb h (cs h) :=
  ⟨cs_diff hh, fun x hx y hy e => by rw [← ds_cs hh hx, e, ds_cs hh hy],
    Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact cs_mem hh hz) fun u hu =>
      ⟨ds h u, ds_mem hh hu, cs_ds hh hu⟩⟩

lemma equi_int {m : ℝ} {Λ : ℂ → ℂ} (h3 : ∀ z ∈ S m, Λ (z + 1) = Λ z + 1) (n : ℤ) :
    ∀ z ∈ S m, Λ (z + n) = Λ z + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    intro z hz
    have := h3 _ (add_int_S hz n); rw [ih z hz] at this
    rw [show z + ((n + 1 : ℤ) : ℂ) = z + (n : ℤ) + 1 by push_cast; ring, this]; push_cast;
    ring
  | pred n ih =>
    intro z hz
    have := h3 _ (add_int_S hz (-n - 1));
    rw [show z + ((-n - 1 : ℤ) : ℂ) + 1 = z + (-n : ℤ) by push_cast; ring, ih z hz] at this
    push_cast at this ⊢; linear_combination -this

/--
an equivariant map of strips moves the translation of the middle line to a translation of small
length
-/
lemma equi_move {m h : ℝ} (hm : 0 < m) {Λ l : ℂ → ℂ} (h1 : DifferentiableOn ℂ Λ (S m))
    (h2 : MapsTo Λ (S m) (S h)) (h3 : ∀ z ∈ S m, Λ (z + 1) = Λ z + 1) (hl : Sb h l) {z : ℂ}
    (hz : z.im = m / 2) (n : ℤ) : dd (l (Λ z)) (l (Λ z + n)) ≤ π / m * |(n : ℝ)| :=
  by
  have hzS := mid_mem' hm hz
  have hn := add_int_S hzS n
  have hF : Self fun u => l (Λ (ds m u)) :=
    by
    have k1 : MapsTo (ds m) (ball 0 1) (S m) := fun u hu => ds_mem hm hu
    exact
      ⟨hl.1.comp (h1.comp (ds_diff m) k1) (h2.comp k1), fun u hu =>
        mem_ball1.2 (hl.lt (h2 (k1 hu)))⟩
  have k := hF.dd (mem_ball1.1 (cs_mem hm hzS)) (mem_ball1.1 (cs_mem hm hn))
  simp only [ds_cs hm hzS, ds_cs hm hn, equi_int h3 n z hzS] at k
  exact k.trans (turn_dist hm (sb_cs hm) hz n).le

/-- monotonicity of heights -/
lemma equi_le {m h : ℝ} (hm : 0 < m) (hh : 0 < h) {Λ : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ Λ (S m)) (h2 : MapsTo Λ (S m) (S h))
    (h3 : ∀ z ∈ S m, Λ (z + 1) = Λ z + 1) : m ≤ h :=
  by
  have hl := sb_cs hh
  have hz : ((m / 2 : ℝ) * I : ℂ).im = m / 2 := by simp
  set z : ℂ := (m / 2 : ℝ) * I with hzd
  have hw := h2 (mid_mem' hm hz)
  set w := Λ z with hwd
  set o : ℂ := (h / 2 : ℝ) * I with ho
  have hoi : o.im = h / 2 := by simp [ho]
  have hoS := mid_mem' hh hoi
  set D := dd (cs h w) (cs h o) with hD
  have hD0 : 0 ≤ D :=
    dd_nonneg (hl.lt hw)
      (hl.lt hoS)
        -- translations are isometries
  have tr : ∀ n : ℤ, dd (cs h (w + n)) (cs h (o + n)) ≤ D := fun n =>
    by
    have hF : Self fun u => cs h (ds h u + n) :=
      by
      have k1 : MapsTo (fun u => ds h u + n) (ball 0 1) (S h) := fun u hu =>
        add_int_S (ds_mem hh hu) n
      exact
        ⟨hl.1.comp ((ds_diff h).add_const _) k1, fun u hu => mem_ball1.2 (hl.lt (k1 hu))⟩
    have k := hF.dd (hl.lt hw) (hl.lt hoS)
    simpa only [ds_cs hh hw, ds_cs hh hoS] using k
  have key : ∀ n : ℕ, n * (π / h) ≤ 2 * D + n * (π / m) := fun n =>
    by
    have hwn := hl.lt (add_int_S hw n); have hon := hl.lt (add_int_S hoS n)
    have k1 := turn_dist hh hl hoi (n : ℤ)
    have k2 := equi_move hm h1 h2 h3 hl hz (n : ℤ)
    have k3 := dd_tri (hl.lt hoS) (hl.lt hw) hon
    have k4 := dd_tri (hl.lt hw) hwn hon
    have k5 := tr n
    rw [dd_comm (cs h o) (cs h w)] at k3
    have e1 : |((n : ℤ) : ℝ)| = n := by simp
    rw [e1] at k1 k2
    linarith
  have h4 : π / h ≤ π / m := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * D / (π / h - π / m))
    rw [div_lt_iff₀ (by linarith)] at hn
    linarith [key n]
  rwa [div_le_div_iff_of_pos_left Real.pi_pos hh hm] at h4

namespace Wd
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y : ZMod q → Set ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q}
  {ι e : ℂ → ℂ} (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e)
include H

/-- the annulus outside `X` in the outer strip -/
lemma out_lift {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : ℂ → ℂ,
      DifferentiableOn ℂ Λ (S hX) ∧
        MapsTo Λ (S hX) (S h₀) ∧
          (∀ z ∈ S hX, P₀ (Λ z) = R z) ∧
            (∀ z ∈ S hX, Λ (z + 1) = Λ z + 1) ∧
              ∀ ζ ∈ S h₀,
                ε ≤ ζ.im → P₀ ζ ∈ X → ∃ z ∈ S hX, z.im = hX / 2 ∧ (Λ z).im ≤ ζ.im :=
  by
  have A := H.aX hER
  have hh := A.h_pos
  have hy : hX / 2 ∈ Ioo 0 hX := ⟨by linarith, by linarith⟩
  obtain ⟨x, hx⟩ := (H.bd.holes.conn 0).nonempty
  obtain ⟨M, m1, m2, m3⟩ := outer_log A H.ring.inj H.cont.cpt H.sub (H.holes 0 hx)
  have hw : wind (cv R (hX / 2)) x = 1 :=
    wind_of (L := fun s : ℝ => M (s + (hX / 2 : ℝ) * I)) (cv_cont m1 hy).continuousOn
      (fun s _ => m2 _ (line_mem hy s))
      (by
        have := m3 _ (line_mem hy 0)
        rw [show ((1 : ℝ) : ℂ) + (hX / 2 : ℝ) * I = ((0 : ℝ) : ℂ) + (hX / 2 : ℝ) * I + 1 by
            push_cast; ring,
          this];
        ring)
  have B := H.bd.af_out hER
  obtain ⟨L, l1, l2, l3, l4, l5⟩ :=
    turn_out hER B H.bd.outer.inj H.bd.ycpt (iUnion_subset H.holes) H.cont H.sub
      (mem_iUnion.2 ⟨0, hx⟩) (cv_cont A.diff.continuousOn hy).continuousOn
      (cv_loop A.period hy)
      (fun t _ => ⟨mem_ball1.1 (A.maps (line_mem hy t)).1, (A.maps (line_mem hy t)).2⟩) hw
      hε
  obtain ⟨Λ, a1, a2, a3, a4, a5⟩ :=
    ring_lift B hh A.diff
      (fun z hz => ⟨(A.maps hz).1, fun h1 => (A.maps hz).2 (iUnion_subset H.holes h1)⟩)
      A.period l1 l2 l3 l4
  exact ⟨Λ, a1, a2, a3, a4, fun ζ hζ h1 h2 => a5 ζ (l5 ζ hζ h1 h2)⟩

lemma h₀_ge : 1 / K ≤ h₀ := by
  obtain ⟨Λ, a1, a2, -, a4, -⟩ := H.out_lift one_pos
  exact H.ringh.trans (equi_le H.ring.pos H.bd.outer.pos a1 a2 a4)

end Wd

/--
**the constants of one bush**: sizes, heights, and the points in no funnel are near each other
-/
theorem consts (b : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ δ > 0,
      ∃ C ≥ (1 : ℝ),
        ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ)
          (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ)
          (k : ZMod q) (ι e : ℂ → ℂ),
          q ≤ b →
            Wd K X Y h P h₀ P₀ p hX R v a k ι e →
              (∀ j, δ ≤ diam (Y j)) ∧
                (∀ e, 1 / K ≤ allh h h₀ e ∧ allh h h₀ e ≤ C) ∧
                  ∀ x y,
                    ‖x‖ < 1 →
                      ‖y‖ < 1 →
                        (∀ e, x ∉ Fn Y h P h₀ P₀ e) →
                          (∀ e, y ∉ Fn Y h P h₀ P₀ e) → Nr p C x y :=
  by
  obtain ⟨δ, δ0, hδ⟩ := sizes b K hK
  have e0 := Real.exp_pos (-(2 * π / (1 / (4 * K))))
  obtain ⟨c, c0, hc⟩ :=
    exists_far K (1 / (1 + Real.exp (-(2 * π / (1 / (4 * K)))))) δ hK
      (by rw [div_lt_one (by linarith)]; linarith) δ0
  obtain ⟨N, hN⟩ := exists_nat_ge (4 / c)
  have C0 : 0 ≤ π * K := by positivity
  have n0 := ch_nonneg (Nat.cast_nonneg (α := ℝ) N) C0 (b + 1)
  have hd0 : 0 ≤ 104 * π / δ := by positivity
  refine
    ⟨δ, δ0, 1 + ch N (π * K) (b + 1) + 104 * π / δ, by linarith,
      fun q _ X Y h P h₀ P₀ p hX R v a k ι e hqb H => ?_⟩
  have h1 := hδ q X Y h P h₀ P₀ p hX R v a k ι e hER hqb H
  have h2 : ∀ e, 1 / K ≤ allh h h₀ e := by rintro (_ | j); exacts [H.h₀_ge, H.high j]
  refine
    ⟨h1, fun e => ⟨h2 e, (H.bd.up hER δ0 h1 e).trans (by linarith)⟩,
      fun x y hx hy hx' hy' => ?_⟩
  refine
    (H.bd.nr_core hER c0 C0 (fun e => ?_)
          (hc q Y h P h₀ P₀ p hER H.bd H.high H.h₀_ge h1 fun j x hx =>
            H.X_far hER (H.holes j hx))
          hN hx hy hx' hy').mono
      ?_
  · rw [div_le_iff₀ (H.bd.hpos e)]
    have := h2 e
    rw [div_le_iff₀ hK] at this
    nlinarith [Real.pi_pos]
  · have := ch_mono (Nat.cast_nonneg (α := ℝ) N) C0 (show q + 1 ≤ b + 1 by omega)
    linarith

end MLC.Pt
