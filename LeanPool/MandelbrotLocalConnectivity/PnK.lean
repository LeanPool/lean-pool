/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlI
public import LeanPool.MandelbrotLocalConnectivity.PnI

/-!
# (H3) and (H4′) for one leaf: from star points to `Lifted` and `Good`

`notes-review/AL-blueprint-A.md`, package B9; `AL-proof.md`, 9.2 and 10.2. For all towers (`J ≥ 0`).

* `lifted_star`: the lift of the strip of the arc `b` that takes the center of its star to a point
  of `L t b.e ∩ L t b.f` is the periodic lift.
* `side_isl`: a part of a good leaf with no piece in a star stays at one island of time `t`, and
  leaves it by trivial pieces only.
* `good_star`: a good leaf whose only piece in a star is at the star point `y` has all fields of
  `Good`.
* `mem_lvl`: the marking of time `t` takes `L t i` to the same little set as the marking of time
  `0`.
* `star_lift`, `wave_star`: the same for the leaves of a canonical rectangle and the center `x` of
  its star; `Wave`.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Pn
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Surf MLC.Nc MLC.Fl MLC.StarRot MLC.Prim MLC.Tw

/-- the affine change of the parameter -/
lemma aff_par {u v : ℝ} (huv : u < v) :
    ∃ φ : ℝ → ℝ,
      Continuous φ ∧
        MapsTo φ (Ioo u v) (Ioo 0 1) ∧
          (∀ s, u + φ s * (v - u) = s) ∧
            Tendsto φ (𝓝[>] u) (𝓝[>] 0) ∧ Tendsto φ (𝓝[<] v) (𝓝[<] 1) :=
  by
  have hd : 0 < v - u := sub_pos.2 huv
  have p1 : MapsTo (fun s => (s - u) / (v - u)) (Ioo u v) (Ioo 0 1) := fun s hs =>
    ⟨div_pos (by linarith [hs.1]) hd, (div_lt_one hd).2 (by linarith [hs.2])⟩
  have p2 : Continuous fun s => (s - u) / (v - u) := by fun_prop
  refine ⟨_, p2, p1, fun s => by rw [div_mul_cancel₀ _ hd.ne']; ring, ?_, ?_⟩
  · exact
      tendsto_nhdsWithin_iff.2
        ⟨(p2.tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [Ioo_mem_nhdsGT huv] with s hs using (p1 hs).1⟩
  · exact
      tendsto_nhdsWithin_iff.2
        ⟨(p2.tendsto' _ _ (div_self hd.ne')).mono_left nhdsWithin_le_nhds, by
          filter_upwards [Ioo_mem_nhdsLT huv] with s hs using (p1 hs).2⟩

section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {fs is : ℕ → ℂ → ℂ} {Θ Θ' : ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {t : ℕ}
  (N : Nest c r p q K a θ Z) (M : Mrk K (U 0) (C 0) Θ) (T : Tower p U C fs is)
  (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i))
include N M T hA

/-! ## 1. The periodic lift -/

omit T in
/-- the arc of a star has curves close to the two little sets, with the center in the middle
-/
theorem near_star (H : Little U C L fs is) (hL : ∀ i, Θ '' L 0 i ⊆ fill c) {b : Arc P h}
    {z : ℂ} (hz : z ∈ Z) {κ : ℝ → ℂ} (X : StarPath r Z Θ b z κ)
    (h1 : P b.e (κ (1 / 2)) ∈ L 0 b.e) (h2 : P b.e (κ (1 / 2)) ∈ L 0 b.f) {O O' : Set ℂ}
    (o1 : IsOpen O) (o2 : IsOpen O') (o3 : L 0 b.e ⊆ O) (o4 : L 0 b.f ⊆ O') :
    ∃ g,
      Thr b g 0 1 ∧
        g (1 / 2) = κ (1 / 2) ∧
          (∀ y ∈ Ioc (0 : ℝ) (1 / 2), P b.e (g y) ∈ O) ∧
            ∀ y ∈ Ico (1 / 2 : ℝ) 1, P b.e (g y) ∈ O' :=
  by
  have off : ∀ i, ∀ w ∈ L 0 i, ∀ l, fl l ≠ i → ¬On r θ l (Θ w) :=
    fun i w hw l _ ⟨s, hs, e⟩ => N.ex.esc _ _ hs (e ▸ hL i (mem_image_of_mem _ hw))
  obtain ⟨g, g1, g2, g3, g4, g5, g6, g7⟩ :=
    starNear N M hA hz X (L := fun s => if s then L 0 b.f else L 0 b.e) (O := fun s =>
      if s then O' else O)
      (fun s => by
        cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
          [exact ⟨(H.conn 0 _).isPreconnected, H.sub' 0 _, _, h1, X.mid⟩;
          exact ⟨(H.conn 0 _).isPreconnected, H.sub' 0 _, _, h2, X.mid⟩])
      (by simpa using H.sub 0 b.e) (by simpa using H.sub 0 b.f)
      (fun i hi => by simpa using H.off 0 i _ hi)
      (fun i hi => by simpa using H.off 0 i _ hi) (by simpa using off b.e)
      (by simpa using off b.f)
      (fun s => by
        cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> [exact ⟨o1, o3⟩;
          exact ⟨o2, o4⟩])
  exact ⟨g, ⟨g1, g2, g3, g4⟩, g5, by simpa using g6, by simpa using g7⟩

/--
**(H3).** `y` is a common point of `L t b.e` and `L t b.f`, over the center of the star of `b`.
The lift with the star point `y` is the periodic lift of `b`.
-/
theorem lifted_star (H : Little U C L fs is) (ht : (t : ZMod p) = 0)
    (hL : ∀ i, Θ '' L 0 i ⊆ fill c) {b : Arc P h} (hb : b.e ≠ b.f) {y : ℂ}
    (h1 : y ∈ L t b.e) (h2 : y ∈ L t b.f) (hz : Θ (ft fs 0 t y) ∈ Z) {κ : ℝ → ℂ}
    (X : StarPath r Z Θ b (Θ (ft fs 0 t y)) κ) :
    ft fs 0 t y ∈ L 0 b.e ∩ L 0 b.f ∧
      NearS b (P b.e) (L 0 b.e) (L 0 b.f) ∧
        ∃ Pt,
          Lf (ft fs 0 t) (P b.e) (U t) (h b.e) Pt ∧
            Pt (κ (1 / 2)) = y ∧ Lifted U C L fs t b Pt :=
  by
  have m := X.maps half_mem
  have hy : y ∈ U t := H.sub' t _ h1
  have hF : ∀ (s : ℕ) (j : ZMod p), MapsTo (ft fs 0 s) (L s j) (L 0 (j + s)) := fun s => by
    induction s with
    | zero => intro j z hz; simpa using hz
    | succ s ih =>
      intro j z hz
      have h1 := ih (j + 1) (H.cyc s j ▸ mem_image_of_mem _ hz)
      rw [ft_succ, zero_add]; convert h1 using 2; push_cast; ring
  have k1 : ft fs 0 t y ∈ L 0 b.e := by have := hF t _ h1; rwa [ht, add_zero] at this
  have k2 : ft fs 0 t y ∈ L 0 b.f := by have := hF t _ h2; rwa [ht, add_zero] at this
  have he : ft fs 0 t y = P b.e (κ (1 / 2)) :=
    M.inj (H.sub' 0 _ k1) ((hA _).cover.1 m).1 X.mid.symm
  have nr := fun O O' o1 o2 o3 o4 =>
    near_star N M hA H hL hz X (he ▸ k1) (he ▸ k2) (O := O) (O' := O') o1 o2 o3 o4
  obtain ⟨Pt, c1, c2⟩ := lf_exists T hA m hy he
  refine
    ⟨⟨k1, k2⟩, fun O O' hO hO' h3 h4 => ?_, Pt, c1, c2,
      lifted_mk T H ht (Sd.ac_of (T.holes 0) hA) hb (lf_hol T hA c1).1 c1.2.1 c1.2.2
        (near_lift T H ht c1.1 c1.2.1 c1.2.2 (by rw [c2]; exact h1) (by rw [c2]; exact h2)
          nr)⟩
  obtain ⟨g, g1, -, g3, g4⟩ := nr O O' hO hO' h3 h4
  exact ⟨g, g1, g3, g4⟩

/-! ## 2. Pieces that are in no star -/

/--
**a piece that is in no star is trivial**: it starts and ends at one flower, and lifts to a curve
from the lower line to the lower line
-/
theorem piece_ret {γ : ℝ → ℂ} {j j' : ZMod p}
    (X : Nc.Leaf c r K a θ t (U t) (C 0) Θ Θ' (ft fs 0 t) γ j j') {s u : ℝ}
    (hp : PcF (ft fs 0 t) (C 0) γ s u)
    (hno :
      ∀ (e : Arc P h) y,
        e.e ≠ e.f → Θ (ft fs 0 t y) ∈ Z → ¬AtStar r Z (U t) Θ (ft fs 0 t) γ s u e y) :
    ∃ i,
      ft fs 0 t (γ s) ∈ C 0 i ∧
        ft fs 0 t (γ u) ∈ C 0 i ∧
          ∃ w, Ret (h i) w s u ∧ ∀ y ∈ Ioo s u, ft fs 0 t (γ y) = P i (w y) :=
  by
  obtain ⟨τ, hτ, ho⟩ := X.piece s u hp
  obtain ⟨p1, p2, p3, ⟨i, hi⟩, ⟨i', hi'⟩, p6⟩ := hp
  have hF := (ftH T t).continuousOn
  set δ : ℝ → ℂ := fun v => ft fs 0 t (γ (s + v * (u - s))) with hδ
  have m1 : ∀ v ∈ Icc (0 : ℝ) 1, s + v * (u - s) ∈ Icc (0 : ℝ) 1 := fun v hv =>
    aff_mem p1 p2 p3 hv
  have m2 : ∀ v ∈ Ioo (0 : ℝ) 1, s + v * (u - s) ∈ Ioo s u := fun v hv =>
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have cG : ContinuousOn (fun v => γ (s + v * (u - s))) (Icc 0 1) :=
    X.cont.comp (by fun_prop) m1
  have mG : MapsTo (fun v => γ (s + v * (u - s))) (Icc 0 1) (U t) := fun v hv =>
    X.maps (m1 v hv)
  have hFU : MapsTo (ft fs 0 t) (U t) (U 0) := by have := T.ft_maps 0 t; rwa [zero_add] at this
  have cδ : ContinuousOn δ (Icc 0 1) := hF.comp cG mG
  have dU : MapsTo δ (Icc 0 1) (U 0) := hFU.comp mG
  have off : ∀ v ∈ Ioo (0 : ℝ) 1, δ v ∉ ⋃ i, C 0 i := fun v hv hc => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hc; exact p6 _ (m2 v hv) j hj
  have d0 : δ 0 ∈ C 0 i := by simpa [hδ] using hi
  have d1 : δ 1 ∈ C 0 i' := by simpa [hδ] using hi'
  rcases piece_arc M hA cδ d0 d1 fun v hv => ⟨dU (Ioo_subset_Icc_self hv), off v hv⟩ with
    ⟨g, g1, g2, g3, g4⟩ | ⟨e, hJ⟩
  · obtain ⟨φ, f1, f2, f3, f4, f5⟩ := aff_par p2
    have he : ∀ y ∈ Ioo s u, ft fs 0 t (γ y) = P i (g (φ y)) := fun y hy => by
      rw [(g2 _ (f2 hy)).2]; simp only [hδ, f3]
    refine
      ⟨i, hi, ?_, fun y => g (φ y),
        ⟨g1.comp f1.continuousOn f2, fun y hy => (g2 _ (f2 hy)).1, g3.comp f4, g4.comp f5⟩,
        he⟩
        -- the end is at the same flower
    by_contra hcon
    have hne : i ≠ i' := fun e => hcon (e ▸ hi')
    obtain ⟨O, O', o1, o2, o3, o4, o5⟩ :=
      SeparatedNhds.of_isCompact_isCompact ((T.holes 0).compact i) ((T.holes 0).compact i')
        ((T.holes 0).disj _ _ hne)
    obtain ⟨ε, e1, e2⟩ := (Sd.ac_of (T.holes 0) hA i).low O o1 o3
    have k1 : Tendsto δ (𝓝[<] 1) (𝓝 (δ 1)) :=
      (cδ 1 ⟨zero_le_one, le_rfl⟩).mono_left (by
          rw [nhdsWithin_Icc_eq_nhdsLE one_pos]
          exact nhdsWithin_mono _ Iio_subset_Iic_self)
    obtain ⟨v, ⟨v1, v2⟩, v3⟩ :=
      ((g4.eventually_lt_const e1).and (k1.eventually (o2.mem_nhds (o4 d1))) |>.and
          (Ioo_mem_nhdsLT one_pos)).exists
    exact disjoint_left.1 o5 (e2 _ (g2 v v3).1 v1) ((g2 v v3).2 ▸ v2)
  · exfalso
    have hne := okay_ne M hA N hJ dU hτ ho
    obtain ⟨z', ⟨hz', κ, Y⟩, -⟩ := starStrip N M hA hJ dU hτ ho hne
    obtain ⟨g, g1, g2, g3, g4⟩ := hJ
    obtain ⟨χ, hχ, h2⟩ :=
      lf_exists T hA (g2 _ half_mem).1 (mG (Ioo_subset_Icc_self half_mem))
        (g2 _ half_mem).2.symm
    have h3 :=
      T.f_uniq 0 t isPreconnected_Ioo (hχ.1.comp g1 fun v hv => (g2 v hv).1) (g' := fun v =>
        γ (s + v * (u - s))) (cG.mono Ioo_subset_Icc_self)
        (fun v hv => by rw [zero_add]; exact hχ.2.1 (g2 v hv).1)
        (fun v hv => by rw [comp_apply, hχ.2.2 _ (g2 v hv).1, (g2 v hv).2]; exact off v hv)
        (fun v hv => by rw [comp_apply, hχ.2.2 _ (g2 v hv).1, (g2 v hv).2]) half_mem h2
    exact
      hno e _ hne (by rw [hχ.2.2 _ (Y.maps half_mem), Y.mid]; exact hz')
        ⟨g, κ, χ, g1, fun v hv => (g2 v hv).1, g3, g4, by
          rw [hχ.2.2 _ (Y.maps half_mem), Y.mid]; exact Y, hχ, h3, rfl⟩

omit N M hA in
/-- the times at which a good leaf hits the flowers -/
lemma hits_cpt {γ : ℝ → ℂ} (h1 : ContinuousOn γ (Icc 0 1)) (h2 : MapsTo γ (Icc 0 1) (U t)) :
    IsCompact (Icc (0 : ℝ) 1 ∩ (fun x => ft fs 0 t (γ x)) ⁻¹' ⋃ i, C 0 i) :=
  isCompact_Icc.of_isClosed_subset
    (((ftH T t).continuousOn.comp h1 h2).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_iUnion_of_finite fun i => ((T.holes 0).compact i).isClosed))
    inter_subset_left

/-- **One side.** `Q` is a lift of the strip of `i` that starts at the island `i`. The part of the
leaf over `[x₁, x₂]` has no piece in a star, and is at the island `i` at one of its ends. Then all
its hits are at this island,
and each component of the rest is trivial. -/
theorem side_isl (H : Little U C L fs is) (ht : (t : ZMod p) = 0) {i : ZMod p} {Q : ℂ → ℂ}
    (hQ : Lf (ft fs 0 t) (P i) (U t) (h i) Q) (hlow : ∀ O, IsOpen O → Isl U C fs t i ⊆ O → ∃ ε >
    0, ∀ z ∈ S (h i), z.im < ε → Q z ∈ O)
    {γ : ℝ → ℂ} {j j' : ZMod p} (X : Nc.Leaf c r K a θ t (U t) (C 0) Θ Θ' (ft fs 0 t) γ j j')
        {x₁ x₂ : ℝ} (h0 : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (h1 : x₂ ≤ 1) (hx₁ : ft fs 0 t (γ x₁) ∈ ⋃ i,
        C 0 i) (hx₂ : ft fs 0 t (γ x₂) ∈ ⋃ i, C 0 i)
    (hno : ∀ s u, x₁ ≤ s → u ≤ x₂ → PcF (ft fs 0 t) (C 0) γ s u → ∀ (e : Arc P h) y,
        e.e ≠ e.f → Θ (ft fs 0 t y) ∈ Z → ¬ AtStar r Z (U t) Θ (ft fs 0 t) γ s u e y)
        (hi : γ x₁ ∈ Isl U C fs t i ∨ γ x₂ ∈ Isl U C fs t i) :
    γ x₁ ∈ Isl U C fs t i ∧ γ x₂ ∈ Isl U C fs t i ∧ ∀ y ∈ Ioo x₁ x₂, γ y ∉ Isl U C fs t i → ∃ s u,
        y ∈ Ioo s u ∧ x₁ ≤ s ∧ u ≤ x₂ ∧ γ s ∈ Isl U C fs t i ∧ γ u ∈ Isl U C fs t i ∧ ∃ w,
        Ret (h i) w s u ∧ ∀ y ∈ Ioo s u, γ y = Q (w y) := by
  set E := Icc (0 : ℝ) 1 ∩ (fun x => ft fs 0 t (γ x)) ⁻¹' ⋃ i, C 0 i with hE
  have hEc : IsCompact E := hits_cpt T X.cont X.maps
  have hU := T.opn t
  have cl : IsClosed (Isl U C fs t i) := (isl_cpt T H t i).isClosed
  have hmap : ∀ x, γ x ∈ Isl U C fs t i → ft fs 0 t (γ x) ∈ C 0 i :=
      fun x hx => by have := isl_maps T t i hx; rwa [ht, add_zero] at this
  obtain ⟨O, o1, o2, -, o4⟩ := isl_iso T H ht i
  -- the island of a hit is locally constant
  have loc : ∀ y ∈ E, ∀ᶠ z in 𝓝[E] y, (γ z ∈ Isl U C fs t i) = (γ y ∈ Isl U C fs t i) :=
      fun y hy => by
    have hc : ContinuousWithinAt γ E y := (X.cont y hy.1).mono inter_subset_left
    have hc' : ContinuousWithinAt (fun x => ft fs 0 t (γ x)) E y := (((ftH T t).continuousOn.comp
        X.cont X.maps) y hy.1).mono inter_subset_left
    by_cases h : γ y ∈ Isl U C fs t i
    · have hN : IsClosed (⋃ k ∈ {k | k ≠ i}, C 0 k) := (toFinite _).isClosed_biUnion fun k _ =>
        ((T.holes 0).compact k).isClosed
      have h2 : ft fs 0 t (γ y) ∉ ⋃ k ∈ {k | k ≠ i}, C 0 k := fun h3 => by
        obtain ⟨k, hk, h4⟩ := mem_iUnion₂.1 h3
        exact disjoint_left.1 ((T.holes 0).disj _ _ hk) h4 (hmap y h)
      filter_upwards [hc.eventually (o1.mem_nhds (o2 h)), hc'.eventually (hN.isOpen_compl.mem_nhds
          h2), self_mem_nhdsWithin] with z z1 z2 z3
      refine propext ⟨fun _ => h, fun _ => o4 ⟨z1, ?_⟩⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 z3.2
      by_cases hki : k = i
      · exact hki ▸ hk
      · exact absurd (mem_biUnion (s := {k | k ≠ i}) hki hk) z2
    · filter_upwards [hc.eventually (cl.isOpen_compl.mem_nhds h)] with z hz using propext ⟨fun h'
        => absurd h' hz, fun h' => absurd h' h⟩
  -- the pieces
  have pc : ∀ s u, x₁ ≤ s → u ≤ x₂ → Gap E s u → ((γ s ∈ Isl U C fs t i) = (γ u ∈ Isl U C fs t i))
      ∧ (γ s ∈ Isl U C fs t i → ∃ w, Ret (h i) w s u ∧ ∀ y ∈ Ioo s u, γ y = Q (w y)) :=
      fun s u hs hu ⟨g1, g2, g3, g4⟩ => by
    have hp : PcF (ft fs 0 t) (C 0) γ s u := ⟨g1.1.1, g3, g2.1.2, mem_iUnion.1 g1.2,
        mem_iUnion.1 g2.2, fun v hv k hk => g4 v hv ⟨⟨g1.1.1.trans hv.1.le, hv.2.le.trans g2.1.2⟩,
        mem_iUnion.2 ⟨k, hk⟩⟩⟩
    obtain ⟨k, k1, k2, w, ⟨w1, w2, w3, w4⟩, w5⟩ := piece_ret N M T hA X hp (hno s u hs hu hp)
    have hsub : Ioo s u ⊆ Icc 0 1 := fun v hv => ⟨g1.1.1.trans hv.1.le, hv.2.le.trans g2.1.2⟩
    have gs : Tendsto γ (𝓝[>] s) (𝓝 (γ s)) := ((X.cont s g1.1).mono
      (Ico_subset_Icc_self.trans (Icc_subset_Icc g1.1.1 g2.1.2)) |>.mono_left (by
      rw [nhdsWithin_Ico_eq_nhdsGE g3]; exact nhdsWithin_mono _ Ioi_subset_Ici_self))
    have gu : Tendsto γ (𝓝[<] u) (𝓝 (γ u)) := ((X.cont u g2.1).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc g1.1.1 g2.1.2)) |>.mono_left (by
      rw [nhdsWithin_Ioc_eq_nhdsLE g3]; exact nhdsWithin_mono _ Iio_subset_Iic_self))
    -- from one end to the other
    have key : ∀ {l l' : Filter ℝ} {x x' : ℝ} [l.NeBot] [l'.NeBot], Ioo s u ∈ l → Ioo s u ∈ l' →
        Tendsto γ l (𝓝 (γ x)) → Tendsto γ l' (𝓝 (γ x')) → Tendsto (fun y => (w y).im) l (𝓝 0)
        → Tendsto (fun y => (w y).im) l' (𝓝 0) → ft fs 0 t (γ x) ∈ C 0 k →
        γ x ∈ Isl U C fs t i → γ x' ∈ Isl U C fs t i ∧ ∃ w, Ret (h i) w s u ∧ ∀ y ∈ Ioo s u, γ y =
            Q (w y) := fun {l l' x x'} _ _ l1 l2 t1 t2 t3 t4 hk hx => by
      obtain rfl : k = i := by
        by_contra hki
        exact disjoint_left.1 ((T.holes 0).disj _ _ hki) hk (hmap x hx)
      obtain ⟨n, hn⟩ := isl_conv T H ht (Sd.ac_of (T.holes 0) hA k) hQ.1 hQ.2.1 hQ.2.2 hlow l1
          (X.cont.mono hsub) (fun y hy => X.maps (hsub hy)) (t1.mono_right (nhds_le_nhdsSet hx))
          w1 w2 t3 w5
      refine ⟨?_, fun y => w y + n, ⟨w1.add continuousOn_const, fun y hy => CanonProof.add_mem (w2
          y hy) n, by simpa using w3, by simpa using w4⟩, hn⟩
      by_contra hx'
      obtain ⟨G, G', q1, q2, q3, q4, q5⟩ := SeparatedNhds.of_isCompact_isCompact (isl_cpt T H t k)
          (isCompact_singleton (x := γ x')) (disjoint_singleton_right.2 hx')
      obtain ⟨ε, e1, e2⟩ := hlow G q1 q3
      obtain ⟨y, ⟨y1, y2⟩, y3⟩ := ((t4.eventually_lt_const e1).and (t2.eventually (q2.mem_nhds (q4
          rfl))) |>.and l2).exists
      exact disjoint_left.1 q5 (e2 (w y + n) (CanonProof.add_mem (w2 y y3) n) (by simpa using y1))
          (hn y y3 ▸ y2)
    have a1 := key (Ioo_mem_nhdsGT g3) (Ioo_mem_nhdsLT g3) gs gu w3 w4 k1
    have a2 := key (Ioo_mem_nhdsLT g3) (Ioo_mem_nhdsGT g3) gu gs w4 w3 k2
    exact ⟨propext ⟨fun h => (a1 h).1, fun h => (a2 h).1⟩, fun h => (a1 h).2⟩
  have e1 : x₁ ∈ E := ⟨⟨h0, h12.trans h1⟩, hx₁⟩
  have e2 : x₂ ∈ E := ⟨⟨h0.trans h12, h1⟩, hx₂⟩
  have hx : γ x₁ ∈ Isl U C fs t i := hi.elim id fun h => (const_of_gaps hEc loc e1 e2 h12 fun s u
      hs hu hg => (pc s u hs hu hg).1).mpr h
  have all : ∀ x ∈ E, x₁ ≤ x → x ≤ x₂ → γ x ∈ Isl U C fs t i := fun x hx' k1 k2 => (const_of_gaps
      hEc loc e1 hx' k1 fun s u hs hu hg => (pc s u hs (hu.trans k2) hg).1).mp hx
  refine ⟨hx, all _ e2 h12 le_rfl, fun y hy hyI => ?_⟩
  obtain ⟨s, u, g, g1, g2, g3⟩ := Pn.exists_gap hEc e1 e2 hy.1 hy.2 fun hyE => hyI (all y hyE
      hy.1.le hy.2.le)
  have hs := all s g.1 g2 (g.2.2.1.le.trans g3)
  exact ⟨s, u, g1, g2, g3, hs, all u g.2.1 (g2.trans g.2.2.1.le) g3, (pc s u g2 g3 g).2 hs⟩

/-! ## 3. The good leaf -/

/--
**(H4′) for one leaf.** `γ` is the lift of the leaf `x` by `ι^t`. All its pieces in stars are at
the star point `y`, and there is at most one. Then the leaf is good for the periodic lift `Pt`.
(There is one piece in the star `y`, and its arc is `b`:
otherwise the leaf would stay at the island of `b.e`.) -/
theorem good_star (H : Little U C L fs is) (M' : Mrk K (U t) (C t) Θ')
    (ht : (t : ZMod p) = 0) {b : Arc P h} (hb : b.e ≠ b.f) {y : ℂ}
    (hz : Θ (ft fs 0 t y) ∈ Z) {κ : ℝ → ℂ} (X : StarPath r Z Θ b (Θ (ft fs 0 t y)) κ)
    {Pt : ℂ → ℂ} (c1 : Lf (ft fs 0 t) (P b.e) (U t) (h b.e) Pt) (c2 : Pt (κ (1 / 2)) = y)
    (hL : Lifted U C L fs t b Pt) {γ : ℝ → ℂ}
    (Y : Nc.Leaf c r K a θ t (U t) (C 0) Θ Θ' (ft fs 0 t) γ b.e b.f)
    (one :
      ∀ s u (e : Arc P h) y',
        PcF (ft fs 0 t) (C 0) γ s u →
          e.e ≠ e.f →
            Θ (ft fs 0 t y') ∈ Z → AtStar r Z (U t) Θ (ft fs 0 t) γ s u e y' → y' = y)
    (one' :
      ∀ s u (e : Arc P h) s' u' (e' : Arc P h),
        PcF (ft fs 0 t) (C 0) γ s u →
          e.e ≠ e.f →
            AtStar r Z (U t) Θ (ft fs 0 t) γ s u e y →
              PcF (ft fs 0 t) (C 0) γ s' u' →
                e'.e ≠ e'.f → AtStar r Z (U t) Θ (ft fs 0 t) γ s' u' e' y → s = s')
    {f : ℂ → ℂ} {x : ℝ} {k : Pw.Cv} (hk : Pw.Leaf f x k)
    (hγ : ∀ y ∈ Ioo (0 : ℝ) 1, ft is 0 t (γ y) = f (x + y * I)) :
    ∃ g u v, Fl.Good U C fs is t b Pt k g u v :=
  by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨zero_le_one, le_rfl⟩
      -- the ends
  obtain ⟨k₀, k₁, e0, e1, W⟩ := Y.crv
  have s0 : γ 0 ∈ C t b.e := e0 ▸ M'.mem_of (Y.maps h01) W.start
  have s1 : γ 1 ∈ C t b.f := e1 ▸ M'.mem_of (Y.maps h11) W.stop
  have s0' := sub_isl T H t _ s0
  have s1' := sub_isl T H t _ s1
  have hits : ∀ {i x}, γ x ∈ Isl U C fs t i → ft fs 0 t (γ x) ∈ C 0 i := fun {i x} hx => by
    have := isl_maps T t i hx; rwa [ht, add_zero] at this
  have hits' : ∀ {i x}, γ x ∈ Isl U C fs t i → ft fs 0 t (γ x) ∈ ⋃ i, C 0 i := fun hx =>
    mem_iUnion.2
      ⟨_, hits hx⟩
        -- the lift at the other end
  have c1' : Lf (ft fs 0 t) (P b.f) (U t) (h b.f) fun z => Pt (b.T' z) :=
    ⟨c1.1.comp b.L.d'.continuousOn b.L.m', fun z hz => c1.2.1 (b.L.m' hz), fun z hz =>
      (c1.2.2 _ (b.L.m' hz)).trans (b.L.symm.c z hz)⟩
  have low' :
    ∀ O,
      IsOpen O →
        Isl U C fs t b.f ⊆ O → ∃ ε > 0, ∀ z ∈ S (h b.f), z.im < ε → Pt (b.T' z) ∈ O :=
    fun O hO hIO => by
    obtain ⟨ε, e1, e2⟩ := hL.far O hO hIO
    exact
      ⟨ε, e1, fun z hz hz' => e2 _ (b.L.m' hz) (by rwa [b.L.r z hz])⟩
        -- the piece in the star
  obtain ⟨u, v, e, hp, hef, hs⟩ :
    ∃ s u,
      ∃ e : Arc P h,
        PcF (ft fs 0 t) (C 0) γ s u ∧
          e.e ≠ e.f ∧ AtStar r Z (U t) Θ (ft fs 0 t) γ s u e y :=
    by
    by_contra! hcon
    have :=
      (side_isl N M T hA H ht c1 hL.low Y le_rfl zero_le_one le_rfl (hits' s0') (hits' s1')
            (fun s u _ _ hp e y' hef hy' hs =>
              hcon s u e hp hef (one s u e y' hp hef hy' hs ▸ hs))
            (.inl s0')).2.1
    exact disjoint_left.1 (isl_disj T t hb) this s1'
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := id hp
  obtain ⟨-, l2, l3⟩ :=
    side_isl N M T hA H ht c1 hL.low Y le_rfl p1 (p2.le.trans p3) (hits' s0')
      (mem_iUnion.2 p4)
      (fun s' u' _ hu' hp' e' y' hef' hy' hs' => by
        have := one' _ _ _ _ _ _ hp hef hs hp' hef' (one _ _ _ _ hp' hef' hy' hs' ▸ hs');
        have := hp'.2.1; linarith)
      (.inl s0')
  obtain ⟨r1, -, r3⟩ :=
    side_isl N M T hA H ht c1' low' Y (p1.trans p2.le) p3 le_rfl (mem_iUnion.2 p5)
      (hits' s1')
      (fun s' u' hs'' _ hp' e' y' hef' hy' hs' => by
        have := one' _ _ _ _ _ _ hp hef hs hp' hef' (one _ _ _ _ hp' hef' hy' hs' ▸ hs');
        linarith)
      (.inr s1')
        -- its arc is `b`
  have uniq : ∀ {z i j}, z ∈ C 0 i → z ∈ C 0 j → i = j := fun {z i j} h1 h2 => by
    by_contra hij; exact disjoint_left.1 ((T.holes 0).disj _ _ hij) h1 h2
  obtain ⟨φ, f1, f2, f3, f4, f5⟩ := aff_par p2
  have hin : ∀ v' ∈ Ioo (0 : ℝ) 1, u + v' * (v - u) ∈ Ioo u v := fun v' hv =>
    ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hsub : Ioo u v ⊆ Icc 0 1 := fun w hw => ⟨p1.trans hw.1.le, hw.2.le.trans p3⟩
  have gs : Tendsto γ (𝓝[>] u) (𝓝 (γ u)) :=
    ((Y.cont u ⟨p1, p2.le.trans p3⟩).mono
        (Ico_subset_Icc_self.trans (Icc_subset_Icc p1 p3)) |>.mono_left
      (by rw [nhdsWithin_Ico_eq_nhdsGE p2]; exact nhdsWithin_mono _ Ioi_subset_Ici_self))
  have gu : Tendsto γ (𝓝[<] v) (𝓝 (γ v)) :=
    ((Y.cont v ⟨p1.trans p2.le, p3⟩).mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc p1 p3)) |>.mono_left
      (by rw [nhdsWithin_Ioc_eq_nhdsLE p2]; exact nhdsWithin_mono _ Iio_subset_Iic_self))
  have hFc : ∀ x ∈ Icc (0 : ℝ) 1, ContinuousAt (ft fs 0 t) (γ x) := fun x hx =>
    (ftH T t).continuousOn.continuousAt ((T.opn t).mem_nhds (Y.maps hx))
  have E : e.Eqv b :=
    by
    obtain ⟨g, κ', χ, g1, g2, g3, g4, X', hχ, x1, x2⟩ := hs
    have low :
      ∀ {i : ZMod p} {w : ℝ → ℂ} {l : Filter ℝ} {z : ℂ} [l.NeBot],
        Ioo u v ∈ l →
          (∀ y ∈ Ioo u v, w y ∈ S (h i) ∧ P i (w y) = ft fs 0 t (γ y)) →
            Tendsto (fun y => (w y).im) l (𝓝 0) →
              Tendsto (fun y => ft fs 0 t (γ y)) l (𝓝 z) → (∃ j, z ∈ C 0 j) → z ∈ C 0 i :=
      fun {i w l z} _ l1 l2 l3 l4 ⟨j, hj⟩ =>
      by
      by_contra hcon
      have hne : i ≠ j := fun e => hcon (e ▸ hj)
      obtain ⟨O, O', o1, o2, o3, o4, o5⟩ :=
        SeparatedNhds.of_isCompact_isCompact ((T.holes 0).compact i) ((T.holes 0).compact j)
          ((T.holes 0).disj _ _ hne)
      obtain ⟨ε, e1, e2⟩ := (Sd.ac_of (T.holes 0) hA i).low O o1 o3
      obtain ⟨v, ⟨v1, v2⟩, v3⟩ :=
        ((l3.eventually_lt_const e1).and (l4.eventually (o2.mem_nhds (o4 hj))) |>.and
            l1).exists
      exact disjoint_left.1 o5 (e2 _ (l2 v v3).1 v1) ((l2 v v3).2 ▸ v2)
    have eg : ∀ y ∈ Ioo u v, P e.e (g (φ y)) = ft fs 0 t (γ y) := fun y hy => by
      rw [← hχ.2.2 _ (g2 (f2 hy)), x1 _ (f2 hy), f3]
    have a1 :=
      low (i := e.e) (w := fun y => g (φ y)) (Ioo_mem_nhdsGT p2)
        (fun y hy => ⟨g2 (f2 hy), eg y hy⟩) (g3.comp f4)
        ((hFc u ⟨p1, p2.le.trans p3⟩).tendsto.comp gs) p4
    have a2 :=
      low (i := e.f) (w := fun y => e.T (g (φ y))) (Ioo_mem_nhdsLT p2)
        (fun y hy => ⟨e.L.m (g2 (f2 hy)), by rw [e.L.c _ (g2 (f2 hy))]; exact eg y hy⟩)
        (g4.comp f5) ((hFc v ⟨p1.trans p2.le, p3⟩).tendsto.comp gu) p5
    exact starEqv N M hA hz X' X (uniq a1 (hits l2)) (uniq a2 (hits r1))
  obtain ⟨g, κ', χ, g1, g2, g3, g4, X', hχ, x1, x2⟩ := AtStar.eqv hA E hs
  have q1 : κ' (1 / 2) = κ (1 / 2) := starMid N M hA hz X' X hb
  have q2 : EqOn χ Pt (S (h b.e)) :=
    lf_uniq T hA hχ c1 (X.maps half_mem)
      (by rw [c2, ← q1]; exact x2)
        -- the curve
  obtain ⟨n1, n2, n3⟩ := hk
  have hD : ∀ y ∈ Ioo k.a k.b, γ y ∈ U t ∧ ft is 0 t (γ y) = k.γ y := fun y hy => by
    rw [n1, n2] at hy; exact ⟨Y.maps (Ioo_subset_Icc_self hy), by rw [n3 y hy, hγ y hy]⟩
  let G : Pw.Cv :=
    k.lift (T.opn t) (imm0 T t).holo (imm0 T t).imm (g := γ)
      (Y.cont.mono (by rw [n1, n2]; exact Ioo_subset_Icc_self)) hD
  have G1 : G.a = 0 := n1
  have G2 : G.b = 1 := n2
  have G3 : G.γ = γ := rfl
  refine
    ⟨G, u, v,
      { img := ⟨rfl, rfl, fun y hy => (hD y hy).2.symm⟩, inU := fun y hy => (hD y hy).1,
        start := ?_, fin := ?_, le_u := G1.trans_le p1, lt := p2,
        v_le := p3.trans_eq G2.symm, at_u := fun _ => l2, at_v := fun _ => r1, mid := ?_,
        left := ?_, right := ?_ }⟩
  · rw [G1, G3]
    exact
      Tendsto.mono_right ((Y.cont 0 h01).mono_left (by
            rw [nhdsWithin_Icc_eq_nhdsGE one_pos]
            exact nhdsWithin_mono _ Ioi_subset_Ici_self))
        (nhds_le_nhdsSet s0)
  · rw [G2, G3]
    exact
      Tendsto.mono_right
        ((Y.cont 1 h11).mono_left
          (by
            rw [nhdsWithin_Icc_eq_nhdsLE one_pos]
            exact nhdsWithin_mono _ Iio_subset_Iic_self))
        (nhds_le_nhdsSet s1)
  · refine
      ⟨fun y => g (φ y),
        ⟨g1.comp f1.continuousOn f2, fun y hy => g2 (f2 hy), g3.comp f4, g4.comp f5⟩,
        fun y hy => ?_⟩
    rw [G3, ← q2 (g2 (f2 hy)), x1 _ (f2 hy), f3]
  · rw [G1, G3]
    intro y hy hyI
    obtain ⟨s', u', j1, j2, j3, j4, j5, j6⟩ := l3 y hy hyI
    exact ⟨s', u', j1, j2, j3, fun _ => j4, j5, j6⟩
  · rw [G2, G3]
    intro y hy hyI
    obtain ⟨s', u', j1, j2, j3, j4, j5, j6⟩ := r3 y hy hyI
    exact ⟨s', u', j1, j2, j3, j4, fun _ => j5, j6⟩
end

/-! ## 4. The leaves of a canonical rectangle -/
section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {fs is : ℕ → ℂ → ℂ} {Θs : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

omit [NeZero q] in
/--
**The marking of time `t` takes `L t i` to the little set of time `0`**, if `f` maps the little
sets of the plane into each other.
-/
theorem mem_lvl (T : Tower p U C fs is) (H : Little U C L fs is)
    (hM : ∀ t, Mrk K (U t) (C t) (Θs t))
    (hs : ∀ t, ∀ z ∈ U t, (f c)^[t] (Θs t z) = Θs 0 (ft fs 0 t z))
    (hΛ : ∀ i, MapsTo (f c) (Θs 0 '' L 0 i) (Θs 0 '' L 0 (i + 1))) {t : ℕ} {i : ZMod p}
    {y : ℂ} (hy : y ∈ U t) (hx : Θs t y ∈ Θs 0 '' L 0 i) : y ∈ L t i :=
  by
  obtain ⟨Λ, l1, l2, l3⟩ := (hM t).exists_inv
  have hF : MapsTo (ft fs 0 t) (U t) (U 0) := by have := T.ft_maps 0 t; rwa [zero_add] at this
  have it : ∀ (s : ℕ) i, MapsTo (f c)^[s] (Θs 0 '' L 0 i) (Θs 0 '' L 0 (i + s)) := fun s =>
    by
    induction s with
    | zero => intro i z hz; simpa using hz
    | succ s ih => intro i z hz; rw [Function.iterate_succ_apply]; convert ih (i + 1) (hΛ i hz)
          using 3; push_cast; ring
  set Q := Λ '' (Θs 0 '' L 0 i) with hQ
  have q1 : IsPreconnected Q :=
    ((H.conn 0 i).isPreconnected.image _ ((hM 0).cont.mono (H.sub' 0 i))).image _
      l1.continuousOn
  have q2 : ∀ z ∈ Q, z ∈ U t ∧ ft fs 0 t z ∈ L 0 (i + t) :=
    by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, e⟩ := it t i hw
    have h1 := hs t _ (l2 w).1
    rw [(l2 w).2, ← e] at h1
    exact
      ⟨(l2 w).1, (hM 0).inj (H.sub' 0 _ hz) (hF (l2 w).1) h1 ▸ hz⟩
        -- the flower is in both
  obtain ⟨u, hu⟩ := ((T.holes t).conn i).nonempty
  have hu' : u ∈ Q := by
    obtain ⟨k, rfl, hk⟩ := (hM t).petal hu
    have h1 : Θs t u ∈ Θs 0 '' C 0 (fl k) := by
      rw [(hM 0).img]
      exact mem_iUnion₂.2 ⟨k, rfl, hk⟩
    exact ⟨_, image_mono (H.sub 0 _) h1, l3 u ((T.holes t).sub _ hu)⟩
  obtain ⟨O, o1, o2, o3, o4⟩ := H.iso_t T t i
  have h1 : Q ⊆ O ∪ (L t i)ᶜ := fun x _ =>
    by
    by_cases h : x ∈ L t i
    exacts [.inl (o2 h), .inr h]
  have hyQ : y ∈ Q := ⟨_, hx, l3 y hy⟩
  by_contra hcon
  obtain ⟨z, hz, hz1, hz2⟩ :=
    q1 _ _ o1 (H.cpt t i).isClosed.isOpen_compl h1 ⟨u, hu', o2 (H.sub t i hu)⟩
      ⟨y, hyQ, hcon⟩
  exact hz2 (o4 ⟨hz1, (q2 z hz).2⟩)

variable (N : Nest c r p q K a θ Z) (T : Tower p U C fs is) (H : Little U C L fs is)
  (hM : ∀ t, Mrk K (U t) (C t) (Θs t))
  (hs : ∀ t, ∀ z ∈ U t, (f c)^[t] (Θs t z) = Θs 0 (ft fs 0 t z))
  (hL : ∀ i, Θs 0 '' L 0 i ⊆ fill c)
  (hΛ : ∀ i, MapsTo (f c) (Θs 0 '' L 0 i) (Θs 0 '' L 0 (i + 1)))
  (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) {lw : ZMod p → ℝ}
  {Ce : ℝ} {D : Canon (U 0) (C 0) lw Ce} {E : D.Quads h P} {A : Fin D.m → Arc P h}
  (hAr : ∀ a, Is E (A a) (a, true))
include N T H hM hs hL hΛ hA hAr

/--
**(H3) and (H4′) at one time `t ∈ pℤ`**, for the arc `A o` with the center `x`, `f^t x = x`. There
is one lift `Pt`; a leaf of the rectangle `o` whose pieces in stars are over `x`, and at most one,
is good for it.
-/
theorem star_lift {t : ℕ} (ht : (t : ZMod p) = 0) {o : Fin D.m} (hb : (A o).e ≠ (A o).f)
    {x : ℂ} (hx : x ∈ Z) (h1 : x ∈ Θs 0 '' L 0 (A o).e) (h2 : x ∈ Θs 0 '' L 0 (A o).f)
    (hf : (f c)^[t] x = x) {κ : ℝ → ℂ} (X : StarPath r Z (Θs 0) (A o) x κ) :
    ∃ Pt,
      Lifted U C L fs t (A o) Pt ∧
        ∀ s n,
          t + s = n →
            ∀ ℓ ∈ Lv D.XH,
              ℓ.1 = o →
                ∀ l : ℝ → ℂ,
                  (∀ y ∈ Ioo (0 : ℝ) 1, ft is 0 n (l y) = lp D.qh (ℓ, y)) →
                    Nc.Leaf c r K a θ t (U t) (C 0) (Θs 0) (Θs t) (ft fs 0 t)
                        (fun y => ft is t s (l y)) (D.hs ℓ.1) (D.ht ℓ.1) →
                      (∀ u v (e : Arc P h) y,
                          PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l y)) u v →
                            e.e ≠ e.f →
                              Θs 0 (ft fs 0 t y) ∈ Z →
                                AtStar r Z (U t) (Θs 0) (ft fs 0 t)
                                    (fun y => ft is t s (l y)) u v e y →
                                  Θs t y = x ∧
                                    ∀ u' v' (e' : Arc P h) y',
                                      PcF (ft fs 0 t) (C 0) (fun y => ft is t s (l y)) u'
                                          v' →
                                        e'.e ≠ e'.f →
                                          Θs 0 (ft fs 0 t y') ∈ Z →
                                            AtStar r Z (U t) (Θs 0) (ft fs 0 t)
                                                (fun y => ft is t s (l y)) u' v' e' y' →
                                              u = u') →
                        ∀ k,
                          Pw.Leaf (fun w => P (A o).e (E.Φ (o, true) w)) ℓ.2 k →
                            ∃ g u v, Fl.Good U C fs is t (A o) Pt k g u v :=
  by
  obtain ⟨y, hy, rfl⟩ : x ∈ Θs t '' U t := by rw [(hM t).sur]; trivial
  have e1 : Θs 0 (ft fs 0 t y) = Θs t y := by rw [← hs t y hy, hf]
  rw [← e1] at X
  have hz : Θs 0 (ft fs 0 t y) ∈ Z := by rwa [e1]
  obtain ⟨-, -, Pt, c1, c2, hLt⟩ :=
    lifted_star N (hM 0) T hA H ht hL hb (mem_lvl T H hM hs hΛ hy h1)
      (mem_lvl T H hM hs hΛ hy h2) hz X
  refine ⟨Pt, hLt, fun s n hn ℓ hℓ hℓa l hl Y one k hk => ?_⟩
  obtain ⟨b, x'⟩ := ℓ
  obtain rfl : b = o := hℓa
  have hI := hAr b
  have b1 : D.hs b = (A b).e := hI.1
  have b2 : D.ht b = (A b).f := hI.2.1
  dsimp only at Y
  rw [b1, b2] at Y
  have inU :
    ∀ {u v} {e : Arc P h} {y'},
      AtStar r Z (U t) (Θs 0) (ft fs 0 t) (fun y => ft is t s (l y)) u v e y' → y' ∈ U t :=
    fun ⟨_, κ', χ, _, _, _, _, X', hχ, _, e2⟩ => e2 ▸ hχ.2.1 (X'.maps half_mem)
  refine
    good_star N (hM 0) T hA H (hM t) ht hb hz X c1 c2 hLt Y
      (fun u v e y' g1 g2 hz' g3 => (hM t).inj (inU g3) hy (one u v e y' g1 g2 hz' g3).1)
      (fun u v e u' v' e' g1 g2 g3 g1' g2' g3' =>
        (one u v e _ g1 g2 hz g3).2 u' v' e' _ g1' g2' hz g3')
      hk fun y hy' => ?_
  have h3 := hl y hy'
  rw [← hn, ft_add, zero_add] at h3
  rw [h3, ← b1]
  exact
    (E.base b _
        ⟨by simpa using (show x' ∈ Ioo 0 (D.XH b) from hℓ), by simpa using hy'⟩).symm

end
end MLC.Pn
