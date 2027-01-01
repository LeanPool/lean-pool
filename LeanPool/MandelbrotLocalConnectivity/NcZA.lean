/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.Order.ExtendFrom
public import LeanPool.MandelbrotLocalConnectivity.NcW
public import LeanPool.MandelbrotLocalConnectivity.PwF

/-!
# `NoCross`: two rectangles in one star do not have linked ends

`notes-review/AL-blueprint-C.md`, section 3; `AL-proof.md`, 9.2.

* `okay_of_star`: the class of a curve of an arc with a star path is aligned (the converse of
  `starPath_of_adj`). In words: the lower half of the path reads a power of the letter of the
  first flower, the upper half a power of that of the second one.
* `landed`: each rectangle has a leaf that lands at both ends, off the cusps; so it has a class.
* **`noCross`**: by `Ga.starCross'` (S5) two such leaves with linked ends have a common point; but
  the rectangles are disjoint.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Funnel MLC.Surf MLC.CanonProof MLC.Tw MLC.Fl MLC.Pn

/-- a limit of points that enter each neighborhood of a compact set is in the set -/
lemma land_mem {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℂ} {C : Set ℂ} {z : ℂ}
    (hC : IsCompact C) (hz : Tendsto f l (𝓝 z))
    (h : ∀ O, IsOpen O → C ⊆ O → ∀ᶠ x in l, f x ∈ O) : z ∈ C :=
  by
  by_contra hne
  obtain ⟨O, O', o1, o2, o3, o4, o5⟩ :=
    SeparatedNhds.of_isCompact_isCompact hC (isCompact_singleton (x := z))
      (disjoint_singleton_right.2 hne)
  obtain ⟨x, h1, h2⟩ := ((h O o1 o3).and (hz.eventually (o2.mem_nhds (o4 rfl)))).exists
  exact disjoint_left.1 o5 h1 h2

section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U : Set ℂ} {C : ZMod p → Set ℂ} {Θ : ℂ → ℂ}
  {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

/-- **an arc with a star path is aligned** -/
theorem okay_of_star (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ) (hA : ∀ j, Height.AnnularCover U
    (⋃ i, C i) (C j) (h j) (P j)) {e : CanonProof.Arc P h} {γ : ℝ → ℂ} {σ : Cl p q}
    (hJ : e.Joins γ) (hγU : MapsTo γ (Icc 0 1) U)
    (hσ : InC r K a θ (fun t => Θ (γ t)) σ) {z : ℂ} (hz : z ∈ Z) {κ : ℝ → ℂ} (X : StarPath r Z Θ e
        z κ) : Okay σ := by
  intro s hs
  have hp := fun j => (hA j).pos
  obtain ⟨k1, k2⟩ := joins_flw M hA hJ hγU hσ
  obtain ⟨g, g1, g2, g3, g4⟩ := hJ
  obtain ⟨W, hW⟩ := strip_rdr M hA N.toNestP e.e
  have hW' : Rdr r θ (fun z => Θ (P e.f z)) (S (h e.f)) fun w => W (e.T' w) := (hW.comp
    e.L.d'.continuousOn e.L.m').congr (fun w hw => by change Θ (P e.f w) = Θ (P e.e (e.T' w)); rw
    [e.L.symm.c w hw]) fun _ _ => rfl
  obtain ⟨V, v1, v2, v3⟩ := word_ends N hσ
  obtain ⟨b, hb⟩ := readerU isPreconnected_Ioo (v1.mono Ioo_subset_Icc_self) ((hW.comp g1 fun t ht
      => (g2 t ht).1).congr (fun t ht => by change Θ (γ t) = Θ (P e.e (g t)); rw [(g2 t ht).2])
      fun _ _ => rfl)
  have m1 := X.maps half_mem
  -- the lower half
  obtain ⟨m, hm⟩ : ∃ m : ℤ, proj s (W (κ (1 / 2))) = proj s b * FreeGroup.of e.e ^ m := by
    obtain ⟨ε, e1, e2⟩ := lw_low N M hA hs hW
    obtain ⟨t, h1, h2, h3⟩ := ((g3.eventually_lt_const e1).and ((show ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).and v2)).exists
    obtain ⟨i, hi⟩ := (e2 _ (g2 t h2).1 h1).rl (hp _) (star_lw N M hA hs hz X hW)
    rw [show W (g t) = b * V t from hb t h2, h3, mul_one] at hi
    exact ⟨i, hi⟩
  -- the upper half
  obtain ⟨n, hn⟩ : ∃ n : ℤ, proj s (W (κ (1 / 2))) = proj s b * proj s σ.w * FreeGroup.of e.f ^ n
      := by
    obtain ⟨ε, e1, e2⟩ := lw_low N M hA hs hW'
    obtain ⟨t, h1, h2, h3⟩ := ((g4.eventually_lt_const e1).and ((show ∀ᶠ t in 𝓝[<] (1 : ℝ),
        t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos).and v3)).exists
    obtain ⟨i, hi⟩ := (e2 _ (e.L.m (g2 t h2).1) h1).rl (hp _) (star_lw N M hA hs hz (X.rev hp) hW')
    change proj s (W (e.T' (e.T (κ (1 - 1 / 2))))) = proj s (W (e.T' (e.T (g t))))
        * FreeGroup.of e.f ^ i at hi
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, e.L.l _ m1, e.L.l _ (g2 t h2).1, show W (g t) =
        b * V t from hb t h2, h3, map_mul] at hi
    exact ⟨i, hi⟩
  refine ⟨m, -n, ?_⟩
  rw [k1, k2, zpow_neg, eq_mul_inv_iff_mul_eq]
  exact mul_left_cancel (a := proj s b) (by rw [← mul_assoc, ← hn, hm])
end

section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ}
  {fs is : ℕ → ℂ → ℂ} {Θs : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {D : Canon (U 0) (C 0) (fun i => 1 / h i) 53} {E : D.Quads h P}
  {A : Fin D.m → CanonProof.Arc P h} (W : Twr c r K a θ Z U C fs is Θs D E A)
include W

omit W in
/--
a rectangle has a leaf that lands at both ends and does not meet a countable set; the leaf with
its ends is a curve
-/
lemma leaf_ex {X : ℝ} {q : ℂ → ℂ} (hX : 0 < X) (hq : DifferentiableOn ℂ q (Bx X))
    (hi : InjOn q (Bx X)) (hb : Bornology.IsBounded (q '' Bx X)) {B : Set ℂ}
    (hB : B.Countable) :
    ∃ x ∈ Ioo 0 X,
      ∃ γ : ℝ → ℂ,
        ContinuousOn γ (Icc 0 1) ∧
          (∀ v ∈ Ioo (0 : ℝ) 1, γ v = q (x + v * I)) ∧
            Tendsto (fun y : ℝ => q (x + y * I)) (𝓝[>] 0) (𝓝 (γ 0)) ∧
              Tendsto (fun y : ℝ => q (x + y * I)) (𝓝[<] 1) (𝓝 (γ 1)) ∧
                ∀ v ∈ Icc (0 : ℝ) 1, γ v ∉ B :=
  by
  have hl := Pw.leaves_land hq hi hb hB
  obtain ⟨x, hx, h⟩ :
    ∃ x ∈ Ioo 0 X,
      (∃ z ∉ B, Tendsto (fun y : ℝ => q (x + y * I)) (𝓝[>] 0) (𝓝 z)) ∧
        (∃ z ∉ B, Tendsto (fun y : ℝ => q (x + y * I)) (𝓝[<] 1) (𝓝 z)) ∧
          ∀ y ∈ Ioo (0 : ℝ) 1, q (x + y * I) ∉ B :=
    by
    by_contra hno
    have h0 : volume (Ioo 0 X) = 0 :=
      measure_mono_null (fun x hx => fun h => hno ⟨x, hx, h hx⟩) (mem_ae_iff.1 hl)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h0
    exact absurd hX (not_lt.2 h0)
  obtain ⟨⟨z, z1, z2⟩, ⟨z', z1', z2'⟩, h3⟩ := h
  have c0 : ContinuousOn (fun v : ℝ => q (x + v * I)) (Ioo 0 1) :=
    hq.continuousOn.comp (by fun_prop) fun v hv => bx_pt hx hv
  have g0 := eq_lim_at_left_extendFrom_Ioo one_pos z2
  have g1 := eq_lim_at_right_extendFrom_Ioo one_pos z2'
  have gi :
    ∀ v ∈ Ioo (0 : ℝ) 1,
      extendFrom (Ioo (0 : ℝ) 1) (fun v : ℝ => q (x + v * I)) v = q (x + v * I) :=
    fun v hv =>
    extendFrom_eq (by rw [closure_Ioo zero_ne_one]; exact Ioo_subset_Icc_self hv) (c0 v hv)
  refine
    ⟨x, hx, _, continuousOn_Icc_extendFrom_Ioo c0 z2 z2', gi, by rw [g0]; exact z2, by
      rw [g1]; exact z2', fun v hv => ?_⟩
  rcases hv.1.eq_or_lt with h | h
  · rw [← h, g0]; exact z1
  · rcases hv.2.eq_or_lt with h' | h'
    · rw [h', g1]; exact z1'
    · rw [gi v ⟨h, h'⟩]; exact h3 v ⟨h, h'⟩

/-- **a leaf that lands**, with its class -/
theorem landed (b : Fin D.m) :
    ∃ (γ : ℝ → ℂ) (σ : Cl p q) (x : ℝ),
      x ∈ Ioo 0 (D.XH b) ∧
        (∀ v ∈ Ioo (0 : ℝ) 1, γ v = D.qh b (x + v * I)) ∧
          (A b).Joins γ ∧
            MapsTo γ (Icc 0 1) (U 0) ∧
              InC r K a θ (fun v => Θs 0 (γ v)) σ ∧ γ 0 ∈ C 0 (A b).e ∧ γ 1 ∈ C 0 (A b).f :=
  by
  have M := W.mrk 0
  obtain ⟨Λ, -, l2, l3⟩ := M.exists_inv
  have hsub : D.qh b '' Bx (D.XH b) ⊆ U 0 := by rintro _ ⟨w, hw, rfl⟩; exact (D.rh.maps b hw).1
  obtain ⟨x, hx, γ, cγ, gi, z2, z2', hB⟩ :=
    leaf_ex (W.pos b) (D.rh.hol b) (D.rh.inj b) ((W.bdd 0).subset hsub) (B :=
      range fun j => Λ (a j)) (countable_range _)
  have e0 : γ 0 ∈ C 0 (A b).e := by
    rw [← show D.hs b = (A b).e from (W.is b).1]
    exact land_mem (M.holes.compact _) z2 (D.h_start b x hx)
  have e1 : γ 1 ∈ C 0 (A b).f := by
    rw [← show D.ht b = (A b).f from (W.is b).2.1]
    exact land_mem (M.holes.compact _) z2' (D.h_end b x hx)
  have hY : ∀ v ∈ Ioo (0 : ℝ) 1, γ v ∈ U 0 \ ⋃ i, C 0 i := fun v hv => by
    rw [gi v hv]
    exact D.rh.maps _ (bx_pt hx hv)
  have ends : ∀ v ∈ Icc (0 : ℝ) 1, v = 0 ∨ v = 1 ∨ v ∈ Ioo (0 : ℝ) 1 := fun v hv =>
    by
    rcases hv.1.eq_or_lt with h | h
    · exact .inl h.symm
    · rcases hv.2.eq_or_lt with h' | h'
      exacts [.inr (.inl h'), .inr (.inr ⟨h, h'⟩)]
  have hU : MapsTo γ (Icc 0 1) (U 0) := fun v hv =>
    by
    rcases ends v hv with rfl | rfl | h
    exacts [M.holes.sub _ e0, M.holes.sub _ e1, (hY v h).1]
  have cusp : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j, Θs 0 (γ v) ≠ a j := fun v hv j e => by
    exact hB v hv ⟨j, by dsimp only; rw [← e, l3 _ (hU hv)]⟩
  have cΘ : ContinuousOn (fun v => Θs 0 (γ v)) (Icc 0 1) := M.cont.comp cγ hU
  have pet : ∀ {u i}, u ∈ C 0 i → ∃ k : Pt p q, Θs 0 u ∈ K k := fun {u i} hu =>
    by
    have h1 := (M.img i).subset (mem_image_of_mem _ hu)
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 h1
    exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := pet e0
  obtain ⟨k', hk'⟩ := pet e1
  obtain ⟨V, hV⟩ := readerE W.nest.toNestP (convex_Icc (0 : ℝ) 1) cΘ cusp
  have cr : Crv K a k k' fun v => Θs 0 (γ v) :=
    ⟨cΘ, hk, hk', cusp, fun v hv i hi =>
      (hY v hv).2 (mem_iUnion.2 ⟨_, M.mem_of (hY v hv).1 hi⟩)⟩
  have hJ : (A b).Joins γ := by
    have R := W.rect b
    have m1 : ∀ y ∈ Ioo (0 : ℝ) 1, (x + y * I : ℂ) ∈ Qd (D.XH b) := fun y hy =>
      ⟨by simp; constructor <;> linarith [hx.1, hx.2], by simpa using hy⟩
    refine
      ⟨fun y => E.Φ (b, true) (x + y * I), R.hol.continuousOn.comp (by fun_prop) m1,
        fun y hy => ⟨R.bij.mapsTo (m1 y hy), ?_⟩,
        R.bot x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        R.top x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    rw [gi y hy, ← show D.hs b = (A b).e from (W.is b).1]
    exact E.base b _ ⟨by simpa using hx, by simpa using hy⟩
  exact
    ⟨γ, ⟨k, (V 0)⁻¹ * V 1, k'⟩, x, hx, gi, hJ, hU,
      ⟨cr, fun v => (V 0)⁻¹ * V v, hV.mul _, by simp, rfl⟩, e0, e1⟩

omit W in
/-- the flowers of linked pairs are different, and they have rays in this order -/
lemma lnk_ray {z : ℂ} {i j i' j' : ZMod p} (N : Nest c r p q K a θ Z)
    (L : Lnk r a z i j i' j') :
    [i, i', j, j'].Nodup ∧
      ∃ x₁ x₂ x₃ x₄ : ℝ,
        Ld r x₁ (a i) ∧
          Ld r x₂ (a i') ∧
            Ld r x₃ (a j) ∧ Ld r x₄ (a j') ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧ x₄ < x₁ + 1 :=
  by
  have hne : ∀ j, (An r (a j)).Nonempty := fun j => by
    obtain ⟨l, rfl⟩ : ∃ l : Pt p q, fl l = j := Ga.fl_surj j; exact ⟨_, N.land l⟩
  obtain ⟨u₁, u₂, u₃, u₄, -, -, -, -, h1, h2, h3, h4, a1, a2, a3, a4⟩ := L
  have key :
    ∀ {i j : ZMod p} {u v : ℝ}, InA (An r (a i)) u v → InA (An r (a j)) v (u + 1) → i ≠ j :=
    fun {i j u v} h h' e => InA.not (hne i) h (by rw [e]; exact h')
  have pick :
    ∀ {i : ZMod p} {u v : ℝ}, InA (An r (a i)) u v → ∃ x, Ld r x (a i) ∧ x ∈ Ioo u v :=
    fun {i u v} h => by
      obtain ⟨x, hx⟩ := hne i
      obtain ⟨n, hn⟩ := h x hx
      exact ⟨x + n, N.ex.ld_add n hx, hn⟩
  obtain ⟨x₁, b1, c1, c1'⟩ := pick a1; obtain ⟨x₂, b2, c2, c2'⟩ := pick a2;
  obtain ⟨x₃, b3, c3, c3'⟩ := pick a3; obtain ⟨x₄, b4, c4, c4'⟩ := pick a4
  have d1 := key a1 (a2.mono le_rfl (by linarith));
  have d2 := key a1 (a3.mono h2.le (by linarith));
  have d3 := key a1 (a4.mono (by linarith) le_rfl)
  have d4 := key a2 (a3.mono le_rfl (by linarith));
  have d5 := key a2 (a4.mono (by linarith) (by linarith));
  have d6 := key a3 (a4.mono le_rfl (by linarith))
  exact
    ⟨by simp [d1, d2, d3, d4, d5, d6], x₁, x₂, x₃, x₄, b1, b2, b3, b4, by linarith, by
      linarith, by linarith, by linarith⟩

/-- **9.2, no crossing.** -/
theorem noCross : NoCross r a Z U C Θs A := by
  have M := W.mrk 0
  intro z hz b b' ⟨hne, κ, X⟩ ⟨hne', κ', X'⟩ i' j' L hb'
  obtain ⟨nd, x₁, x₂, x₃, x₄, b1, b2, b3, b4, h1, h2, h3, h4⟩ := lnk_ray W.nest L
  obtain ⟨γ, σ, x, hx, g1, g2, g3, g4, g5, g6⟩ := landed W b
  obtain ⟨γ', σ', x', hx', g1', g2', g3', g4', g5', g6'⟩ := landed W b'
  have o := okay_of_star W.nest M W.cov g2 g3 g4 hz X
  have o' := okay_of_star W.nest M W.cov g2' g3' g4' hz X'
  obtain ⟨k1, k2⟩ := joins_flw M W.cov g2 g3 g4
  obtain ⟨k1', k2'⟩ := joins_flw M W.cov g2' g3' g4'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      not_false_eq_true, List.nodup_nil, and_true] at nd
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6⟩ := nd
  -- the common point
  obtain ⟨s, hs, t, ht, e⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, Θs 0 (γ s) = Θs 0 (γ' t) :=
      by
    rcases hb' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine Ga.starCross' W.nest.toNestP W.nest.all g4 g4' o o' ⟨x₁, x₂, x₃, x₄, ?_, ?_, ?_, ?_,
        h1, h2, h3, h4⟩ ?_
      · rwa [k1]
      · rwa [k1', e1]
      · rwa [k2]
      · rwa [k2', e2]
      · rw [k1, k2, k1', k2', e1, e2]; simp [d1, d2, d3, d4, d5, d6]
    · obtain ⟨s, hs, t, ht, e⟩ := Ga.starCross' W.nest.toNestP W.nest.all g4' g4 o' o ⟨x₄, x₁ + 1,
        x₂ + 1, x₃ + 1, by rwa [k1', e1], by rw [k1]; simpa using W.nest.ex.ld_add 1 b1,
        by rw [k2', e2]; simpa using W.nest.ex.ld_add 1 b2,
        by rw [k2]; simpa using W.nest.ex.ld_add 1 b3, h4, by linarith, by linarith, by linarith⟩
            (by rw [k1, k2, k1', k2', e1, e2]; simp [Ne.symm d3, Ne.symm d5, Ne.symm d6, d1, d2,
            d4])
      exact ⟨t, ht, s, hs, e.symm⟩
  have e := M.inj (g3 hs) (g3' ht) e
  -- it is in both rectangles, or in a flower of each
  have ends : ∀ v ∈ Icc (0 : ℝ) 1, v = 0 ∨ v = 1 ∨ v ∈ Ioo (0 : ℝ) 1 := fun v hv => by
    rcases hv.1.eq_or_lt with h | h
    · exact .inl h.symm
    · rcases hv.2.eq_or_lt with h' | h'
      exacts [.inr (.inl h'), .inr (.inr ⟨h, h'⟩)]
  have f1 : (s ∈ Ioo (0 : ℝ) 1) ∨ γ s ∈ C 0 (A b).e ∨ γ s ∈ C 0 (A b).f := by
    rcases ends s hs with rfl | rfl | h
    exacts [.inr (.inl g5), .inr (.inr g6), .inl h]
  have f2 : (t ∈ Ioo (0 : ℝ) 1) ∨ γ' t ∈ C 0 i' ∨ γ' t ∈ C 0 j' := by
    rcases ends t ht with rfl | rfl | h
    · rcases hb' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at g5'
      exacts [.inr (.inl g5'), .inr (.inr g5')]
    · rcases hb' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] at g6'
      exacts [.inr (.inr g6'), .inr (.inl g6')]
    · exact .inl h
  have o1 : ∀ {v : ℝ}, v ∈ Ioo (0 : ℝ) 1 → ∀ i, γ v ∉ C 0 i := fun hv i hi => (D.rh.maps b (bx_pt
      hx hv)).2 (by rw [← g1 _ hv]; exact mem_iUnion.2 ⟨i, hi⟩)
  have o2 : ∀ {v : ℝ}, v ∈ Ioo (0 : ℝ) 1 → ∀ i, γ' v ∉ C 0 i := fun hv i hi => (D.rh.maps b'
      (bx_pt hx' hv)).2 (by rw [← g1' _ hv]; exact mem_iUnion.2 ⟨i, hi⟩)
  have dj : ∀ {i j : ZMod p}, i ≠ j → ∀ {u}, u ∈ C 0 i → u ∉ C 0 j := fun h _ h1 h2 =>
      disjoint_left.1 (M.holes.disj _ _ h) h1 h2
  rcases f1 with f1 | f1
  · rcases f2 with f2 | f2 | f2
    · have hbb : b ≠ b' := by
        rintro rfl
        rcases hb' with ⟨e1, -⟩ | ⟨e1, -⟩
        exacts [d1 e1, d3 e1]
      refine disjoint_left.1 (D.rh.disj b b' hbb) (mem_image_of_mem _ (bx_pt hx f1)) ?_
      rw [← g1 _ f1, e, g1' _ f2]; exact mem_image_of_mem _ (bx_pt hx' f2)
    · exact o1 f1 _ (e ▸ f2)
    · exact o1 f1 _ (e ▸ f2)
  · rcases f2 with f2 | f2 | f2
    · rcases f1 with f1 | f1 <;> exact o2 f2 _ (e ▸ f1)
    · rw [← e] at f2
      rcases f1 with f1 | f1
      exacts [dj d1 f1 f2, dj d4 f2 f1]
    · rw [← e] at f2
      rcases f1 with f1 | f1
      exacts [dj d3 f1 f2, dj d6 f1 f2]
end
end MLC.Nc
