/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtJ
public import LeanPool.MandelbrotLocalConnectivity.CtF
public import LeanPool.MandelbrotLocalConnectivity.CtI

/-!
# The lifts of the leaves: proof of `LiftsGoal`

`Strand.ht x`: the largest height up to which the line over `x` lifts; `Strand.lf`: the lift.
`Strand.leaves`: at its end the lift leaves every compact subset of `V`, or it arrives at the copy
of the island where the
line ends. `Quads.start_unif`: the leaves of the canonical rectangles start uniformly (`im_low`,
for the map `Φ` of the quadrilateral).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S)

namespace Strand
variable {V K₀ : Set ℂ} {φ q : ℂ → ℂ} {X : ℝ}

/-- the heights up to which the line over `x` lifts -/
def Hts (V : Set ℂ) (φ : ℂ → ℂ) (K₀ : Set ℂ) (q : ℂ → ℂ) (x : ℝ) : Set ℝ :=
  {T | T ∈ Ioc (0 : ℝ) 1 ∧ ∃ g, Good V φ K₀ q x T g}

/-- the largest height -/
def ht (V : Set ℂ) (φ : ℂ → ℂ) (K₀ : Set ℂ) (q : ℂ → ℂ) (x : ℝ) : ℝ := sSup (Hts V φ K₀ q x)

open scoped Classical in
/-- the lift -/
def lf (V : Set ℂ) (φ : ℂ → ℂ) (K₀ : Set ℂ) (q : ℂ → ℂ) (x y : ℝ) : ℂ :=
  if h : ∃ g T, T ≤ 1 ∧ y < T ∧ Good V φ K₀ q x T g then h.choose y else 0

variable (H : Strand V φ K₀ q X)

lemma bdd (x : ℝ) : BddAbove (Hts V φ K₀ q x) := ⟨1, fun _ h => h.1.2⟩

include H in
lemma lf_eq {x T y : ℝ} {g : ℝ → ℂ} (h : Good V φ K₀ q x T g) (hT : T ≤ 1)
    (hy : y ∈ Ioo 0 T) : lf V φ K₀ q x y = g y :=
  by
  classical
  have h1 : ∃ g T, T ≤ 1 ∧ y < T ∧ Good V φ K₀ q x T g := ⟨g, T, hT, hy.2, h⟩
  rw [lf, dite_eq_left h1]
  obtain ⟨T', h2, h3, h4⟩ := h1.choose_spec
  rcases le_total T T' with h5 | h5
  · exact ((Good.eqOn H h h4 (hy.1.trans hy.2) h5) hy).symm
  · exact (Good.eqOn H h4 h (hy.1.trans h3) h5) ⟨hy.1, h3⟩

include H in
lemma nonempty {x : ℝ} (hx : x ∈ Ioo 0 X) : (Hts V φ K₀ q x).Nonempty := by
  obtain ⟨r, r0, r1, -, Λ, -, l2⟩ := H.exists_low hx
  exact ⟨r, ⟨r0, r1⟩, _, l2 x (by simpa using r0)⟩

include H in
lemma ht_mem {x : ℝ} (hx : x ∈ Ioo 0 X) : ht V φ K₀ q x ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨r, hr⟩ := H.nonempty hx
  exact ⟨hr.1.1.trans_le (le_csSup (bdd x) hr), csSup_le ⟨r, hr⟩ fun _ h => h.1.2⟩

include H in
lemma lt_ht {x y : ℝ} (hx : x ∈ Ioo 0 X) :
    y < ht V φ K₀ q x ↔ ∃ T g, T ∈ Ioc (0 : ℝ) 1 ∧ y < T ∧ Good V φ K₀ q x T g :=
  by
  rw [ht, lt_csSup_iff (bdd x) (H.nonempty hx)]
  exact
    ⟨fun ⟨T, ⟨h1, g, h2⟩, h3⟩ => ⟨T, g, h1, h3, h2⟩, fun ⟨T, g, h1, h3, h2⟩ =>
      ⟨T, ⟨h1, g, h2⟩, h3⟩⟩

include H in
/-- the lift is good up to the largest height -/
lemma good_ht {x : ℝ} (hx : x ∈ Ioo 0 X) :
    Good V φ K₀ q x (ht V φ K₀ q x) (lf V φ K₀ q x) :=
  by
  have key :
    ∀ y ∈ Ioo 0 (ht V φ K₀ q x), ∃ T g, T ∈ Ioc (0 : ℝ) 1 ∧ y < T ∧ Good V φ K₀ q x T g :=
    fun y hy => (H.lt_ht hx).1 hy.2
  refine
    ⟨fun y hy => ContinuousAt.continuousWithinAt ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨T, g, h1, h2, h3⟩ := key y hy
    refine (h3.cont.continuousAt (Ioo_mem_nhds hy.1 h2)).congr ?_
    filter_upwards [Ioo_mem_nhds hy.1 h2] with z hz using (H.lf_eq h3 h1.2 hz).symm
  · obtain ⟨T, g, h1, h2, h3⟩ := key y hy
    rw [H.lf_eq h3 h1.2 ⟨hy.1, h2⟩]; exact h3.mem y ⟨hy.1, h2⟩
  · obtain ⟨T, g, h1, h2, h3⟩ := key y hy
    rw [H.lf_eq h3 h1.2 ⟨hy.1, h2⟩]; exact h3.eq y ⟨hy.1, h2⟩
  · obtain ⟨T, h1, g, h3⟩ := H.nonempty hx
    refine h3.start.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h1.1] with y hy using (H.lf_eq h3 h1.2 hy).symm

include H in
/-- the domain of the lifts is open, and there they are holomorphic -/
lemma dom_hol {w : ℂ} (hw : w ∈ Bx X) (h : w.im < ht V φ K₀ q w.re) :
    (∀ᶠ u in 𝓝 w, u ∈ Bx X ∧ u.im < ht V φ K₀ q u.re) ∧
      DifferentiableAt ℂ (fun u => lf V φ K₀ q u.re u.im) w :=
  by
  obtain ⟨T, g, h1, h2, h3⟩ := (H.lt_ht hw.1).1 h
  obtain ⟨W, G, w1, w2, w3, w4, w5⟩ := H.spread h3 hw.1 h1.2 ⟨hw.2.1, h2⟩
  rw [re_add_im] at w2
  refine ⟨?_, ?_⟩
  · filter_upwards [w1.mem_nhds w2] with u hu
    obtain ⟨T', g', k1, k2, k3, -⟩ := w5 u hu
    exact ⟨w3 hu, (H.lt_ht (w3 hu).1).2 ⟨T', g', ⟨(w3 hu).2.1.trans k2, k1⟩, k2, k3⟩⟩
  · refine (w4.differentiableAt (w1.mem_nhds w2)).congr_of_eventuallyEq ?_
    filter_upwards [w1.mem_nhds w2] with u hu
    obtain ⟨T', g', k1, k2, k3, k4⟩ := w5 u hu
    rw [← k4]; exact H.lf_eq k3 k1 ⟨(w3 hu).2.1, k2⟩

include H in
/--
a lift near the end that meets the maximal lift inside an open set on which `φ` is injective
agrees with it
-/
lemma agree_end {x l : ℝ} (hx : x ∈ Ioo 0 X) {O : Set ℂ} {f : ℝ → ℂ} (hi : InjOn φ O)
    (hl : l < ht V φ K₀ q x) (hf : ContinuousOn f (Ioo l (ht V φ K₀ q x))) (hl0 : 0 ≤ l)
    (fO : ∀ y ∈ Ioo l (ht V φ K₀ q x), f y ∈ O ∧ φ (f y) = q (x + y * I)) (hOV : O ⊆ V)
    (hfr : ∃ᶠ y in 𝓝[<] ht V φ K₀ q x, lf V φ K₀ q x y ∈ O) :
    EqOn (lf V φ K₀ q x) f (Ioo l (ht V φ K₀ q x)) :=
  by
  have h0 := H.good_ht hx
  have hs : Ioo l (ht V φ K₀ q x) ⊆ Ioo 0 (ht V φ K₀ q x) := Ioo_subset_Ioo_left hl0
  obtain ⟨y, h1, h2⟩ := (hfr.and_eventually (Ioo_mem_nhdsLT hl)).exists
  exact
    lift_eqOn H.opn H.holo H.imm isPreconnected_Ioo (h0.cont.mono hs) hf
      (fun y hy => h0.mem y (hs hy)) (fun y hy => hOV (fO y hy).1)
      (fun y hy => by rw [h0.eq y (hs hy), (fO y hy).2]) h2
      (hi h1 (fO y h2).1 (by rw [h0.eq y (hs h2), (fO y h2).2]))

include H in
/--
**The end of the lift.** It leaves every compact subset of `V`, or it is complete and arrives at
the copy `K₁` of the island where the line ends.
-/
theorem leaves {x : ℝ} (hx : x ∈ Ioo 0 X) {K₁ L₁ : Set ℂ} (hL : IsClosed L₁)
    (hpre : V ∩ φ ⁻¹' L₁ = K₁) (himg : φ '' K₁ = L₁)
    (hnear : ∃ O, IsOpen O ∧ K₁ ⊆ O ∧ O ⊆ V ∧ InjOn φ O)
    (hend : Tendsto (fun y : ℝ => q (x + y * I)) (𝓝[<] 1) (𝓝ˢ L₁)) :
    (ht V φ K₀ q x = 1 ∧ Tendsto (lf V φ K₀ q x) (𝓝[<] 1) (𝓝ˢ K₁)) ∨
      ∀ A ⊆ V, IsCompact A → ∀ᶠ y in 𝓝[<] ht V φ K₀ q x, lf V φ K₀ q x y ∉ A :=
  by
  classical
  by_cases hA : ∀ A ⊆ V, IsCompact A → ∀ᶠ y in 𝓝[<] ht V φ K₀ q x, lf V φ K₀ q x y ∉ A
  · exact .inr hA
  left
  simp only [not_forall] at hA
  obtain ⟨A, a1, a2, a3⟩ := hA
  have a3' : ∃ᶠ y in 𝓝[<] ht V φ K₀ q x, lf V φ K₀ q x y ∈ A := a3
  obtain ⟨v, v1, v2⟩ := a2.exists_mapClusterPt_of_frequently a3'
  have h0 := H.good_ht hx
  obtain ⟨m1, m2⟩ := H.ht_mem hx
  have hvV := a1 v1
  have hφv : ContinuousAt φ v := H.holo.continuousOn.continuousAt (H.opn.mem_nhds hvV)
  have hfr : ∀ N ∈ 𝓝 v, ∃ᶠ y in 𝓝[<] ht V φ K₀ q x, lf V φ K₀ q x y ∈ N := fun N hN =>
    mapClusterPt_iff_frequently.1 v2 N hN
  have hIoo : ∀ᶠ y in 𝓝[<] ht V φ K₀ q x, y ∈ Ioo 0 (ht V φ K₀ q x) := Ioo_mem_nhdsLT m1
  rcases m2.lt_or_eq with hlt | h1
  · -- the lift goes on
    exfalso
    set s := ht V φ K₀ q x with hs
    have hsB : (x + s * I : ℂ) ∈ Bx X := mem_Bx hx ⟨m1, hlt⟩
    have hqc : ContinuousAt (fun y : ℝ => q (x + y * I)) s :=
      ContinuousAt.comp (g := q) (f := fun y : ℝ => (x + y * I : ℂ))
        (H.q_holo.continuousOn.continuousAt ((isOpen_Bx X).mem_nhds hsB)) (by fun_prop)
    have hv : φ v = q (x + s * I) := by
      by_contra hne
      obtain ⟨M, N, n1, n2, n3, n4, n5⟩ := t2_separation hne
      have h2 := hfr _ (hφv.eventually_mem (n1.mem_nhds n3))
      have h3 : ∀ᶠ y in 𝓝[<] s, q ((x : ℂ) + (y : ℝ) * I) ∈ N :=
        nhdsWithin_le_nhds (hqc.eventually_mem (n2.mem_nhds n4))
      obtain ⟨y, h4, h5, h6⟩ := (h2.and_eventually (h3.and hIoo)).exists
      have h7 : φ (lf V φ K₀ q x y) ∈ M := h4
      rw [h0.eq y h6] at h7
      exact disjoint_left.1 n5 h7 h5
    obtain ⟨O, o1, o2, o3, o4⟩ := imm_inj H.opn H.holo H.imm hvV
    obtain ⟨σ, s1, s2, s3, -⟩ :=
      inv_near H.opn H.holo H.imm o1 (singleton_subset_iff.2 o2) o3 o4
    have h2 : ∀ᶠ y : ℝ in 𝓝 s, q (x + y * I) ∈ φ '' O ∧ y ∈ Ioo (0 : ℝ) 1 :=
      (hqc.eventually_mem (s1.mem_nhds ⟨v, o2, hv⟩)).and (Ioo_mem_nhds m1 hlt)
    obtain ⟨l, u, ⟨h3, h4⟩, h5⟩ := mem_nhds_iff_exists_Ioo_subset.1 h2
    have hl : max l 0 < s := max_lt h3 m1
    have hu : ∀ y ∈ Ioo (max l 0) (min u 1), q (x + y * I) ∈ φ '' O ∧ y ∈ Ioo (0 : ℝ) 1 :=
      fun y hy => h5 ⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩
    have hsu : s < min u 1 := lt_min h4 hlt
    have fc : ContinuousOn (fun y : ℝ => σ (q (x + y * I))) (Ioo (max l 0) (min u 1)) :=
      s2.comp (H.q_holo.continuousOn.comp (by fun_prop) fun y hy => mem_Bx hx (hu y hy).2)
        fun y hy => (hu y hy).1
    have hsub : Ioo (max l 0) s ⊆ Ioo (max l 0) (min u 1) := Ioo_subset_Ioo_right hsu.le
    have e :=
      H.agree_end hx o4 hl (fc.mono hsub) (le_max_right _ _)
        (fun y hy => s3 _ (hu y (hsub hy)).1) o3
        (hfr O (o1.mem_nhds o2))
          -- the longer lift
    have hgood :
      Good V φ K₀ q x (min u 1) fun y =>
        if y < s then lf V φ K₀ q x y else σ (q (x + y * I)) :=
      by
      have k1 :
        ∀ y ∈ Ioo 0 s,
          (if y < s then lf V φ K₀ q x y else σ (q (x + y * I))) = lf V φ K₀ q x y :=
        fun y hy => ite_eq_left hy.2
      have k2 :
        ∀ y ∈ Ioo (max l 0) (min u 1),
          (if y < s then lf V φ K₀ q x y else σ (q (x + y * I))) = σ (q (x + y * I)) :=
        fun y hy => by
        split_ifs with hc
        · exact e ⟨hy.1, hc⟩
        · rfl
      have k3 : ∀ y ∈ Ioo 0 (min u 1), y ∈ Ioo 0 s ∨ y ∈ Ioo (max l 0) (min u 1) :=
        fun y hy => by
        rcases lt_or_ge y s with h | h
        · exact .inl ⟨hy.1, h⟩
        · exact .inr ⟨hl.trans_le h, hy.2⟩
      refine
        ⟨fun y hy => ContinuousAt.continuousWithinAt ?_, fun y hy => ?_, fun y hy => ?_,
          h0.start.congr' ?_⟩
      · rcases k3 y hy with h | h
        · refine (h0.cont.continuousAt (Ioo_mem_nhds h.1 h.2)).congr ?_
          filter_upwards [Ioo_mem_nhds h.1 h.2] with z hz using (k1 z hz).symm
        · refine (fc.continuousAt (Ioo_mem_nhds h.1 h.2)).congr ?_
          filter_upwards [Ioo_mem_nhds h.1 h.2] with z hz using (k2 z hz).symm
      · rcases k3 y hy with h | h
        · simp only [k1 y h]; exact h0.mem y h
        · simp only [k2 y h]; exact o3 (s3 _ (hu y h).1).1
      · rcases k3 y hy with h | h
        · simp only [k1 y h]; exact h0.eq y h
        · simp only [k2 y h]; exact (s3 _ (hu y h).1).2
      · filter_upwards [Ioo_mem_nhdsGT m1] with y hy using (k1 y hy).symm
    exact
      absurd (le_csSup (bdd x) ⟨⟨m1.trans hsu, min_le_right _ _⟩, _, hgood⟩) (not_le.2 hsu)
  · -- the lift arrives
    refine ⟨h1, ?_⟩
    obtain ⟨O, o1, o2, o3, o4⟩ := hnear
    obtain ⟨σ, s1, s2, s3, s4⟩ := inv_near H.opn H.holo H.imm o1 o2 o3 o4
    rw [himg] at s4
    have hvK : v ∈ K₁ := by
      rw [← hpre]
      refine ⟨hvV, ?_⟩
      by_contra hne
      obtain ⟨M, N, n1, n2, n3, n4, n5⟩ :=
        normal_separation hL (isClosed_singleton (x := φ v))
          (disjoint_singleton_right.2 hne)
      have h2 := hfr _ (hφv.eventually_mem (n2.mem_nhds (n4 rfl)))
      have h3 : ∀ᶠ y : ℝ in 𝓝[<] ht V φ K₀ q x, q (x + y * I) ∈ M :=
        h1 ▸ hend.eventually_mem (n1.mem_nhdsSet.2 n3)
      obtain ⟨y, h4, h5, h6⟩ := (h2.and_eventually (h3.and hIoo)).exists
      have h7 : φ (lf V φ K₀ q x y) ∈ N := h4
      rw [h0.eq y h6] at h7
      exact disjoint_left.1 n5 h5 h7
    have h2 : ∀ᶠ y : ℝ in 𝓝[<] 1, q (x + y * I) ∈ φ '' O :=
      hend.eventually_mem (s1.mem_nhdsSet.2 (himg ▸ image_mono o2))
    obtain ⟨l, h3, h4⟩ :=
      (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 from one_pos)).1 h2
    have hl : max l 0 < ht V φ K₀ q x := h1 ▸ max_lt h3 one_pos
    have hu :
      ∀ y ∈ Ioo (max l 0) (ht V φ K₀ q x), q (x + y * I) ∈ φ '' O ∧ y ∈ Ioo (0 : ℝ) 1 :=
      fun y hy => by
      rw [h1] at hy
      exact
        ⟨h4 ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩, (le_max_right _ _).trans_lt hy.1, hy.2⟩
    have fc :
      ContinuousOn (fun y : ℝ => σ (q (x + y * I))) (Ioo (max l 0) (ht V φ K₀ q x)) :=
      s2.comp (H.q_holo.continuousOn.comp (by fun_prop) fun y hy => mem_Bx hx (hu y hy).2)
        fun y hy => (hu y hy).1
    have e :=
      H.agree_end hx o4 hl fc (le_max_right _ _) (fun y hy => s3 _ (hu y hy).1) o3
        (hfr O (o1.mem_nhds (o2 hvK)))
    refine (s4.comp hend).congr' ?_
    rw [h1] at e hl
    filter_upwards [Ioo_mem_nhdsLT hl] with y hy using (e hy).symm

end Strand

/-! ## The canonical rectangles -/

/-- **The leaves of the canonical rectangles start uniformly.** -/
theorem start_unif {p : ℕ} [NeZero p] {U : Set ℂ} {K : ZMod p → Set ℂ} {lw : ZMod p → ℝ}
    {Ce : ℝ} {D : Canon U K lw Ce} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (E : D.Quads h P)
    (hP : ∀ i, Height.AnnularCover U (⋃ j, K j) (K i) (h i) (P i)) (a : Fin D.m) {x : ℝ}
    (hx : x ∈ Ioo 0 (D.XH a)) :
    Tendsto (D.qh a) (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝ˢ (K (D.hs a))) :=
  by
  have m := (E.bij (a, true)).mapsTo
  have hs : D.src (a, true) = D.hs a := rfl
  have h1 :=
    im_low (E.hol (a, true)) (h := h (D.hs a)) (fun w hw => m hw)
      (fun x hx => E.leaf_start (a, true) x hx) (x₀ := x)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine Filter.tendsto_def.2 fun N hN => ?_
  obtain ⟨N', n1, n2, n3⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨ε, ε0, hε⟩ := (hP (D.hs a)).collar.low N' n1 n2
  have hh := (hP (D.hs a)).pos
  have hB : ∀ᶠ w in 𝓝[{w : ℂ | 0 < w.im}] (x : ℂ), w ∈ Bx (D.XH a) :=
    by
    have k1 : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), w.re ∈ Ioo 0 (D.XH a) ∧ w.im < 1 :=
      (continuous_re.continuousAt.eventually_mem
            (Ioo_mem_nhds (by simpa using hx.1) (by simpa using hx.2))).and
        (continuous_im.continuousAt.eventually_lt continuousAt_const (by simp))
    filter_upwards [nhdsWithin_le_nhds k1, self_mem_nhdsWithin] with w k2 k3
    exact ⟨k2.1, k3, k2.2⟩
  filter_upwards [hB, h1.eventually (gt_mem_nhds (lt_min ε0 (half_pos hh)))] with w k1 k2
  have k3 : w ∈ Qd (D.XH a) := ⟨⟨by linarith [k1.1.1], by linarith [k1.1.2]⟩, k1.2⟩
  have k4 := m k3
  rw [mem_preimage, ← E.base a w k1]
  exact n3 (hε _ ⟨k4.1, k2.trans_le (min_le_right _ _)⟩ (k2.trans_le (min_le_left _ _)))

/-- **`LiftsGoal` holds.** -/
theorem liftsGoal : LiftsGoal :=
  by
  intro p _ U V K K' lw Ce D h P φ ⟨E⟩ hP hU hV hK hK' hd A
  have St : ∀ a, Strand V φ (K' (D.hs a)) (D.qh a) (D.XH a) := fun a =>
    ⟨hV, A.holo, A.imm, A.near _, D.rh.hol a, fun x hx => by
      rw [A.img]
      exact start_unif E hP a hx⟩
  let s : Fin D.m × ℝ → ℝ := fun ℓ => Strand.ht V φ (K' (D.hs ℓ.1)) (D.qh ℓ.1) ℓ.2
  let γ : (Fin D.m × ℝ) × ℝ → ℂ := fun z =>
    Strand.lf V φ (K' (D.hs z.1.1)) (D.qh z.1.1) z.1.2 z.2
  refine
    ⟨⟨s, γ, fun ℓ hℓ => (St ℓ.1).ht_mem hℓ, fun a => ?_, fun a w hw => ?_, fun ℓ hℓ =>
        ((St ℓ.1).good_ht hℓ).mem, fun ℓ hℓ => ((St ℓ.1).good_ht hℓ).eq, fun ℓ hℓ =>
        ((St ℓ.1).good_ht hℓ).start, fun ℓ hℓ => ?_⟩⟩
  · exact isOpen_iff_mem_nhds.2 fun w hw => ((St a).dom_hol hw.1 hw.2).1
  · exact ((St a).dom_hol hw.1 hw.2).2.differentiableWithinAt
  · refine
      (St ℓ.1).leaves hℓ (hK (D.ht ℓ.1)).isClosed (A.pre _) (A.img _) (A.near _)
        (Filter.tendsto_def.2 fun O hO => ?_)
    obtain ⟨O', h1, h2, h3⟩ := mem_nhdsSet_iff_exists.1 hO
    exact mem_of_superset (D.h_end ℓ.1 ℓ.2 hℓ O' h1 h2) fun y hy => h3 hy

end MLC.Ct
