/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Marginal

/-! # Glass decompositions of windows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

open MeasureTheory Momentum

open scoped Classical in
/-- Spectral subdivision of U: track probes, mass bound, and projection identity. -/
structure Glass (U : Set C.M) where
  /-- The finite type indexing the cells of the subdivision. -/
  I : Type
  [finite : Fintype I]
  /-- The cells of the subdivision, each a window contained in `U`. -/
  cell : I → Set C.M
  win (i) : C.Window (cell i)
  sub (i) : cell i ⊆ U
  /-- The track probe point chosen in each cell. -/
  pt : I → C.M
  mem (i) : pt i ∈ cell i
  mass : (∑ i, C.mass (cell i)) ≤ C.mass U
  view {K A : Type} [CommRing K] [CommRing A] [Algebra K A] (p : Action S K A) (x : A) :
    p.e C U x = ∑ i, p.e C (cell i) x

open scoped Classical in
attribute [instance] Glass.finite

namespace Glass

open scoped Classical in
/-- The glass of the window `U` with a single cell `U` and the chosen point `x`. -/
def single (h : C.Window U) {x} (hx : x ∈ U) : Glass U where
  I := Unit
  cell _ := U
  win _ := h
  sub _ := Subset.rfl
  pt _ := x
  mem _ := hx
  mass := by simp
  view _ _ := by simp

open scoped Classical in
/-- The glass of the empty set, with empty index type. -/
def empty : Glass (∅ : Set C.M) where
  I := Empty
  cell := Empty.elim
  win i := i.elim
  sub i := i.elim
  pt := Empty.elim
  mem i := i.elim
  mass := by simp [Frame.mass]
  view p _ := by simp [p.empty]

open scoped Classical in
lemma finite_mass (h : C.Window U) : Λ C.M U < ⊤ := by
  obtain ⟨b,e⟩ := h.bounded
  refine (measure_mono e).trans_lt ?_
  rw [C.measure_slab]
  exact ENNReal.ofReal_lt_top

variable {v : C.M} {b : ℝ}

open scoped Classical in
lemma divide_mass (h : C.Window U) (c : IsCut U v b) :
    C.mass (U ∩ half v b) + C.mass (U ∩ half (-v) (-b)) ≤ C.mass U := by
  let μ : Measure C.M := Λ C.M
  have disjoint : Disjoint (U ∩ half v b) (U ∩ half (-v) (-b)) := by
    rw [disjoint_left]
    simp only [mem_inter_iff, mem_half, WithLp.prod_inner_apply,
        WithLp.ofLp_fst,
        RCLike.inner_apply, conj_trivial, WithLp.ofLp_snd, inner_neg_left,
            neg_add_rev,
        add_neg_lt_iff_lt_add, lt_neg_add_iff_add_lt, not_and, not_lt,
                and_imp]; exact fun _ _ a _ => a.le
  have f : μ U < ⊤ := finite_mass h
  have finite {V} : μ (U ∩ V) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt f).ne
  unfold Frame.mass Measure.real
  rw [←ENNReal.toReal_add finite finite,
    ←measure_union disjoint c.flip.left.isOpen.measurableSet]
  exact ENNReal.toReal_mono f.ne (measure_mono (union_subset inter_subset_left inter_subset_left))

open scoped Classical in
/-- The glass of `U` obtained by joining a glass of `U ∩ half v b` and a glass of `U ∩ half (-v)
(-b)` over the sum of their index types. -/
def join (h : C.Window U) (c : IsCut U v b)
    (L : Glass (U ∩ half v b)) (R : Glass (U ∩ half (-v) (-b))) :
    Glass U where
  I := L.I ⊕ R.I
  cell := Sum.elim L.cell R.cell
  win := Sum.rec L.win R.win
  sub := Sum.rec (fun i => (L.sub i).trans inter_subset_left)
    (fun i => (R.sub i).trans inter_subset_left)
  pt := Sum.elim L.pt R.pt
  mem := Sum.rec L.mem R.mem
  mass := by rw [Fintype.sum_sum_type]; exact (add_le_add L.mass R.mass).trans (divide_mass h c)
  view p _ := by rw [Fintype.sum_sum_type,←p.cut C c,L.view,R.view]; rfl

open scoped Classical in
/-- A blade in the frame `C`: a nonzero vector `v` and a real offset `b`. -/
structure Blade (C : Frame S) where
  /-- The nonzero vector `v` of the blade. -/
  v : C.M
  /-- The real offset `b` of the blade. -/
  b : ℝ
  ne : v ≠ 0

namespace Blade

open scoped Classical in
/-- The set of pairs `(x, y)` with `x` in `half f.v f.b` and `y` in `half (-f.v) (-f.b)`. -/
def separates (f : Blade C) : Set (C.M × C.M) :=
  {p | p.1 ∈ half f.v f.b ∧ p.2 ∈ half (-f.v) (-f.b)}

open scoped Classical in
lemma sep_open (f : Blade C) : IsOpen f.separates :=
  (isOpen_lt (show Continuous (fun p : C.M × C.M => ⟪f.v,p.1⟫) by fun_prop)
    continuous_const).inter
      (isOpen_lt (show Continuous (fun p : C.M × C.M => ⟪-f.v,p.2⟫) by fun_prop)
        continuous_const)

open scoped Classical in
lemma sep {x y : C.M} (ne : x ≠ y) : ∃ f : Blade C, (x,y) ∈ f.separates := by
  have nz : y-x ≠ 0 := sub_ne_zero.mpr ne.symm
  obtain ⟨b,l,r⟩ := exists_between (show ⟪y-x,x⟫ < ⟪y-x,y⟫ by
    rw [←sub_pos,←inner_sub_right]; exact real_inner_self_pos.mpr nz)
  exact ⟨⟨_,b,nz⟩,l,by rwa [mem_half,inner_neg_left,neg_lt_neg_iff]⟩

end Blade

open scoped Classical in
lemma subwindow (h : C.Window U) (l : V ⊆ U) (c : IsCell V) : C.Window V :=
  ⟨c,h.bounded.imp fun _ b => l.trans b⟩

open scoped Classical in
lemma zero_out (h : C.Window U) : 0 ∉ U :=
  let ⟨i,l⟩ := h.bounded
  fun m => i.pos.le.not_gt (l m).1

open scoped Classical in
lemma refine_window (h : C.Window U) (s : Finset (Blade C)) :
    ∃ g : Glass U, ∀ i, ∀ x ∈ g.cell i, ∀ y ∈ g.cell i, ∀ f ∈ s, (x,y) ∉ f.separates := by
  induction s using Finset.cons_induction generalizing U with
  | empty =>
    rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨empty, by simp⟩
    · exact ⟨single h hx, by simp⟩
  | cons f _ _ ih =>
    let c : IsCut U f.v f.b := ⟨h.cell,f.ne,fun m => (zero_out h m).elim⟩
    obtain ⟨L,l⟩ := ih (subwindow h inter_subset_left c.left)
    obtain ⟨R,r⟩ := ih (subwindow h inter_subset_left c.flip.left)
    refine ⟨join h c L R, ?_⟩
    rintro (i|i) x hx y hy j hj <;> rcases Finset.mem_cons.mp hj with e|m
    · subst j; rintro ⟨-,miss⟩
      rw [mem_half,inner_neg_left,neg_lt_neg_iff] at miss
      exact miss.not_gt (L.sub i hy).2
    · exact l _ _ hx _ hy _ m
    · subst j; rintro ⟨miss,-⟩
      have p := (R.sub i hx).2
      rw [mem_half,inner_neg_left,neg_lt_neg_iff] at p
      exact p.not_gt miss
    · exact r _ _ hx _ hy _ m

open scoped Classical in
/-- Subdivide window finely by hyperplane cuts: compactness, separate pairs. -/
lemma mesh (h : C.Window U) (compact : IsCompact (closure U))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ g : Glass U, ∀ i, g.cell i ⊆ Metric.ball (g.pt i) ε := by
  have cmp : IsCompact ((closure U ×ˢ closure U) ∩ {p | ε ≤ dist p.1 p.2}) :=
    (compact.prod compact).inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨s,hs⟩ := cmp.elim_finite_subcover Blade.separates Blade.sep_open
    (fun _ m => mem_iUnion.mpr (Blade.sep (dist_pos.mp (pos.trans_le m.2))))
  obtain ⟨g,r⟩ := refine_window h s
  refine ⟨g, fun i x hx => Metric.mem_ball.mpr (lt_of_not_ge fun high => ?_)⟩
  obtain ⟨f,hf,bad⟩ := mem_iUnion₂.mp (hs (a := (x,g.pt i))
    ⟨⟨subset_closure (g.sub i hx),subset_closure (g.sub i (g.mem i))⟩,high⟩)
  exact r _ _ hx _ (g.mem i) _ hf bad

open scoped Classical in
/-- Glass compatible with an open cover and sampling scores to within ε. -/
lemma focus (h : C.Window U) (compact : IsCompact (closure U))
    {s : C.M → ℝ} (hs : ContinuousOn s (closure U)) {ε : ℝ} (pos : 0 < ε)
    {I : Sort*} {H : I → Set C.M} (op : ∀ i, IsOpen (H i))
    (cover : closure U ⊆ ⋃ i, H i) :
    ∃ g : Glass U, (∀ i, ∀ x ∈ g.cell i, |s x - s (g.pt i)| ≤ ε) ∧
      ∀ i, ∃ j, g.cell i ⊆ H j := by
  obtain ⟨δ,dp,osc⟩ :=
      Metric.uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous hs) ε pos
  obtain ⟨r,rp,near⟩ := lebesgue_number_lemma_of_metric compact op cover
  obtain ⟨g,b⟩ := mesh h compact (lt_min dp rp)
  have m i := subset_closure (g.sub i (g.mem i))
  refine ⟨g,fun i x hx => ?_,fun i => (near _ (m i)).imp fun _ l =>
    (b i).trans ((Metric.ball_subset_ball (min_le_right ..)).trans l)⟩
  rw [←Real.dist_eq]
  exact (osc x (subset_closure (g.sub i hx)) _ (m i)
    ((Metric.mem_ball.mp (b i hx)).trans_le (min_le_left ..))).le

end Glass
end OAI.NumberTheory.EllipticRank.Apex
