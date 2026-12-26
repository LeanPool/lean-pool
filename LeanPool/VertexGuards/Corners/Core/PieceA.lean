/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Lines
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Linarith

/-! # Complexes: turning, fans, boundary curves

Facts about a single complex (`S.Piece ln o`):
* the number of boundary curves and the sum of their turnings (`Piece.euler`, `Piece.gauss`;
  Lemma 2.2);
* the turning of the outer curve is at least 360 degrees, and every curve has at least three walls
  (`Piece.outer_exc`, `Piece.three_walls`; Lemma 2.3(a));
* no fan closes up (`Piece.no_closed_run`). This is condition (C2) of Definition 2.1,
  which is proved here and not assumed;
* no triangle is glued to itself (`Piece.lk_not_mem_tri`).

The *excess* `exc` of a curve is minus its turning, in units of 180 degrees. The names of facts
about a complex begin with `Piece.`, so one can write `h.euler` for `h : S.Piece ln o`. -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

/-! ## Without `DecidableEq`: labels, one step around a vertex, other names -/
section Plain
variable {D V U : Type} {S : Reg D V} {ln : V → ℕ} {x y : D}

/-- the number of the boundary curve is a label -/
theorem lab_of (h : S.Glued) (hw : ∀ z, S.Wall z → ln (S.dst z) = ln (S.org z)) :
    S.Lab fun z => ln (S.org z) := by
  constructor
  · intro z hz
    have h1 : S.org (S.lk (S.lk z)) = S.dst (S.lk z) := h.ends (S.lk z) (hz.symm h)
    have h2 : S.lk (S.lk z) = z := h.lk2 z hz.1
    rw [h2] at h1
    exact congrArg ln h1.symm
  · intro z hz
    exact hw z hz

/-- one step around a vertex: the same vertex -/
theorem Glued.org_back (h : S.Glued) (hx : S.Link x) : S.org (S.back x) = S.org x := by
  have h1 : S.org (S.lk (S.lk x)) = S.dst (S.lk x) := h.ends (S.lk x) (hx.symm h)
  have h2 : S.lk (S.lk x) = x := h.lk2 x hx.1
  rw [h2] at h1
  exact h1.symm

theorem Glued.back_mem (h : S.Glued) (hx : S.Link x) : S.back x ∈ S.A :=
  h.nxA (S.lk x) hx.2.1

theorem Glued.back_inj (h : S.Glued) (hx : S.Link x) (hy : S.Link y)
    (e : S.back x = S.back y) : x = y :=
  h.lk_inj hx.1 hy.1 (h.nx_inj hx.2.1 hy.2.1 e)

/-- `n + 1` steps are `n` steps and one more -/
theorem back_succ (S : Reg D V) (n : ℕ) (x : D) :
    S.back^[n + 1] x = S.back (S.back^[n] x) :=
  Function.iterate_succ_apply' S.back n x

/-- `S` with other names for the vertices: `p x` is the new name of the vertex where `x` starts -/
def ren (S : Reg D V) (p : D → U) : Reg D U where
  A := S.A
  nx := S.nx
  lk := S.lk
  org := p
  ang := S.ang
  dm := S.dm
  am := S.am

@[simp] theorem ren_A (S : Reg D V) (p : D → U) : (S.ren p).A = S.A := rfl
@[simp] theorem ren_nx (S : Reg D V) (p : D → U) : (S.ren p).nx = S.nx := rfl
@[simp] theorem ren_lk (S : Reg D V) (p : D → U) : (S.ren p).lk = S.lk := rfl
@[simp] theorem ren_org (S : Reg D V) (p : D → U) : (S.ren p).org = p := rfl
@[simp] theorem ren_ang (S : Reg D V) (p : D → U) : (S.ren p).ang = S.ang := rfl
@[simp] theorem ren_dm (S : Reg D V) (p : D → U) : (S.ren p).dm = S.dm := rfl
@[simp] theorem ren_am (S : Reg D V) (p : D → U) : (S.ren p).am = S.am := rfl
@[simp] theorem ren_link (S : Reg D V) (p : D → U) : (S.ren p).Link x ↔ S.Link x := Iff.rfl

/-- the new names must agree at the two ends of a link -/
theorem Glued.ren {p : D → U} (h : S.Glued) (hp : ∀ z, S.Link z → p (S.lk z) = p (S.nx z)) :
    (S.ren p).Glued where
  nxA := h.nxA
  nx3 := h.nx3
  nx1 := h.nx1
  lk2 := h.lk2
  ends := hp
  dmW := h.dmW
  amW := h.amW

end Plain

variable {D V : Type} [DecidableEq D] {S : Reg D V} {ln : V → ℕ} {o : ℕ} {x y : D}
  {B : Finset D}

/-! ## The number of boundary curves -/

/-- the number of the boundary curve is a label -/
theorem Piece.lab (h : S.Piece ln o) : S.Lab fun z => ln (S.org z) :=
  lab_of h.toGlued h.wall

/-- **Triangles + curves = links + 2** (Lemma 2.2; `A` has `3 F` darts and `W` has
`3 F - 2 L`) -/
theorem Piece.euler (h : S.Piece ln o) :
    6 * (S.labels ln).card + 3 * S.W.card = S.A.card + 12 := by
  have h1 : 6 * (S.labels ln).card + 3 * S.W.card ≤ S.A.card + 12 :=
    euler_le h.toGlued h.conn h.lab
  have h2 : S.A.card + 12 ≤ 6 * (S.labels ln).card + 3 * S.W.card := h.flat
  omega

/-! ## Sums of angles -/

/-- the angles of a set of triangles: 180 degrees for each triangle -/
theorem Piece.sum_ang_on (h : S.Piece ln o) (hB : S.TSet B) :
    3 * ∑ z ∈ B, S.ang z = (B.card : ℝ) := by
  have h1 : ∑ z ∈ B, (S.ang z + S.ang (S.nx z) + S.ang (S.pv z)) = ∑ z ∈ B, (1 : ℝ) :=
    Finset.sum_congr rfl fun z hz => h.sum1 z (hB.1 hz)
  have h2 : ∑ z ∈ B, S.ang (S.nx z) = ∑ z ∈ B, S.ang z :=
    Glued.sum_nx h.toGlued hB S.ang
  have h3 : ∑ z ∈ B, S.ang (S.pv z) = ∑ z ∈ B, S.ang z :=
    Glued.sum_pv h.toGlued hB S.ang
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2, h3, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h1
  linarith

/-- the angles of all triangles -/
theorem Piece.sum_ang (h : S.Piece ln o) : 3 * ∑ z ∈ S.A, S.ang z = (S.A.card : ℝ) :=
  h.sum_ang_on h.toGlued.tset_A

/-- 1 for every side that is no link: the sum is the number of walls -/
theorem sum_wall (S : Reg D V) (B : Finset D) :
    ∑ z ∈ B, (if S.Link z then (0 : ℝ) else 1) = ((B.filter fun z => ¬ S.Link z).card : ℝ) := by
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : S.Link z
  · exact (ite_eq_left hz).trans (ite_eq_right (not_not.2 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_left hz).symm

/-- the excess of several curves together -/
theorem sum_exc (S : Reg D V) (ln : V → ℕ) (M : Finset ℕ) :
    ∑ i ∈ M, S.exc ln i =
      ∑ z ∈ S.A with ln (S.org z) ∈ M, (S.ang z - if S.Link z then (0 : ℝ) else 1) := by
  unfold exc
  exact Finset.sum_fiberwise_eq_sum_filter S.A M (fun z => ln (S.org z))
    (fun z => S.ang z - if S.Link z then (0 : ℝ) else 1)

/-- the excess of all curves together: the sum of all angles minus the number of walls -/
theorem sum_exc_all (S : Reg D V) (ln : V → ℕ) :
    ∑ i ∈ S.labels ln, S.exc ln i = ∑ z ∈ S.A, S.ang z - (S.W.card : ℝ) := by
  have h1 : ∑ i ∈ S.labels ln, S.exc ln i =
      ∑ z ∈ S.A, (S.ang z - if S.Link z then (0 : ℝ) else 1) := by
    have hmap : ∀ z ∈ S.A, ln (S.org z) ∈ S.labels ln :=
      fun z hz => mem_labels.2 ⟨z, hz, rfl⟩
    unfold exc
    exact Finset.sum_fiberwise_of_maps_to (g := fun z => ln (S.org z)) hmap
      (fun z => S.ang z - if S.Link z then (0 : ℝ) else 1)
  have h2 : ∑ z ∈ S.A, (if S.Link z then (0 : ℝ) else 1) = (S.W.card : ℝ) := sum_wall S S.A
  rw [h1, Finset.sum_sub_distrib, h2]

/-- **The sum of all turnings** (Lemma 2.2): with `b` curves, the excesses add up to
`2 b - 4`, so the turnings add up to `360 (2 - b)` degrees -/
theorem Piece.gauss (h : S.Piece ln o) :
    ∑ i ∈ S.labels ln, S.exc ln i = 2 * ((S.labels ln).card : ℝ) - 4 := by
  have h1 : 3 * ∑ z ∈ S.A, S.ang z = (S.A.card : ℝ) := h.sum_ang
  have h2 : 6 * ((S.labels ln).card : ℝ) + 3 * (S.W.card : ℝ) = (S.A.card : ℝ) + 12 := by
    exact_mod_cast h.euler
  rw [sum_exc_all]
  linarith

/-- there is an outer curve -/
theorem Piece.outer_mem (h : S.Piece ln o) : o ∈ S.labels ln := by
  by_contra hno
  have h1 : ∑ i ∈ S.labels ln, (2 : ℝ) ≤ ∑ i ∈ S.labels ln, S.exc ln i := by
    refine Finset.sum_le_sum fun i hi => h.hole i hi fun e => hno ?_
    rw [← e]
    exact hi
  rw [Finset.sum_const, nsmul_eq_mul, h.gauss] at h1
  linarith

/-- the outer curve has turning at least 360 degrees (Lemma 2.3(a)) -/
theorem Piece.outer_exc (h : S.Piece ln o) : S.exc ln o ≤ -2 := by
  have h1 : ∑ i ∈ (S.labels ln).erase o, (2 : ℝ) ≤ ∑ i ∈ (S.labels ln).erase o, S.exc ln i :=
    Finset.sum_le_sum fun i hi =>
      h.hole i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have h2 : S.exc ln o + ∑ i ∈ (S.labels ln).erase o, S.exc ln i =
      ∑ i ∈ S.labels ln, S.exc ln i :=
    Finset.add_sum_erase (S.labels ln) (S.exc ln) h.outer_mem
  have h3 : ∑ i ∈ S.labels ln, S.exc ln i = 2 * ((S.labels ln).card : ℝ) - 4 := h.gauss
  have h4 : (((S.labels ln).erase o).card : ℝ) + 1 = ((S.labels ln).card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one h.outer_mem
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-! ## No fan closes up -/

/-- No fan closes up, stated for the set `O` of its darts: no nonempty set of links that start at
one vertex is mapped into itself by `back`. Otherwise "lies in `O`" would be a label, so by
`Lab.finest` the curve of `v` would consist of `O` alone. Its excess would be a sum of angles at
`v`, between 0 and 2, but the excess of a hole curve is at least 2 and that of the outer curve at
most -2. -/
theorem Piece.no_cycle (h : S.Piece ln o) {O : Finset D} (hne : O.Nonempty) {v : V}
    (hOl : ∀ z ∈ O, S.Link z) (hOv : ∀ z ∈ O, S.org z = v) (hOb : ∀ z ∈ O, S.back z ∈ O) :
    False := by
  have hg : S.Glued := h.toGlued
  obtain ⟨x, hxO⟩ := hne
  -- `back` maps `O` onto `O`
  have hinj : Set.InjOn S.back (O : Set D) := by
    intro a ha b hb hab
    exact hg.back_inj (hOl a (Finset.mem_coe.1 ha)) (hOl b (Finset.mem_coe.1 hb)) hab
  have hsub : O.image S.back ⊆ O := by
    intro z hz
    obtain ⟨a, ha, haz⟩ := Finset.mem_image.1 hz
    rw [← haz]
    exact hOb a ha
  have himg : O.image S.back = O :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injOn hinj).ge
  have hsurj : ∀ z ∈ O, ∃ u ∈ O, S.back u = z := by
    intro z hz
    have h1 : z ∈ O.image S.back := by
      rw [himg]
      exact hz
    exact Finset.mem_image.1 h1
  -- so "lies in `O`" is a label
  obtain ⟨g, hg1, hg0⟩ : ∃ g : D → ℕ, (∀ z ∈ O, g z = 1) ∧ ∀ z, z ∉ O → g z = 0 :=
    ⟨fun z => if z ∈ O then 1 else 0, fun z hz => ite_eq_left hz, fun z hz => ite_eq_right hz⟩
  have hgl : S.Lab g := by
    constructor
    · intro z hz
      by_cases hzO : z ∈ O
      · have h1 : S.nx (S.lk z) ∈ O := hOb z hzO
        rw [hg1 z hzO, hg1 _ h1]
      · have h1 : S.nx (S.lk z) ∉ O := by
          intro h2
          obtain ⟨u, hu, hue⟩ := hsurj _ h2
          have h3 : u = z := hg.back_inj (hOl u hu) hz hue
          rw [h3] at hu
          exact hzO hu
        rw [hg0 z hzO, hg0 _ h1]
    · intro w hw
      have h0 : w ∉ O := fun h1 => hw.2 (hOl w h1)
      have h1 : S.nx w ∉ O := by
        intro h2
        obtain ⟨u, hu, hue⟩ := hsurj _ h2
        have hul : S.Link u := hOl u hu
        have hue' : S.nx (S.lk u) = S.nx w := hue
        have h3 : S.lk u = w := hg.nx_inj hul.2.1 hw.1 hue'
        have h4 : S.Link (S.lk u) := hul.symm hg
        rw [h3] at h4
        exact hw.2 h4
      rw [hg0 w h0, hg0 _ h1]
  -- all darts of the curve of `v` lie in `O`
  have hxl : S.Link x := hOl x hxO
  have hfin : ∀ z ∈ S.A, ln (S.org z) = ln (S.org x) → z ∈ O := by
    intro z hz he
    have h1 : g z = g x :=
      Lab.finest (f := fun z => ln (S.org z)) hg h.conn h.flat h.lab hgl z hz x hxl.1 he
    by_contra hzO
    rw [hg0 z hzO, hg1 x hxO] at h1
    omega
  have hset : (S.A.filter fun z => ln (S.org z) = ln (S.org x)) = O := by
    ext z
    constructor
    · intro hz
      have h1 := Finset.mem_filter.1 hz
      exact hfin z h1.1 h1.2
    · intro hz
      have h1 : S.org z = S.org x := (hOv z hz).trans (hOv x hxO).symm
      exact Finset.mem_filter.2 ⟨(hOl z hz).1, congrArg ln h1⟩
  -- so its excess is a sum of angles, between 0 and 2
  have hexc : S.exc ln (ln (S.org x)) = ∑ z ∈ O, S.ang z := by
    unfold exc
    refine Finset.sum_congr hset fun z hz => ?_
    have h1 : (if S.Link z then (0 : ℝ) else 1) = 0 := ite_eq_left (hOl z hz)
    rw [h1, sub_zero]
  have hpos : 0 < ∑ z ∈ O, S.ang z :=
    Finset.sum_pos (fun z hz => h.pos z (hOl z hz).1) ⟨x, hxO⟩
  have hlt : ∑ z ∈ O, S.ang z < 2 := by
    classical
    refine lt_of_le_of_lt ?_ (h.lt2 (S.org x))
    unfold tot
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun z hz _ => ?_)
    · exact Finset.mem_filter.2 ⟨(hOl z hz).1, (hOv z hz).trans (hOv x hxO).symm⟩
    · exact (h.pos z (Finset.mem_filter.1 hz).1).le
  have hlab : ln (S.org x) ∈ S.labels ln := mem_labels.2 ⟨x, hxl.1, rfl⟩
  by_cases he : ln (S.org x) = o
  · have h1 : S.exc ln o ≤ -2 := h.outer_exc
    rw [← he, hexc] at h1
    linarith
  · have h1 : 2 ≤ S.exc ln (ln (S.org x)) := h.hole _ hlab he
    rw [hexc] at h1
    linarith

/-- **Condition (C2)**: if we turn back around a vertex, we come to a wall -/
theorem Piece.no_closed_run (h : S.Piece ln o) (hx : x ∈ S.A) :
    ∃ n, S.Wall (S.back^[n] x) := by
  classical
  by_contra hno
  have hg : S.Glued := h.toGlued
  have hA : ∀ n, S.back^[n] x ∈ S.A := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      have hl : S.Link (S.back^[n] x) := by
        by_contra hl
        exact hno ⟨n, ⟨ih, hl⟩⟩
      rw [back_succ]
      exact hg.back_mem hl
  have hl : ∀ n, S.Link (S.back^[n] x) := by
    intro n
    by_contra hl
    exact hno ⟨n, ⟨hA n, hl⟩⟩
  have hv : ∀ n, S.org (S.back^[n] x) = S.org x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [back_succ, hg.org_back (hl n)]
      exact ih
  -- the set of all darts that we meet
  obtain ⟨O, hO⟩ : ∃ O : Finset D, ∀ z, z ∈ O ↔ ∃ n, S.back^[n] x = z := by
    refine ⟨S.A.filter fun z => ∃ n, S.back^[n] x = z, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · exact (Finset.mem_filter.1 hz).2
    · obtain ⟨n, hn⟩ := hz
      refine Finset.mem_filter.2 ⟨?_, ⟨n, hn⟩⟩
      rw [← hn]
      exact hA n
  refine h.no_cycle (O := O) (v := S.org x) ⟨x, (hO x).2 ⟨0, rfl⟩⟩ ?_ ?_ ?_
  · intro z hz
    obtain ⟨n, hn⟩ := (hO z).1 hz
    rw [← hn]
    exact hl n
  · intro z hz
    obtain ⟨n, hn⟩ := (hO z).1 hz
    rw [← hn]
    exact hv n
  · intro z hz
    obtain ⟨n, hn⟩ := (hO z).1 hz
    refine (hO _).2 ⟨n + 1, ?_⟩
    rw [back_succ, hn]

/-- the wall where the fan of `x` begins: it starts at the same vertex, and all darts between it and
`x` are links -/
theorem Piece.exists_first (h : S.Piece ln o) (hx : x ∈ S.A) :
    ∃ n, S.Wall (S.back^[n] x) ∧ S.org (S.back^[n] x) = S.org x ∧
      ∀ m < n, S.Link (S.back^[m] x) := by
  have hex : ∃ n, S.Wall (S.back^[n] x) := h.no_closed_run hx
  have key : ∀ m ≤ Nat.find hex, S.back^[m] x ∈ S.A ∧ S.org (S.back^[m] x) = S.org x := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨hx, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 : ¬ S.Wall (S.back^[m] x) := Nat.find_min hex (by omega)
      have h4 : S.Link (S.back^[m] x) := by
        by_contra hl
        exact h3 ⟨h1, hl⟩
      rw [back_succ]
      exact ⟨h.toGlued.back_mem h4, (h.toGlued.org_back h4).trans h2⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, (key _ le_rfl).2, fun m hm => ?_⟩
  by_contra hl
  exact Nat.find_min hex hm ⟨(key m hm.le).1, hl⟩

/-- a wall starts at every vertex -/
theorem Piece.name_has_wall (h : S.Piece ln o) (hx : x ∈ S.A) :
    ∃ w, S.Wall w ∧ S.org w = S.org x := by
  obtain ⟨n, h1, h2, _⟩ := h.exists_first hx
  exact ⟨_, h1, h2⟩

/-- no fan closes up after one step -/
theorem Piece.back_ne (h : S.Piece ln o) (hx : S.Link x) : S.back x ≠ x := by
  intro e
  obtain ⟨n, hn⟩ := h.no_closed_run hx.1
  have h1 : S.back^[n] x = x := Function.iterate_fixed e n
  rw [h1] at hn
  exact hn.2 hx

/-- no triangle is glued to itself -/
theorem Piece.lk_not_mem_tri (h : S.Piece ln o) (hx : S.Link x) : S.lk x ∉ S.tri x := by
  intro hm
  rcases mem_tri.1 hm with e | e | e
  · exact hx.2.2 e
  · -- `lk x = nx x`: the fan of the end of `x` closes up
    refine h.back_ne (hx.symm h.toGlued) ?_
    have h1 : S.lk (S.lk x) = x := h.lk2 x hx.1
    change S.nx (S.lk (S.lk x)) = S.lk x
    rw [h1]
    exact e.symm
  · -- `lk x = pv x`: the fan of the start of `x` closes up
    refine h.back_ne hx ?_
    change S.nx (S.lk x) = x
    rw [e]
    exact h.toGlued.nx_pv hx.1

/-- the same for any side of the triangle -/
theorem Piece.lk_not_mem_tri' (h : S.Piece ln o) (hx : x ∈ S.A) (hy : y ∈ S.tri x)
    (hl : S.Link y) : S.lk y ∉ S.tri x := by
  have h1 : S.tri y = S.tri x := h.toGlued.tri_eq hx hy
  rw [← h1]
  exact h.lk_not_mem_tri hl

/-! ## Every curve has at least three walls -/

/-- the walls on the curve `i`, counted in two ways -/
theorem card_wall_line (S : Reg D V) (ln : V → ℕ) (i : ℕ) :
    ((S.A.filter fun z => ln (S.org z) = i).filter fun z => ¬ S.Link z).card =
      (S.W.filter fun z => ln (S.org z) = i).card := by
  refine congrArg Finset.card ?_
  ext z
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_W]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.1, h2⟩, h1.2⟩

/-- the excess of a curve: its angles minus its walls -/
theorem exc_eq (S : Reg D V) (ln : V → ℕ) (i : ℕ) :
    S.exc ln i = ∑ z ∈ S.A with ln (S.org z) = i, S.ang z -
      ((S.W.filter fun z => ln (S.org z) = i).card : ℝ) := by
  have h1 := sum_wall S (S.A.filter fun z => ln (S.org z) = i)
  rw [card_wall_line S ln i] at h1
  unfold exc
  rw [Finset.sum_sub_distrib, h1]

/-- **Every boundary curve has at least three walls** (Lemma 2.3(a)) -/
theorem Piece.three_walls (h : S.Piece ln o) {i : ℕ} (hi : i ∈ S.labels ln) :
    3 ≤ (S.W.filter fun z => ln (S.org z) = i).card := by
  classical
  obtain ⟨x, hx, hxi⟩ := mem_labels.1 hi
  -- the darts on the curve, its walls, and the vertices where these start
  obtain ⟨T, hT⟩ : ∃ T : Finset D, T = S.A.filter fun z => ln (S.org z) = i := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Finset V,
      N = (S.W.filter fun z => ln (S.org z) = i).image S.org := ⟨_, rfl⟩
  have hTm : ∀ z ∈ T, z ∈ S.A ∧ ln (S.org z) = i := by
    intro z hz
    rw [hT] at hz
    exact Finset.mem_filter.1 hz
  have hxT : x ∈ T := by
    rw [hT]
    exact Finset.mem_filter.2 ⟨hx, hxi⟩
  have hmap : ∀ z ∈ T, S.org z ∈ N := by
    intro z hz
    obtain ⟨h1, h2⟩ := hTm z hz
    obtain ⟨w, hw, hwz⟩ := h.name_has_wall h1
    have h3 : ln (S.org w) = i := (congrArg ln hwz).trans h2
    rw [hN]
    exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨mem_W.2 hw, h3⟩, hwz⟩
  have hNne : N.Nonempty := ⟨S.org x, hmap x hxT⟩
  have hNcard : N.card ≤ (S.W.filter fun z => ln (S.org z) = i).card := by
    rw [hN]
    exact Finset.card_image_le
  -- the angles on the curve, vertex by vertex
  have h1 : ∑ v ∈ N, ∑ z ∈ T with S.org z = v, S.ang z = ∑ z ∈ T, S.ang z :=
    Finset.sum_fiberwise_of_maps_to hmap S.ang
  have h2 : ∀ v ∈ N, ∑ z ∈ T with S.org z = v, S.ang z < 2 := by
    intro v _
    refine lt_of_le_of_lt ?_ (h.lt2 v)
    rw [S.tot_eq v]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun z hz _ => ?_)
    · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨(hTm z h3).1, h4⟩
    · exact (h.pos z (Finset.mem_filter.1 hz).1).le
  have h3 : ∑ v ∈ N, ∑ z ∈ T with S.org z = v, S.ang z < ∑ v ∈ N, (2 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hNne h2
  rw [h1, Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : 0 < ∑ z ∈ T, S.ang z :=
    Finset.sum_pos (fun z hz => h.pos z (hTm z hz).1) ⟨x, hxT⟩
  have h5 : S.exc ln i = ∑ z ∈ T, S.ang z -
      ((S.W.filter fun z => ln (S.org z) = i).card : ℝ) := by
    rw [hT]
    exact exc_eq S ln i
  have h6 : (N.card : ℝ) ≤ ((S.W.filter fun z => ln (S.org z) = i).card : ℝ) := by
    exact_mod_cast hNcard
  -- with fewer than three walls, the excess would lie strictly between -2 and 2
  by_contra hlt
  have h7 : (S.W.filter fun z => ln (S.org z) = i).card ≤ 2 := by omega
  have h8 : ((S.W.filter fun z => ln (S.org z) = i).card : ℝ) ≤ 2 := by exact_mod_cast h7
  by_cases hio : i = o
  · have h9 : S.exc ln o ≤ -2 := h.outer_exc
    rw [← hio] at h9
    linarith
  · have h9 : 2 ≤ S.exc ln i := h.hole i hi hio
    linarith

/-! ## A part with one link to the rest is connected -/

/-- if `S` is connected and only one link leaves `B`, then `B` is connected -/
theorem one_exit_conn (h : S.Glued) (hc : S.Conn) (hB : S.TSet B) (hx : S.exits B = {x}) :
    (S.res B).Conn := by
  have hx1 : x ∈ S.exits B := by
    rw [hx]
    exact Finset.mem_singleton_self x
  obtain ⟨hxB, hxl, _⟩ := mem_exits.1 hx1
  -- a closed set of the part without `x` is closed in `S`
  have key : ∀ C : Finset D, (S.res B).Closed C → C.Nonempty → x ∉ C → False := by
    intro C hC hne hxC
    have hCB : C ⊆ B := hC.1.1
    have h1 : S.Closed C := by
      refine ⟨TSet.of_res hB.1 hC.1, fun z hz hl => ?_⟩
      by_cases h2 : S.lk z ∈ B
      · exact hC.2 z hz ⟨hCB hz, h2, hl.2.2⟩
      · exfalso
        have h3 : z ∈ S.exits B := mem_exits.2 ⟨hCB hz, hl, h2⟩
        rw [hx] at h3
        have h4 : z = x := Finset.mem_singleton.1 h3
        rw [h4] at hz
        exact hxC hz
    have h2 : C = S.A := hc.2 C h1 hne
    refine hxC ?_
    rw [h2]
    exact hxl.1
  refine ⟨⟨x, hxB⟩, fun C hC hne => ?_⟩
  have h1 : x ∈ C := by
    by_contra h1
    exact key C hC hne h1
  have h2 : B ⊆ C := by
    intro z hz
    by_contra h3
    have h4 : (S.res B).Closed (B \ C) := Closed.compl (h.res hB) hC
    exact key (B \ C) h4 ⟨z, Finset.mem_sdiff.2 ⟨hz, h3⟩⟩
      fun h5 => (Finset.mem_sdiff.1 h5).2 h1
  exact Finset.Subset.antisymm hC.1.1 h2

/-! ## More demands; other names for the vertices -/

/-- demands do not change the excess -/
theorem more_exc (S : Reg D V) (e a : D → ℕ) (ln : V → ℕ) (i : ℕ) :
    (S.more e a).exc ln i = S.exc ln i := by
  unfold exc
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : (if (S.more e a).Link z then (0 : ℝ) else 1) = if S.Link z then (0 : ℝ) else 1 := by
    by_cases hl : S.Link z
    · have hl' : (S.more e a).Link z := hl
      exact (ite_eq_left hl').trans (ite_eq_left hl).symm
    · have hl' : ¬ (S.more e a).Link z := hl
      exact (ite_eq_right hl').trans (ite_eq_right hl).symm
  exact congrArg (fun t : ℝ => S.ang z - t) h1

/-- a complex with more demands, all written on walls, is a complex -/
theorem Piece.more {e a : D → ℕ} (h : S.Piece ln o) (he : ∀ z ∈ S.A, 0 < e z → ¬ S.Link z)
    (ha : ∀ z ∈ S.A, 0 < a z → ¬ S.Link z) : (S.more e a).Piece ln o where
  toGlued := Glued.more h.toGlued he ha
  conn := h.conn
  wall := h.wall
  flat := by
    have h1 : (S.more e a).W = S.W := more_W S e a
    have h2 : S.A.card + 12 ≤ 6 * (S.labels ln).card + 3 * S.W.card := h.flat
    rw [h1]
    exact h2
  pos := h.pos
  sum1 := h.sum1
  lt2 := h.lt2
  hole := fun i hi hio => by
    have h1 : i ∈ S.labels ln := hi
    rw [more_exc]
    exact h.hole i h1 hio

/-- other names do not change the walls -/
theorem ren_W {U : Type} (S : Reg D V) (p : D → U) : (S.ren p).W = S.W := by
  ext z
  have h1 : z ∈ (S.ren p).W ↔ (S.ren p).Wall z := mem_W
  have h2 : (S.ren p).Wall z ↔ S.Wall z := Iff.rfl
  have h3 : z ∈ S.W ↔ S.Wall z := mem_W
  exact (h1.trans h2).trans h3.symm

theorem ren_val6 {U : Type} (S : Reg D V) (p : D → U) : (S.ren p).val6 = S.val6 := by
  have h1 : (S.ren p).val6 = S.A.card + 3 * (S.ren p).W.card + 6 * (∑ z ∈ S.A, S.dm z) +
      12 * (∑ z ∈ S.A, S.am z) := rfl
  have h2 : S.val6 = S.A.card + 3 * S.W.card + 6 * (∑ z ∈ S.A, S.dm z) +
      12 * (∑ z ∈ S.A, S.am z) := rfl
  rw [h1, h2, ren_W]

/-- a complex with other names for its vertices is a complex; `q` leads from the new names back to
the old ones -/
theorem Piece.ren {U : Type} {p : D → U} {q : U → V} (h : S.Piece ln o)
    (hq : ∀ z ∈ S.A, q (p z) = S.org z)
    (hp : ∀ z, S.Link z → p (S.lk z) = p (S.nx z)) :
    (S.ren p).Piece (ln ∘ q) o := by
  have hL : (S.ren p).labels (ln ∘ q) = S.labels ln := by
    change (S.A.image fun z => ln (q (p z))) = S.A.image fun z => ln (S.org z)
    exact Finset.image_congr fun z hz => congrArg ln (hq z (Finset.mem_coe.1 hz))
  have hE : ∀ i, (S.ren p).exc (ln ∘ q) i = S.exc ln i := by
    intro i
    unfold exc
    refine Finset.sum_congr ?_ fun z _ => ?_
    · refine Finset.filter_congr fun z hz => ?_
      have h1 : q (p z) = S.org z := hq z hz
      change ln (q (p z)) = i ↔ ln (S.org z) = i
      rw [h1]
    · have h1 : (if (S.ren p).Link z then (0 : ℝ) else 1) = if S.Link z then (0 : ℝ) else 1 := by
        by_cases hl : S.Link z
        · have hl' : (S.ren p).Link z := hl
          exact (ite_eq_left hl').trans (ite_eq_left hl).symm
        · have hl' : ¬ (S.ren p).Link z := hl
          exact (ite_eq_right hl').trans (ite_eq_right hl).symm
      exact congrArg (fun t : ℝ => S.ang z - t) h1
  refine
    { toGlued := Glued.ren h.toGlued hp
      conn := h.conn
      wall := fun z hz => ?_
      flat := ?_
      pos := h.pos
      sum1 := h.sum1
      lt2 := fun u => ?_
      hole := fun i hi hio => ?_ }
  · have hzA : z ∈ S.A := hz.1
    have h1 : ln (S.dst z) = ln (S.org z) := h.wall z hz
    have h2 : q (p z) = S.org z := hq z hzA
    have h3 : q (p (S.nx z)) = S.dst z := hq (S.nx z) (h.nxA z hzA)
    change ln (q (p (S.nx z))) = ln (q (p z))
    rw [h2, h3]
    exact h1
  · have h1 : S.A.card + 12 ≤ 6 * (S.labels ln).card + 3 * S.W.card := h.flat
    rw [hL, ren_W]
    exact h1
  · classical
    refine lt_of_le_of_lt ?_ (h.lt2 (q u))
    unfold tot
    refine Finset.sum_le_sum_of_subset_of_nonneg (f := S.ang) (fun z hz => ?_)
      (fun z hz _ => ?_)
    · have h1 := Finset.mem_filter.1 hz
      have h2 : z ∈ S.A := h1.1
      have h3 : p z = u := h1.2
      exact Finset.mem_filter.2 ⟨h2, (hq z h2).symm.trans (congrArg q h3)⟩
    · exact (h.pos z (Finset.mem_filter.1 hz).1).le
  · rw [hE i]
    rw [hL] at hi
    exact h.hole i hi hio

end Reg
end VertexGuards
