/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.PieceA
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Parts of a complex are complexes (Lemma 2.4); convex vertices
(Lemma 2.3(b))

The main step is `Piece.part_compl`: if a connected set `X` of triangles is taken away and the rest
is connected, then the rest is a complex, and all boundary curves that `X` touches go into one
curve, whose turning is given by `Piece.exc_melt`. In the paper `X` is a single triangle in this
step; that case is `Piece.peel`. Taking away one triangle after the other gives `Piece.part`: every
nonempty connected part is a complex.

There are no surfaces here. The proof counts how many boundary curves of `S` a connected part can
touch (`part_euler`), with `euler_le` and `cut_parity`.

At the end there are three convex vertices on the outer curve (`Piece.convex3`), and the sum of
their angles if there are no others (`Piece.convex3_sum`). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

/-! ## Several numbers are replaced by one -/

/-- all numbers in `M` become `m`: the curves in `M` go into the curve `m` -/
def melt (M : Finset ℕ) (m i : ℕ) : ℕ := if i ∈ M then m else i

theorem melt_of_mem {M : Finset ℕ} {m i : ℕ} (hi : i ∈ M) : melt M m i = m := ite_eq_left hi
theorem melt_of_notMem {M : Finset ℕ} {m i : ℕ} (hi : i ∉ M) : melt M m i = i :=
  ite_eq_right hi

theorem melt_eq_iff {M : Finset ℕ} {m i : ℕ} (hm : m ∈ M) : melt M m i = m ↔ i ∈ M := by
  constructor
  · intro e
    by_contra hi
    rw [melt_of_notMem hi] at e
    rw [e] at hi
    exact hi hm
  · exact melt_of_mem

theorem melt_eq_other {M : Finset ℕ} {m i j : ℕ} (hm : m ∈ M) (hj : j ∉ M) :
    melt M m i = j ↔ i = j := by
  by_cases hi : i ∈ M
  · rw [melt_of_mem hi]
    constructor
    · intro e
      rw [e] at hm
      exact absurd hm hj
    · intro e
      rw [e] at hi
      exact absurd hi hj
  · rw [melt_of_notMem hi]

/-! ## The vertices on a curve -/
section Plain
variable {D V : Type} {S : Reg D V} {ln : V → ℕ} {i : ℕ}

open Classical in
/-- the vertices on the curve `i` -/
def names (S : Reg D V) (ln : V → ℕ) (i : ℕ) : Finset V :=
  (S.A.filter fun z => ln (S.org z) = i).image S.org

theorem mem_names {v : V} : v ∈ S.names ln i ↔ ∃ z ∈ S.A, ln (S.org z) = i ∧ S.org z = v := by
  classical
  unfold names
  constructor
  · intro hv
    obtain ⟨z, hz, hzv⟩ := Finset.mem_image.1 hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    exact ⟨z, h1, h2, hzv⟩
  · rintro ⟨z, h1, h2, hzv⟩
    exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨h1, h2⟩, hzv⟩

end Plain

variable {D V : Type} [DecidableEq D] {S : Reg D V} {ln : V → ℕ} {o : ℕ} {x y : D}
  {B X Z : Finset D} {m i : ℕ}

omit [DecidableEq D] in
/-- the curves that `X` touches -/
theorem mem_touch : i ∈ (S.res X).labels ln ↔ ∃ z ∈ X, ln (S.org z) = i := by
  classical
  constructor
  · intro h1
    obtain ⟨z, hz, hzi⟩ := mem_labels.1 h1
    exact ⟨z, hz, hzi⟩
  · rintro ⟨z, hz, hzi⟩
    exact mem_labels.2 ⟨z, hz, hzi⟩

omit [DecidableEq D] in
theorem touch_sub (hX : X ⊆ S.A) : (S.res X).labels ln ⊆ S.labels ln := by
  classical
  intro i hi
  obtain ⟨z, hz, hzi⟩ := mem_touch.1 hi
  exact mem_labels.2 ⟨z, hX hz, hzi⟩

/-! ## How many curves of `S` a connected part touches -/

/-- **The count for a part and a label of `S`.** A label `f` of `S` need not be constant along the
new walls of the part `X`, which are the links that leave it. If it is constant along all of them
but the `n + 1` in `E`, then `X` has at most `n` values more than `euler_le` allows. One is saved,
because the last change along a boundary curve is forced (`cut_parity`). Induction on `n`: the two
values at the ends of a link in `E` are made equal. -/
theorem part_euler (h : S.Glued) (hX : S.TSet X) (hXc : (S.res X).Conn) (n : ℕ) :
    ∀ (f : D → ℕ) (E : Finset D), S.Lab f → E ⊆ S.exits X → E.card = n + 1 →
      (∀ z ∈ S.exits X, z ∉ E → f (S.nx z) = f z) →
      6 * (X.image f).card + 3 * (S.res X).W.card ≤ X.card + 6 * n + 12 := by
  induction n with
  | zero =>
    intro f E hf hE hcard hoff
    have hcard1 : E.card = 1 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hcard1
    have huE : u ∈ E := by
      rw [hu]
      exact Finset.mem_singleton_self u
    have huX : u ∈ S.exits X := hE huE
    have hne : ∀ z ∈ S.exits X, z ≠ u → f (S.nx z) = f z := by
      intro z hz hzu
      refine hoff z hz fun hzE => hzu ?_
      rw [hu] at hzE
      exact Finset.mem_singleton.1 hzE
    -- at the last link the two values are equal, too
    have hlast : f (S.nx u) = f u := by
      by_contra hn
      obtain ⟨φ, h1, h0⟩ := Eul.exists_ind (f u)
      have h2 : ∑ z ∈ S.exits X, (φ (f z) + φ (f (S.nx z))) = 0 := cut_parity h hX hf φ
      have h3 : ∑ z ∈ S.exits X, (φ (f z) + φ (f (S.nx z))) = φ (f u) + φ (f (S.nx u)) := by
        refine Finset.sum_eq_single_of_mem u huX fun z hz hzu => ?_
        rw [hne z hz hzu]
        exact Eul.add_self_two _
      rw [h3, h1, h0 _ hn] at h2
      exact absurd h2 (by decide : ¬ ((1 : ZMod 2) + 0 = 0))
    have hlab : (S.res X).Lab f := by
      refine Lab.res hX hf fun z hz => ?_
      by_cases hzu : z = u
      · rw [hzu]
        exact hlast
      · exact hne z hz hzu
    have h4 : 6 * (X.image f).card + 3 * (S.res X).W.card ≤ X.card + 12 :=
      euler_le (h.res hX) hXc hlab
    omega
  | succ n ih =>
    intro f E hf hE hcard hoff
    obtain ⟨u, hu⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
    -- `f (nx u)` is replaced by `f u`
    obtain ⟨g, hg1, hg2⟩ : ∃ g : ℕ → ℕ, g (f (S.nx u)) = f u ∧
        ∀ j, j ≠ f (S.nx u) → g j = j :=
      ⟨fun j => if j = f (S.nx u) then f u else j, ite_eq_left rfl, fun j hj => ite_eq_right hj⟩
    have hgu : g (f u) = f u := by
      by_cases hs : f u = f (S.nx u)
      · exact (congrArg g hs).trans hg1
      · exact hg2 _ hs
    have hlab : S.Lab fun z => g (f z) := hf.comp g
    have hcard' : (E.erase u).card = n + 1 := by
      have h1 : (E.erase u).card + 1 = E.card := Finset.card_erase_add_one hu
      omega
    have h1 : 6 * (X.image fun z => g (f z)).card + 3 * (S.res X).W.card ≤
        X.card + 6 * n + 12 := by
      refine ih (fun z => g (f z)) (E.erase u) hlab
        ((Finset.erase_subset u E).trans hE) hcard' fun z hz hzE => ?_
      show g (f (S.nx z)) = g (f z)
      by_cases hzu : z = u
      · rw [hzu, hg1, hgu]
      · have h2 : z ∉ E := fun h3 => hzE (Finset.mem_erase.2 ⟨hzu, h3⟩)
        rw [hoff z hz h2]
    have h2 : X.image f ⊆ insert (f (S.nx u)) (X.image fun z => g (f z)) := by
      intro j hj
      obtain ⟨z, hz, hzj⟩ := Finset.mem_image.1 hj
      by_cases hjj : j = f (S.nx u)
      · rw [hjj]
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨z, hz, ?_⟩)
        show g (f z) = j
        rw [hzj]
        exact hg2 j hjj
    have h3 : (X.image f).card ≤ (insert (f (S.nx u)) (X.image fun z => g (f z))).card :=
      Finset.card_le_card h2
    have h4 : (insert (f (S.nx u)) (X.image fun z => g (f z))).card ≤
        (X.image fun z => g (f z)).card + 1 := Finset.card_insert_le _ _
    omega

/-- the walls of a part and of the rest: each link between them counts twice -/
theorem card_W_parts (h : S.Glued) (hX : S.TSet X) :
    (S.res X).W.card + (S.res (S.A \ X)).W.card = S.W.card + 2 * (S.exits X).card := by
  have h1 : (S.res X).W.card = (S.W ∩ X).card + (S.exits X).card := card_W_res hX.1
  have h2 : (S.res (S.A \ X)).W.card = (S.W ∩ (S.A \ X)).card + (S.exits (S.A \ X)).card :=
    card_W_res Finset.sdiff_subset
  have h3 : (S.exits (S.A \ X)).card = (S.exits X).card := h.exits_compl hX
  have h4 : (S.W ∩ (S.A \ X)).card + (S.W ∩ X).card = S.W.card := card_W_cut S X
  omega

/-! ## A connected set is taken away, and the rest is connected -/

/-- both ends of a link that leaves the rest lie on curves that `X` touches -/
theorem Piece.exit_touch (h : S.Piece ln o) (hX : S.TSet X) (hx : x ∈ S.exits (S.A \ X)) :
    ln (S.org x) ∈ (S.res X).labels ln ∧ ln (S.dst x) ∈ (S.res X).labels ln := by
  obtain ⟨_, h2, h3⟩ := mem_exits.1 hx
  have h4 : S.lk x ∈ X := by
    by_contra h5
    exact h3 (Finset.mem_sdiff.2 ⟨h2.2.1, h5⟩)
  constructor
  · have h5 : ln (S.org (S.nx (S.lk x))) = ln (S.org x) := h.lab.1 x h2
    exact mem_touch.2 ⟨S.nx (S.lk x), hX.2 _ h4, h5⟩
  · have h5 : S.org (S.lk x) = S.dst x := h.ends x h2
    exact mem_touch.2 ⟨S.lk x, h4, congrArg ln h5⟩

/-- the field `wall` for the rest -/
theorem Piece.melt_wall (h : S.Piece ln o) (hX : S.TSet X)
    (hx : (S.res (S.A \ X)).Wall x) :
    melt ((S.res X).labels ln) m (ln (S.dst x)) =
      melt ((S.res X).labels ln) m (ln (S.org x)) := by
  have hxR : x ∈ S.A \ X := hx.1
  by_cases hl : S.Link x
  · have h1 : x ∈ S.exits (S.A \ X) :=
      mem_exits.2 ⟨hxR, hl, fun h2 => hx.2 ⟨hxR, h2, hl.2.2⟩⟩
    obtain ⟨h3, h4⟩ := h.exit_touch hX h1
    rw [melt_of_mem h3, melt_of_mem h4]
  · have h1 : ln (S.dst x) = ln (S.org x) := h.wall x ⟨(Finset.mem_sdiff.1 hxR).1, hl⟩
    rw [h1]

/-- if `X` and the rest are both connected (so neither is empty), a link leads from `X` to the
rest -/
theorem Piece.exits_pos (h : S.Piece ln o) (hX : S.TSet X) (hXc : (S.res X).Conn)
    (hRc : (S.res (S.A \ X)).Conn) : 0 < (S.exits X).card := by
  have hXne : X.Nonempty := hXc.1
  have hXA : X ≠ S.A := by
    intro e
    obtain ⟨z, hz⟩ := hRc.1
    have h1 : z ∈ S.A \ X := hz
    obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 h1
    rw [← e] at h2
    exact h3 h2
  exact Finset.card_pos.2 (h.conn.exit hX hXne hXA)

/-- **The count for `part_compl`**: the curves that `X` touches go into exactly one curve of the
rest; how many they are; and the field `flat` for the rest -/
theorem Piece.melt_count (h : S.Piece ln o) (hX : S.TSet X) (hXc : (S.res X).Conn)
    (hRc : (S.res (S.A \ X)).Conn) (hm : m ∈ (S.res X).labels ln) :
    ((S.res (S.A \ X)).labels (melt ((S.res X).labels ln) m ∘ ln)).card +
        ((S.res X).labels ln).card = (S.labels ln).card + 1 ∧
      6 * ((S.res X).labels ln).card + 3 * (S.res X).W.card =
        X.card + 6 * (S.exits X).card + 6 ∧
      (S.A \ X).card + 12 ≤
        6 * ((S.res (S.A \ X)).labels (melt ((S.res X).labels ln) m ∘ ln)).card +
          3 * (S.res (S.A \ X)).W.card := by
  have hg : S.Glued := h.toGlued
  have hR : S.TSet (S.A \ X) := hX.compl hg
  have hpos : 0 < (S.exits X).card := h.exits_pos hX hXc hRc
  obtain ⟨n, hn⟩ : ∃ n, (S.exits X).card = n + 1 := ⟨(S.exits X).card - 1, by omega⟩
  -- `X` touches at most so many curves
  have p1 : 6 * ((S.res X).labels ln).card + 3 * (S.res X).W.card ≤ X.card + 6 * n + 12 :=
    part_euler hg hX hXc n (fun z => ln (S.org z)) (S.exits X) h.lab (Finset.Subset.refl _) hn
      fun z hz hz' => absurd hz hz'
  -- the rest has at most so many curves
  have p2 : 6 * ((S.res (S.A \ X)).labels (melt ((S.res X).labels ln) m ∘ ln)).card +
      3 * (S.res (S.A \ X)).W.card ≤ (S.A \ X).card + 12 := by
    have hlab : (S.res (S.A \ X)).Lab
        fun z => (melt ((S.res X).labels ln) m ∘ ln) ((S.res (S.A \ X)).org z) :=
      lab_of (ln := melt ((S.res X).labels ln) m ∘ ln) (hg.res hR)
        fun z hz => h.melt_wall (x := z) (m := m) hX hz
    exact euler_le (hg.res hR) hRc hlab
  -- and at least so many: all curves that `X` does not touch, and `m`
  have hsub : insert m (S.labels ln \ (S.res X).labels ln) ⊆
      (S.res (S.A \ X)).labels (melt ((S.res X).labels ln) m ∘ ln) := by
    intro j hj
    rcases Finset.mem_insert.1 hj with e | hj'
    · have h1 : (S.exits (S.A \ X)).card = (S.exits X).card := hg.exits_compl hX
      obtain ⟨u, hu⟩ : (S.exits (S.A \ X)).Nonempty := Finset.card_pos.1 (by omega)
      have h2 : ln (S.org u) ∈ (S.res X).labels ln := (h.exit_touch hX hu).1
      have h3 : melt ((S.res X).labels ln) m (ln (S.org u)) = j := (melt_of_mem h2).trans e.symm
      exact mem_labels.2 ⟨u, (mem_exits.1 hu).1, h3⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hj'
      obtain ⟨u, hu, huj⟩ := mem_labels.1 h1
      have h3 : u ∉ X := fun h4 => h2 (mem_touch.2 ⟨u, h4, huj⟩)
      have h4 : melt ((S.res X).labels ln) m (ln (S.org u)) = j := by
        rw [huj]
        exact melt_of_notMem h2
      exact mem_labels.2 ⟨u, Finset.mem_sdiff.2 ⟨hu, h3⟩, h4⟩
  have p3 : (S.labels ln).card + 1 ≤
      ((S.res (S.A \ X)).labels (melt ((S.res X).labels ln) m ∘ ln)).card +
        ((S.res X).labels ln).card := by
    have h1 := Finset.card_le_card hsub
    have h2 : m ∉ S.labels ln \ (S.res X).labels ln := fun h3 => (Finset.mem_sdiff.1 h3).2 hm
    rw [Finset.card_insert_of_notMem h2] at h1
    have h3 : (S.labels ln \ (S.res X).labels ln).card + ((S.res X).labels ln).card =
        (S.labels ln).card := Finset.card_sdiff_add_card_eq_card (touch_sub hX.1)
    omega
  have p4 : (S.res X).W.card + (S.res (S.A \ X)).W.card = S.W.card + 2 * (S.exits X).card :=
    card_W_parts hg hX
  have p5 : (S.A \ X).card + X.card = S.A.card := Finset.card_sdiff_add_card_eq_card hX.1
  have p6 : 6 * (S.labels ln).card + 3 * S.W.card = S.A.card + 12 := h.euler
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- a curve that `X` does not touch keeps its turning -/
theorem exc_same (hm : m ∈ (S.res X).labels ln) (hi : i ∉ (S.res X).labels ln)
    (hex : ∀ z ∈ S.exits (S.A \ X), ln (S.org z) ∈ (S.res X).labels ln) :
    (S.res (S.A \ X)).exc (melt ((S.res X).labels ln) m ∘ ln) i = S.exc ln i := by
  unfold exc
  refine Finset.sum_congr ?_ fun z hz => ?_
  · ext z
    constructor
    · intro hz
      have h1 := Finset.mem_filter.1 hz
      have h2 : z ∈ S.A \ X := h1.1
      have h3 : melt ((S.res X).labels ln) m (ln (S.org z)) = i := h1.2
      exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 h2).1, (melt_eq_other hm hi).1 h3⟩
    · intro hz
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
      have h3 : z ∉ X := fun h4 => hi (mem_touch.2 ⟨z, h4, h2⟩)
      have h4 : melt ((S.res X).labels ln) m (ln (S.org z)) = i := (melt_eq_other hm hi).2 h2
      exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨h1, h3⟩, h4⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    have h3 : z ∉ X := fun h4 => hi (mem_touch.2 ⟨z, h4, h2⟩)
    have h4 : z ∈ S.A \ X := Finset.mem_sdiff.2 ⟨h1, h3⟩
    change S.ang z - (if (S.res (S.A \ X)).Link z then (0 : ℝ) else 1) =
      S.ang z - if S.Link z then (0 : ℝ) else 1
    by_cases hl : S.Link z
    · have h5 : S.lk z ∈ S.A \ X := by
        by_contra h6
        have h7 := hex z (mem_exits.2 ⟨h4, hl, h6⟩)
        rw [h2] at h7
        exact hi h7
      have h6 : (S.res (S.A \ X)).Link z := ⟨h4, h5, hl.2.2⟩
      rw [ite_eq_left hl, ite_eq_left h6]
    · have h6 : ¬ (S.res (S.A \ X)).Link z := fun h7 =>
        hl ((link_res Finset.sdiff_subset).1 h7).2.1
      rw [ite_eq_right hl, ite_eq_right h6]

/-- a sum over all darts with a property that every dart of `X` has -/
theorem sum_filter_split {A : Finset D} (hXA : X ⊆ A) (p : D → Prop) [DecidablePred p]
    (hp : ∀ z ∈ X, p z) (w : D → ℝ) :
    ∑ z ∈ A with p z, w z = ∑ z ∈ A \ X with p z, w z + ∑ z ∈ X, w z := by
  have h1 : ∑ z ∈ A with p z, w z = ∑ z ∈ A, if p z then w z else 0 := Finset.sum_filter _ _
  have h2 : ∑ z ∈ A \ X with p z, w z = ∑ z ∈ A \ X, if p z then w z else 0 :=
    Finset.sum_filter _ _
  have h3 : ∑ z ∈ A \ X, (if p z then w z else 0) + ∑ z ∈ X, (if p z then w z else 0) =
      ∑ z ∈ A, if p z then w z else 0 := Finset.sum_sdiff hXA
  have h4 : ∑ z ∈ X, (if p z then w z else 0) = ∑ z ∈ X, w z :=
    Finset.sum_congr rfl fun z hz => ite_eq_left (hp z hz)
  rw [h1, h2, ← h3, h4]

/-- **The turning of the new curve** (the formula in Lemma 2.4): if `r` curves go into
it, its excess is the sum of their excesses minus `2 (r - 1)`, that is, its turning is the sum of
their turnings plus `360 (r - 1)` degrees -/
theorem Piece.exc_melt (h : S.Piece ln o) (hX : S.TSet X) (hXc : (S.res X).Conn)
    (hRc : (S.res (S.A \ X)).Conn) (hm : m ∈ (S.res X).labels ln) :
    (S.res (S.A \ X)).exc (melt ((S.res X).labels ln) m ∘ ln) m =
      ∑ i ∈ (S.res X).labels ln, S.exc ln i - 2 * ((((S.res X).labels ln).card : ℝ) - 1) := by
  have hg : S.Glued := h.toGlued
  obtain ⟨_, hcount, _⟩ := h.melt_count hX hXc hRc hm
  have hex : ∀ z ∈ S.exits (S.A \ X), ln (S.org z) ∈ (S.res X).labels ln :=
    fun z hz => (h.exit_touch hX hz).1
  have hXM : ∀ z ∈ X, ln (S.org z) ∈ (S.res X).labels ln := fun z hz => mem_touch.2 ⟨z, hz, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Finset ℕ, M = (S.res X).labels ln := ⟨_, rfl⟩
  rw [← hM] at hm hcount hex hXM ⊢
  -- what one dart gives in `S` and in the rest
  obtain ⟨w, hw⟩ : ∃ w : D → ℝ, ∀ z, w z = S.ang z - if S.Link z then (0 : ℝ) else 1 :=
    ⟨fun z => S.ang z - if S.Link z then (0 : ℝ) else 1, fun _ => rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : D → ℝ, ∀ z, w' z =
      S.ang z - if (S.res (S.A \ X)).Link z then (0 : ℝ) else 1 :=
    ⟨fun z => S.ang z - if (S.res (S.A \ X)).Link z then (0 : ℝ) else 1, fun _ => rfl⟩
  have a1 : ∑ i ∈ M, S.exc ln i = ∑ z ∈ S.A with ln (S.org z) ∈ M, w z := by
    rw [sum_exc]
    exact Finset.sum_congr rfl fun z _ => (hw z).symm
  have a2 : ∑ z ∈ S.A with ln (S.org z) ∈ M, w z =
      ∑ z ∈ S.A \ X with ln (S.org z) ∈ M, w z + ∑ z ∈ X, w z :=
    sum_filter_split hX.1 (fun z => ln (S.org z) ∈ M) hXM w
  -- the darts of `X`
  have a3 : ∑ z ∈ X, w z = ∑ z ∈ X, S.ang z - ((S.W ∩ X).card : ℝ) := by
    have b1 : ∑ z ∈ X, w z = ∑ z ∈ X, (S.ang z - if S.Link z then (0 : ℝ) else 1) :=
      Finset.sum_congr rfl fun z _ => hw z
    have b2 : (X.filter fun z => ¬ S.Link z) = S.W ∩ X := by
      ext z
      constructor
      · intro hz
        obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hz
        exact Finset.mem_inter.2 ⟨mem_W.2 ⟨hX.1 c1, c2⟩, c1⟩
      · intro hz
        obtain ⟨c1, c2⟩ := Finset.mem_inter.1 hz
        exact Finset.mem_filter.2 ⟨c2, (mem_W.1 c1).2⟩
    have b3 : ∑ z ∈ X, (if S.Link z then (0 : ℝ) else 1) = ((S.W ∩ X).card : ℝ) := by
      rw [← b2]
      exact sum_wall S X
    rw [b1, Finset.sum_sub_distrib, b3]
  -- the darts of the rest: each link to `X` is a new wall
  have a4 : ∑ z ∈ S.A \ X with ln (S.org z) ∈ M, w z =
      ∑ z ∈ S.A \ X with ln (S.org z) ∈ M, w' z + ((S.exits (S.A \ X)).card : ℝ) := by
    have b1 : ∀ z ∈ (S.A \ X).filter (fun z => ln (S.org z) ∈ M),
        w z = w' z + if z ∈ S.exits (S.A \ X) then (1 : ℝ) else 0 := by
      intro z hz
      have hzR : z ∈ S.A \ X := (Finset.mem_filter.1 hz).1
      rw [hw z, hw' z]
      by_cases hl : S.Link z
      · by_cases hr : S.lk z ∈ S.A \ X
        · have c1 : (S.res (S.A \ X)).Link z := ⟨hzR, hr, hl.2.2⟩
          have c2 : z ∉ S.exits (S.A \ X) := fun c3 => (mem_exits.1 c3).2.2 hr
          rw [ite_eq_left hl, ite_eq_left c1, ite_eq_right c2]
          ring
        · have c1 : ¬ (S.res (S.A \ X)).Link z := fun c3 => hr c3.2.1
          have c2 : z ∈ S.exits (S.A \ X) := mem_exits.2 ⟨hzR, hl, hr⟩
          rw [ite_eq_left hl, ite_eq_right c1, ite_eq_left c2]
          ring
      · have c1 : ¬ (S.res (S.A \ X)).Link z := fun c3 =>
          hl ((link_res Finset.sdiff_subset).1 c3).2.1
        have c2 : z ∉ S.exits (S.A \ X) := fun c3 => hl (mem_exits.1 c3).2.1
        rw [ite_eq_right hl, ite_eq_right c1, ite_eq_right c2]
        ring
    have b2 : (((S.A \ X).filter fun z => ln (S.org z) ∈ M).filter
        fun z => z ∈ S.exits (S.A \ X)) = S.exits (S.A \ X) := by
      ext z
      constructor
      · exact fun hz => (Finset.mem_filter.1 hz).2
      · intro hz
        exact Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨(mem_exits.1 hz).1, hex z hz⟩, hz⟩
    have b3 : ((((S.A \ X).filter fun z => ln (S.org z) ∈ M).filter
        fun z => z ∈ S.exits (S.A \ X)).card : ℝ) =
        ∑ z ∈ S.A \ X with ln (S.org z) ∈ M, if z ∈ S.exits (S.A \ X) then (1 : ℝ) else 0 :=
      Finset.natCast_card_filter _ _
    rw [b2] at b3
    rw [b3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl b1
  -- the new curve of the rest
  have a5 : (S.res (S.A \ X)).exc (melt M m ∘ ln) m =
      ∑ z ∈ S.A \ X with ln (S.org z) ∈ M, w' z := by
    unfold exc
    refine Finset.sum_congr ?_ fun z _ => (hw' z).symm
    refine Finset.filter_congr fun z _ => ?_
    exact melt_eq_iff (i := ln (S.org z)) hm
  have r1 : 3 * ∑ z ∈ X, S.ang z = (X.card : ℝ) := h.sum_ang_on hX
  have r2 : 6 * (M.card : ℝ) + 3 * ((S.res X).W.card : ℝ) =
      (X.card : ℝ) + 6 * ((S.exits X).card : ℝ) + 6 := by exact_mod_cast hcount
  have r3 : ((S.res X).W.card : ℝ) = ((S.W ∩ X).card : ℝ) + ((S.exits X).card : ℝ) := by
    exact_mod_cast card_W_res hX.1
  have r4 : ((S.exits (S.A \ X)).card : ℝ) = ((S.exits X).card : ℝ) := by
    exact_mod_cast hg.exits_compl hX
  rw [a5, a1]
  linarith

/-- in a part, the angle at a vertex is not greater -/
theorem Piece.res_tot_le (h : S.Piece ln o) (hB : B ⊆ S.A) (v : V) :
    (S.res B).tot v ≤ S.tot v := by
  unfold tot
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg (f := S.ang) (fun z hz => ?_) (fun z hz _ => ?_)
  · have h1 := Finset.mem_filter.1 hz
    have h2 : z ∈ B := h1.1
    exact Finset.mem_filter.2 ⟨hB h2, h1.2⟩
  · exact (h.pos z (Finset.mem_filter.1 hz).1).le

/-- **Lemma 2.4 for the rest of a connected set.** If `X` and the rest are connected,
the rest is a complex, and exactly the curves that `X` touches go into one curve, called `m`. The
outer curve is the one into which the old outer curve goes. The turning of the new curve is given by
`Piece.exc_melt`, that of the others by `exc_same`. -/
theorem Piece.part_compl (h : S.Piece ln o) (hX : S.TSet X) (hXc : (S.res X).Conn)
    (hRc : (S.res (S.A \ X)).Conn) (hm : m ∈ (S.res X).labels ln) :
    (S.res (S.A \ X)).Piece (melt ((S.res X).labels ln) m ∘ ln)
      (melt ((S.res X).labels ln) m o) := by
  have hg : S.Glued := h.toGlued
  have hR : S.TSet (S.A \ X) := hX.compl hg
  obtain ⟨_, _, hflat⟩ := h.melt_count hX hXc hRc hm
  have hsub : S.A \ X ⊆ S.A := Finset.sdiff_subset
  refine
    { toGlued := hg.res hR
      conn := hRc
      wall := fun z hz => h.melt_wall (x := z) (m := m) hX hz
      flat := hflat
      pos := fun z hz => h.pos z (hsub hz)
      sum1 := fun z hz => h.sum1 z (hsub hz)
      lt2 := fun v => lt_of_le_of_lt (h.res_tot_le hsub v) (h.lt2 v)
      hole := fun j hj hjo => ?_ }
  obtain ⟨z, hz, hzj'⟩ := mem_labels.1 hj
  have hzR : z ∈ S.A \ X := hz
  have hzj : melt ((S.res X).labels ln) m (ln (S.org z)) = j := hzj'
  by_cases hM : ln (S.org z) ∈ (S.res X).labels ln
  · -- the new curve; `X` does not touch `o`
    have hjm : j = m := hzj.symm.trans (melt_of_mem hM)
    have hoM : o ∉ (S.res X).labels ln := by
      intro h1
      exact hjo (hjm.trans (melt_of_mem h1).symm)
    have h1 : ∑ i ∈ (S.res X).labels ln, (2 : ℝ) ≤ ∑ i ∈ (S.res X).labels ln, S.exc ln i := by
      refine Finset.sum_le_sum fun i hi => h.hole i (touch_sub hX.1 hi) fun e => hoM ?_
      rw [← e]
      exact hi
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    rw [hjm, h.exc_melt hX hXc hRc hm]
    linarith
  · -- another curve
    have h1 : ln (S.org z) = j := (melt_of_notMem hM).symm.trans hzj
    have hjM : j ∉ (S.res X).labels ln := by
      rw [← h1]
      exact hM
    have hjo' : j ≠ o := by
      intro e
      refine hjo ?_
      rw [← e]
      exact (melt_of_notMem hjM).symm
    rw [exc_same hm hjM fun u hu => (h.exit_touch hX hu).1]
    exact h.hole j (mem_labels.2 ⟨z, hsub hzR, h1⟩) hjo'

/-! ## One triangle is taken away -/

/-- **One triangle is taken away**, and the rest is connected. The curves at the vertices of the
triangle, `(S.res (S.tri y)).labels ln`, go into the curve `ln (S.org y)`; there are as many of them
as the triangle has links. -/
theorem Piece.peel (h : S.Piece ln o) (hy : y ∈ S.A) (hR : (S.res (S.A \ S.tri y)).Conn) :
    (S.res (S.A \ S.tri y)).Piece
        (melt ((S.res (S.tri y)).labels ln) (ln (S.org y)) ∘ ln)
        (melt ((S.res (S.tri y)).labels ln) (ln (S.org y)) o) ∧
      ((S.res (S.tri y)).labels ln).card = ((S.tri y).filter fun z => S.Link z).card := by
  have hg : S.Glued := h.toGlued
  have hX : S.TSet (S.tri y) := hg.tset_tri hy
  have hXc : (S.res (S.tri y)).Conn := hg.tri_conn hy
  have hm : ln (S.org y) ∈ (S.res (S.tri y)).labels ln := mem_touch.2 ⟨y, mem_tri_self, rfl⟩
  refine ⟨h.part_compl hX hXc hR hm, ?_⟩
  obtain ⟨_, hcount, _⟩ := h.melt_count hX hXc hR hm
  -- as a part, the triangle has three walls
  have e1 : (S.res (S.tri y)).W = S.tri y := by
    ext z
    constructor
    · intro hz
      exact (mem_W.1 hz).1
    · intro hz
      refine mem_W.2 ⟨hz, fun hl => ?_⟩
      obtain ⟨_, h2, h3⟩ := (link_res hX.1).1 hl
      exact h.lk_not_mem_tri' hy hz h2 h3
  have e2 : S.exits (S.tri y) = (S.tri y).filter fun z => S.Link z := by
    ext z
    constructor
    · intro hz
      obtain ⟨h1, h2, _⟩ := mem_exits.1 hz
      exact Finset.mem_filter.2 ⟨h1, h2⟩
    · intro hz
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
      exact mem_exits.2 ⟨h1, h2, h.lk_not_mem_tri' hy h1 h2⟩
  have e3 : (S.tri y).card = 3 := hg.tri_card hy
  rw [e1, e2, e3] at hcount
  omega

/-! ## Every connected part is a complex -/

/-- `Piece.part` with a bound for the number of darts outside `Z`, for the induction -/
theorem part_aux (n : ℕ) : ∀ (T : Reg D V) (l : V → ℕ) (p : ℕ), T.Piece l p → T.TSet Z →
    (T.res Z).Conn → (T.A \ Z).card ≤ n →
    ∃ (c : ℕ → ℕ) (o' : ℕ), (T.res Z).Piece (c ∘ l) o' := by
  induction n with
  | zero =>
    intro T l p h hZ _ hn
    have h0 : (T.A \ Z).card = 0 := by omega
    have h1 : T.A \ Z = ∅ := Finset.card_eq_zero.1 h0
    have h2 : Z = T.A :=
      Finset.Subset.antisymm hZ.1 (Finset.sdiff_eq_empty_iff_subset.1 h1)
    refine ⟨id, p, ?_⟩
    rw [h2]
    exact h
  | succ n ih =>
    intro T l p h hZ hZc hn
    by_cases hZA : Z = T.A
    · refine ⟨id, p, ?_⟩
      rw [hZA]
      exact h
    · obtain ⟨u, hu, huc⟩ := exists_peel h.toGlued h.conn hZ hZc hZA
      obtain ⟨huA, huZ⟩ := Finset.mem_sdiff.1 hu
      have h1 := (h.peel huA huc).1
      have hsub : Z ⊆ T.A \ T.tri u := by
        intro z hz
        refine Finset.mem_sdiff.2 ⟨hZ.1 hz, fun hzt => huZ ?_⟩
        have h2 : u ∈ T.tri z := h.toGlued.mem_tri_symm huA hzt
        exact hZ.tri_sub hz h2
      have hcard : ((T.A \ T.tri u) \ Z).card ≤ n := by
        have h2 : (T.A \ T.tri u) \ Z ⊆ (T.A \ Z).erase u := by
          intro z hz
          obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hz
          obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 h3
          refine Finset.mem_erase.2 ⟨fun e => h6 ?_, Finset.mem_sdiff.2 ⟨h5, h4⟩⟩
          rw [e]
          exact mem_tri_self
        have h3 := Finset.card_le_card h2
        have h4 : ((T.A \ Z).erase u).card + 1 = (T.A \ Z).card := Finset.card_erase_add_one hu
        omega
      obtain ⟨c, o', hc⟩ := ih (T.res (T.A \ T.tri u)) _ _ h1 (hZ.res hsub) hZc hcard
      exact ⟨c ∘ melt ((T.res (T.tri u)).labels l) (l (T.org u)), o', hc⟩

/-- **Lemma 2.4**: every nonempty connected part of a complex is a complex; `c` says
into which curve of the part a curve of `S` goes -/
theorem Piece.part (h : S.Piece ln o) (hZ : S.TSet Z) (hZc : (S.res Z).Conn) :
    ∃ (c : ℕ → ℕ) (o' : ℕ), (S.res Z).Piece (c ∘ ln) o' :=
  part_aux (S.A \ Z).card S ln o h hZ hZc le_rfl

/-- the same without naming the curves -/
theorem OK.part (h : S.OK) (hZ : S.TSet Z) (hZc : (S.res Z).Conn) : (S.res Z).OK := by
  obtain ⟨l, p, hp⟩ := h
  obtain ⟨c, o', hc⟩ := hp.part hZ hZc
  exact ⟨c ∘ l, o', hc⟩

/-! ## Convex vertices on the outer curve -/

open Classical in
/-- the number of walls that start at `v` -/
def cop (S : Reg D V) (v : V) : ℕ := (S.W.filter fun z => S.org z = v).card

/-- the excess of a curve, vertex by vertex -/
theorem exc_names (S : Reg D V) (ln : V → ℕ) (i : ℕ) :
    S.exc ln i = ∑ v ∈ S.names ln i, (S.tot v - (S.cop v : ℝ)) := by
  classical
  have h1 : ∑ v ∈ S.names ln i,
      ∑ z ∈ S.A.filter (fun z => ln (S.org z) = i) with S.org z = v,
        (S.ang z - if S.Link z then (0 : ℝ) else 1) = S.exc ln i := by
    have hmap : ∀ z ∈ S.A.filter (fun z => ln (S.org z) = i), S.org z ∈ S.names ln i := by
      intro z hz
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hz
      exact mem_names.2 ⟨z, h2, h3, rfl⟩
    unfold exc
    exact Finset.sum_fiberwise_of_maps_to (g := S.org) hmap
      (fun z => S.ang z - if S.Link z then (0 : ℝ) else 1)
  rw [← h1]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvi : ln v = i := by
    obtain ⟨z, _, h2, h3⟩ := mem_names.1 hv
    rw [← h3]
    exact h2
  have h2 : ((S.A.filter fun z => ln (S.org z) = i).filter fun z => S.org z = v) =
      S.A.filter fun z => S.org z = v := by
    ext z
    constructor
    · intro hz
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h3).1, h4⟩
    · intro hz
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hz
      have h5 : ln (S.org z) = i := (congrArg ln h4).trans hvi
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h3, h5⟩, h4⟩
  have h3 : ((S.A.filter fun z => S.org z = v).filter fun z => ¬ S.Link z).card = S.cop v := by
    unfold cop
    refine congrArg Finset.card ?_
    ext z
    constructor
    · intro hz
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hz
      obtain ⟨h6, h7⟩ := Finset.mem_filter.1 h4
      exact Finset.mem_filter.2 ⟨mem_W.2 ⟨h6, h5⟩, h7⟩
    · intro hz
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hz
      have h6 : S.Wall z := mem_W.1 h4
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h6.1, h5⟩, h6.2⟩
  have h4 : ∑ z ∈ S.A with S.org z = v, S.ang z = S.tot v := (S.tot_eq v).symm
  have h5 : ∑ z ∈ S.A with S.org z = v, (if S.Link z then (0 : ℝ) else 1) = (S.cop v : ℝ) := by
    rw [← h3]
    exact sum_wall S (S.A.filter fun z => S.org z = v)
  rw [h2, Finset.sum_sub_distrib, h4, h5]

/-- the angle at a vertex is positive -/
theorem Piece.tot_pos (h : S.Piece ln o) (hx : x ∈ S.A) : 0 < S.tot (S.org x) := by
  classical
  rw [S.tot_eq (S.org x)]
  refine Finset.sum_pos (fun z hz => h.pos z (Finset.mem_filter.1 hz).1) ?_
  exact ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩

/-- the outer curve has turning at least 360 degrees, vertex by vertex -/
theorem Piece.outer_convex (h : S.Piece ln o) :
    2 ≤ ∑ v ∈ S.names ln o, ((S.cop v : ℝ) - S.tot v) := by
  have h1 : S.exc ln o ≤ -2 := h.outer_exc
  rw [exc_names] at h1
  have h2 : ∑ v ∈ S.names ln o, ((S.cop v : ℝ) - S.tot v) +
      ∑ v ∈ S.names ln o, (S.tot v - (S.cop v : ℝ)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun v _ => ?_
    ring
  linarith

/-- If `F` is a set of vertices of the outer curve that contains all convex ones, the angles at the
vertices in `F` have a sum of at most `180 (|F| - 2)` degrees. The hypothesis `h1` says that on the
outer curve at most one wall starts at each vertex; it holds if `S.Exact` -/
theorem Piece.convex_sum (h : S.Piece ln o)
    (h1 : ∀ x y, S.Wall x → S.Wall y → S.org x = S.org y → ln (S.org x) = o → x = y)
    {F : Finset V} (hF : F ⊆ S.names ln o)
    (hall : ∀ v ∈ S.names ln o, S.tot v < 1 → v ∈ F) :
    ∑ v ∈ F, S.tot v ≤ (F.card : ℝ) - 2 := by
  classical
  have hcop : ∀ v ∈ S.names ln o, (S.cop v : ℝ) ≤ 1 := by
    intro v hv
    have hvo : ln v = o := by
      obtain ⟨z, _, h2, h3⟩ := mem_names.1 hv
      rw [← h3]
      exact h2
    have h2 : S.cop v ≤ 1 := by
      unfold cop
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      exact h1 a b (mem_W.1 ha1) (mem_W.1 hb1) (ha2.trans hb2.symm)
        ((congrArg ln ha2).trans hvo)
    exact_mod_cast h2
  have h2 : 2 ≤ ∑ v ∈ S.names ln o, ((S.cop v : ℝ) - S.tot v) := h.outer_convex
  have h3 : ∑ v ∈ S.names ln o \ F, ((S.cop v : ℝ) - S.tot v) +
      ∑ v ∈ F, ((S.cop v : ℝ) - S.tot v) =
      ∑ v ∈ S.names ln o, ((S.cop v : ℝ) - S.tot v) := Finset.sum_sdiff hF
  have h4 : ∑ v ∈ S.names ln o \ F, ((S.cop v : ℝ) - S.tot v) ≤ 0 := by
    refine Finset.sum_nonpos fun v hv => ?_
    obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hv
    have h7 : 1 ≤ S.tot v := not_lt.1 fun h8 => h6 (hall v h5 h8)
    have h8 : (S.cop v : ℝ) ≤ 1 := hcop v h5
    linarith
  have h5 : ∑ v ∈ F, ((S.cop v : ℝ) - S.tot v) ≤ ∑ v ∈ F, ((1 : ℝ) - S.tot v) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have h6 : (S.cop v : ℝ) ≤ 1 := hcop v (hF hv)
    linarith
  have h6 : ∑ v ∈ F, ((1 : ℝ) - S.tot v) = (F.card : ℝ) - ∑ v ∈ F, S.tot v := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- **At least three vertices of the outer curve are convex** (Lemma 2.3(b)) -/
theorem Piece.convex3 (h : S.Piece ln o)
    (h1 : ∀ x y, S.Wall x → S.Wall y → S.org x = S.org y → ln (S.org x) = o → x = y) :
    ∃ a ∈ S.names ln o, ∃ b ∈ S.names ln o, ∃ c ∈ S.names ln o,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S.tot a < 1 ∧ S.tot b < 1 ∧ S.tot c < 1 := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset V, ∀ v, v ∈ F ↔ v ∈ S.names ln o ∧ S.tot v < 1 :=
    ⟨(S.names ln o).filter fun v => S.tot v < 1, fun v => Finset.mem_filter⟩
  have h2 : ∑ v ∈ F, S.tot v ≤ (F.card : ℝ) - 2 :=
    h.convex_sum h1 (fun v hv => ((hF v).1 hv).1) fun v hv hlt => (hF v).2 ⟨hv, hlt⟩
  have hpos : ∀ v ∈ F, 0 < S.tot v := by
    intro v hv
    obtain ⟨z, hz, _, hzv⟩ := mem_names.1 ((hF v).1 hv).1
    rw [← hzv]
    exact h.tot_pos hz
  have h3 : 0 ≤ ∑ v ∈ F, S.tot v := Finset.sum_nonneg fun v hv => (hpos v hv).le
  have h4 : (2 : ℝ) ≤ (F.card : ℝ) := by linarith
  have h5 : 2 ≤ F.card := by exact_mod_cast h4
  have hne : F.Nonempty := Finset.card_pos.1 (by omega)
  have h6 : 0 < ∑ v ∈ F, S.tot v := Finset.sum_pos hpos hne
  have h7 : (2 : ℝ) < (F.card : ℝ) := by linarith
  have h8 : 2 < F.card := by exact_mod_cast h7
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h8
  exact ⟨a, ((hF a).1 ha).1, b, ((hF b).1 hb).1, c, ((hF c).1 hc).1, hab, hac, hbc,
    ((hF a).1 ha).2, ((hF b).1 hb).2, ((hF c).1 hc).2⟩

/-- **If only three vertices of the outer curve are convex, their angles add up to at most 180
degrees** (Lemma 2.3(b)) -/
theorem Piece.convex3_sum (h : S.Piece ln o)
    (h1 : ∀ x y, S.Wall x → S.Wall y → S.org x = S.org y → ln (S.org x) = o → x = y)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ S.names ln o)
    (hb : b ∈ S.names ln o) (hc : c ∈ S.names ln o)
    (hall : ∀ v ∈ S.names ln o, S.tot v < 1 → v = a ∨ v = b ∨ v = c) :
    S.tot a + S.tot b + S.tot c ≤ 1 := by
  classical
  have hm : ∀ v, v ∈ ({a, b, c} : Finset V) ↔ v = a ∨ v = b ∨ v = c := by
    intro v
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  have hF : ({a, b, c} : Finset V) ⊆ S.names ln o := by
    intro v hv
    rcases (hm v).1 hv with e | e | e
    · rw [e]
      exact ha
    · rw [e]
      exact hb
    · rw [e]
      exact hc
  have h2 : ∑ v ∈ ({a, b, c} : Finset V), S.tot v ≤ ((({a, b, c} : Finset V).card : ℕ) : ℝ) - 2 :=
    h.convex_sum h1 hF fun v hv hlt => (hm v).2 (hall v hv hlt)
  have hna : a ∉ ({b, c} : Finset V) := by
    intro h3
    rcases Finset.mem_insert.1 h3 with e | h4
    · exact hab e
    · exact hac (Finset.mem_singleton.1 h4)
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    have e1 : ({a, b, c} : Finset V).card = ({b, c} : Finset V).card + 1 :=
      Finset.card_insert_of_notMem hna
    have e2 : ({b, c} : Finset V).card = 2 := Finset.card_pair hbc
    omega
  have h4 : ∑ v ∈ ({a, b, c} : Finset V), S.tot v = S.tot a + (S.tot b + S.tot c) := by
    rw [Finset.sum_insert hna, Finset.sum_pair hbc]
  have h5 : ((({a, b, c} : Finset V).card : ℕ) : ℝ) = 3 := by exact_mod_cast h3
  rw [h5, h4] at h2
  linarith

end Reg
end VertexGuards
