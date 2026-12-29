/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors, Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors, Álvaro Begué
-/

/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for the standalone crossing inequalities project.

The ordering and gap arguments adapt Álvaro Begué's Schoenflies/Realization.lean.
The edge orientation and preimage proofs adapt Caius Folkerts's graphical_zonotopes.
-/
module

public import LeanPool.CrossingInequalities.Planarization
public import LeanPool.CrossingInequalities.Preliminaries.KPlanarDrawing
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Order.Interval.Set.Monotone
import LeanPool.CrossingInequalities.PlanarizationArcs
import LeanPool.CrossingInequalities.Preliminaries.Arc

/-!
# Cutting a simple topological drawing at its intersections

We choose one parametrization of each edge and order the parameters of its interior
intersections. An extra point in each gap keeps the subdivision graph simple even when
two edges meet repeatedly. Even indices mark the actual cuts and odd indices mark the
extra points. The resulting dart rotation remembers the original edge through every cut,
without any transversality assumption.

`SimpleGraph.IsSimpleDrawing.exists_planarization` records this information in
`PaperLib.SimpleGraph.Planarization.Realizes`. The rotation can come from any plane embedding of
the subdivision. In particular it need not preserve a prescribed cyclic order at contacts.

## References

* E. Ackerman, *On topological graphs with at most four crossings per edge*, §2,
  for the plane map induced by a drawing.
* C. Folkerts, *Indecomposable generalized permutahedra*, Lean development
  `graphical_zonotopes`, especially `HasPlaneStraightLineDrawing.hasPlaneDrawing` and
  `PathDrawing`'s `plane_vertex_not_on_edge`, `plane_ordered_edges_meet` and
  `path_plane_drawing`. The supplementary proof of `PlaneDrawing.exists_subdivision`
  shares the cut ordering and the proofs about oriented pieces and their interiors.
* Á. Begué, `Schoenflies/Realization.lean`, in particular `Schoenflies.par`,
  `Schoenflies.parNext`, `Schoenflies.notMem_of_mem_gap` and `Schoenflies.gap_disjoint`.
-/

public section

open Equiv Function Set TauCeti SimpleGraph
open scoped unitInterval

namespace PaperLib.SimpleGraph.Planarization

/-- The incidence and counting data inherited by a planarization of the given drawing. -/
structure Realizes {V D : Type*} (P : Planarization V D) (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop where
  euler : P.HasEulerBound G.support.ncard
  card_crossing : Nat.card {d // P.Crossing d} = 4 * G.crossingCount ν γ
  depth_le : ∀ d, P.depth d ≤ G.edgeCrossingCount ν γ (P.edge d)
  adj : ∀ d, G.Adj (P.tail d) (P.tail (P.rev d))
  exists_original : ∀ u v, G.Adj u v → ∃ d, P.Original d ∧ P.tail d = u ∧ P.tail (P.rev d) = v
  sameCycle : ∀ a b, P.Original a → P.Original b → P.tail a = P.tail b → P.rot.SameCycle a b
  crosses_iff : ∀ e f, P.Crosses e f ↔ G.EdgePairCrosses ν γ s(e, f)

/-- Every represented edge has two original darts. The same count applies to any
subfamily of the edges, including each marked triple. -/
theorem card_original_on {V D : Type*} [Finite V] (P : Planarization V D) {H : SimpleGraph V}
    (hsrc : ∀ a b, H.Adj a b → ∃ d, P.Original d ∧ P.tail d = a ∧ P.tail (P.rev d) = b)
    {s : Set (Sym2 V)} (hs : s ⊆ H.edgeSet) :
    Nat.card {d // P.edge d ∈ s ∧ P.Original d} = 2 * s.ncard := by
  classical
  let _ := Fintype.ofFinite V
  let G := fromEdgeSet s
  have he : G.edgeSet = s := (edgeSet_eq_iff _ _).mpr
    ⟨rfl, Set.disjoint_left.mpr fun _ h ↦ H.not_isDiag_of_mem_edgeSet (hs h)⟩
  let f (d : {d // P.edge d ∈ s ∧ P.Original d}) : G.Dart :=
    ⟨(P.tail d, P.tail (P.rev d)), d.property.1, P.tail_ne d⟩
  have hf : Bijective f := by
    refine ⟨fun d e hx ↦ Subtype.ext (P.simple d e d.property.2 e.property.2
      (congrArg (·.fst) hx) (congrArg (·.snd) hx)), fun a ↦ ?_⟩
    obtain ⟨d, hd, hx, hy⟩ := hsrc a.fst a.snd (hs a.adj.1)
    refine ⟨⟨d, ?_, hd⟩, Dart.ext _ _ (Prod.ext hx hy)⟩
    rw [edge, hx, hy]
    exact a.adj.1
  have hc (X : SimpleGraph V) : Nat.card X.Dart = 2 * X.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, X.dart_card_eq_twice_card_edges, ← X.coe_edgeFinset,
      Set.ncard_coe_finset]
  rw [Nat.card_congr (Equiv.ofBijective f hf), hc, he]

namespace Realizes

variable {V D : Type*} {P : Planarization V D} {G : SimpleGraph V} {ν : V → ℂ}
  {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}

/-- The original darts are in bijection with the darts of the drawn graph. -/
theorem card_original [Finite V] (h : P.Realizes G ν γ) :
    Nat.card {d // P.Original d} = 2 * G.edgeSet.ncard := by
  rw [← P.card_original_on h.exists_original (Set.Subset.refl _)]
  exact Nat.card_congr (subtypeEquivRight fun d ↦ (and_iff_right (h.adj d)).symm)

/-- A second neighbour rules out a fixed point of the rotation. -/
theorem rot_ne_of_adj (h : P.Realizes G ν γ) {d : D} (ho : P.Original d) {w : V}
    (hw : G.Adj (P.tail d) w) (hne : w ≠ P.tail (P.rev d)) : P.rot d ≠ d := by
  obtain ⟨e, he, hx, hy⟩ := h.exists_original (P.tail d) w hw
  intro hd
  have hde := (h.sameCycle d e ho he hx.symm).eq_of_left hd
  exact hne (hy.symm.trans (congrArg (P.tail ∘ P.rev) hde.symm))

end Realizes

noncomputable section

/-! ### Ordering a finite set of cuts -/

private lemma exists_parameters {S : Set I} (hs : S.Finite) (hi : S ⊆ Ioo 0 1) :
    ∃ p : ℕ → I, p 0 = 0 ∧ p (S.ncard + 1) = 1 ∧ StrictMonoOn p (Iic (S.ncard + 1)) ∧
      ∀ t, t ∈ S ↔ ∃ i, 0 < i ∧ i < S.ncard + 1 ∧ p i = t := by
  classical
  let T := insert (0 : I) hs.toFinset
  have ht : T.card = S.ncard + 1 := by
    have h0 : (0 : I) ∉ hs.toFinset := fun h ↦
      (lt_irrefl (0 : I)) (hi (hs.mem_toFinset.mp h)).1
    rw [Set.ncard_eq_toFinset_card S hs, Finset.card_insert_of_notMem h0]
  let p : ℕ → I := fun i ↦ if h : i < S.ncard + 1 then T.orderEmbOfFin ht ⟨i, h⟩ else 1
  have mem (i : ℕ) (h : i < S.ncard + 1) : p i = 0 ∨ p i ∈ S := by
    have := T.orderEmbOfFin_mem ht ⟨i, h⟩
    simpa only [p, dite_eq_left h, T, Finset.mem_insert, hs.mem_toFinset] using this
  have mono : StrictMonoOn p (Iic (S.ncard + 1)) := by
    intro i hi' j hj hij
    have hlt : i < S.ncard + 1 := hij.trans_le hj
    by_cases hj' : j < S.ncard + 1
    · simp only [p, dite_eq_left hlt, dite_eq_left hj']
      exact (T.orderEmbOfFin ht).strictMono (Fin.mk_lt_mk.mpr hij)
    · rw [show p j = 1 by simp only [p, dite_eq_right hj']]
      rcases mem i hlt with hz | h
      · rw [hz]
        exact zero_lt_one
      · exact (hi h).2
  have hit {t : I} (h : t ∈ T) : ∃ i, i < S.ncard + 1 ∧ p i = t := by
    obtain ⟨⟨i, hi'⟩, rfl⟩ := (show t ∈ range (T.orderEmbOfFin ht) by
      rw [Finset.range_orderEmbOfFin]
      exact h)
    exact ⟨i, hi', dite_eq_left hi'⟩
  have hz : p 0 = 0 := by
    obtain ⟨i, hi', he⟩ := hit (Finset.mem_insert_self (0 : I) hs.toFinset)
    exact le_antisymm ((mono.monotoneOn (Nat.zero_le _) hi'.le (Nat.zero_le _)).trans he.le)
      (unitInterval.nonneg _)
  refine ⟨p, hz, by simp [p], mono, fun t ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · obtain ⟨i, hi', he⟩ := hit (Finset.mem_insert_of_mem (hs.mem_toFinset.mpr h))
    exact ⟨i, Nat.pos_of_ne_zero fun eq ↦ (hi h).1.ne (hz.symm.trans (eq ▸ he)), hi', he⟩
  · rintro ⟨i, hpos, hi', rfl⟩
    exact (mem i hi').resolve_left (hz ▸ (mono (Nat.zero_le _) hi'.le hpos).ne')

private lemma exists_marked_parameters {S : Set I} (hs : S.Finite) (hi : S ⊆ Ioo 0 1) :
    ∃ p : ℕ → I, p 0 = 0 ∧ p (2 * (S.ncard + 1)) = 1 ∧
      StrictMonoOn p (Iic (2 * (S.ncard + 1))) ∧
      ∀ t, t ∈ S ↔ ∃ i, 0 < i ∧ i < 2 * (S.ncard + 1) ∧ i % 2 = 0 ∧ p i = t := by
  obtain ⟨f, hf, hl, hm, hit⟩ := exists_parameters hs hi
  have gaps : ∀ i : ℕ, ∃ t : I, i < S.ncard + 1 → f i < t ∧ t < f (i + 1) := by
    intro i
    by_cases h : i < S.ncard + 1
    · obtain ⟨t, ht⟩ := exists_between (hm h.le h (Nat.lt_succ_self i))
      exact ⟨t, fun _ ↦ ht⟩
    exact ⟨0, fun h' ↦ (h h').elim⟩
  choose g hg using gaps
  let p (i : ℕ) := if i % 2 = 0 then f (i / 2) else g (i / 2)
  have he (i : ℕ) : p (2 * i) = f i := by simp [p]
  refine ⟨p, hf, (he _).trans hl, ?_, ?_⟩
  · apply strictMonoOn_Iic_of_lt_succ
    intro i h
    change p i < p (i + 1)
    have ht := hg (i / 2) (by omega)
    dsimp only [p]
    split_ifs
    · omega
    · simpa only [show (i + 1) / 2 = i / 2 by omega] using ht.1
    · simpa only [show (i + 1) / 2 = i / 2 + 1 by omega] using ht.2
    · omega
  · intro t
    rw [hit]
    constructor
    · rintro ⟨i, h0, hi', rfl⟩
      exact ⟨2 * i, by omega, by omega, by omega, he i⟩
    · rintro ⟨i, h0, hi', hi2, rfl⟩
      exact ⟨i / 2, by omega, by omega, (ite_eq_left hi2).symm⟩

private lemma notMem_gap {n : ℕ} {p : ℕ → I} (hm : StrictMonoOn p (Iic n))
    {i j : ℕ} (hi : i < n) (hj : j ≤ n) : p j ∉ Ioo (p i) (p (i + 1)) := by
  intro h
  have hij := (hm.lt_iff_lt hi.le hj).mp h.1
  exact h.2.not_ge (hm.monotoneOn hi hj hij)

private lemma gap_disjoint {n : ℕ} {p : ℕ → I} (hm : StrictMonoOn p (Iic n))
    {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    Disjoint (Ioo (p i) (p (i + 1))) (Ioo (p j) (p (j + 1))) := by
  rw [Set.disjoint_left]
  intro t ht ht'
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ht'.1.not_ge (ht.2.le.trans (hm.monotoneOn hi hj.le hij))
  · exact ht.1.not_ge (ht'.2.le.trans (hm.monotoneOn hj hi.le hji))

/-! ### One parametrization per unordered edge -/

variable {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
  {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}

private lemma out_adj (e : G.edgeSet) : G.Adj e.val.out.1 e.val.out.2 := by
  rw [← G.mem_edgeSet, Sym2.mk_fst_out_snd_out]
  exact e.property

private def arc (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : G.edgeSet) :
    _root_.Path (ν e.val.out.1) (ν e.val.out.2) :=
  γ (out_adj e)

private def interiorArc (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (e : G.edgeSet) : Set ℂ := arc γ e '' Ioo (0 : I) 1

private def cuts (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (e : G.edgeSet) : Set I :=
  {t | t ∈ Ioo (0 : I) 1 ∧ ∃ f : G.edgeSet, f ≠ e ∧ arc γ e t ∈ interiorArc γ f}

private lemma out_ne {e f : G.edgeSet} (h : e ≠ f) :
    s(e.val.out.1, e.val.out.2) ≠ s(f.val.out.1, f.val.out.2) := by
  rw [Sym2.mk_fst_out_snd_out, Sym2.mk_fst_out_snd_out]
  exact fun eq ↦ h (Subtype.ext eq)

variable (h : G.IsSimpleDrawing ν γ)
include h

private lemma interiorArc_eq (e : G.edgeSet) {u v : V} (huv : G.Adj u v)
    (he : e.val = s(u, v)) : interiorArc γ e = γ huv '' Ioo (0 : I) 1 :=
  h.isGoodDrawing.image_Ioo_eq_of_mk_eq (out_adj e) huv ((Sym2.mk_fst_out_snd_out _).trans he)

private lemma cuts_finite [Finite V] (e : G.edgeSet) : (cuts γ e).Finite := by
  refine ((h.finite_edgeCrossingIncidences e).image Prod.snd).preimage
    (h.isGoodDrawing.injective_arc (out_adj e)).injOn |>.subset ?_
  rintro t ⟨ht, f, hne, htf⟩
  refine ⟨(s(e.val, f.val), arc γ e t), ⟨⟨_, _, _, _, out_adj e, out_adj f, ?_,
    out_ne (Ne.symm hne), ⟨t, ht, rfl⟩, htf⟩, Sym2.mem_mk_left _ _⟩, rfl⟩
  rw [Sym2.mk_fst_out_snd_out, Sym2.mk_fst_out_snd_out]

private lemma edge_unique {e f g : G.edgeSet} {z : ℂ} (he : z ∈ interiorArc γ e)
    (hf : z ∈ interiorArc γ f) (hg : z ∈ interiorArc γ g) (hef : e ≠ f) (heg : e ≠ g) :
    f = g := by
  by_contra hfg
  have hnot := h.2.2 (out_adj e) (out_adj f) (out_adj g) (out_ne hef) (out_ne heg)
    (out_ne hfg)
  exact (Set.notMem_empty z) (hnot ▸ show z ∈ (interiorArc γ e ∩ interiorArc γ f) ∩
    interiorArc γ g from ⟨⟨he, hf⟩, hg⟩)

/-- The parameter on a given edge determines the whole incidence. This is where the
exclusion of triple intersections is used. -/
private lemma cuts_ncard (e : G.edgeSet) : (cuts γ e).ncard = G.edgeCrossingCount ν γ e := by
  let other (t : I) (ht : t ∈ cuts γ e) := ht.2.choose
  have spec (t : I) (ht : t ∈ cuts γ e) :
      other t ht ≠ e ∧ arc γ e t ∈ interiorArc γ (other t ht) := ht.2.choose_spec
  rw [edgeCrossingCount_def]
  refine Set.ncard_congr (fun t ht ↦ (s(e.val, (other t ht).val), arc γ e t)) ?_ ?_ ?_
  · intro t ht
    let f := other t ht
    refine ⟨⟨_, _, _, _, out_adj e, out_adj f, ?_, out_ne (spec t ht).1.symm,
      ⟨t, ht.1, rfl⟩, (spec t ht).2⟩, Sym2.mem_mk_left _ _⟩
    rw [Sym2.mk_fst_out_snd_out, Sym2.mk_fst_out_snd_out]
  · intro a b _ _ he
    exact h.isGoodDrawing.injective_arc (out_adj e) (congrArg Prod.snd he)
  · have hit (z : ℂ) (f : G.edgeSet) (hef : e ≠ f)
        (he : z ∈ interiorArc γ e) (hf : z ∈ interiorArc γ f) :
        ∃ t, ∃ ht : t ∈ cuts γ e,
          (s(e.val, (other t ht).val), arc γ e t) = (s(e.val, f.val), z) := by
      obtain ⟨t, ht, rfl⟩ := he
      have ht' : t ∈ cuts γ e := ⟨ht, f, hef.symm, hf⟩
      have ho := edge_unique h (e := e) ⟨t, ht, rfl⟩ (spec t ht').2 hf
        (spec t ht').1.symm hef
      exact ⟨t, ht', by rw [ho]⟩
    rintro ⟨p, z⟩ ⟨⟨u, v, x, y, hu, hx, hp, hne, hzu, hzx⟩, he⟩
    change p = _ at hp
    subst p
    let a : G.edgeSet := ⟨s(u, v), hu⟩
    let b : G.edgeSet := ⟨s(x, y), hx⟩
    have ha : z ∈ interiorArc γ a := by rwa [interiorArc_eq h a hu rfl]
    have hb : z ∈ interiorArc γ b := by rwa [interiorArc_eq h b hx rfl]
    have hab : a ≠ b := fun eq ↦ hne (congrArg Subtype.val eq)
    rcases Sym2.mem_iff.mp he with eu | ex
    · obtain rfl : e = a := Subtype.ext eu
      exact hit z b hab ha hb
    · obtain rfl : e = b := Subtype.ext ex
      rw [show s(s(u, v), s(x, y)) = s(s(x, y), s(u, v)) from Sym2.eq_swap]
      exact hit z a hab.symm hb ha

omit h in
private abbrev width (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (e : G.edgeSet) : ℕ := 2 * (G.edgeCrossingCount ν γ e + 1)

private structure CutData (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) where
  drawing : G.IsSimpleDrawing ν γ
  time : G.edgeSet → ℕ → I
  zero : ∀ e, time e 0 = 0
  last : ∀ e, time e (width γ e) = 1
  mono : ∀ e, StrictMonoOn (time e) (Iic (width γ e))
  hit : ∀ e t, t ∈ cuts γ e ↔ ∃ i, 0 < i ∧ i < width γ e ∧ i % 2 = 0 ∧ time e i = t

private lemma exists_cutData [Finite V] : Nonempty (CutData γ) := by
  have params (e : G.edgeSet) := exists_marked_parameters (cuts_finite h e) (fun _ ht ↦ ht.1)
  simp_rw [cuts_ncard h] at params
  choose p hp hq hm ht using params
  exact ⟨⟨h, p, hp, hq, hm, ht⟩⟩

omit h

/-! ### Oriented segments

The rank starts at zero at the original endpoint behind the dart. Reversing the
orientation of the edge reads the list of times in the opposite order. -/

private structure Piece (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) where
  edge : G.edgeSet
  dir : Bool
  rank : ℕ
  bound : rank < width γ edge

namespace Piece

private lemma eq_of_fields {a b : Piece γ} (he : a.edge = b.edge) (hd : a.dir = b.dir)
    (hi : a.rank = b.rank) : a = b := by
  cases a
  cases b
  congr

private instance [Finite V] : Finite (Piece γ) :=
  Finite.of_injective
    (fun d : Piece γ ↦ (⟨d.edge, d.dir, ⟨d.rank, d.bound⟩⟩ :
      Σ e : G.edgeSet, Bool × Fin (width γ e))) (by
        rintro ⟨e, b, i, hi⟩ ⟨f, c, j, hj⟩ h
        cases h
        rfl)

private def reverse (d : Piece γ) : Piece γ :=
  ⟨d.edge, !d.dir, width γ d.edge - 1 - d.rank, by have := d.bound; omega⟩

private lemma reverse_involutive : Involutive (reverse (γ := γ)) := by
  intro d
  exact eq_of_fields rfl (Bool.not_not _) (Nat.sub_sub_self (Nat.le_sub_one_of_lt d.bound))

private abbrev revSeg : Perm (Piece γ) := Involutive.toPerm reverse reverse_involutive

private lemma revSeg_apply (d : Piece γ) : revSeg d = reverse d := rfl

private lemma revSeg_revSeg (d : Piece γ) : revSeg (revSeg d) = d := reverse_involutive d

private def opposite (d : Piece γ) : Piece γ :=
  if h : d.rank = 0 then d else
    ⟨d.edge, !d.dir, width γ d.edge - d.rank, by have := d.bound; omega⟩

private lemma opposite_involutive : Involutive (opposite (γ := γ)) := by
  intro d
  by_cases h : d.rank = 0
  · simp [opposite, h]
  have h' : width γ d.edge - d.rank ≠ 0 := Nat.sub_ne_zero_of_lt d.bound
  simp only [opposite, dite_eq_right h, dite_eq_right h']
  exact eq_of_fields rfl (Bool.not_not _) (Nat.sub_sub_self d.bound.le)

private abbrev pass : Perm (Piece γ) := Involutive.toPerm opposite opposite_involutive

private lemma pass_apply (d : Piece γ) : pass d = opposite d := rfl

private lemma fixed_iff (d : Piece γ) : pass d = d ↔ d.rank = 0 := by
  rw [pass_apply, opposite]
  split_ifs with h
  · exact iff_of_true rfl h
  exact iff_of_false (fun he ↦ (Bool.not_eq_self d.dir).mp (congrArg Piece.dir he)) h

private lemma rank_step (d : Piece γ) (h : pass d ≠ d) :
    (revSeg (pass d)).rank + 1 = d.rank := by
  have hn := mt (fixed_iff d).mpr h
  have := d.bound
  simp only [revSeg_apply, pass_apply, reverse, opposite, dite_eq_right hn]
  omega

private def endpt (d : Piece γ) : V := if d.dir then d.edge.val.out.2 else d.edge.val.out.1

private lemma tail_pair (d : Piece γ) : s(d.endpt, (revSeg d).endpt) = d.edge.val := by
  cases he : d.dir <;> simp only [revSeg_apply, endpt, reverse, he, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_true, ite_false]
  · exact Sym2.mk_fst_out_snd_out _
  · exact Sym2.eq_swap.trans (Sym2.mk_fst_out_snd_out _)

private lemma tail_adj (d : Piece γ) : G.Adj d.endpt (revSeg d).endpt := by
  rw [← G.mem_edgeSet, tail_pair]
  exact d.edge.property

private lemma tail_strand (d : Piece γ) (h : pass d ≠ d) :
    (pass d).endpt = (revSeg d).endpt := by
  rw [pass_apply, opposite, dite_eq_right (mt (fixed_iff d).mpr h)]
  rfl

private lemma dir_eq_of_tail_eq {a b : Piece γ} (he : a.edge = b.edge)
    (ht : a.endpt = b.endpt) : a.dir = b.dir := by
  by_contra hne
  apply a.tail_adj.ne
  rw [ht]
  simp only [revSeg_apply, endpt, reverse, Bool.not_eq_iff.mpr hne, he]

private def idx (d : Piece γ) : ℕ := if d.dir then width γ d.edge - d.rank else d.rank

private lemma idx_le (d : Piece γ) : d.idx ≤ width γ d.edge := by
  have := d.bound
  unfold idx
  split <;> omega

private lemma idx_inner (d : Piece γ) (h : d.rank ≠ 0) :
    0 < d.idx ∧ d.idx < width γ d.edge := by
  have := d.bound
  unfold idx
  split <;> omega

private lemma idx_even_iff (d : Piece γ) : d.idx % 2 = 0 ↔ d.rank % 2 = 0 := by
  have := d.bound
  unfold idx width at *
  split <;> omega

private lemma edge_strand (d : Piece γ) : (pass d).edge = d.edge := by
  rw [pass_apply, opposite]
  split <;> rfl

private lemma idx_strand (d : Piece γ) : (pass d).idx = d.idx := by
  have := d.bound
  rw [pass_apply, opposite]
  split_ifs
  · rfl
  cases hd : d.dir <;> simp only [idx, hd, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, Nat.sub_sub_self d.bound.le]

private lemma idx_step (d : Piece γ) :
    (d.dir = false ∧ (revSeg d).idx = d.idx + 1) ∨ (d.dir = true ∧ d.idx = (revSeg d).idx + 1) := by
  rw [revSeg_apply]
  have := d.bound
  cases hd : d.dir <;> simp only [idx, reverse, hd, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false, true_and, false_and, or_false] <;> omega

private lemma eq_of_idx_dir {a b : Piece γ} (he : a.edge = b.edge) (hi : a.idx = b.idx)
    (hd : a.dir = b.dir) : a = b := by
  apply eq_of_fields he hd
  have ha := a.bound
  have hb := b.bound
  rw [he] at ha
  simp only [idx, he, hd] at hi
  split_ifs at hi <;> omega

private def lo (d : Piece γ) : ℕ := min d.idx (revSeg d).idx

private lemma lo_lt (d : Piece γ) : d.lo < width γ d.edge := by
  have ha := d.idx_le
  have hb : (revSeg d).idx ≤ width γ d.edge := (revSeg d).idx_le
  unfold lo
  rcases d.idx_step with h | h <;> omega

private lemma eq_of_idx_pair {a b : Piece γ} (he : a.edge = b.edge) (hi : a.idx = b.idx)
    (hj : (revSeg a).idx = (revSeg b).idx) : a = b := by
  have dir_iff (d : Piece γ) : d.dir = true ↔ (revSeg d).idx < d.idx := by
    rcases d.idx_step with ⟨hd, h⟩ | ⟨hd, h⟩ <;> rw [hd, h] <;> simp
  refine eq_of_idx_dir he hi ?_
  rw [Bool.eq_iff_iff, dir_iff, dir_iff, hi, hj]

end Piece

namespace CutData

open Piece

private def point (C : CutData γ) (d : Piece γ) : ℂ := arc γ d.edge (C.time d.edge d.idx)

private lemma point_idx (C : CutData γ) {a b : Piece γ} (he : a.edge = b.edge) :
    C.point a = C.point b ↔ a.idx = b.idx := by
  have ha := a.idx_le
  rw [he] at ha
  have hinj : Injective (arc γ b.edge) := C.drawing.isGoodDrawing.injective_arc (out_adj _)
  rw [point, point, he, hinj.eq_iff]
  exact ⟨fun h ↦ (C.mono b.edge).injOn ha b.idx_le h, congrArg _⟩

private lemma point_strand (C : CutData γ) (d : Piece γ) : C.point (pass d) = C.point d :=
  (C.point_idx d.edge_strand).mpr d.idx_strand

private lemma point_ne_rev (C : CutData γ) (d : Piece γ) : C.point d ≠ C.point (revSeg d) := by
  rw [Ne, C.point_idx (show d.edge = (revSeg d).edge from rfl)]
  rcases d.idx_step with h | h <;> omega

private lemma point_original (C : CutData γ) {d : Piece γ} (hd : d.rank = 0) :
    C.point d = ν d.endpt := by
  cases h : d.dir <;> simp [point, endpt, idx, hd, h, C.zero, C.last, arc]

private lemma time_interior (C : CutData γ) {d : Piece γ} (hd : d.rank ≠ 0) :
    C.time d.edge d.idx ∈ Ioo (0 : I) 1 := by
  obtain ⟨h0, hn⟩ := d.idx_inner hd
  rw [mem_Ioo, ← C.zero d.edge, ← C.last d.edge]
  exact ⟨C.mono _ (Nat.zero_le _) hn.le h0, C.mono _ hn.le (mem_Iic.mpr le_rfl) hn⟩

private lemma point_interior (C : CutData γ) {d : Piece γ} (hd : d.rank ≠ 0) :
    C.point d ∈ interiorArc γ d.edge := ⟨_, C.time_interior hd, rfl⟩

private lemma point_mem_range (C : CutData γ) (d : Piece γ) : C.point d ∈ range ν ↔ d.rank = 0 := by
  refine ⟨?_, fun hd ↦ ⟨_, (C.point_original hd).symm⟩⟩
  rintro ⟨v, hv⟩
  by_contra hn
  exact C.drawing.isGoodDrawing.vertex_notMem_image_Ioo (out_adj d.edge) v
    (hv.symm ▸ C.point_interior hn)

private lemma rank_zero_iff (C : CutData γ) {a b : Piece γ} (he : C.point a = C.point b) :
    a.rank = 0 ↔ b.rank = 0 := by
  rw [← C.point_mem_range, ← C.point_mem_range, he]

private lemma point_same (C : CutData γ) {a b : Piece γ} (ha : a.rank ≠ 0) (he : a.edge = b.edge)
    (hp : C.point a = C.point b) : b = a ∨ b = pass a := by
  by_cases hd : a.dir = b.dir
  · exact Or.inl (eq_of_idx_dir he ((C.point_idx he).mp hp) hd).symm
  have hs : (pass a).dir = b.dir := by
    rw [pass_apply, opposite, dite_eq_right ha]
    exact Bool.not_eq_iff.mpr hd
  exact Or.inr (eq_of_idx_dir (a.edge_strand.trans he)
    (a.idx_strand.trans ((C.point_idx he).mp hp)) hs).symm

private lemma point_meet (C : CutData γ) {a b : Piece γ} (ha : a.rank ≠ 0) (he : a.edge ≠ b.edge)
    (hp : C.point a = C.point b) : G.EdgePairCrosses ν γ s(a.edge.val, b.edge.val) := by
  have hb := (C.rank_zero_iff hp).not.mp ha
  refine ⟨_, _, _, _, out_adj a.edge, out_adj b.edge, ?_, out_ne he, C.point a,
    C.point_interior ha, hp.symm ▸ C.point_interior hb⟩
  rw [Sym2.mk_fst_out_snd_out, Sym2.mk_fst_out_snd_out]

private lemma tail_ne_of_point_eq (C : CutData γ) {a b : Piece γ} (ha : a.rank ≠ 0) (hab : a ≠ b)
    (hp : C.point a = C.point b) : a.endpt ≠ b.endpt := by
  by_cases he : a.edge = b.edge
  · exact fun ht ↦ hab (eq_of_idx_dir he ((C.point_idx he).mp hp) (dir_eq_of_tail_eq he ht))
  intro ht
  apply C.drawing.isGoodDrawing.disjoint_of_edgePairCrosses (C.point_meet ha he hp) a.endpt
  rw [← a.tail_pair, ← b.tail_pair, ht]
  exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

private lemma point_even (C : CutData γ) {a b : Piece γ} (he : a.edge ≠ b.edge)
    (hp : C.point a = C.point b) : a.rank % 2 = 0 := by
  by_cases ha : a.rank = 0
  · simp [ha]
  have hb := (C.rank_zero_iff hp).not.mp ha
  have hcut : C.time a.edge a.idx ∈ cuts γ a.edge :=
    ⟨C.time_interior ha, b.edge, he.symm, show C.point a ∈ _ from hp.symm ▸ C.point_interior hb⟩
  obtain ⟨i, -, hi, hi2, ht⟩ := (C.hit _ _).mp hcut
  have eq := (C.mono a.edge).injOn hi.le a.idx_le ht
  exact a.idx_even_iff.mp (eq ▸ hi2)

/-- At least one end of each segment has odd index, so belongs to just one original edge.
The two endpoint indices on that edge then determine the dart. -/
private lemma point_pair_injective (C : CutData γ) (a b : Piece γ) (hp : C.point a = C.point b)
    (hq : C.point (revSeg a) = C.point (revSeg b)) : a = b := by
  have he : a.edge = b.edge := by
    by_contra hne
    have he := a.idx_even_iff.mpr (C.point_even hne hp)
    have he' := (revSeg a).idx_even_iff.mpr (C.point_even (b := revSeg b) hne hq)
    rcases a.idx_step with h | h <;> omega
  exact eq_of_idx_pair he ((C.point_idx he).mp hp)
    ((C.point_idx (a := revSeg a) (b := revSeg b) he).mp hq)

/-! ### The planar subdivision -/

private def vertices (C : CutData γ) : Set ℂ := ν '' G.support ∪ range C.point

private instance [Finite V] (C : CutData γ) : Finite C.vertices :=
  (((Set.toFinite G.support).image ν).union (finite_range C.point)).to_subtype

private def pieceArc (C : CutData γ) (d : Piece γ) :
    _root_.Path (C.point d) (C.point (revSeg d)) :=
  (arc γ d.edge).subpath (C.time d.edge d.idx) (C.time d.edge (revSeg d).idx)

private lemma injective_pieceArc (C : CutData γ) (d : Piece γ) : Injective (C.pieceArc d) := by
  apply (_root_.Path.injective_subpath_iff (C.drawing.isGoodDrawing.injective_arc (out_adj _))
    (C.time d.edge d.idx) (C.time d.edge (revSeg d).idx)).mpr
  exact fun eq ↦ C.point_ne_rev d (congrArg (arc γ d.edge) eq)

private lemma pieceArc_rev (C : CutData γ) (d : Piece γ) :
    range (C.pieceArc (revSeg d)) = range (C.pieceArc d) := by
  change range ((arc γ d.edge).subpath (C.time d.edge (revSeg d).idx)
    (C.time d.edge (revSeg (revSeg d)).idx)) =
      range ((arc γ d.edge).subpath (C.time d.edge d.idx) (C.time d.edge (revSeg d).idx))
  rw [_root_.Path.range_subpath, _root_.Path.range_subpath,
    revSeg_revSeg, uIcc_comm]

/-- Both orientations of a piece lift to the same open parameter gap. Changing the
edge label by `he` lets two lifts use the very same parametrization. -/
private lemma pieceArc_lift (C : CutData γ) {d : Piece γ} {e : G.edgeSet} (he : d.edge = e) :
    SurjOn (arc γ e) (Ioo (C.time e d.lo) (C.time e (d.lo + 1)))
      (C.pieceArc d '' Ioo (0 : I) 1) := by
  subst e
  have hi : Injective (arc γ d.edge) := C.drawing.isGoodDrawing.injective_arc (out_adj _)
  intro z hz
  have ht := C.mono d.edge d.lo_lt.le d.lo_lt (Nat.lt_succ_self _)
  change z ∈ arc γ d.edge '' Ioo (C.time d.edge d.lo) (C.time d.edge (d.lo + 1))
  rw [← Icc_sdiff_both, image_sdiff hi, image_pair]
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (C.injective_pieceArc d)] at hz
  change z ∈ range ((arc γ d.edge).subpath (C.time d.edge d.idx)
    (C.time d.edge (revSeg d).idx)) \
    {arc γ d.edge (C.time d.edge d.idx), arc γ d.edge (C.time d.edge (revSeg d).idx)} at hz
  rcases d.idx_step with ⟨_, h⟩ | ⟨_, h⟩
  · have eq : d.lo = d.idx := min_eq_left (by omega)
    rwa [← eq, h, ← eq, _root_.Path.range_subpath_of_le _ _ _ ht.le] at hz
  · have eq : d.lo = (revSeg d).idx := min_eq_right (by omega)
    rwa [← eq, h, ← eq, _root_.Path.range_subpath_of_ge _ _ _ ht.le, pair_comm] at hz

private lemma pieceArc_subset (C : CutData γ) {d : Piece γ} {z : ℂ}
    (hz : z ∈ C.pieceArc d '' Ioo (0 : I) 1) :
    z ∈ interiorArc γ d.edge ∧ ∀ f, f ≠ d.edge → z ∉ interiorArc γ f := by
  obtain ⟨t, ht, rfl⟩ := C.pieceArc_lift (d := d) rfl hz
  have hi : t ∈ Ioo (0 : I) 1 :=
    ⟨lt_of_le_of_lt (unitInterval.nonneg _) ht.1, lt_of_lt_of_le ht.2 (unitInterval.le_one _)⟩
  refine ⟨⟨t, hi, rfl⟩, ?_⟩
  intro f hne hf
  obtain ⟨i, -, hu, -, rfl⟩ := (C.hit d.edge t).mp ⟨hi, f, hne, hf⟩
  exact notMem_gap (C.mono _) d.lo_lt hu.le ht

private lemma pieceArc_avoids (C : CutData γ) (d : Piece γ) :
    Disjoint (C.pieceArc d '' Ioo (0 : I) 1) C.vertices := by
  rw [Set.disjoint_left]
  intro z hz
  obtain ⟨hi, hne⟩ := C.pieceArc_subset hz
  have hv : z ∉ range ν := by
    rintro ⟨v, rfl⟩
    exact C.drawing.isGoodDrawing.vertex_notMem_image_Ioo (out_adj _) v hi
  rintro (h | ⟨b, rfl⟩)
  · exact hv (Set.image_subset_range ν _ h)
  have hb := (C.point_mem_range b).not.mp hv
  have he : b.edge = d.edge := by_contra fun h ↦ hne _ h (C.point_interior hb)
  have hinj : Injective (arc γ b.edge) := C.drawing.isGoodDrawing.injective_arc (out_adj _)
  exact notMem_gap (C.mono _) (he.symm ▸ d.lo_lt) b.idx_le
    (hinj.mem_set_image.mp (C.pieceArc_lift he.symm hz))

private lemma pieceArc_disjoint (C : CutData γ) (d b : Piece γ) (h : d ≠ b)
    (h' : revSeg d ≠ b) :
    Disjoint (C.pieceArc d '' Ioo (0 : I) 1) (C.pieceArc b '' Ioo (0 : I) 1) := by
  rw [Set.disjoint_left]
  intro z hd hb
  have he : d.edge = b.edge :=
    by_contra fun hh ↦ (C.pieceArc_subset hb).2 d.edge hh (C.pieceArc_subset hd).1
  have hinj : Injective (arc γ b.edge) := C.drawing.isGoodDrawing.injective_arc (out_adj _)
  have meet := (C.pieceArc_lift he).inter_inter (C.pieceArc_lift (d := b) rfl) hinj.injOn
  obtain ⟨p, ⟨hp, hq⟩, -⟩ := meet ⟨hd, hb⟩
  have hmin : d.lo = b.lo := by_contra fun hne ↦
    Set.disjoint_left.mp (gap_disjoint (C.mono _) (he ▸ d.lo_lt) b.lo_lt hne) hp hq
  have hpair : (d.idx = b.idx ∧ (revSeg d).idx = (revSeg b).idx) ∨
      (d.idx = (revSeg b).idx ∧ (revSeg d).idx = b.idx) := by
    have hu := d.idx_step
    have hv := b.idx_step
    unfold lo at hmin
    omega
  rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact h (eq_of_idx_pair he hi hj)
  · refine h' (eq_of_idx_pair he hj ?_)
    rw [revSeg_revSeg, hi]

private lemma exists_rotation [Finite V] (C : CutData γ) (hn : 3 ≤ G.support.ncard) :
    ∃ ρ : Perm (Piece γ), (∀ a b, ρ.SameCycle a b ↔ C.point a = C.point b) ∧
      Nat.card (Piece γ) + 4 ≤ 2 * (Nat.card C.vertices + orbitCount (ρ * revSeg)) := by
  let start (d : Piece γ) : C.vertices := ⟨C.point d, Or.inr ⟨d, rfl⟩⟩
  have hv : 3 ≤ Nat.card C.vertices := by
    rw [Nat.card_coe_set_eq]
    exact hn.trans ((Set.ncard_image_of_injective G.support
      C.drawing.isGoodDrawing.injective_vertex).symm.le.trans
        (Set.ncard_le_ncard subset_union_left))
  obtain ⟨ρ, hρ, he⟩ := exists_rotation_of_disjoint_arcs hv start revSeg reverse_involutive
    (fun d hd ↦ C.point_ne_rev d (congrArg Subtype.val hd))
    (fun a b hp hq ↦ C.point_pair_injective a b (congrArg Subtype.val hp) (congrArg Subtype.val hq))
    C.pieceArc C.injective_pieceArc C.pieceArc_rev C.pieceArc_avoids C.pieceArc_disjoint
  exact ⟨ρ, fun a b ↦ (hρ a b).trans Subtype.ext_iff, he⟩

/-! ### Two darts at a subdivision point and four at a contact -/

private lemma exists_piece (C : CutData γ) {e f : G.edgeSet} {z : ℂ} (hne : e ≠ f)
    (he : z ∈ interiorArc γ e) (hf : z ∈ interiorArc γ f) :
    ∃ d : Piece γ, d.edge = e ∧ d.rank ≠ 0 ∧ d.rank % 2 = 0 ∧ C.point d = z := by
  obtain ⟨t, ht, rfl⟩ := he
  obtain ⟨i, hpos, hi, heven, rfl⟩ := (C.hit e t).mp ⟨ht, f, hne.symm, hf⟩
  exact ⟨⟨e, false, i, hi⟩, rfl, hpos.ne', heven, rfl⟩

private lemma second_edge (C : CutData γ) {d : Piece γ} (hd : d.rank ≠ 0)
    (heven : d.rank % 2 = 0) : ∃ b, b.edge ≠ d.edge ∧ C.point b = C.point d := by
  obtain ⟨h0, hn⟩ := d.idx_inner hd
  obtain ⟨-, f, hne, hf⟩ := (C.hit d.edge (C.time d.edge d.idx)).mpr
    ⟨d.idx, h0, hn, d.idx_even_iff.mpr heven, rfl⟩
  obtain ⟨b, hb, -, -, hp⟩ := C.exists_piece hne hf (C.point_interior hd)
  exact ⟨b, hb ▸ hne, hp⟩

private lemma point_fiber (C : CutData γ) {d : Piece γ} (hd : d.rank ≠ 0) :
    {a | C.point d = C.point a}.ncard = if d.rank % 2 = 0 then 4 else 2 := by
  have pair (b : Piece γ) (hb : b.rank ≠ 0) : ({b, pass b} : Set (Piece γ)).ncard = 2 :=
    Set.ncard_pair (Ne.symm (mt (fixed_iff b).mp hb))
  have same (b a : Piece γ) (hb : b.rank ≠ 0) :
      a ∈ ({b, pass b} : Set (Piece γ)) ↔ b.edge = a.edge ∧ C.point b = C.point a := by
    refine ⟨?_, fun he ↦ C.point_same hb he.1 he.2⟩
    rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨b.edge_strand.symm, (C.point_strand b).symm⟩
  split_ifs with he
  · obtain ⟨b, hne, hp⟩ := C.second_edge hd he
    have hb := (C.rank_zero_iff hp).not.mpr hd
    have hdis : Disjoint ({d, pass d} : Set (Piece γ)) {b, pass b} :=
      Set.disjoint_left.mpr fun a ha ha' ↦
        hne (((same b a hb).mp ha').1.trans ((same d a hd).mp ha).1.symm)
    have hset : {a | C.point d = C.point a} = {d, pass d} ∪ {b, pass b} := by
      ext a
      rw [mem_union, same d a hd, same b a hb, hp]
      refine ⟨fun ha ↦ ?_, fun h ↦ h.elim And.right And.right⟩
      by_cases hda : d.edge = a.edge
      · exact Or.inl ⟨hda, ha⟩
      have ha' := (C.rank_zero_iff ha).not.mp hd
      exact Or.inr ⟨edge_unique C.drawing (C.point_interior hd)
        (hp ▸ C.point_interior hb) (ha.symm ▸ C.point_interior ha') hne.symm hda, ha⟩
    rw [hset, Set.ncard_union_eq hdis, pair d hd, pair b hb]
  · have hset : {a | C.point d = C.point a} = {d, pass d} := by
      ext a
      rw [same d a hd]
      exact ⟨fun ha ↦ ⟨by_contra fun hn ↦ he (C.point_even hn ha), ha⟩, And.right⟩
    rw [hset, pair d hd]

private lemma rot_period (C : CutData γ) {ρ : Perm (Piece γ)}
    (hr : ∀ a b, ρ.SameCycle a b ↔ C.point a = C.point b) (d : Piece γ) (hd : pass d ≠ d) :
    minimalPeriod ρ d = if d.rank % 2 = 0 then 4 else 2 := by
  rw [← Perm.ncard_setOf_sameCycle]
  simp_rw [hr]
  exact C.point_fiber (mt (fixed_iff d).mpr hd)

private lemma rot_four (C : CutData γ) {ρ : Perm (Piece γ)}
    (hr : ∀ a b, ρ.SameCycle a b ↔ C.point a = C.point b) (d : Piece γ) (hd : pass d ≠ d) :
    ρ (ρ (ρ (ρ d))) = d := by
  change IsPeriodicPt ρ 4 d
  rw [isPeriodicPt_iff_minimalPeriod_dvd, C.rot_period hr d hd]
  split <;> decide

private lemma crossing_iff (C : CutData γ) {ρ : Perm (Piece γ)}
    (hr : ∀ a b, ρ.SameCycle a b ↔ C.point a = C.point b) (d : Piece γ) :
    pass d ≠ d ∧ ρ (ρ d) ≠ d ↔ d.rank ≠ 0 ∧ d.rank % 2 = 0 := by
  rw [show d.rank ≠ 0 ↔ pass d ≠ d from (not_congr (fixed_iff d)).symm]
  refine and_congr_right fun hd ↦ ?_
  change ¬ IsPeriodicPt ρ 2 d ↔ _
  rw [isPeriodicPt_iff_minimalPeriod_dvd, C.rot_period hr d hd]
  split <;> omega

/-! ### Counting by initial points -/

private lemma point_parity (C : CutData γ) {a b : Piece γ} (hp : C.point a = C.point b) :
    a.rank % 2 = 0 ↔ b.rank % 2 = 0 := by
  by_cases he : a.edge = b.edge
  · rw [← a.idx_even_iff, ← b.idx_even_iff, (C.point_idx he).mp hp]
  exact iff_of_true (C.point_even he hp) (C.point_even (Ne.symm he) hp.symm)

private lemma ncard_mul_image {A B : Type*} [Finite A] (f : A → B) (s : Set A) (n : ℕ)
    (hclosed : ∀ a ∈ s, ∀ b, f a = f b → b ∈ s)
    (hcard : ∀ a ∈ s, {b | f a = f b}.ncard = n) :
    s.ncard = (f '' s).ncard * n := by
  let _ := Fintype.ofFinite (f '' s)
  have he (a : A) : a ∈ s ↔ f a ∈ f '' s := by
    refine ⟨mem_image_of_mem f, ?_⟩
    rintro ⟨b, hb, h⟩
    exact hclosed b hb a h
  have hc (z : f '' s) : Nat.card {a // f a = z.val} = n := by
    rcases z with ⟨_, a, ha, rfl⟩
    rw [← hcard a ha, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (subtypeEquivRight fun _ ↦ eq_comm)
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (sigmaSubtypeFiberEquivSubtype f he), Nat.card_sigma]
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

/-- Count darts based at original vertices, contacts and auxiliary points separately.
Each contact contributes four darts and each auxiliary point two. Substituting these
multiplicities in Euler's inequality cancels the auxiliary points. -/
private lemma euler [Finite V] (C : CutData γ) {ρ : Perm (Piece γ)}
    (hr : ∀ a b, ρ.SameCycle a b ↔ C.point a = C.point b)
    (he : Nat.card (Piece γ) + 4 ≤ 2 * (Nat.card C.vertices + orbitCount (ρ * revSeg))) :
    2 * Nat.card {d : Piece γ // pass d = d} +
      Nat.card {d // pass d ≠ d ∧ ρ (ρ d) ≠ d} + 8 ≤
      4 * (G.support.ncard + orbitCount (ρ * revSeg)) := by
  let O : Set (Piece γ) := {d | d.rank = 0}
  let X : Set (Piece γ) := {d | d.rank ≠ 0 ∧ d.rank % 2 = 0}
  let M : Set (Piece γ) := {d | d.rank % 2 ≠ 0}
  have ho : Nat.card {d : Piece γ // pass d = d} = O.ncard := by
    simp_rw [fixed_iff]
    exact Nat.card_coe_set_eq O
  have hx : Nat.card {d // pass d ≠ d ∧ ρ (ρ d) ≠ d} = X.ncard := by
    simp_rw [C.crossing_iff hr]
    exact Nat.card_coe_set_eq X
  have hX : X.ncard = (C.point '' X).ncard * 4 := ncard_mul_image _ _ _
    (fun _ ha _ hp ↦ ⟨(C.rank_zero_iff hp).not.mp ha.1, (C.point_parity hp).mp ha.2⟩)
    (fun _ ha ↦ by rw [C.point_fiber ha.1, ite_eq_left ha.2])
  have hM : M.ncard = (C.point '' M).ncard * 2 := ncard_mul_image _ _ _
    (fun _ ha _ hp ↦ (C.point_parity hp).not.mp ha)
    (fun a ha ↦ by
      change a.rank % 2 ≠ 0 at ha
      rw [C.point_fiber (by omega), ite_eq_right ha])
  have hc : Nat.card (Piece γ) = O.ncard + (X.ncard + M.ncard) := by
    have hu : O ∪ (X ∪ M) = univ := by
      ext d
      simp only [O, X, M, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      omega
    have h₁ : Disjoint O (X ∪ M) := by
      rw [Set.disjoint_left]
      intro d hd
      simp only [O, X, M, mem_union, mem_ofPred_eq] at hd ⊢
      omega
    have h₂ : Disjoint X M := Set.disjoint_left.mpr fun _ h h' ↦ h' h.2
    rw [← Set.ncard_univ, ← hu, Set.ncard_union_eq h₁, Set.ncard_union_eq h₂]
  have hw : C.vertices ⊆ ν '' G.support ∪ (C.point '' X ∪ C.point '' M) := by
    rintro z (h | ⟨d, rfl⟩)
    · exact Or.inl h
    by_cases h : d.rank = 0
    · exact Or.inl ⟨d.endpt, ⟨_, d.tail_adj⟩, (C.point_original h).symm⟩
    by_cases he' : d.rank % 2 = 0
    · exact Or.inr (Or.inl ⟨d, ⟨h, he'⟩, rfl⟩)
    exact Or.inr (Or.inr ⟨d, he', rfl⟩)
  have hv := (Set.ncard_le_ncard hw).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add le_rfl (Set.ncard_union_le _ _)))
  rw [Set.ncard_image_of_injective _ C.drawing.isGoodDrawing.injective_vertex] at hv
  rw [Nat.card_coe_set_eq] at he
  omega

/-- Positive even ranks in each direction enumerate the contacts on an edge. Summing
over the two directions of all edges counts each intersection four times. -/
private lemma card_crossing [Finite V] (C : CutData γ) {ρ : Perm (Piece γ)}
    (hr : ∀ a b, ρ.SameCycle a b ↔ C.point a = C.point b) :
    Nat.card {d // pass d ≠ d ∧ ρ (ρ d) ≠ d} = 4 * G.crossingCount ν γ := by
  classical
  let _ := Fintype.ofFinite V
  simp_rw [C.crossing_iff hr]
  let e : {d : Piece γ // d.rank ≠ 0 ∧ d.rank % 2 = 0} ≃
      Σ f : G.edgeSet, Bool × Fin (G.edgeCrossingCount ν γ f.val) :=
    { toFun := fun ⟨d, hd, he⟩ ↦ ⟨d.edge, d.dir, ⟨d.rank / 2 - 1, by
        have h := d.bound
        unfold width at h
        omega⟩⟩
      invFun := fun ⟨f, b, i⟩ ↦ ⟨⟨f, b, 2 * (i.val + 1), by unfold width; omega⟩,
        by simp, by simp⟩
      left_inv := by
        rintro ⟨d, h, h'⟩
        exact Subtype.ext (eq_of_fields rfl rfl (by dsimp; omega))
      right_inv := by
        rintro ⟨f, b, i⟩
        simp }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  rw [← Finset.mul_sum, ← Finset.sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset),
    C.drawing.sum_edgeCrossingCount_eq_two_mul_crossingCount]
  omega

/-! ### Assembly -/

private def planarization (C : CutData γ) {ρ : Perm (Piece γ)}
    (hr : ∀ a b, ρ.SameCycle a b ↔ C.point a = C.point b) :
    Planarization V (Piece γ) where
  rev := revSeg
  rot := ρ
  strand := pass
  tail := endpt
  rank := Piece.rank
  depth d := d.rank / 2
  rev_rev := reverse_involutive
  strand_strand := opposite_involutive
  tail_ne d := d.tail_adj.ne
  original_rot d hd := by
    have hp := (hr d (ρ d)).mp (Perm.SameCycle.rfl.apply_right)
    exact (fixed_iff _).mpr ((C.rank_zero_iff hp).mp ((fixed_iff _).mp hd))
  tail_rot d hd := by
    have hp := (hr d (ρ d)).mp (Perm.SameCycle.rfl.apply_right)
    have hz := (fixed_iff _).mp hd
    exact C.drawing.isGoodDrawing.injective_vertex
      ((C.point_original ((C.rank_zero_iff hp).mp hz)).symm.trans
        (hp.symm.trans (C.point_original hz)))
  simple a b ha hb ht ht' := by
    have he' : a.edge = b.edge := by
      apply Subtype.ext
      rw [← a.tail_pair, ← b.tail_pair, ht, ht']
    exact eq_of_fields he' (dir_eq_of_tail_eq he' ht)
      (((fixed_iff _).mp ha).trans ((fixed_iff _).mp hb).symm)
  tail_strand := Piece.tail_strand
  rank_lt d hd := Nat.lt_of_succ_le (d.rank_step hd).le
  depth_le d hd := Nat.div_le_div_right ((Nat.le_succ _).trans (d.rank_step hd).le)
  depth_lt d hd h₂ := by
    have hstep := d.rank_step hd
    have heven := ((C.crossing_iff hr d).mp ⟨hd, h₂⟩).2
    omega
  rot_four := C.rot_four hr
  strand_cycle d := (hr _ _).mpr (C.point_strand d).symm
  distinct_tails _ _ hd hc hn :=
    C.tail_ne_of_point_eq (mt (fixed_iff _).mpr hd) hn ((hr _ _).mp hc)

private lemma realizes [Finite V] (C : CutData γ) {ρ : Perm (Piece γ)}
    (hr : ∀ a b, ρ.SameCycle a b ↔ C.point a = C.point b)
    (he : Nat.card (Piece γ) + 4 ≤ 2 * (Nat.card C.vertices + orbitCount (ρ * revSeg))) :
    (C.planarization hr).Realizes G ν γ where
  euler := C.euler hr he
  card_crossing := C.card_crossing hr
  depth_le d := by
    change d.rank / 2 ≤ G.edgeCrossingCount ν γ s(d.endpt, (revSeg d).endpt)
    rw [d.tail_pair]
    have hb := d.bound
    unfold width at hb
    omega
  adj := Piece.tail_adj
  exists_original u v huv := by
    let e : G.edgeSet := ⟨s(u, v), huv⟩
    have hn : 0 < width γ e := by unfold width; omega
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out e.val) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨⟨e, false, 0, hn⟩, (fixed_iff _).mpr rfl, h₁, h₂⟩
    · exact ⟨⟨e, true, 0, hn⟩, (fixed_iff _).mpr rfl, h₂, h₁⟩
  sameCycle a b ha hb ht := by
    change a.endpt = b.endpt at ht
    apply (hr a b).mpr
    rw [C.point_original ((fixed_iff _).mp ha), C.point_original ((fixed_iff _).mp hb), ht]
  crosses_iff e f := by
    let P := C.planarization hr
    have hlabel (a : Piece γ) : P.edge a = a.edge.val := a.tail_pair
    constructor
    · rintro ⟨a, b, ha, hab, rfl, rfl, hne⟩
      change P.edge a ≠ P.edge b at hne
      rw [hlabel, hlabel] at hne
      change G.EdgePairCrosses ν γ s(P.edge a, P.edge b)
      rw [hlabel, hlabel]
      exact C.point_meet (mt (fixed_iff _).mpr ha.1)
        (fun h ↦ hne (congrArg Subtype.val h)) ((hr _ _).mp hab)
    · have cross {e f : G.edgeSet} {z : ℂ} (hne : e ≠ f)
          (hz : z ∈ interiorArc γ e) (hw : z ∈ interiorArc γ f) : P.Crosses e.val f.val := by
        obtain ⟨a, ea, ha, ha', hza⟩ := C.exists_piece hne hz hw
        obtain ⟨b, eb, -, -, hzb⟩ := C.exists_piece hne.symm hw hz
        exact ⟨a, b, (C.crossing_iff hr a).mpr ⟨ha, ha'⟩,
          (hr _ _).mpr (hza.trans hzb.symm), (hlabel a).trans (congrArg Subtype.val ea),
          (hlabel b).trans (congrArg Subtype.val eb), fun eq ↦ hne (Subtype.ext eq)⟩
      rintro ⟨u, v, x, y, hu, hx, hp, hn, z, hz, hw⟩
      have hz' : z ∈ interiorArc γ (⟨s(u, v), hu⟩ : G.edgeSet) := by
        rwa [interiorArc_eq C.drawing _ hu rfl]
      have hw' : z ∈ interiorArc γ (⟨s(x, y), hx⟩ : G.edgeSet) := by
        rwa [interiorArc_eq C.drawing _ hx rfl]
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cross (fun h ↦ hn (congrArg Subtype.val h)) hz' hw'
      · exact cross (fun h ↦ hn (congrArg Subtype.val h.symm)) hw' hz'

end CutData
end
end PaperLib.SimpleGraph.Planarization

namespace SimpleGraph

open PaperLib.SimpleGraph PaperLib.SimpleGraph.Planarization in
/-- Subdividing the paths of a simple drawing preserves the intersecting edge pairs
and the total crossing count, counting different meetings of the same two edges separately.
The Euler bound counts only the original vertices incident to an edge. -/
theorem IsSimpleDrawing.exists_planarization.{u} {V : Type u} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : G.IsSimpleDrawing ν γ) (hn : 3 ≤ G.support.ncard) :
    ∃ (D : Type u) (_ : Finite D) (P : Planarization V D), P.Realizes G ν γ := by
  obtain ⟨C⟩ := exists_cutData h
  obtain ⟨ρ, hr, he⟩ := C.exists_rotation hn
  exact ⟨Piece γ, inferInstance, C.planarization hr, C.realizes hr he⟩

end SimpleGraph
