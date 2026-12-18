/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TopologyImports

/-!
# Surjectivity on fundamental groups from an open cover

Subdivide a path in the target into pieces in single open sets. Move
each transition point to an image point within the overlap, inserting
a path and its reverse. The resulting segments have lifts up to relative
homotopy because the preimages are path connected and the target sets
are simply connected.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
namespace WhiteheadDirect

variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The lifting and fundamental-group surjectivity conditions for an open cover. -/
structure CoverEpi (f : C(X, Y)) (V : J → Set Y) : Prop where
  cover : ∀ y, ∃ i, y ∈ V i
  opened : ∀ i, IsOpen (V i)
  simple : ∀ i, SimplyConnectedSpace (V i)
  source : ∀ i, IsPathConnected (f ⁻¹' V i)
  overlap : ∀ i j, (V i ∩ V j).Nonempty →
    IsPathConnected (V i ∩ V j) ∧ ∃ x, f x ∈ V i ∩ V j

namespace CoverEpi

variable {f : C(X, Y)} {V : J → Set Y} (h : CoverEpi f V)

include h in
private theorem local_lift (i : J) {x y : X} (p : Path (f x) (f y)) (hp : range p ⊆ V i) :
    ∃ r : Path x y, (r.map f.continuous).Homotopic p := by
  have hx := hp p.source_mem_range
  have hy := hp p.target_mem_range
  obtain ⟨r,hr⟩ := (h.source i).joinedIn x hx y hy
  let := h.simple i
  let aux (q : Path (f x) (f y)) (hq : range q ⊆ V i) :
      Path (⟨f x,hx⟩ : V i) ⟨f y,hy⟩ :=
    ⟨⟨fun t => ⟨q t,hq (mem_range_self t)⟩,q.continuous.subtype_mk _⟩,
      Subtype.ext q.source,Subtype.ext q.target⟩
  have hg : range (r.map f.continuous) ⊆ V i := by
    rintro _ ⟨t,rfl⟩
    exact hr t
  exact ⟨r,(SimplyConnectedSpace.paths_homotopic (aux _ hg) (aux p hp)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(V i,Y))⟩

private theorem detour {a b c d e : Y}
    (p : Path a b) (r : Path b c) (u : Path c d) (q : Path c e) :
    ((p.trans (r.trans u)).trans (u.symm.trans q)).Homotopic ((p.trans r).trans q) := by
  have cancel : (u.trans (u.symm.trans q)).Homotopic q :=
    (Path.Homotopic.trans_assoc u u.symm q).symm.trans
      (((Path.Homotopic.trans_symm u).hcomp (.refl q)).trans (.refl_trans q))
  exact ((Path.Homotopic.trans_assoc p r u).symm.hcomp (.refl _)).trans
    ((Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.refl _).hcomp cancel))

/-- The portion already covered can be lifted after any final segment
inside a single cover member leading to an image point. -/
private def Reaches (f : C(X, Y)) (V : J → Set Y) {x : X} {b : Y} (p : Path (f x) b) : Prop :=
  ∀ (i : J) (y : X) (q : Path b (f y)), range q ⊆ V i →
    ∃ r : Path x y, (r.map f.continuous).Homotopic (p.trans q)

private theorem Reaches.cast {x : X} {a b : Y} {p : Path (f x) a}
    (hp : Reaches f V p) (e : b = a) : Reaches f V (p.cast rfl e) := by
  subst b
  exact hp

private theorem Reaches.homotopic {x : X} {a : Y} {p q : Path (f x) a}
    (hp : Reaches f V p) (he : p.Homotopic q) : Reaches f V q := by
  intro i y r hr
  obtain ⟨g,hg⟩ := hp i y r hr
  exact ⟨g,hg.trans (he.hcomp (.refl r))⟩

include h in
private theorem initial (x : X) : Reaches f V (Path.refl (f x)) := by
  intro i y q hq
  obtain ⟨r,hr⟩ := h.local_lift i q hq
  exact ⟨r,hr.trans (Path.Homotopic.refl_trans q).symm⟩

include h in
private theorem step {x : X} {b c : Y} {p : Path (f x) b} (hp : Reaches f V p)
    (r : Path b c) (i : J) (hr : range r ⊆ V i) : Reaches f V (p.trans r) := by
  intro j y q hq
  have hc : c ∈ V i ∩ V j := ⟨hr r.target_mem_range,hq q.source_mem_range⟩
  obtain ⟨conn,z,hz⟩ := h.overlap i j ⟨c,hc⟩
  obtain ⟨u,hu⟩ := conn.joinedIn c hc (f z) hz
  have hu' : range u ⊆ V i ∩ V j := range_subset_iff.mpr hu
  obtain ⟨a,ha⟩ := hp i z (r.trans u) (by
    rw [Path.trans_range]
    exact union_subset hr (hu'.trans inter_subset_left))
  obtain ⟨b,hb⟩ := h.local_lift j (u.symm.trans q) (by
    rw [Path.trans_range,Path.symm_range]
    exact union_subset (hu'.trans inter_subset_right) hq)
  exact ⟨a.trans b,by
    rw [Path.map_trans]
    exact (ha.hcomp hb).trans (detour p r u q)⟩

include h

theorem lift {x y : X} (γ : Path (f x) (f y)) :
    ∃ r : Path x y, (r.map f.continuous).Homotopic γ := by
  let U := fun i => γ ⁻¹' V i
  have cover : univ ⊆ ⋃ i, U i := by
    intro t _
    obtain ⟨i,hi⟩ := h.cover (γ t)
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨t,t₀,mono,⟨N,t₁⟩,seg⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (zero_le_one : (0 : ℝ) ≤ 1) (fun i => (h.opened i).preimage γ.continuous) cover
  let part (s : I) := (γ.subpath 0 s).cast γ.source.symm rfl
  have reaches (n : ℕ) : Reaches f V (part (t n)) := by
    induction n with
    | zero =>
      have start : t 0 = 0 := Subtype.ext t₀
      rw [start]
      have he : part 0 = (Path.refl (f x)).cast rfl γ.source := by
        unfold part
        rw [Path.subpath_self]
        exact Path.ext (funext fun _ => γ.source)
      rw [he]
      exact (h.initial x).cast γ.source
    | succ n ih =>
      obtain ⟨i,hi⟩ := seg n
      have inside : range (γ.subpath (t n) (t (n+1))) ⊆ V i := by
        rw [Path.range_subpath,uIcc_of_le (mono (Nat.le_succ n))]
        exact image_subset_iff.mpr hi
      have next := h.step ih _ i inside
      exact next.homotopic ⟨(Path.Homotopy.subpathTransSubpath γ 0 (t n) (t (n+1))).pathCast
        γ.source.symm rfl⟩
  have done := reaches N
  have stop : t N = 1 := Subtype.ext (t₁ N le_rfl)
  rw [stop] at done
  have he : (part 1).cast rfl γ.target.symm = γ := by
    unfold part
    rw [Path.subpath_zero_one]
    rfl
  have full := done.cast γ.target.symm
  rw [he] at full
  obtain ⟨j,hj⟩ := h.cover (f y)
  obtain ⟨r,hr⟩ := full j y (Path.refl _) (by rintro _ ⟨s,rfl⟩; exact hj)
  exact ⟨r,hr.trans (Path.Homotopic.trans_refl γ)⟩

theorem onto (x : X) : Function.Surjective (FundamentalGroup.map f x) := by
  intro g
  obtain ⟨⟨γ⟩⟩ := g
  obtain ⟨r,hr⟩ := h.lift γ
  exact ⟨FundamentalGroup.fromPath (.mk r),
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hr)⟩

end CoverEpi

end WhiteheadDirect
