/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWPair
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Topology
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.TopologyImports

/-!
# Maps supported on a contractible set and finitely many bridges

An interval coordinate is constant at an endpoint off each open bridge.
This lets us cut one bridge at a time without building new CW complexes.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped unitInterval
namespace WhiteheadDirect

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CWComplex (univ : Set Y)]

/-- The subcomplex left after deleting an open edge lies over the two
endpoints of an interval, and the closed edge is a section. -/
structure BridgeArc (C : CWComplex.Subcomplex (univ : Set Y)) (e : C(I, Y)) (q : C(Y, I)) : Prop
  where
  cover : ∀ y, y ∈ (C : Set Y) ∨ ∃ t, e t = y
  path : ∀ t, q (e t) = t
  ends : ∀ y ∈ (C : Set Y), q y = 0 ∨ q y = 1
  attach : ∀ t, e t ∈ (C : Set Y) ↔ t = 0 ∨ t = 1

variable [T2Space Y] {C : CWComplex.Subcomplex (univ : Set Y)} {e : C(I, Y)} {q : C(Y, I)}

/-- Extend either side of the cut by the value at its attaching point. -/
private theorem BridgeArc.cut (h : BridgeArc C e q) (f : C(Y, Z)) (a b : I) (ne : a ≠ b)
    (ends : ∀ y ∈ (C : Set Y), q y = a ∨ q y = b) :
    Continuous (fun y => if q y = a then f y else f (e a)) := by
  refine Continuous.if ?_ f.continuous continuous_const
  intro y hy
  have eq : q y = a := by
    have cl : IsClosed {z | q z = a} := isClosed_eq q.continuous continuous_const
    exact (closure_minimal (Subset.refl _) cl) hy.1
  have sub : {z | q z = a}ᶜ ⊆ {z | q z = b} ∪ range e := by
    intro z hz
    rcases h.cover z with hc|ht
    · exact .inl ((ends z hc).resolve_left hz)
    · exact .inr ht
  have cl : IsClosed ({z | q z = b} ∪ range e) :=
    (isClosed_eq q.continuous continuous_const).union (isCompact_range e.continuous).isClosed
  have mem : y ∈ frontier ({z | q z = a}ᶜ) := by rwa [frontier_compl]
  rcases closure_minimal sub cl mem.1 with hb|⟨t,rfl⟩
  · exact (ne (eq.symm.trans hb)).elim
  · rw [h.path] at eq
    rw [eq]

private def NullOn (q : C(Y, I)) (a : I) (f : C(Y, Z)) : Prop :=
  ∃ z, ∃ H : C(I × Y,Z), (∀ y, q y = a → H (0,y) = f y) ∧ ∀ y, H (1,y) = z

variable [CWComplex.Finite (univ : Set Y)]

/-- Join the homotopies on the two sides, then extend over the edge.
The resulting map factors through the interval. -/
private theorem BridgeArc.join (h : BridgeArc C e q) {f : C(Y, Z)}
    (l : NullOn q 0 f) (r : NullOn q 1 f) : f.Nullhomotopic := by
  obtain ⟨z,L,l₀,l₁⟩ := l
  obtain ⟨w,R,r₀,r₁⟩ := r
  let k : C(I × C,Z) := ⟨fun p => if (q p.2.val : ℝ) ≤ 1/2 then L (p.1,p.2.val)
    else R (p.1,p.2.val),by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
      intro p hp
      rcases h.ends _ p.2.property with he|he <;> norm_num [he] at hp⟩
  have left (t : I) (y : C) (hy : q y.val = 0) : k (t,y) = L (t,y.val) := by
    norm_num [k,hy]
  have right (t : I) (y : C) (hy : q y.val = 1) : k (t,y) = R (t,y.val) := by
    norm_num [k,hy]
  have start (y : C) : k (0,y) = f y.val := by
    rcases h.ends _ y.property with hy|hy
    · exact (left _ _ hy).trans (l₀ _ hy)
    · exact (right _ _ hy).trans (r₀ _ hy)
  obtain ⟨H,h₀,res⟩ := CyclicTowers.CWStage.subcomplex_extension C f k start
  let m := H.comp ((ContinuousMap.const I (1 : I)).prodMk e)
  have last (y : C) : H (1,y.val) = if q y.val = 0 then z else w := by
    rw [res]
    rcases h.ends _ y.property with hy|hy
    · rw [left _ _ hy,l₁,ite_eq_left hy]
    · rw [right _ _ hy,r₁,ite_eq_right (by rw [hy]; exact one_ne_zero)]
  have hom : f.Homotopic (m.comp q) := by
    refine ⟨⟨H,h₀,?_⟩⟩
    intro y
    change H (1,y) = H (1,e (q y))
    rcases h.cover y with hy|⟨t,rfl⟩
    · have ha := (h.attach _).mpr (h.ends _ hy)
      exact (last ⟨y,hy⟩).trans (by simpa only [h.path] using (last ⟨_,ha⟩).symm)
    · rw [h.path]
  have ctr : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨p,hp⟩ := (((contractible_iff_id_nullhomotopic _).mp ctr).comp_left q).comp_right m
  exact ⟨p,hom.trans hp⟩

/-- A map into a contractible set except along finitely many open bridges
is nullhomotopic. -/
theorem null_off_bridges {κ : Type*} (U : κ → Set Y) (s : Finset κ)
    {D : Set Z} (ctr : ContractibleSpace D) (f : C(Y, Z))
    (outside : ∀ y, f y ∉ D → ∃ i ∈ s, y ∈ U i)
    (cuts : ∀ i ∈ s, ∃ (C : CWComplex.Subcomplex (univ : Set Y)) (e : C(I, Y)) (q : C(Y, I)),
      BridgeArc C e q ∧ f (e 0) ∈ D ∧ f (e 1) ∈ D ∧ ∀ y ∈ U i, y ∉ (C : Set Y)) :
    f.Nullhomotopic := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have into (y : Y) : f y ∈ D := by
      by_contra hn
      simpa using outside y hn
    let g : C(Y,D) := ⟨fun y => ⟨f y,into y⟩,f.continuous.subtype_mk into⟩
    exact (((contractible_iff_id_nullhomotopic _).mp ctr).comp_left g).comp_right (incl D)
  | @insert i s _ ih =>
    obtain ⟨C,e,q,h,h₀,h₁,out⟩ := cuts i (Finset.mem_insert_self _ _)
    have side (a b : I) (ne : a ≠ b) (ha : f (e a) ∈ D)
        (ends : ∀ y ∈ (C : Set Y), q y = a ∨ q y = b) : NullOn q a f := by
      let g : C(Y,Z) := ⟨_,h.cut f a b ne ends⟩
      have keep (y : Y) (hy : f y ∈ D) : g y ∈ D := by
        change (if q y = a then f y else f (e a)) ∈ D
        split <;> assumption
      have small : g.Nullhomotopic := by
        apply ih g
        · intro y hy
          obtain ⟨j,hj,mem⟩ := outside y (mt (keep y) hy)
          rcases Finset.mem_insert.mp hj with rfl|hs
          · obtain ⟨t,rfl⟩ := (h.cover y).resolve_left (out y mem)
            exfalso
            apply hy
            change (if q (e t) = a then f (e t) else f (e a)) ∈ D
            rw [h.path]
            split
            · rename_i ht
              exact ht.symm ▸ ha
            · exact ha
          · exact ⟨j,hs,mem⟩
        · intro j hj
          obtain ⟨B,d,p,hd,hl,hr,ho⟩ := cuts j (Finset.mem_insert_of_mem hj)
          exact ⟨B,d,p,hd,keep _ hl,keep _ hr,ho⟩
      obtain ⟨z,⟨H⟩⟩ := small
      exact ⟨z,H.toContinuousMap,fun y hy => (H.apply_zero y).trans (ite_eq_left hy),H.apply_one⟩
    exact h.join (side 0 1 zero_ne_one h₀ h.ends)
      (side 1 0 one_ne_zero h₁ (fun y hy => (h.ends y hy).symm))

end WhiteheadDirect
