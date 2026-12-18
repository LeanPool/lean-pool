/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCorrection

/-!
# Realizing a finite graph with fixed endpoint maps

Interpolate the vertex coordinates linearly. On the interior of an
edge, two additional coordinates recover both its index and its
parameter. This allows loops, parallel edges and isolated vertices.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

/-- A topological realization of an indexed graph with specified endpoints. -/
structure GraphSpace (V E : Type) (v : E × Bool → V) where
  /-- The underlying topological space of the realized graph. -/
  space : Type u
  [top : TopologicalSpace space]
  [hausdorff : T2Space space]
  [compact : CompactSpace space]
  /-- The location of a vertex in the realized graph. -/
  point : V → space
  /-- The characteristic path of an edge. -/
  path : E → C(I,space)
  zero : ∀ e, path e 0 = point (v (e,true))
  one : ∀ e, path e 1 = point (v (e,false))
  pinj : Function.Injective point
  away : ∀ e t i, path e t = point i → t = 0 ∨ t = 1
  disj : ∀ e f s t, s ≠ 0 → s ≠ 1 → path e s = path f t → e = f ∧ s = t
  cover : ∀ x, (∃ i, point i = x) ∨ ∃ e t, path e t = x

attribute [instance] GraphSpace.top GraphSpace.hausdorff GraphSpace.compact

theorem graphSpace {V E : Type} [Finite V] [Finite E] (v : E × Bool → V) :
    Nonempty (GraphSpace.{u} V E v) := by
  classical
  let X := (V → ℝ) × (E → ℝ × ℝ)
  let a (i : V) : V → ℝ := Pi.single i 1
  let p (i : V) : X := (a i,0)
  let u (t : I) := (t : ℝ) * (1 - (t : ℝ))
  let q (e : E) (t : I) : X :=
    ((1 - (t : ℝ)) • a (v (e,true)) + (t : ℝ) • a (v (e,false)),
      Pi.single e (u t,u t * (t : ℝ)))
  have axis (e : E) (t : I) : (q e t).2 e = (u t,u t * (t : ℝ)) :=
    by simp [q]
  have off {e f : E} (hne : e ≠ f) (t : I) : (q f t).2 e = 0 :=
    Pi.single_eq_of_ne hne _
  have cont (e : E) : Continuous (q e) := by
    refine Continuous.prodMk ?_ (continuous_pi fun f => ?_)
    · fun_prop
    · change Continuous (fun t => (q e t).2 f)
      by_cases hf : f = e
      · subst f
        simp only [axis]
        unfold u
        fun_prop
      · simp only [off hf]
        exact continuous_const
  have zero (e : E) : q e 0 = p (v (e,true)) := by
    simp [q,u,p,show ((0,0) : ℝ × ℝ) = 0 from rfl]
  have one (e : E) : q e 1 = p (v (e,false)) := by
    simp [q,u,p,show ((0,0) : ℝ × ℝ) = 0 from rfl]
  have ends (s : I) (hs : u s = 0) : s = 0 ∨ s = 1 := by
    rcases mul_eq_zero.mp hs with h|h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext (sub_eq_zero.mp h).symm)
  let S : Set X := range p ∪ ⋃ e, range (q e)
  have hc : IsCompact S := (finite_range p).isCompact.union
    (isCompact_iUnion fun e => isCompact_range (cont e))
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let h : S ≃ₜ ULift.{u} S := Homeomorph.ulift.symm
  let point (i : V) := h ⟨p i,.inl (mem_range_self i)⟩
  let path (e : E) : C(I,ULift.{u} S) :=
    ⟨fun t => h ⟨q e t,.inr (mem_iUnion.mpr ⟨e,mem_range_self t⟩)⟩,
      h.continuous.comp ((cont e).subtype_mk _)⟩
  refine ⟨{
    space := ULift.{u} S
    point := point
    path := path
    zero := fun e => congrArg h (Subtype.ext (zero e))
    one := fun e => congrArg h (Subtype.ext (one e))
    pinj := ?_
    away := ?_
    disj := ?_
    cover := ?_ }⟩
  · intro i j he
    have eq : a i i = a j i := congrArg (fun z : S => z.val.1 i) (h.injective he)
    by_contra hn
    simp [a,hn] at eq
  · intro e t i he
    have eq : (q e t).2 e = 0 := congrArg (fun z : S => z.val.2 e) (h.injective he)
    rw [axis] at eq
    exact ends t (congrArg Prod.fst eq)
  · intro e f s t hs0 hs1 he
    have eq : (q e s).2 e = (q f t).2 e := congrArg (fun z : S => z.val.2 e) (h.injective he)
    have nz : u s ≠ 0 := fun h => (ends s h).elim hs0 hs1
    rw [axis] at eq
    have ef : e = f := by
      by_contra hn
      rw [off hn] at eq
      exact nz (congrArg Prod.fst eq)
    subst f
    rw [axis] at eq
    obtain ⟨hu,ht⟩ := Prod.mk.inj eq
    rw [← hu] at ht
    exact ⟨rfl,Subtype.ext (mul_left_cancel₀ nz ht)⟩
  · intro x
    obtain ⟨⟨y,hy⟩,rfl⟩ := h.surjective x
    rcases hy with ⟨i,rfl⟩|hy
    · exact .inl ⟨i,rfl⟩
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp hy
      exact .inr ⟨e,t,rfl⟩

end WhiteheadDirect
