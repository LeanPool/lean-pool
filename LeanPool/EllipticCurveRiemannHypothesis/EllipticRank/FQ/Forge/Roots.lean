/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.SSA
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Exchange
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Join

/-! # Footprints of guards under sockets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

variable {z : Input}

open scoped Classical in
/-- Finite sets of keys of the alphabet `abc z`. -/
abbrev Foot (z : Input) := HFinset (keys (abc z))

open scoped Classical in
/-- The image of the key set `s` under renaming by `i` with zero shift. -/
@[internal] def printFoot (i : Socket (abc z)) (s : Foot z) : Foot z :=
  ★(s.image (Alphabet.Key.rename i 0))

open scoped Classical in
theorem printFoot_mem (i : Socket (abc z)) (s) (j : Key (abc z)) :
    j ∈ printFoot i s ↔ ∃ k : Key (abc z), k ∈ s ∧ k.rename i 0 = j := by
  standardize; simp

open scoped Classical in
theorem printFoot_mono (i : Socket (abc z)) {s t} (h : s ≤ t) :
    printFoot i s ≤ printFoot i t := by standardize with h; exact Finset.image_subset_image h

open scoped Classical in
theorem printFoot_range (i : Socket (abc z)) {s} {j : Key (abc z)} (h : j ∈ printFoot i s) :
    j.store ∈ i.range := by
  obtain ⟨k,_,rfl⟩ := (printFoot_mem ..).mp h; standardize; exact ⟨_,rfl⟩

open scoped Classical in
@[simp] theorem root_sup (g h : Guard (abc z)) :
    root (g ⊔ h) = root g ⊔ root h := by standardize; ext; simp [roots,or_and_right,exists_or]

variable {a : Target (abc z)}

open scoped Classical in
@[simp] theorem root_see (r : Sensor a) (d x) :
    root {see r d x} = x.support := by standardize; ext; simp [roots]

open scoped Classical in
theorem support_plug (i) (x : Expr a) :
    (plug i ⋆ₑ x).support ≤ printFoot i x.support := by
  intro j m; rw [printFoot_mem]; exact (x.mem_post i 0).mp m

open scoped Classical in
theorem root_plug (i) (g : Guard (abc z)) :
    root (plug i ▷ g) ≤ printFoot i (root g) := by
  have e := fun a (x : Expr (s := abc z) a) => support_plug i x
  standardize with e
  intro j m; obtain ⟨_,h,t⟩ := Finset.mem_biUnion.mp m
  obtain ⟨c,k,rfl⟩ := Finset.mem_image.mp h
  change j ∈ (Alphabet.post i 0 _ c.expr).support at t
  have r := @e c.target c.expr j (by simpa using t)
  obtain ⟨u,d,rfl⟩ := Finset.mem_image.mp r
  exact Finset.mem_image.mpr ⟨u,Finset.mem_biUnion.mpr ⟨c,k,by simpa using d⟩,rfl⟩

namespace Firing

variable {ω : Oracle.Eye} {v : Mode z} {x y : Bed z} {p : Firing x} {s t : Foot z}

open scoped Classical in
theorem Free.down (h : p.Free ω v s) (l : t ≤ s) : p.Free ω v t := by
  refine ⟨h.mirror,h.ok,fun q k => ?_⟩
  obtain ⟨f,hf,r⟩ := h.lifts q k
  exact ⟨f,hf,by standardize with r l; exact fun j m => r j (l m)⟩

variable (i : Socket (abc z))

open scoped Classical in
/-- The firing `p` precomposed with the zero-shift inner renaming along `i`. -/
@[internal] def inside (p : Firing x) : Firing x := ★(p.inner i 0)
open scoped Classical in
/-- The firing `p` with the zero-shift outer renaming along `i`. -/
@[internal] def outside (p : Firing x) : Firing x := ★(p.outer i 0)

open scoped Classical in
theorem Ok.inside (h : p.Ok ω v) : (p.inside i).Ok ω v := by
  have e : p.inside i = p.cross (Socket.id _) i 0 := by
    standardize; funext j
    have e := Assign.outer_rename (p.inner i 0) (.refl _) 0 j
    unfold Alphabet.Key.rename at e; rw [add_zero] at e; exact e.symm
  rw [e]; exact h.cross _ _ z.G.mod_zero le_rfl

open scoped Classical in
theorem Ok.outside (h : p.Ok ω v) : (p.outside i).Ok ω v := by
  have e : p.outside i = p.cross i (Socket.id _) 0 := by
    standardize; congr 1
    funext j; unfold Assign.inner Alphabet.Key.rename; rw [add_zero]; rfl
  rw [e]; exact h.cross _ _ z.G.mod_zero le_rfl

open scoped Classical in
theorem Free.outside (h : p.Free ω v s) : (p.outside i).Free ω v (printFoot i s) := by
  refine ⟨h.mirror,h.ok.outside _, fun q k => ?_⟩
  obtain ⟨f,hf,r⟩ := h.lifts _ (k.inside i)
  refine ⟨f,hf,?_⟩
  standardize with r; intro j m
  obtain ⟨j,n,rfl⟩ := Finset.mem_image.mp m
  simp only [Assign.pre,Assign.outer_rename]
  exact r j n

open scoped Classical in
/-- The join over the range of `i` of the outside of `p` along `i` and the outside of `q` along `j`.
-/
@[internal] def stitch (j) (p : Firing x) (q : Firing y) :=
  join i.range (p.outside i) (q.outside j)

open scoped Classical in
/-- Combine assignments free on footprints, apart socket relocations. -/
theorem Free.stitch {q : Firing y} (h : p.Free ω v s) (k : q.Free ω v t)
    {i j} (a : i.Apart j) :
    (stitch i j p q).Free ω v (printFoot i s ⊔ printFoot j t) := by
  refine (h.outside _).join _ (k.outside _) (fun u m => ?_)
  rcases mem_sup.mp m with l|l
  · exact ⟨fun _ => l,fun n => (n (printFoot_range i l)).elim⟩
  · have e := a.symm (printFoot_range j l)
    exact ⟨fun n => ((show u.store ∉ i.range from by simpa using e) n).elim,fun _ => l⟩

end Firing
end OAI.NumberTheory.EllipticRank.Forge
