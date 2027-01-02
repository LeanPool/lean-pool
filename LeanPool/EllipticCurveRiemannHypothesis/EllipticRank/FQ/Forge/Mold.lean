/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Forge.Panel
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.API.Same

/-! # Molds and their operations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine

/-- Local specification: a query block and a prospective output. -/
structure Mold (F : Frame) (v : V F) (a : Shape F.g) where
  /-- The query block over the token symbols and the ports of the mode `v`. -/
  block : Block F.C.tokens.Sym (F.K.ports v)
  /-- The prospective output label of the shape `a` for each point of the block. -/
  out : block.c.Ω → a.Label

variable {F : Frame} {v : V F} {a b : Shape F.g}

namespace Mold

variable (x : Mold F v a)

/-- The mold of `b` with the same block as `x` and output composed with `liftHom f`. -/
@[implicit_reducible] def map (f : a.Hom b) : Mold F v b :=
  ⟨x.block, liftHom f ∘ x.out⟩

/-- The product mold of `x` and `y`, with product block and paired outputs. -/
@[implicit_reducible] def pair (y : Mold F v b) : Mold F v (a.prod b) :=
  ⟨x.block.prod y.block, fun s i => (x.out s.1 i,y.out s.2 i)⟩

/-- The mold `x` with its block test increased by the test `t` pulled back along the output. -/
@[implicit_reducible] def stamp (t : Test (F.K.ports v) a.Label) : Mold F v a :=
  ⟨{ x.block with t := x.block.t + t.pull x.out }, x.out⟩

/-- The mold `x` stamped with the exact test at the hurdle for `liftHom f`. -/
@[implicit_reducible] def ker (f : a.Hom b) :=
  x.stamp (.exact (hurdle F v) (liftHom f))

/-- The block of `x` stamped with the exact test at the hurdle for the identity. -/
@[implicit_reducible] def lock :=
  (x.stamp (.exact (hurdle F v) id)).block

/-- Identify by reindexing and test equivalence. -/
def Same (y : Mold F v a) :=
  ∃ r : Ctx.Reindex x.block.c y.block.c,
    (∀ i, x.block.s i = y.block.s (r.a i)) ∧
    Ties x.block.t (y.block.t.pull r.b) ∧
    ∀ s, x.out s = y.out (r.b s)

@[refl] theorem Same.refl : Same x x :=
  ⟨.refl _,fun _ => rfl,by simpa [Ctx.Reindex.refl] using Ties.refl x.block.t,fun _ => rfl⟩

namespace Same
variable {x y z : Mold F v a}

theorem block (h : x.Same y) : x.block.Same y.block :=
  let ⟨r,s,t,_⟩ := h; ⟨r,s,t.le,t.ge⟩

theorem trans (h : x.Same y) (k : y.Same z) : x.Same z := by
  obtain ⟨r,s,t,u⟩ := h; obtain ⟨r',s',t',u'⟩ := k
  refine ⟨r.trans r',fun i => (s i).trans (s' _),?_,fun i => (u i).trans (u' _)⟩
  have g := t.trans (t'.pull _); rw [Test.pull_pull] at g; exact g

theorem map (h : x.Same y) (f : a.Hom b) : (x.map f).Same (y.map f) :=
  let ⟨r,s,t,u⟩ := h; ⟨r,s,t,fun i => congrArg (liftHom f) (u i)⟩

theorem stamp (h : x.Same y) (p) : (x.stamp p).Same (y.stamp p) := by
  obtain ⟨r,s,t,u⟩ := h
  refine ⟨r,s,?_,u⟩
  simp only [Mold.stamp,Test.add_pull,Test.pull_pull,show y.out ∘ r.b = x.out from (funext u).symm]
  exact t.add (.refl _)

theorem ker (h : x.Same y) (f : a.Hom b) : (x.ker f).Same (y.ker f) := h.stamp _

theorem lock (h : x.Same y) : x.lock.Same y.lock := (h.stamp _).block

theorem pair {x' y' : Mold F v b} (h : x.Same y) (k : x'.Same y') :
    (x.pair x').Same (y.pair y') := by
  obtain ⟨r,s,t,u⟩ := h; obtain ⟨r',s',t',u'⟩ := k
  refine ⟨r.prod r',by
      rintro (_|_)
      · exact s _
      · exact s' _,?_,
    fun p => funext fun i => Prod.ext (congrFun (u _) i) (congrFun (u' _) i)⟩
  simp only [Mold.pair,Block.prod,Test.add_pull,Test.pull_pull]
  apply Ties.add
  · have g := t.pull (Prod.fst (β:=x'.block.c.Ω)); rw [Test.pull_pull] at g; exact g
  · have g := t'.pull (Prod.snd (α:=x.block.c.Ω)); rw [Test.pull_pull] at g; exact g

end Same

end Mold

/-- Read active output channel. -/
def printOut (F : Frame) {a : Shape F.g} : V F → Amp (port F a) → a.Label
  | none => Prod.fst
  | some _ => Prod.snd

theorem printOut_wire (v : V F) (f : a.Hom b) (u : Amp (port F a)) :
    printOut F v (wire F f u) = liftHom f (printOut F v u) := by cases v <;> rfl

theorem ping_eye (a : Shape F.g) (v : V F) :
    ping (eye F a) 0 v = Test.exact (hurdle F v) (printOut F v) := by
  cases v
  · rfl
  · rw [ping_eye_some,add_zero]; rfl

namespace Assign

variable {X : Material F} (p : Assign X) (v : V F)
    (g : (letters F).Guard) (x : (letters F).Expr (port F a))

open scoped Classical in
/-- Forget naming and expression syntax: a plain query and output. -/
@[implicit_reducible] def mold : Mold F v a :=
  ⟨⟨X.c,X.s,(p.panel v g).pull X.code⟩, printOut F v ∘ p.render x ∘ X.code⟩

open scoped Classical in
theorem mold_map (f : a.Hom b) :
    p.mold v g (Alphabet.Expr.map (route F f) x) = (p.mold v g x).map f := by
  simp [mold,Mold.map,Function.comp_def,printOut_wire]

open scoped Classical in
theorem mold_ker (f : a.Hom b) :
    (p.mold v (g ∪ {⟨_,eye F b,0,Alphabet.Expr.map (route F f) x⟩}) x).Same
      ((p.mold v g x).ker f) := by
  refine ⟨.refl _,fun _ => rfl,?_,fun _ => rfl⟩
  simp only [mold,Mold.ker,Mold.stamp,Ctx.Reindex.refl,Equiv.coe_refl,Test.pull_id]
  refine ((p.panel_union v g _).pull X.code).trans ?_
  simp only [panel_single, probe, ping_eye, render_map, AddMonoidHom.coe_comp, Function.comp_def,
      Test.exact_pull, printOut_wire, LinearMap.toAddMonoidHom_coe, Test.add_pull]
  exact .refl _

open scoped Classical in
theorem mold_lock :
    (p.mold v (g ∪ {⟨_,eye F a,0,x⟩}) x).block.Same (p.mold v g x).lock := by
  refine ⟨.refl _,fun _ => rfl,?_⟩
  have e := (p.panel_union v g {⟨_,eye F a,0,x⟩}).pull X.code
  simp only [panel_single,probe,ping_eye,Test.add_pull,Test.exact_pull] at e
  simp only [mold,Mold.lock,Mold.stamp,Ctx.Reindex.refl,Equiv.coe_refl,Test.pull_id]
  exact ⟨e.le,e.ge⟩

end Assign
end OAI.NumberTheory.EllipticRank.Forge
