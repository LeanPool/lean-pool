/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flow.Test
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Flows: desks, contexts, costs and laws -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Flow

/-- A flow: a weighted vertex type with ports, desks with finite nonempty symbol types and heights,
and a cost function on tests. -/
structure Flow where
  /-- The type of vertices of the flow. -/
  V : Type
  /-- The real weight of each vertex. -/
  weight : V → ℝ
  /-- The ports at each vertex, including the `none` case. -/
  ports : Option V → Ports
  /-- The type of desks of the flow. -/
  Desk : Type 1
  /-- The symbol type of each desk, finite and nonempty. -/
  Sym : Desk → Type
  [inh (d) : Nonempty (Sym d)]
  [fin (d) : Finite (Sym d)]
  /-- The real height of each desk. -/
  ht : Desk → ℝ
  /-- Cost on arbitrary finite lists of desks.
  Use `Ctx.Q` for a bundled interface. -/
  cost (v : Option V) (I : Type) [Fintype I] (d : I → Desk) (Ω : Type)
    (symbols : Ω ≃ ∀ i, Sym (d i))
    (starts : I → ℝ) (t : Test (ports v) Ω) : ℝ

namespace Flow

attribute [instance] inh fin

/-- A context of `F`: a finite family of desks together with an outcome type equivalent to the
product of their symbols. -/
structure Ctx (F : Flow) where
  /-- The finite index type of the desks in the context. -/
  I : Type
  [fintype : Fintype I]
  /-- The desk of `F` at each index of the context. -/
  desk : I → F.Desk
  /-- The outcome type of the context. -/
  Ω : Type
  /-- The equivalence between outcomes and the product of the symbol types of the desks. -/
  symbols : Ω ≃ ∀ i, F.Sym (desk i)

attribute [instance] Ctx.fintype

variable {F : Flow}

namespace Ctx

variable (c c' : Ctx F)

instance : Nonempty c.Ω := c.symbols.nonempty_congr.mpr inferInstance
instance : Finite c.Ω := Finite.of_equiv _ c.symbols.symm

/-- The symbol at desk `i` of the outcome `x`. -/
def sym (i : c.I) (x : c.Ω) : F.Sym (c.desk i) := c.symbols x i

/-- The cost of the test `t` in the context `c` at vertex `v`, with start times `s`. -/
def Q (v) (s : c.I → ℝ) (t : Test (F.ports v) c.Ω) : ℝ :=
  F.cost v c.I c.desk c.Ω c.symbols s t

/-- The entropy of a function `f` on outcomes: the cost at no vertex of the exact depth-1 read of
`f`. -/
def ent {A : Type} (f : c.Ω → A) : ℝ :=
  c.Q none 0 (.exact 1 f)

/-- The total height of the context: the sum of desk heights. -/
def height : ℝ := ∑ i, F.ht (c.desk i)

/-- The exact symbols each available free at the respective starts. -/
def reveals {P : Ports} (s : c.I → ℝ) : Test P c.Ω :=
  ∑ i, Test.exact (s i) (c.sym i)

/-- The context whose outcomes are all assignments of symbols to the desks in the family `d`. -/
abbrev ofFamily {I : Type} [Fintype I] (d : I → F.Desk) : Ctx F where
  I := I
  desk := d
  Ω := ∀ i, F.Sym (d i)
  symbols := .refl _

/-- The context consisting of the single desk `d`. -/
abbrev single (d : F.Desk) : Ctx F where
  I := Unit
  desk := fun _ ↦ d
  Ω := F.Sym d
  symbols := {
    toFun x _ := x
    invFun y := y ()
    left_inv _ := rfl
    right_inv _ := rfl
  }

/-- The product context of `c` and `c'`, with desks indexed by the disjoint union. -/
abbrev prod : Ctx F where
  I := c.I ⊕ c'.I
  desk := Sum.elim c.desk c'.desk
  Ω := c.Ω × c'.Ω
  symbols := (c.symbols.prodCongr c'.symbols).trans
    (Equiv.sumPiEquivProdPi (fun i ↦ F.Sym (Sum.elim c.desk c'.desk i))).symm

/-- The context indexed by pairs, combining a family of contexts `d j`. -/
abbrev pi {J : Type} [Fintype J] (d : J → Ctx F) : Ctx F where
  I := Σ j, (d j).I
  desk := fun i ↦ (d i.1).desk i.2
  Ω := ∀ j, (d j).Ω
  symbols := (Equiv.piCongrRight fun j ↦ (d j).symbols).trans
    (Equiv.piCurry (fun j i ↦ F.Sym ((d j).desk i))).symm

/-- Entropy of the former dominated by the latter, with arbitrary independent spectator. -/
def Dom {A : Type} (f : c.Ω → A) (c' : Ctx F) (g : c'.Ω → A) : Prop :=
  Set.range f ⊆ Set.range g ∧
  ∀ (z : Ctx F) {B : Type} (h : A → z.Ω → B),
    (c.prod z).ent (fun p ↦ h (f p.1) p.2) ≤
      (c'.prod z).ent (fun p ↦ h (g p.1) p.2)

end Ctx

/-- The entropy of the desk `d`: the entropy of the identity function in its single-desk context. -/
def e (F : Flow) (d : F.Desk) : ℝ := (Ctx.single d).ent id

/-- A packet of `F` valued in `A`: a desk with an injective signal from its symbols into `A`. -/
structure Packet (F : Flow) (A : Type) where
  /-- The desk of the packet. -/
  desk : F.Desk
  /-- The injective signal from the symbols of the desk into `A`. -/
  signal : F.Sym desk → A
  inj : Function.Injective signal

/-- A finite selection of distinct places and their requested observation depths. -/
structure Request (F : Flow) where
  /-- The finite set of distinct places that are requested. -/
  places : Finset F.V
  /-- The observation depth at each place, nonnegative on the requested places. -/
  depth : F.V → ℝ
  ok : ∀ v ∈ places, 0 ≤ depth v

/-- The rebate of a request in `c` for `f`: the weighted sum over places of depth times entropy
minus the exact-read cost. -/
def Request.rebate (r : Request F) (c : Ctx F) {A : Type} (f : c.Ω → A) : ℝ :=
  ∑ v ∈ r.places, F.weight v *
    (r.depth v * c.ent f - c.Q (some v) 0 (.exact (r.depth v) f))

/-- The kernel and (possibly blocked) image guarantees of grading. -/
structure Grade (d : F.Desk) {A : Type} (f : F.Sym d → A) (r : Request F) (ε : ℝ) where
  /-- The finite nonempty index type of the blocks in the grading. -/
  I : Type
  [fintype : Fintype I]
  [inh : Nonempty I]
  /-- The kernel packet, whose signal takes values in the symbols of `d`. -/
  k : Packet F (F.Sym d)
  /-- The image packet, whose signal takes tuples in `A` indexed by `I`. -/
  y : Packet F (I → A)
  k_dom : (Ctx.single k.desk).Dom k.signal (Ctx.single d) id
  k_entropy : F.e k.desk = F.e d - (Ctx.single d).ent f
  k_trivial : (Ctx.single k.desk).ent (f ∘ k.signal) = 0
  y_dom : (Ctx.single y.desk).Dom y.signal
    (.ofFamily (fun _ : I ↦ d)) (fun w i ↦ f (w i))
  y_entropy : F.e y.desk = Fintype.card I * (Ctx.single d).ent f
  budget :
    F.ht k.desk + F.ht y.desk / (Fintype.card I : ℝ) + r.rebate (Ctx.single d) f ≤
    F.ht d + ε

attribute [instance] Grade.fintype Grade.inh

/-- The laws of a flow: nonnegative weights and heights, vanishing cost on the empty test, and
monotonicity, product and further cost axioms. -/
class Laws (F : Flow) : Prop where
  weight_nonneg (v) : 0 ≤ F.weight v
  ht_nonneg (d) : 0 ≤ F.ht d

  empty (c : Ctx F) (v s) : c.Q v s 0 = 0

  /-- Monotonicity and free recovery. See `Test.Can`. -/
  mono (c : Ctx F) (v s) {t u} :
    t ≤ u + c.reveals s → c.Q v s t ≤ c.Q v s u

  prod (c c' : Ctx F) (v s s') (t : Test (F.ports v) c.Ω) (t' : Test (F.ports v) c'.Ω) :
    (c.prod c').Q v (Sum.elim s s') (t.pull Prod.fst + t'.pull Prod.snd) =
    c.Q v s t + c'.Q v s' t'

  /-- Symmetry under reindexing the contexts. -/
  reindex (c c' : Ctx F) (a : c.I ≃ c'.I) (b : c.Ω ≃ c'.Ω)
    (ha : ∀ i, c.desk i = c'.desk (a i))
    (hb : ∀ i x, cast (congrArg F.Sym (ha i)) (c.sym i x) = c'.sym (a i) (b x))
    (v s') (t' : Test (F.ports v) c'.Ω) :
    c.Q v (s' ∘ a) (t'.pull b) = c'.Q v s' t'

  ready (c : Ctx F) (v) {s s'} (h : s ≤ s') (t) :
    c.Q v s (t + c.reveals s') =
    c.Q v s' t + ∑ i, (s' i - s i) * F.e (c.desk i)

  convex (c : Ctx F) (v) (s : ℝ → c.I → ℝ)
    (hs : ∀ i, (∀ x, s x i = s 0 i + x) ∨ (∀ x, s x i = s 0 i))
    (t u : Test (F.ports v) c.Ω) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ c.Q v (s x) (t + u.shift x))

  aligned (c : Ctx F) (v) (d : ℝ) (hd : 0 ≤ d) {A : Type} (f : c.Ω → A) :
    c.Q v 0 (.exact d f) ≤ d * c.ent f

  size (c : Ctx F) {A : Type} (f : c.Ω → A) :
    c.ent f ≤ Real.log (Nat.card (Set.range f))

/-- A good flow: one satisfying the laws that also has fresh packets, packing of functions, and
grading. -/
class Good (F : Flow) : Prop extends Laws F where
  fresh (A : Type) [Nonempty A] [Finite A] :
    ∃ p : Packet F A, Function.Surjective p.signal ∧
      F.ht p.desk = 0 ∧ F.e p.desk = Real.log (Nat.card A)

  pack (c : Ctx F) {A : Type} (f : c.Ω → A) :
    ∃ p : Packet F A, (Ctx.single p.desk).Dom p.signal c f ∧
      F.e p.desk = c.ent f ∧ F.ht p.desk ≤ c.height

  grade (d : F.Desk) {A : Type} (f : F.Sym d → A) (r : Request F) (ε : ℝ) (h : 0 < ε) :
    Nonempty (Grade d f r ε)

end Flow
end OAI.NumberTheory.RankCircuits
