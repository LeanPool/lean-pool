/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section4.DesignatedTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:258-260
- step: the frozen record and the valid configurations of the proof of Lemma 12.5: tile colours of
  the tiled order, its rational fibres, exceptional fibres, the frozen set F, the designated colour
  family of the parts J_A, and the configurations whose nonfrozen part in each strict cut of F and
  tile is an ordinal interval times ℚ (definitions only).
- excerpt: aec.tex 4738 "Call an old fiber exceptional if it contains a position of T, or if some
  added position of T ~J has old fiber positions strictly below and strictly above it." 4740
  "Freeze the entire initial order J₀, every rational position of every exceptional fiber, and all
  positions of T." 4744 "For a fixed frozen record, retain only ordinal vectors giving valid
  configurations of the displayed tiled form."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

namespace TiledTesting

variable {J₀ : Type u} {m : ℕ} {H : Fin m → Type u}

/-- The colour of a position of the tiled order: `0` on `J₀`, `i + 1` on tile `i`. -/
def tileCol (x : TiledOrder J₀ H) : Fin (m + 1) :=
  Sum.elim (fun _ => 0) (fun p => (ofLex p).1.succ) (ofLex x)

/-- The rational position `(h, q)` of the fibre `{h} × ℚ` of tile `i`. -/
def fib (i : Fin m) (h : H i) (q : ℚ) : TiledOrder J₀ H :=
  toLex (Sum.inr (toLex ⟨i, toLex (h, ULift.up q)⟩))

variable {L : Type u} [LinearOrder L] [LinearOrder J₀] [∀ i, LinearOrder (H i)]

/-- An old fibre `{h} × ℚ` of tile `i` is *exceptional* for a set `S` of positions when a
position of `S` lies in it or strictly between two of its positions. -/
def Exc (e : TiledOrder J₀ H ↪o L) (S : Set L) (p : Σ i, H i) : Prop :=
  ∃ q q' : ℚ, ∃ s ∈ S, e (fib p.1 p.2 q) ≤ s ∧ s < e (fib p.1 p.2 q')

/-- Frozen old positions: all of `J₀` and every rational position of every exceptional fibre. -/
def InFrozen (e : TiledOrder J₀ H ↪o L) (S : Set L) (x : TiledOrder J₀ H) : Prop :=
  ∀ p, ofLex x = Sum.inr p → Exc e S ⟨(ofLex p).1, (ofLex (ofLex p).2).1⟩

/-- The frozen set `F`: the positions of `S`, all of `J₀` and the exceptional fibres. -/
def frozenSet (e : TiledOrder J₀ H ↪o L) (S : Set L) : Set L :=
  S ∪ e '' {x | InFrozen e S x}

/-- The designated colour family of the parts `J_A`, `A ∈ 𝒜`: all labels, the colour `0` of
`J₀` and the colours of the tiles of `A`. -/
def designFam {lab : Type u} (𝒜 : Finset (Finset (Fin m))) : Set (Set lab × Set (Fin (m + 1))) :=
  {P | ∃ A ∈ 𝒜, P = (Set.univ, insert 0 (Fin.succ '' (↑A : Set (Fin m))))}

end TiledTesting

/-- **A valid configuration of the tiled form** with coloured frozen data `F` and ordinal vector
`v`: as `CLayout`, but the component of `I \ T` in a strict cut `c` of `T` and of colour `col`
is `v (c, col) × ℚ` with the lexicographic order (horizontal positions of nonexceptional fibres,
each with its full rational fibre). -/
structure RLayout {lab : Type u} {arity : lab → ℕ} {σ : Cardinal.{u}} {m : ℕ}
    (F : CFrozen lab arity σ m) (v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}) where
  /-- The index order supporting the relative test layout. -/
  I : Type u
  /-- The ambient order containing the layout and the retained support. -/
  L : Type u
  [ordI : LinearOrder I]
  [ordL : LinearOrder L]
  [neI : Nonempty I]
  /-- The placement of the test index order in the ambient order. -/
  e : I ↪o L
  /-- The placement of the fixed support in the ambient order. -/
  ιT : ↥F.F.T ↪o L
  /-- The color of each position in the test index order. -/
  κ : I → Fin m
  κ_mono : Monotone κ
  cover : ∀ x : L, x ∈ Set.range ιT ∨ x ∈ Set.range e
  base_iff : ∀ t, ιT t ∈ Set.range e ↔ t ∈ F.F.base
  base_col : ∀ (i : I) (t : ↥F.F.T) (ht : t ∈ F.F.base), e i = ιT t → κ i = F.col ⟨t, ht⟩
  comp : ∀ (c : LowerSet ↥F.F.T) (col : Fin m),
    Nonempty ({i : I // e i ∉ Set.range ιT ∧ OrderAmalgam.cut ιT (e i) = c ∧ κ i = col} ≃o
      ((v (c, col)).ToType ×ₗ ULift.{u} ℚ))

attribute [instance] RLayout.ordI RLayout.ordL RLayout.neI

namespace RLayout

variable {lab : Type u} {arity : lab → ℕ} {σ : Cardinal.{u}} {m : ℕ} {F : CFrozen lab arity σ m}

/-- The first placement of a tiled configuration. -/
@[reducible] def plc {v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : RLayout F v) :
    Placement lab arity W.I ↥F.F.A where
  J := W.L
  f := W.e
  z := fun a => SupportTerm.along W.ιT (F.F.z a)

/-- The second placement of a tiled configuration. -/
@[reducible] def plc' {v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}} (W : RLayout F v) :
    Placement lab arity W.I ↥F.F.A where
  J := W.L
  f := W.e
  z := fun a => SupportTerm.along W.ιT (F.F.z' a)

end RLayout

/-- The class of ordinal vectors of valid tiled configurations with frozen record `F` in which
the two candidate comparisons differ on some designated parameter query. -/
def rBadVector {K : AbstractElementaryClass.{u}} (E : OrderPresentation K) (D : StableDiagram K)
    {σ : Cardinal.{u}} {m : ℕ} (𝒜 : Set (Set E.lab × Set (Fin m)))
    (F : CFrozen E.lab E.arity σ m) (v : LowerSet ↥F.F.T × Fin m → Ordinal.{u}) : Prop :=
  ∃ W : RLayout F v, ¬ W.plc.AgreeOnTerms E D W.plc' {t | Designated 𝒜 W.κ t}

end
end AEC
