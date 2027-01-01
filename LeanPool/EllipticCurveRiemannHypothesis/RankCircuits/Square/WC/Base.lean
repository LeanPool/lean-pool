/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.Roof
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Finite
public import LeanPool.EllipticCurveModularity.RankCircuits.Cash.Field

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Image

/-! # Bundles of a curve -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX

variable {G : Scale}

/-- Work curve data. A `Bundle` is a label for a cold object and family
of hot objects; its *mark* (shadow degree) is to be clipped. Structural
arrows relate cold maps to families of hot maps. -/
structure Curve {κC : HX.Sig G} (C : HX G κC) {κH : HX.Sig G} (H : HX G κH) (t : Roof G) where
  /-- The type of bundles over a cold object with a family of hot objects indexed by primes. -/
  Bundle : C.Obj → (HPrime → H.Obj) → Type 1
  /-- The space in which the laws on bundle types are taken. -/
  space : Space.{2}
  [law : ∀ X X', Law (Bundle X X') space]
  /-- The mark, or shadow degree, of a bundle on each subobject of `X`. -/
  mark' {X X'} : Bundle X X' → X.Sub → G.R
  /-- The reduction of a subobject of `X` to a subobject of `X' p` via the bundle. -/
  red' {X X'} : Bundle X X' → (p : HPrime) → X.Sub → (X' p).Sub
  /-- The product of two bundles, over the product cold and hot objects. -/
  prod' {X Y X' Y'} : Bundle X X' → Bundle Y Y' →
    Bundle (X ×ₕ Y) (fun p => X' p ×ₕ Y' p)
  /-- The relation that a cold map and a family of hot maps form an arrow of bundles. -/
  Arrow' {X Y X' Y'} : Bundle X X' → Bundle Y Y' →
    (X ⟶ₕ Y) → (∀ p, X' p ⟶ₕ Y' p) → Prop
  [allLegal : ∀ X X', AllLegal (Bundle X X')]
  legal_hot' {X X'} : Bundle X X' → Legal X'
  legal_mark' : Legal @mark'
  legal_red' : Legal @red'
  legal_prod' : Legal @prod'

  fertile : C.Wealth
  warm : H.Wealth
  reward_mark' {I : NSA.Obj.{3}} {X : I → C.Obj} {X' : I → HPrime → H.Obj}
      {a : ∀ i, Bundle (X i) (X' i)} {U : ∀ i, (X i).Sub} :
    Petit X → Petit X' → Petit a → Richly U →
    Reward (fun i => mark' (a i) (U i))
  rich_red' {I : NSA.Obj.{3}} {X : I → C.Obj} {X' : I → HPrime → H.Obj}
      {a : ∀ i, Bundle (X i) (X' i)} {p : I → HPrime} {U : ∀ i, (X i).Sub} :
    Petit X → Petit X' → Petit a → Petit p → Richly U →
    Richly (fun i => red' (a i) (p i) (U i))

attribute [instance] Curve.law Curve.allLegal

variable {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G}

section
variable {W : Curve C H t}
  {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

namespace Curve.Bundle

/-- The mark of a bundle, a function from subobjects of `X` to `G.R`. -/
def mark (a : W.Bundle X X') : X.Sub → G.R := W.mark' a
/-- The reduction at each prime `p` of a subobject of `X` to a subobject of `X' p`. -/
def red (a : W.Bundle X X') : (p : HPrime) → X.Sub → (X' p).Sub := W.red' a

/-- The product bundle of two bundles. -/
def prod (a : W.Bundle X X') (b : W.Bundle Y Y') :
    W.Bundle (X ×ₕ Y) (fun p => X' p ×ₕ Y' p) := W.prod' a b

/-- The arrow relation of the bundles between a map `X ⟶ₕ Y` and a family of maps `X' p ⟶ₕ Y' p`. -/
def Arrow (a : W.Bundle X X') (b : W.Bundle Y Y') :
    (X ⟶ₕ Y) → (∀ p, X' p ⟶ₕ Y' p) → Prop := W.Arrow' a b

theorem legal_hot (a : W.Bundle X X') : Legal X' := W.legal_hot' a

@[legal] theorem legal_mark : Legal (@mark G _ C _ H t W) := W.legal_mark'
@[legal] theorem legal_red : Legal (@red G _ C _ H t W) := W.legal_red'
@[legal] theorem legal_prod : Legal (@prod G _ C _ H t W) := W.legal_prod'

variable {I : NSA.Obj.{3}} {A : I → C.Obj} {B : I → HPrime → H.Obj}
  {a : ∀ i, W.Bundle (A i) (B i)} {U : ∀ i, (A i).Sub}

@[rich] theorem reward_mark : Petit A → Petit B → Petit a → Richly U →
    Reward (fun i => (a i).mark (U i)) :=
  W.reward_mark'

@[rich] theorem rich_red {p : I → HPrime} :
    Petit A → Petit B → Petit a → Petit p → Richly U →
    Richly (fun i => (a i).red (p i) (U i)) :=
  W.rich_red'

end Curve.Bundle
end

/-- `×ᵥ` is infix notation for `Curve.Bundle.prod`, the product of curve bundles. -/
scoped infixr:35 " ×ᵥ " => Curve.Bundle.prod

namespace Curve

/-- Elementary laws. -/
class Sound (W : Curve C H t) : Prop where
  mod_dim {X X'} (a : W.Bundle X X') : t.r.Mod X.dim
  mark_bot {X X'} (a : W.Bundle X X') : a.mark ⊥ = 0
  mark_top {X X'} (a : W.Bundle X X') : t.r.Mod (a.mark ⊤)
  mark_upper {X X'} (a : W.Bundle X X') (U : X.Sub) :
    t.r.Mod (max (a.mark U) 0)
  red_top {X X'} (a : W.Bundle X X') {p} : p ∈ t.primes → a.red p ⊤ = ⊤
  dim_red {X X'} (a : W.Bundle X X') {p} : p ∈ t.primes → ∀ U,
    (a.red p U).dim = G.res t.bar * U.dim
  red_mono {X X'} (a : W.Bundle X X') {p} : p ∈ t.primes → Monotone (a.red p)
  arrow_zero {X Y X' Y'} (a : W.Bundle X X') (b : W.Bundle Y Y') :
    a.Arrow b 0 (fun _ => 0)
  arrow_add {X Y X' Y'} {a : W.Bundle X X'} {b : W.Bundle Y Y'} {f g f' g'} :
    a.Arrow b f f' → a.Arrow b g g' → a.Arrow b (f+g) (fun p => f' p + g' p)
  arrow_neg {X Y X' Y'} {a : W.Bundle X X'} {b : W.Bundle Y Y'} {f f'} :
    a.Arrow b f f' → a.Arrow b (-f) (fun p => -(f' p))
  arrow_id {X X'} (a : W.Bundle X X') :
    a.Arrow a (Hom.id _) (fun _ => Hom.id _)
  arrow_comp {X Y Z X' Y' Z'} {a : W.Bundle X X'} {b : W.Bundle Y Y'}
      {c : W.Bundle Z Z'} {f g f' g'} :
    b.Arrow c g g' → a.Arrow b f f' →
    a.Arrow c (g.comp f) (fun p => (g' p).comp (f' p))
  arrow_inl {X Y X' Y'} (a : W.Bundle X X') (b : W.Bundle Y Y') :
    a.Arrow (a ×ᵥ b) (Hom.inl X Y) (fun _ => Hom.inl _ _)
  arrow_inr {X Y X' Y'} (a : W.Bundle X X') (b : W.Bundle Y Y') :
    b.Arrow (a ×ᵥ b) (Hom.inr X Y) (fun _ => Hom.inr _ _)
  arrow_fst {X Y X' Y'} (a : W.Bundle X X') (b : W.Bundle Y Y') :
    (a ×ᵥ b).Arrow a (Hom.fst X Y) (fun _ => Hom.fst _ _)
  arrow_snd {X Y X' Y'} (a : W.Bundle X X') (b : W.Bundle Y Y') :
    (a ×ᵥ b).Arrow b (Hom.snd X Y) (fun _ => Hom.snd _ _)
  arrow_red {X Y X' Y'} {a : W.Bundle X X'} {b : W.Bundle Y Y'} {f f'} :
    a.Arrow b f f' → ∀ {p}, p ∈ t.primes → ∀ U,
    (f' p).image (a.red p U) ≤ b.red p (f.image U)

namespace Bundle

export Sound (mod_dim mark_bot mark_top mark_upper red_top dim_red red_mono
  arrow_zero arrow_id arrow_inl arrow_inr arrow_fst arrow_snd)

namespace Arrow

alias add := Sound.arrow_add
alias neg := Sound.arrow_neg
alias comp := Sound.arrow_comp
alias red := Sound.arrow_red

end Arrow

attribute [simp] Sound.mark_bot

end Bundle
end Curve
end OAI.NumberTheory.RankCircuits.Square
