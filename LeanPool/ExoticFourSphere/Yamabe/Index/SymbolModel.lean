/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import LeanPool.ExoticFourSphere.Yamabe.Rn.Coordinates
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.QuaternionBasic

/-!
# Mock symbol models

Keep track only of the principal symbol in orthonormal frames and
the two clutching maps in terms of a unit quaternion. This lets us
derive index identities by largely pointwise algebra.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Index

open Monopole

/-- Model for a pair of bundles (source, target) and a symbol. -/
structure SymbolModel (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- Source action of `SymbolModel`, of type `Sp1 → (E ≃L[ℝ] E)`. -/
  sourceAction : Sp1 → (E ≃L[ℝ] E)
  /-- Target action of `SymbolModel`, of type `Sp1 → (F ≃L[ℝ] F)`. -/
  targetAction : Sp1 → (F ≃L[ℝ] F)
  /-- Symbol of `SymbolModel`, of type `Rn 4 → E →L[ℝ] F`. -/
  symbol : Rn 4 → E →L[ℝ] F

namespace SymbolModel

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable (m : SymbolModel E F) (n : SymbolModel G H)

/-- Compatibility with the symbol. -/
def Sym (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) : Prop :=
  ∀ v x, n.symbol v (a x) = b (m.symbol v x)

/-- Equivalence via a single constant intertwiner. -/
def Test : Prop :=
  ∃ a b, m.Sym n a b ∧
    (∀ u x, n.sourceAction u (a x) = a (m.sourceAction u x)) ∧
    (∀ u y, n.targetAction u (b y) = b (m.targetAction u y))

/-- Direct sum. -/
def prod : SymbolModel (E × G) (F × H) where
  sourceAction u := ContinuousLinearEquiv.prodCongr (m.sourceAction u) (n.sourceAction u)
  targetAction u := ContinuousLinearEquiv.prodCongr (m.targetAction u) (n.targetAction u)
  symbol v := (m.symbol v).prodMap (n.symbol v)

theorem prod_src (u : Sp1) :
    (m.prod n).sourceAction u =
      ContinuousLinearEquiv.prodCongr (m.sourceAction u) (n.sourceAction u) := rfl

theorem prod_tgt (u : Sp1) :
    (m.prod n).targetAction u =
      ContinuousLinearEquiv.prodCongr (m.targetAction u) (n.targetAction u) := rfl

theorem prod_sig (v : Rn 4) :
    (m.prod n).symbol v = (m.symbol v).prodMap (n.symbol v) := rfl

@[simp] theorem prod_src_apply (u : Sp1) (x : E × G) :
    (m.prod n).sourceAction u x = (m.sourceAction u x.1, n.sourceAction u x.2) := rfl

@[simp] theorem prod_tgt_apply (u : Sp1) (y : F × H) :
    (m.prod n).targetAction u y = (m.targetAction u y.1, n.targetAction u y.2) := rfl

@[simp] theorem prod_sig_apply (v : Rn 4) (x : E × G) :
    (m.prod n).symbol v x = (m.symbol v x.1, n.symbol v x.2) := rfl

end SymbolModel

end Yamabe.Index

end

end ExoticFourSphere
