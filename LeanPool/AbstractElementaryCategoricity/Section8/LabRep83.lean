/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.LabLang83

/-!
# Lemma 8.3: representation positions and the chart of a closed set

"For each element of a chart choose a representing label and its finite list of positions."
For `X = E(emb)(E(J)) ⊆ E(Jp)` we choose, for each element of `X`, a label and increasing
positions in `J`.  A set `S` closed under the labels restricted to `X` and containing the
skeleton points at the chosen positions of its `X`-elements satisfies `S ∩ X = F(J_S)`, where
`J_S` is the chart of `S` (the positions whose skeleton points lie in `S`): both directions of
generation.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace AEC
namespace Lab83

variable {K : AbstractElementaryClass.{u}} {E : OrderPresentation K}
  {J Jp : Type u} [LinearOrder J] [Nonempty J] [LinearOrder Jp] [Nonempty Jp] (emb : J ↪o Jp)

/-- The chosen representation of an element of `E(J)` through `emb`. -/
theorem rep_exists (x : (E.obj J).carrier) :
    ∃ (n : ℕ) (a : (labLang E).Functions n) (p : Fin n → J), StrictMono p ∧
      labFun a (fun k => E.skeleton (emb (p k))) = E.map emb x :=
  map_label_value emb x

/-- Arity of the chosen representation. -/
noncomputable def repN (x : (E.obj J).carrier) : ℕ := (rep_exists emb x).choose

/-- Label of the chosen representation. -/
noncomputable def repA (x : (E.obj J).carrier) : (labLang E).Functions (repN emb x) :=
  (rep_exists emb x).choose_spec.choose

/-- Positions of the chosen representation. -/
noncomputable def repP (x : (E.obj J).carrier) : Fin (repN emb x) → J :=
  (rep_exists emb x).choose_spec.choose_spec.choose


/-- The chart of a set `S ⊆ E(Jp)`: positions of `J` whose skeleton points lie in `S`. -/
def chart (S : Set (E.obj Jp).carrier) : Set J := {j | E.skeleton (emb j) ∈ S}

/-- The chart order embedding `J_S ↪o Jp`. -/
def chartEmb (S : Set (E.obj Jp).carrier) : chart emb S ↪o Jp :=
  (OrderEmbedding.subtype _).trans emb


/-- The language of representation positions: unary symbols `rep_i`, `i : ℕ`. -/
def repLang : Language.{u, u} where
  Functions n := {_i : ULift.{u} ℕ // n = 1}
  Relations _ := PEmpty

open Classical in
/-- `rep_i y`: the `i`-th chosen representation position (as a skeleton point) of `y ∈ X`;
`y` itself otherwise. -/
noncomputable def repFun (i : ℕ) (y : (E.obj Jp).carrier) : (E.obj Jp).carrier :=
  if h : ∃ x, E.map emb x = y then
    if hi : i < repN emb h.choose then E.skeleton (emb (repP emb h.choose ⟨i, hi⟩)) else y
  else y


end Lab83
end AEC
