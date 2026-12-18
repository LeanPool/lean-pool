/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.GLComplementaryRank
public import LeanPool.AbstractElementaryCategoricity.Section11.PointedSystem

/-!
Rich extensions of geometric systems.

- excerpt: aec.tex 4399 Proposition 11.6(3) "A presentation has an extension by an arrow gaining µ
  independent complementary coordinates at every active label simultaneously."; 4496 "At every leaf
  make a further rich extension by Proposition 11.6, so that the root has complementary rank µ over
  the original X_∅."
- note: "rich extension" is not given a separate definition in aec.tex; it is the extension of
  Proposition 11.6(3): complementary rank `μ` at every active label. A rich extension is in
  particular root-rich (`IsRichExtension.rootRich`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- `f : X → Y` is a rich extension at `μ`: it gains `μ` complementary coordinates at every active
label (Proposition 11.6(3)). -/
def GeometricArrow.IsRichExtension {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (μ : Cardinal.{u}) : Prop :=
  ∀ s (hs : s ∈ L), f.complementaryRank s hs = μ

theorem GeometricArrow.IsRichExtension.rootRich {X Y : GeometricSystem K n L}
    {f : GeometricArrow K X Y} {μ : Cardinal.{u}} (h : f.IsRichExtension μ) : f.RootRich μ :=
  h ∅ X.admissible.empty_mem

/-- Every pointed system uniform at `μ` has a rich extension at `μ` in `G_L` (aec.tex 4498 "present
any system and make a rich extension, transporting it over X using categoricity"; Proposition
11.6(3) for presentations). -/
def RichExtensionsAt (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) (μ : Cardinal.{u}) :
    Prop :=
  ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ →
    ∃ (Y : GeometricSystem K n L) (PY : Y.IsPointed D) (g : GeometricArrow K X Y),
      Y.UniformAt μ ∧ g.IsPointed PX PY ∧ g.IsRichExtension μ

end
end AEC
