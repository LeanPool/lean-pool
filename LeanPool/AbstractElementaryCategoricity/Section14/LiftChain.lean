/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage

/-!
Chain bookkeeping for the transfinite construction of Theorem 14.3 (aec.tex 5256–5282): what a new
stage owes the stages before it. It extends each of them, covers the requested points, its growing
size bounds the retained piece sizes, and its growth over the union of the earlier stages is the
same at every growing label on both sides (so the limit sizes agree, aec.tex 5282).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

namespace LiftStage

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} {h : PrescribedBoundaryIso K X Y}
    {HX : ∀ s, s ∈ L → Set (X.vertex s).carrier} {HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier}
    {γ : Cardinal.{u}} {A : CardinalAssignment n L γ} {κ : Cardinal.{u}}

/-- The growth of `b` over the union of the stages `c` has one size at every growing label, on
both sides ("the variable pieces have equal sizes on the two sides and at all growing labels",
aec.tex 5282). -/
def UniformOver {ι : Type u} (c : ι → LiftStage D PX PY h HX HY A κ)
    (b : LiftStage D PX PY h HX HY A κ) : Prop :=
  ∀ s (hs : s ∈ L) s' (hs' : s' ∈ L), A.kappa s = κ → A.kappa s' = κ →
    #↥(b.imgX s hs \ ⋃ x, (c x).imgX s hs) = #↥(b.imgX s' hs' \ ⋃ x, (c x).imgX s' hs') ∧
    #↥(b.imgY s hs \ ⋃ x, (c x).imgY s hs) = #↥(b.imgX s hs \ ⋃ x, (c x).imgX s hs)

/-- A new stage `b` after the stages `c`, with the requests `reqX`, `reqY`. -/
def ChainStep {ι : Type u} (c : ι → LiftStage D PX PY h HX HY A κ)
    (b : LiftStage D PX PY h HX HY A κ)
    (reqX : ∀ t : Finset (Fin n), Set (X.vertex t).carrier)
    (reqY : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier) : Prop :=
  (∀ x, (c x).Le b) ∧
  (∀ t x, x ∈ reqX t → x ∈ Set.range (b.intoX.onVertex t)) ∧
  (∀ t y, y ∈ reqY t → y ∈ Set.range (b.intoY.onVertex t)) ∧
  (∀ s, s ∈ L → A.kappa s < κ → A.kappa s ≤ b.rho) ∧
  UniformOver c b

/-- Every stage extends itself. -/
theorem Le.refl (S : LiftStage D PX PY h HX HY A κ) : S.Le S :=
  ⟨fun _ => subset_rfl, fun _ => subset_rfl, fun x => ⟨x, rfl, rfl⟩⟩

/-- Extension of stages is transitive. -/
theorem Le.trans {S T U : LiftStage D PX PY h HX HY A κ} (h1 : S.Le T) (h2 : T.Le U) : S.Le U := by
  refine ⟨fun t => (h1.1 t).trans (h2.1 t), fun t => (h1.2.1 t).trans (h2.2.1 t), fun x => ?_⟩
  obtain ⟨x', hx'1, hx'2⟩ := h1.2.2 x
  obtain ⟨x'', hx''1, hx''2⟩ := h2.2.2 x'
  exact ⟨x'', hx''1.trans hx'1, hx''2.trans hx'2⟩

/-- The piece images grow along extensions. -/
theorem Le.imgX_subset {S T : LiftStage D PX PY h HX HY A κ} (hle : S.Le T) (s : Finset (Fin n))
    (hs : s ∈ L) : S.imgX s hs ⊆ T.imgX s hs := by
  intro z hz
  have h1 := (Set.ext_iff.mp (S.pieceX s hs) z).mp hz
  exact (Set.ext_iff.mp (T.pieceX s hs) z).mpr ⟨h1.1, hle.1 s h1.2⟩

/-- The piece images grow along extensions. -/
theorem Le.imgY_subset {S T : LiftStage D PX PY h HX HY A κ} (hle : S.Le T) (s : Finset (Fin n))
    (hs : s ∈ L) : S.imgY s hs ⊆ T.imgY s hs := by
  intro z hz
  have h1 := (Set.ext_iff.mp (S.pieceY s hs) z).mp hz
  exact (Set.ext_iff.mp (T.pieceY s hs) z).mpr ⟨h1.1, hle.2.1 s h1.2⟩

/-- Uniform growth depends only on which stages come before. -/
theorem UniformOver.of_reindex {ι ι' : Type u} {c : ι → LiftStage D PX PY h HX HY A κ}
    {c' : ι' → LiftStage D PX PY h HX HY A κ} {b : LiftStage D PX PY h HX HY A κ}
    (h1 : ∀ x, ∃ y, c' y = c x) (h2 : ∀ y, ∃ x, c x = c' y) (hb : UniformOver c b) :
    UniformOver c' b := by
  have eX : ∀ s (hs : s ∈ L), ⋃ y, (c' y).imgX s hs = ⋃ x, (c x).imgX s hs := by
    intro s hs
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := h2 y
      exact ⟨x, hx ▸ hy⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := h1 x
      exact ⟨y, hy ▸ hx⟩
  have eY : ∀ s (hs : s ∈ L), ⋃ y, (c' y).imgY s hs = ⋃ x, (c x).imgY s hs := by
    intro s hs
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := h2 y
      exact ⟨x, hx ▸ hy⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := h1 x
      exact ⟨y, hy ▸ hx⟩
  intro s hs s' hs' hk hk'
  rw [eX s hs, eX s' hs', eY s hs]
  exact hb s hs s' hs' hk hk'

end LiftStage

end
end AEC
