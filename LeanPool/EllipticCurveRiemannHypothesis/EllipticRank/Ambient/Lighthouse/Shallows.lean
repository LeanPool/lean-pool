/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Basin.Basin
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Deck.Drizzle
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Dry flags and widening -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

namespace Params
open HMeasure Filter
variable (z : Params) {p : HPrime}

open scoped Classical in
/-- The predicate on a flag `f` that `heval (z.cloud p) (z.shade f) ≤ 0` in the order `≤ₐ[z.G.v]`.
-/
def Dry (f : z.Flag p) : Prop :=
  heval (z.cloud p) (z.shade f) ≤ₐ[z.G.v] 0

open scoped Classical in
lemma dry_empty : ∃ f : z.Flag p, z.Dry f := by
  let f : z.Flag p := ★(fun _ => False)
  refine ⟨f, ?_⟩
  have h : z.shade f = fun _ => 0 := by
    funext; standardize; exact ite_eq_right id
  rw [Dry,h,heval_zero]; trop

variable {z}

open scoped Classical in
lemma Dry.union {f g : z.Flag p} (h : z.Dry f) (k : z.Dry g) :
    ∃ u : z.Flag p, z.Dry u ∧ ∀ c, c ∈ u ↔ c ∈ f ∨ c ∈ g := by
  let u : z.Flag p := ★(fun c => f c ∨ g c)
  refine ⟨u,?_,by standardize; exact fun _ => Iff.rfl⟩
  have b : heval (z.cloud p) (z.shade u) ≤
      heval (z.cloud p) (z.shade f) + heval (z.cloud p) (z.shade g) := by
    standardize
    rw [← FMeasure.eval_add]
    refine FMeasure.mono_on _ (fun c _ => ?_)
    dsimp; split_ifs <;> norm_num
    grind
  unfold Dry at *
  trop only [b,h,k]

variable (z) {I : NSA.Obj.{0}}

open scoped Classical in
/-- The land obtained from `X` by replacing the value at each cell where the flag `f` holds with
`⊤`. -/
@[internal] def widen (X : z.Land p I) (f : z.Flag p) : z.Land p I :=
  ★(fun c => if f c then ⊤ else X c)

open scoped Classical in
lemma le_widen (X : z.Land p I) (f : z.Flag p) : X ≤ z.widen X f := by
  standardize; exact fun c => by dsimp; split <;> simp

open scoped Classical in
lemma holds_widen {X : z.Land p I} {f : z.Flag p} {c : z.Cell p} {u : z.vec c I}
    (h : c ∉ f → u ∈ₗ X) :
    u ∈ₗ z.widen X f := by
  standardize with h
  unfold Atlas.landHas; dsimp; split
  · exact Submodule.mem_top
  · exact h ‹_›

open scoped Classical in
private lemma wider_bound (X : z.Land p I) (f : z.Flag p)
    (c : z.Cell p) :
    z.density z.sea (z.widen X f ⊓ z.earth) c ≤
      z.density z.sea (X ⊓ z.earth) c +
        z.density (I := I) z.sea z.earth c * z.shade f c := by
  have h := z.density_nonneg z.sea (X ⊓ z.earth) c
  standardize with h
  simp only [Atlas.len,Pi.inf_apply]
  split
  · rw [top_inf_eq,mul_one]; exact le_add_of_nonneg_left h
  · simp

open scoped Classical in
lemma dry_widen [HFinite I] (_hp : z.Has p) (mi : z.G.Mod (z.multiple I))
    {f : z.Flag p} (h : z.Dry f) (X : z.Land p I) :
    z.vol z.sea (z.widen X f ⊓ z.earth) ≤ₐ[z.G.v] z.vol z.sea (X ⊓ z.earth) := by
  obtain ⟨w,k⟩ : ∃ w : z.Cell p, ∀ c : z.Cell p, z.density (I := I) z.sea z.earth c ≤
      z.density (I := I) z.sea z.earth w := by
    standardize; exact Finite.exists_max _
  let M := z.density (I := I) z.sea z.earth w
  have m : z.G.Mod M := by
    unfold M; rw [density_all]; trop [z.beats_full p w,z.run_master p]
  have l : z.vol z.sea (z.widen X f ⊓ z.earth) ≤
      z.vol z.sea (X ⊓ z.earth) + M * heval (z.cloud p) (z.shade f) := by
    have b (c) : z.density z.sea (z.widen X f ⊓ z.earth) c ≤
        z.density z.sea (X ⊓ z.earth) c + M * z.shade f c :=
      (z.wider_bound X f c).trans (by
        gcongr
        · unfold shade; split <;> norm_num
        · exact k c)
    standardize with b
    rw [← FMeasure.eval_mul, ← FMeasure.eval_add]
    exact FMeasure.mono_on _ (fun c _ => b c)
  have pos : 0 ≤ M := z.density_nonneg ..
  unfold Dry at h; trop only [l,h,m,pos]

end Params
end OAI.NumberTheory.RankCircuits.Square
