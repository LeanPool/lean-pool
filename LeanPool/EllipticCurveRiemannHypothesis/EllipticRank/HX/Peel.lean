/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Join
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.IPredTelescope

/-! # Peeling and triangular rank estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace NSA
open IPred

variable {I : Obj} {G : Scale} [G.Small I]

/-- Grow an internal subset paying a cost per step in decreasing score order. -/
theorem peel_chain (w : I → ℝˢ) (Y : IPred I → G.R) (r : I → G.R)
    (h : ∀ i p, i ∉ p → (∀ j ∈ p, w i ≤ w j) →
      r i ≤ Y (plus i p) - Y p)
    (hw : Legal w := by legal) (hY : Legal Y := by legal) (hr : Legal r := by legal) :
    Scale.sum r ≤ Y fullP - Y emptyP := by
  obtain ⟨w,rfl⟩ := hw.internal
  have := G.small_hFinite I
  obtain ⟨p,ir,tr,tot,ord⟩ :
      ∃ p : I ⟶ᵢ IPred I, (∀ i, i ∉ p i) ∧
        (∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k) ∧
        (∀ i j, i ∉ p j → j ∉ p i → i = j) ∧
        (∀ i, ∀ j ∈ p i, w i ≤ w j) := by
    standardize with this
    let e := Finite.equivFin I
    refine ⟨fun i j => w i < w j ∨ (w i ≤ w j ∧ e i < e j), ?_, ?_, ?_, ?_⟩
    · simp
    · grind
    · intro i j _ _
      apply e.injective; grind
    · grind
  rw [← sum_chain (fun i => p i) ir tr tot Y]
  exact Scale.sum_mono hr (by legal) (fun i => h i _ (ir i) (ord i))

end NSA
namespace HX
open NSA Obj IPred

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X : C.Obj}
  {I : NSA.Obj.{0}} [G.Small I]

namespace Obj.Sub

open scoped Classical in
/-- Given cuts of X and scores, suppose for each i a map killing all
later cuts takes the i-th cut to an image of dimension at least rᵢ. -/
theorem peel (w : I → ℝˢ) (U : I → X.Sub) (r : I → G.R)
    (h : ∀ i, ∃ (Y : C.Obj) (f : X ⟶ₕ Y),
      (∀ j, i ≠ j → w i ≤ w j → U j ≤ f.ker) ∧
      r i ≤ (f.image (U i)).dim)
    (hw : Legal w := by legal) (hU : Legal U := by legal) (hr : Legal r := by legal) :
    Scale.sum r ≤ (⋁ₕ i, U i).dim := by
  let J (p : IPred I) := ⋁ₕ i, if i ∈ p then U i else ⊥
  have lJ : Legal J := by unfold J; legal
  apply (peel_chain w (fun p => (J p).dim) r ?_).trans
  · have e : J fullP = ⋁ₕ i, U i := by simp [J]
    rw [e]; exact sub_le_self _ (dim_nonneg _)
  intro i p hi hp
  obtain ⟨Y,f,kill,rank⟩ := h i
  let q := plus i p
  have le (j : I) (hj : j ∈ q) : U j ≤ J q := by
    simpa only [ite_eq_left hj] using le_join (fun j => if j ∈ q then U j else ⊥) j
  have ker : J p ≤ J q ⊓ f.ker := by
    refine join_le ?_
    intro j; split
    · next hj =>
      exact le_inf (le _ (mem_plus.mpr (.inr hj)))
        (kill _ (by rintro rfl; contradiction) (hp _ hj))
    · exact bot_le
  have e := f.dim_inf_ker_add_image (J q)
  have r := dim_mono (f.image_mono (le i (mem_plus.mpr (.inl rfl))))
  change _ ≤ (J q).dim - (J p).dim
  linarith only [r,e,rank,dim_mono ker]

end Obj.Sub

namespace Obj.Sub

open scoped Classical in
/-- Triangular layout in Z, on specified input cuts. -/
theorem triangular (w : I → ℝˢ) (Z : X.Sub) {A B : I → C.Obj}
    (U : ∀ i, (A i).Sub)
    (a : ∀ i, A i ⟶ₕ X) (b : ∀ i, X ⟶ₕ B i)
    (inZ : ∀ i, (a i).image (U i) ≤ Z)
    (off : ∀ i j, i ≠ j → w i ≤ w j →
      U j ≤ ((b i).comp (a j)).ker)
    (hw : Legal w := by legal) (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hU : Legal U := by legal) (ha : Legal a := by legal) (hb : Legal b := by legal) :
    (Scale.sum fun i => (((b i).comp (a i)).image (U i)).dim) ≤ Z.dim := by
  have le : (⋁ₕ i, (a i).image (U i)) ≤ Z := join_le inZ
  refine le_trans (peel w (fun i => (a i).image (U i)) _ ?_) (dim_mono le)
  intro i
  refine ⟨_,b i, ?_, ?_⟩
  · intro j ne le
    simpa only [Hom.image_le, Hom.ker, Hom.preimage_comp] using off i j ne le
  · simp [Hom.image_comp]

open scoped Classical in
/-- Triangular layout in Z. -/
theorem triangular_rank (w : I → ℝˢ) (Z : X.Sub) {A B : I → C.Obj}
    (a : ∀ i, A i ⟶ₕ X) (b : ∀ i, X ⟶ₕ B i)
    (inZ : ∀ i, (a i).range ≤ Z)
    (off : ∀ i j, i ≠ j → w i ≤ w j → (b i).comp (a j) = 0)
    (hw : Legal w := by legal) (hA : Legal A := by legal) (hB : Legal B := by legal)
    (ha : Legal a := by legal) (hb : Legal b := by legal) :
    (Scale.sum fun i => ((b i).comp (a i)).rank) ≤ Z.dim := by
  refine triangular w Z (fun _ => ⊤) a b inZ ?_
  intro i j ne le; rw [off i j ne le]; simp only [top_le_iff]; ext; simp

end Obj.Sub
end HX
end OAI.NumberTheory.RankCircuits
