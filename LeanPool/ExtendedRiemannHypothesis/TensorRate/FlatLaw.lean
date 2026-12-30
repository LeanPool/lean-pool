/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.TensorRate.CopyLaw
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Space
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Patch
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Spectrum
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.CopyCost
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.MeanWidth
public import LeanPool.ExtendedRiemannHypothesis.SpectralBooks.FlatLaw

/-!
# Flat diagonal theorem

Supply the inputs for the SpectralBooks proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open OAI.LinearAlgebra.SpectralBooks

namespace Rates

variable {K S I E : Type} [Field K]

open scoped Classical in
/-- Evaluate via a map f (fixed through the application of flatDiagonalLaw). -/
def wid (p : Rates K S) (f : E → S) (s : Finset E) : ℝ :=
  p.width (fun i : s => f i)

open scoped Classical in
lemma wid_eq [Finite I] (p : Rates K S) (f : E → S)
    {s : Finset E} (i : I → E) (h : Set.range i = s) :
    p.wid f s = p.width (f ∘ i) :=
  p.width_congr (show Set.range (f ∘ (Subtype.val : s → E)) = Set.range (f ∘ i) by
    simp [Set.range_comp,h])

open scoped Classical in
lemma wid_image (p : Rates K S) (f : E → S) (r : Finset I) (i : I → E) :
    p.wid f (r.image i) = p.width (f ∘ i ∘ (Subtype.val : r → I)) :=
  p.wid_eq f _ (by simp [Set.range_comp])

open scoped Classical in
lemma wid_mono (p : Rates K S) (f : E → S) :
    Monotone (p.wid f) := fun _ _ h =>
  (rates_rules p).width_mono _ _ (by rintro _ ⟨x,rfl⟩; exact ⟨⟨_,h x.property⟩,rfl⟩)

open scoped Classical in
/-- Copy a bit from sites A, charging the price increment from A∩B to B.
`Reads` calculation via TensorClass.diag; cf. also Raw.label_pow.
-/
lemma wid_submodular (p : Rates K S) (copyBound : LabelCopyBound) (f : E → S) :
    IntersectingSubmodular (p.wid f) := by
  intro A B hn
  let i : ↥(A ∩ B : Finset E) → E := Subtype.val
  let a : A → E := Subtype.val
  let b : B → E := Subtype.val
  have := hn.to_subtype
  have := (hn.mono Finset.inter_subset_left).to_subtype
  let L := Layout.shared (f ∘ a) (Fin 2)
  let t (j : Fin 2) (x : A → Fin 2) : K := if x = (fun _ => j) then 1 else 0
  have read (k) : Reads L t ((f ∘ i) k) := by
    intro j ℓ x y hx hy h
    have hx' : x = fun _ => j := by
      by_contra hne
      exact hx (ite_eq_right hne)
    have hy' : y = fun _ => ℓ := by
      by_contra hne
      exact hy (ite_eq_right hne)
    subst x; subst y
    exact h ⟨_,(Finset.mem_inter.mp k.property).1⟩ rfl
  let c := Sum.elim a b
  have stamp' : (stamp L t (f ∘ b)).obj = (Raw.label K (f ∘ c) (Fin 2)).obj := by
    symm
    rw [Raw.obj_eq]
    refine .inl ⟨Equiv.sumArrowEquivProdArrow .., fun _ _ _ h =>
      ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, ?_⟩
    intro x
    simp only [Raw.label, stamp, Raw.of, shared_expansion, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tmul_apply, t, ite_mul, one_mul, zero_mul, ← ite_and]
    simp [funext_iff]
  have h := p.copy_cost copyBound L t (f ∘ i) (f ∘ b) read
  have join : Sum.elim (f ∘ i) (f ∘ b) = f ∘ Sum.elim i b := funext (by rintro (_|_) <;> rfl)
  have range : Set.range (Sum.elim i b) = B := by
    ext e
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | inl x => exact (Finset.mem_inter.mp x.property).2
      | inr x => exact x.property
    · intro he
      exact ⟨Sum.inr ⟨e, he⟩, rfl⟩
  rw [stamp', show ∑ j, t j = shared A (Fin 2) K from (shared_expansion ..).symm,
    join, ← p.wid_eq f _ range, bits_two, mul_one] at h
  change p.width (f ∘ c) ≤ p.wid f A + (p.wid f B - p.wid f (A ∩ B)) at h
  rw [p.wid_eq f c (by simp [c,a,b])]
  linarith

open scoped Classical in
lemma map_coin [Finite I] (p : Rates K S) (f : I → S) :
    p (Obj.map f ((Raw.label K id (Fin 2)).obj)) = p.width f := by
  rw [← Raw.map_obj, Raw.map_label]
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
lemma wid_laws (copyBound : LabelCopyBound) (jc : JointConvexity) (tri : TriangleWidthLaw)
    (p : Rates K S) (f : E → S) (C : Set E) (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, p.d (f x) (f y) = dist x y) :
    DiagonalPriceLawsOn C (p.wid f) where
  monotone := p.wid_mono f
  submodular := p.wid_submodular copyBound f
  wire x hx y hy := by
    rw [p.wid_eq f (cond · x y) (by ext; simp [or_comm,eq_comm]),
      show f ∘ (cond · x y) = (cond · (f x) (f y)) from funext (by rintro (_|_) <;> rfl),
      (rates_rules p).width_pair, hd x hx y hy]
  triangle_le x hx y hy z hz := by
    rw [p.wid_eq f ![x,y,z] (by ext; simp [eq_comm]; tauto)]
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2),
      ← hd x hx y hy, ← hd y hy z hz, ← hd z hz x hx]
    exact tri p (f ∘ ![x,y,z])
  jointlyConvex := by
    intro P _ h a b ha hb he
    obtain rfl : a = 1-b := by linarith
    rw [wid_image,wid_image,wid_image, ← map_coin, ← map_coin, ← map_coin]
    have both (x : P) := h x.val x.property
    have mid (x : P) := hc (both x).1 (both x).2 ha hb he
    apply jc _ _ _ _ _ _ ⟨hb,by linarith⟩
    · intro x
      simp only [Function.comp_apply]
      rw [hd _ (both x).1 _ (mid x), hd _ (both x).1 _ (both x).2,
        ← AffineMap.lineMap_apply_module, dist_comm, dist_lineMap_left, Real.norm_of_nonneg hb]
    · intro x
      simp only [Function.comp_apply]
      rw [hd _ (mid x) _ (both x).2, hd _ (both x).1 _ (both x).2,
        ← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg ha]

end Rates

open scoped Classical in
theorem flatLaw_of_jointConvexity (copyBound : LabelCopyBound) (jc : JointConvexity)
    (tri : TriangleWidthLaw) :
    FlatLaw := by
  intro K S E _ _ _ _ _ _ d p C hc g hd I _ i
  cases Subsingleton.elim (show DecidableEq E from fun _ _ => Classical.propDecidable _) d
  cases isEmpty_or_nonempty I with
  | inl h => simp [p.width_empty]
  | inr h =>
    have : Nonempty C := h.map i
    obtain ⟨f,hf⟩ := (Subtype.val_injective (p := fun x => x ∈ C)).hasLeftInverse
    let e := g ∘ f
    have ei : g ∘ i = e ∘ (fun a => (i a : E)) := funext fun a => congrArg g (hf (i a)).symm
    have laws := p.wid_laws copyBound jc tri e C hc (by
      intro x hx y hy
      simp only [e, Function.comp_apply, hd,
        show f x = _ from hf ⟨x,hx⟩, show f y = _ from hf ⟨y,hy⟩]
      rfl)
    let s := Finset.univ.image (fun a => (i a : E))
    have hs : s.Nonempty := Finset.univ_nonempty.image _
    have range : Set.range (fun a => (i a : E)) = s := by simp [s]
    rw [ei, ← p.wid_eq _ _ range, W_eq hs]
    exact flatDiagonalLaw laws hc s hs (by rw [← range]; rintro _ ⟨a,rfl⟩; exact (i a).property)

open scoped Classical in
theorem patch_of_flatLaw (correspondence : PriceCorrespondence) (fl : FlatLaw) : Patch where
  width p hd g :=
    fl ⟨_, @PriceCorrespondence.rates correspondence _ _ _ p⟩ Set.univ convex_univ Subtype.val
      (fun x y => congrFun (congrFun hd x) y) (fun i => ⟨g i,trivial⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
