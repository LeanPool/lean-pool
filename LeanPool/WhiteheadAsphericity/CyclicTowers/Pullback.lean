/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.TopologyImports
/-!
# Pullback restoration after collapsing a subcomplex

The collapse in Lemma 3.3 of the Whitehead preprint motivates this
restoration construction. Write q : Y → B, s : Z → B, r : W → Y and p : W → Z. The W of this
module is the *full* restored complex, before restricting to the image.
The hypotheses describe the fibers of the two projections, which are the
data one must verify using marked disks. We do not assume any factorization
of the source, any pullback homeomorphism or any homotopy equivalence.
-/

@[expose] public section

open scoped unitInterval
open Topology

namespace CyclicTowers.Pullback

variable {X Y Z B W : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace B] [TopologicalSpace W]

/-- The subspace of pairs with equal image in the base. -/
abbrev ProductOver (q : C(Y, B)) (s : C(Z, B)) := {a : Y × Z // q a.1 = s a.2}
/-- The subspace over a fixed point of the base. -/
abbrev Fiber (q : C(Y, B)) (b : B) := {y : Y // q y = b}
/-- The preimage of one exceptional base point under the composite. -/
abbrev Exceptional (p : C(W, Z)) (s : C(Z, B)) (b : B) := {w : W // s (p w) = b}

/-- Only the extension property into W, starting with the identity, is
used. For a CW pair the full homotopy extension property would suffice. -/
def Extends (p : C(W, Z)) (s : C(Z, B)) (b : B) : Prop :=
  ∀ h : C(I × Exceptional p s b,W), (∀ w, h (0,w) = w.val) →
    ∃ H : C(I × W,W), (∀ w, H (0,w) = w) ∧ (∀ t w, H (t,w.val) = h (t,w))

/-- Conditions that recover a map to the pullback across an exceptional fiber. -/
structure Restoration (q : C(Y, B)) (s : C(Z, B)) (b : B) (r : C(W, Y)) (p : C(W, Z)) : Prop where
  comm : ∀ w, q (r w) = s (p w)
  outside : ∀ y y', q y ≠ b → q y = q y' → y = y'
  single : ∀ z, s z ≠ b → ∃! w, p w = z
  copy : ∀ z, s z = b → ∀ y, q y = b → ∃! w, p w = z ∧ r w = y

variable {q : C(Y, B)} {s : C(Z, B)} {b : B} {r : C(W, Y)} {p : C(W, Z)}

namespace Restoration

variable (R : Restoration q s b r p)

/-- Pair two compatible maps into the pullback. -/
def pair : C(W,ProductOver q s) :=
  ⟨fun w => ⟨(r w,p w), R.comm w⟩,
    (r.continuous.prodMk p.continuous).subtype_mk _⟩

theorem pair_bijective : Function.Bijective R.pair := by
  constructor
  · intro w w' he
    have hr : r w = r w' := congrArg (fun k : ProductOver q s => k.val.1) he
    have hp : p w = p w' := congrArg (fun k : ProductOver q s => k.val.2) he
    by_cases h : s (p w) = b
    · exact (R.copy _ h (r w) ((R.comm w).trans h)).unique ⟨rfl,rfl⟩ ⟨hp.symm,hr.symm⟩
    · exact (R.single _ h).unique rfl hp.symm
  · rintro ⟨⟨y,z⟩,h⟩
    change q y = s z at h
    by_cases he : s z = b
    · obtain ⟨w,⟨hp,hr⟩,_⟩ := R.copy _ he y (h.trans he)
      exact ⟨w,Subtype.ext (Prod.ext hr hp)⟩
    · obtain ⟨w,hp,_⟩ := R.single _ he
      have hh : q (r w) = s z := by rw [R.comm,hp]
      have hr := R.outside (r w) y (fun he' => he (hh.symm.trans he')) (hh.trans h.symm)
      exact ⟨w,Subtype.ext (Prod.ext hr hp)⟩

include R in
theorem onto (a : Fiber q b) : Function.Surjective p := by
  intro z
  by_cases h : s z = b
  · obtain ⟨w,hw,_⟩ := R.copy z h a.val a.property
    exact ⟨w,hw.1⟩
  · exact (R.single _ h).exists

variable [CompactSpace W] [T2Space Y] [T2Space Z]

/-- Compactness upgrades the fiberwise bijection to a homeomorphism. -/
noncomputable def homeomorph : W ≃ₜ ProductOver q s :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ R.pair_bijective) R.pair.continuous

theorem inverse_pair (a : ProductOver q s) :
    r (R.homeomorph.symm a) = a.val.1 ∧ p (R.homeomorph.symm a) = a.val.2 := by
  have he : R.pair (R.homeomorph.symm a) = a := R.homeomorph.apply_symm_apply a
  exact ⟨congrArg (fun k : ProductOver q s => k.val.1) he,
    congrArg (fun k : ProductOver q s => k.val.2) he⟩

include R in
theorem factor (f : C(X, Y)) (g : C(X, Z)) (h : ∀ x, q (f x) = s (g x)) :
    ∃! u : C(X,W), (∀ x, r (u x) = f x) ∧ (∀ x, p (u x) = g x) := by
  let k : C(X,ProductOver q s) := ⟨fun x => ⟨(f x,g x), h x⟩,
    (f.continuous.prodMk g.continuous).subtype_mk _⟩
  let u : C(X,W) := ⟨fun x => R.homeomorph.symm (k x),
    R.homeomorph.symm.continuous.comp k.continuous⟩
  refine ⟨u,⟨fun x => (R.inverse_pair (k x)).1,fun x => (R.inverse_pair (k x)).2⟩,?_⟩
  intro v hv
  apply ContinuousMap.ext
  intro x
  apply R.pair_bijective.1
  have he : R.pair (u x) = k x := R.homeomorph.apply_symm_apply (k x)
  exact (Subtype.ext (Prod.ext (hv.1 x) (hv.2 x)) : R.pair (v x) = k x).trans he.symm

end Restoration

section Descent
variable [CompactSpace W] [T2Space Z]

/-- Descend both the endpoint of H and its projection under p. Compactness
makes the product with the parameter interval a quotient map too. -/
theorem descent (p : C(W, Z)) (onto : Function.Surjective p)
    (H : C(I × W, W)) (zero : ∀ w, H (0, w) = w)
    (last : ∀ w w', p w = p w' → H (1, w) = H (1, w'))
    (all : ∀ t w w', p w = p w' → p (H (t, w)) = p (H (t, w'))) :
    ∃ e : ContinuousMap.HomotopyEquiv W Z, e.toFun = p := by
  have qp := p.continuous.isClosedMap.isQuotientMap p.continuous onto
  let h : C(W,W) := ⟨fun w => H (1,w), H.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  have factors : Function.FactorsThrough h p := fun _ _ he => last _ _ he
  let g := qp.lift h factors
  have hg : g.comp p = h := qp.lift_comp h factors
  let a := (ContinuousMap.id I).prodMap p
  have asur : Function.Surjective a := by
    rintro ⟨t,z⟩
    obtain ⟨w,rfl⟩ := onto z
    exact ⟨(t,w),rfl⟩
  have qa := a.continuous.isClosedMap.isQuotientMap a.continuous asur
  have fac : Function.FactorsThrough (p.comp H) a := by
    rintro ⟨t,w⟩ ⟨u,v⟩ he
    have ht : t = u := congrArg Prod.fst he
    subst u
    exact all t w v (congrArg Prod.snd he)
  let K := qa.lift (p.comp H) fac
  have hk : ∀ t w, K (t,p w) = p (H (t,w)) :=
    fun t w => DFunLike.congr_fun (qa.lift_comp (p.comp H) fac) (t,w)
  have lh : (ContinuousMap.id W).Homotopic (g.comp p) := by
    rw [hg]
    exact ⟨⟨H,zero,fun _ => rfl⟩⟩
  have rh : (ContinuousMap.id Z).Homotopic (p.comp g) := by
    refine ⟨⟨K,?_,?_⟩⟩
    · intro z
      obtain ⟨w,rfl⟩ := onto z
      exact (hk 0 w).trans (congrArg p (zero w))
    · intro z
      obtain ⟨w,rfl⟩ := onto z
      exact (hk 1 w).trans (congrArg p (DFunLike.congr_fun hg w).symm)
  exact ⟨⟨p,g,lh.symm,rh.symm⟩,rfl⟩

end Descent

namespace Restoration

variable [CompactSpace W] [T2Space Y] [T2Space Z]
variable (R : Restoration q s b r p)

include R in
theorem homotopy_equiv (extend : Extends p s b) (ca : ContractibleSpace (Fiber q b)) :
    ∃ e : ContinuousMap.HomotopyEquiv W Z, e.toFun = p := by
  obtain ⟨a,⟨K⟩⟩ := (contractible_iff_id_nullhomotopic _).mp ca
  let y : C(Exceptional p s b,Fiber q b) :=
    ⟨fun w => ⟨r w.val, (R.comm _).trans w.property⟩,
      (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let f : C(I × Exceptional p s b,Y) :=
    ⟨fun tw => (K (tw.1,y tw.2)).val, continuous_subtype_val.comp
      (K.continuous.comp (continuous_fst.prodMk (y.continuous.comp continuous_snd)))⟩
  let g : C(I × Exceptional p s b,Z) := ⟨fun tw => p tw.2.val,
    p.continuous.comp (continuous_subtype_val.comp continuous_snd)⟩
  have comm : ∀ tw, q (f tw) = s (g tw) := fun tw =>
    (K (tw.1,y tw.2)).property.trans tw.2.property.symm
  obtain ⟨k,⟨hr,hp⟩,_⟩ := R.factor f g comm
  have zero : ∀ w, k (0,w) = w.val := by
    intro w
    apply R.pair_bijective.1
    apply Subtype.ext
    apply Prod.ext
    · exact (hr (0,w)).trans (congrArg Subtype.val (K.apply_zero (y w)))
    · exact hp (0,w)
  obtain ⟨H,hz,he⟩ := extend k zero
  have fixed (t : I) (w : W) (hw : s (p w) = b) : p (H (t,w)) = p w := by
    rw [he t ⟨w,hw⟩]
    exact hp (t,⟨w,hw⟩)
  have final (w : W) (hw : s (p w) = b) : r (H (1,w)) = a.val := by
    rw [he 1 ⟨w,hw⟩]
    exact (hr (1,⟨w,hw⟩)).trans (congrArg Subtype.val (K.apply_one (y ⟨w,hw⟩)))
  apply descent p (R.onto a) H hz
  · intro w v hwv
    by_cases h : s (p w) = b
    · have h' : s (p v) = b := hwv ▸ h
      exact R.pair_bijective.1 (Subtype.ext (Prod.ext ((final w h).trans (final v h').symm)
        ((fixed 1 w h).trans (hwv.trans (fixed 1 v h').symm))))
    · rw [(R.single _ h).unique (show p w = p w from rfl) hwv.symm]
  · intro t w v hwv
    by_cases h : s (p w) = b
    · exact (fixed t w h).trans (hwv.trans (fixed t v (hwv ▸ h)).symm)
    · rw [(R.single _ h).unique (show p w = p w from rfl) hwv.symm]

include R in
theorem contractible (extend : Extends p s b)
    (ca : ContractibleSpace (Fiber q b)) [ContractibleSpace Z] : ContractibleSpace W := by
  obtain ⟨e,_⟩ := R.homotopy_equiv extend ca
  exact e.contractibleSpace

end Restoration
end CyclicTowers.Pullback
