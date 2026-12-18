/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Prism
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.FlatCover

/-!
# Descent of integer weights through an open refinement

On each simply connected chart the difference between the refined
weights and a cone on the two-cocycle has locally constant potentials.
Subtracting the difference of these potentials from the cone on a
double overlap gives a well-defined locally constant weight. The overlap
is preconnected, so one integer suffices for the whole overlap.
-/

@[expose] public section

open Set Topology
namespace WhiteheadDirect.Mesh.Cocycle

variable {X J A : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {U : J → Set X} {c : J → J → J → ℤ}
    (h : Cocycle U c) (op : ∀ i, IsOpen (U i))
    (simple : ∀ i, SimplyConnectedSpace (U i))
    (conn : ∀ i j, IsPreconnected (U i ∩ U j))
    (V : A → Set X) (vo : ∀ a, IsOpen (V a)) (vc : ∀ x, ∃ a, x ∈ V a)
    (φ : A → J) (sub : ∀ a, V a ⊆ U (φ a)) (d : A → A → ℤ)
    (law : ∀ a b r x, x ∈ V a → x ∈ V b → x ∈ V r →
      d b r - d a r + d a b = c (φ a) (φ b) (φ r))

include h op simple vo vc sub law

private theorem potentials (i : J) :
    ∃ p : A → U i → ℤ,
      (∀ a (x : U i), x.val ∈ V a → ∃ D : Set (U i), IsOpen D ∧ x ∈ D ∧
        ∀ y ∈ D, p a y = p a x) ∧
      ∀ a b (x : U i), x.val ∈ V a → x.val ∈ V b →
        p b x = d a b - c i (φ a) (φ b) + p a x := by
  let := simple i
  let := (op i).locallyPathConnectedSpace
  let W (a : A) : Set (U i) := Subtype.val ⁻¹' V a
  let g (a b : A) := Multiplicative.ofAdd (d a b - c i (φ a) (φ b))
  have trans (a b r : A) (x : U i) (ha : x ∈ W a) (hb : x ∈ W b) (hr : x ∈ W r) :
      g b r * g a b = g a r := by
    apply Multiplicative.toAdd.injective
    change (d b r - c i (φ b) (φ r)) + (d a b - c i (φ a) (φ b)) =
      d a r - c i (φ a) (φ r)
    linarith [law a b r x.val ha hb hr,
      h.law i (φ a) (φ b) (φ r) x.val x.property (sub a ha) (sub b hb) (sub r hr)]
  obtain ⟨p,hp,ht⟩ := flatLocal W (fun a => (vo a).preimage continuous_subtype_val)
    (fun x => vc x.val) g trans
  refine ⟨fun a x => (p a x).toAdd,?_,fun a b x ha hb =>
    congrArg Multiplicative.toAdd (ht a b x ha hb)⟩
  intro a x ha
  obtain ⟨D,od,xd,hd⟩ := hp a x ha
  exact ⟨D,od,xd,fun y hy => congrArg Multiplicative.toAdd (hd y hy)⟩

include conn in
theorem descend :
    ∃ e : J → J → ℤ, ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      e j k - e i k + e i j = c i j k := by
  choose p hp ht using h.potentials op simple V vo vc φ sub d law
  choose pick mem using vc
  let L (i j : J) : ↥(U i ∩ U j) → U i := inclusion inter_subset_left
  let R (i j : J) : ↥(U i ∩ U j) → U j := inclusion inter_subset_right
  let E (i j : J) (a : A) (x : ↥(U i ∩ U j)) :=
    c i j (φ a) + p i a (L i j x) - p j a (R i j x)
  let F (i j : J) (x : ↥(U i ∩ U j)) := E i j (pick x.val) x
  have eq (i j : J) (a : A) (x : ↥(U i ∩ U j)) (ha : x.val ∈ V a) :
      F i j x = E i j a x := by
    dsimp only [F,E]
    rw [ht i a (pick x.val) (L i j x) ha (mem x.val),
      ht j a (pick x.val) (R i j x) ha (mem x.val)]
    linarith [h.law i j (φ a) (φ (pick x.val)) x.val x.property.1 x.property.2
      (sub a ha) (sub _ (mem _))]
  have lc (i j : J) : IsLocallyConstant (F i j) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    let a := pick x.val
    obtain ⟨D,od,xd,hd⟩ := hp i a (L i j x) (mem x.val)
    obtain ⟨B,ob,xb,hb⟩ := hp j a (R i j x) (mem x.val)
    have cl : Continuous (L i j) := continuous_inclusion _
    have cr : Continuous (R i j) := continuous_inclusion _
    refine ⟨Subtype.val ⁻¹' V a ∩ L i j ⁻¹' D ∩ R i j ⁻¹' B,
      (((vo a).preimage continuous_subtype_val).inter (od.preimage cl)).inter (ob.preimage cr),
      ⟨⟨mem x.val,xd⟩,xb⟩,?_⟩
    rintro y ⟨⟨hy,yd⟩,yb⟩
    rw [eq i j a y hy,eq i j a x (mem x.val)]
    dsimp only [E]
    rw [hd _ yd,hb _ yb]
  let (i j : J) : PreconnectedSpace ↥(U i ∩ U j) :=
    isPreconnected_iff_preconnectedSpace.mp (conn i j)
  choose e he using fun i j => (lc i j).exists_eq_const
  have value (i j : J) (a : A) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (ha : x ∈ V a) :
      e i j = c i j (φ a) + p i a ⟨x,hi⟩ - p j a ⟨x,hj⟩ :=
    (congrFun (he i j) ⟨x,hi,hj⟩).symm.trans (eq i j a ⟨x,hi,hj⟩ ha)
  refine ⟨e,fun i j k x hi hj hk => ?_⟩
  let a := pick x
  have ha : x ∈ V a := mem x
  rw [value j k a x hj hk ha,value i k a x hi hk ha,value i j a x hi hj ha]
  linarith [h.law i j k (φ a) x hi hj hk (sub a ha)]

end WhiteheadDirect.Mesh.Cocycle
