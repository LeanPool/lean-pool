/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Reach.Geometry
public import LeanPool.C183ConditionedIsing.Native.C183Compat.Colored

/-! Nontrivial native signed pair interactions are genuinely local in
the total pair perimeter. Quadratic anchor counts allow either nesting
direction, including a shorter wall surrounding a more coiled one. -/

@[expose] public section

namespace C183Reach
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
theorem native_partner_anchor_reach {R : ℕ} {r : R ≤ L} {u v : Grid L}
    (cu : canonicalShort r u) (cv : canonicalShort r v) {b c : Bool}
    (inter : physicalPairFactor u v b c ≠ 1) :
    squareShift (4*((gridCuts u).card+(gridCuts v).card+1)) (physicalAnchor u)
      (physicalAnchor v) := by
  by_cases sep : separated (gridCuts u) (gridCuts v)
  · by_cases h : anchorRead v u=0
    · have g : anchorRead u v≠0 := by
        intro q
        apply inter
        simp [physicalPairFactor,sep,orderedColorFactor,orderedNesting,h,q,flip_sign_zero]
      exact square_shift_mono (by omega)
        (square_shift_symm (original_compact_pocket_anchor_reach cv _ g))
    · exact square_shift_mono (by omega) (original_compact_pocket_anchor_reach cu _ h)
  · have e : ∃ d∈gridCuts u,∃ f∈gridCuts v,meet d f := by
      by_contra bad
      apply sep
      intro d hd f hf m
      exact bad ⟨d,hd,f,hf,m⟩
    obtain ⟨d,hd,f,hf,m⟩ := e
    exact contacting_pocket_anchor_reach cu cv hd hf m

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
/-- The torus image of the integer box of radius `n` centered at `x`. -/
def signedBoxImage (n : ℕ) (x : Point L) : Finset (Point L) :=
  (univ : Finset (Fin (2*n+1)×Fin (2*n+1))).image
    (fun z=>(x.1+(((z.1.val:ℤ)-n):ZMod L),x.2+(((z.2.val:ℤ)-n):ZMod L)))

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
theorem signed_index_exists {n : ℕ} {z : ℤ} (h : z.natAbs ≤ n) :
    ∃ i : Fin (2*n+1),(i.val:ℤ)-n=z := by
  have low : -(n:ℤ)≤z := by
    rcases Int.natAbs_eq z with w|w <;> omega
  have high : z≤(n:ℤ) := by
    rcases Int.natAbs_eq z with w|w <;> omega
  have nonneg : 0≤z+(n:ℤ) := by omega
  let i : Fin (2*n+1) := ⟨(z+(n:ℤ)).toNat,by omega⟩
  refine ⟨i,?_⟩
  change ((z+(n:ℤ)).toNat:ℤ)-n=z
  rw [Int.toNat_of_nonneg nonneg,add_sub_cancel_right]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem square_shift_mem_signed_box {n : ℕ} {x y : Point L} (h : squareShift n x y) :
    y∈signedBoxImage n x := by
  obtain ⟨⟨a,ha,e⟩,⟨b,hb,f⟩⟩ := h
  obtain ⟨i,ia⟩ := signed_index_exists ha
  obtain ⟨j,jb⟩ := signed_index_exists hb
  apply mem_image.mpr
  refine ⟨(i,j),mem_univ _,?_⟩
  apply Prod.ext
  · change x.1+(((i.val:ℤ)-n):ZMod L)=y.1
    simpa only [Int.cast_sub,
      Int.cast_natCast] using (congrArg (fun z : ℤ=>x.1+(z:ZMod L)) ia).trans e.symm
  · change x.2+(((j.val:ℤ)-n):ZMod L)=y.2
    simpa only [Int.cast_sub,
      Int.cast_natCast] using (congrArg (fun z : ℤ=>x.2+(z:ZMod L)) jb).trans f.symm

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
omit [NeZero L] in
theorem signed_box_count (n : ℕ) (x : Point L) :
    (signedBoxImage n x).card≤(2*n+1)^2 := by
  unfold signedBoxImage
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
/-- Canonical short pockets of perimeter `q` that interact with `u` for some partner color. -/
def geometryPartners {R : ℕ} (r : R ≤ L) (u : Grid L) (b : Bool) (q : ℕ) : Finset (Grid L) :=
  univ.filter (fun v=>canonicalShort r v ∧ (gridCuts v).card=q ∧
    ∃ c : Bool,physicalPairFactor u v b c≠1)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
/-- Canonical short pockets of perimeter `q` paired with a color giving a nontrivial interaction. -/
def coloredPartners {R : ℕ} (r : R ≤ L) (u : Grid L) (b : Bool) (q : ℕ) :
    Finset (Grid L×Bool) :=
  univ.filter (fun v=>canonicalShort r v.1 ∧ (gridCuts v.1).card=q ∧
    physicalPairFactor u v.1 b v.2≠1)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
theorem native_geometric_partner_count {R : ℕ} {r : R ≤ L} {u : Grid L}
    (cu : canonicalShort r u) (b : Bool) (q : ℕ) :
    (geometryPartners r u b q).card≤(8*((gridCuts u).card+q+1)+1)^2*64^q := by
  let n := 4*((gridCuts u).card+q+1)
  let box := signedBoxImage n (physicalAnchor u)
  have sub : geometryPartners r u b q⊆box.biUnion (fun x=>anchoredPockets r x q) := by
    intro v hv
    obtain ⟨cv,per,c,ic⟩ := (mem_filter.mp hv).2
    have h := native_partner_anchor_reach cu cv ic
    rw [per] at h
    exact mem_biUnion.mpr ⟨physicalAnchor v,square_shift_mem_signed_box h,
      mem_filter.mpr ⟨mem_univ _,cv,rfl,per⟩⟩
  calc
    (geometryPartners r u b q).card≤(box.biUnion (fun x=>anchoredPockets r x q)).card :=
      card_le_card sub
    _≤∑ x∈box,(anchoredPockets r x q).card := card_biUnion_le
    _≤∑ _x∈box,64^q := sum_le_sum (fun x _=>original_anchor_count_at_most_64_power r x q)
    _=box.card*64^q := by simp
    _≤(8*((gridCuts u).card+q+1)+1)^2*64^q := by
      apply Nat.mul_le_mul_right
      have eq : 2*n+1=8*((gridCuts u).card+q+1)+1 := by dsimp [n]; omega
      rw [←eq]
      exact signed_box_count n (physicalAnchor u)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183X C183Dipole in
theorem native_colored_partner_count {R : ℕ} {r : R ≤ L} {u : Grid L}
    (cu : canonicalShort r u) (b : Bool) (q : ℕ) :
    (coloredPartners r u b q).card≤2*(8*((gridCuts u).card+q+1)+1)^2*64^q := by
  have sub : coloredPartners r u b q⊆(geometryPartners r u b q)×ˢ(univ : Finset Bool) := by
    intro v hv
    obtain ⟨cv,per,ic⟩ := (mem_filter.mp hv).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,cv,per,v.2,ic⟩,mem_univ _⟩
  apply (card_le_card sub).trans
  rw [card_product,card_univ,Fintype.card_bool]
  have c := Nat.mul_le_mul_right 2 (native_geometric_partner_count cu b q)
  convert c using 1
  ring

end
end C183Reach
