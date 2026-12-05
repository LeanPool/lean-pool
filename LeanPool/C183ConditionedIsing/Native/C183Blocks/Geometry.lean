/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Fair.Moments

/-! Actual disjoint nonwrapping vertex blocks. Local anchor coordinates
include the preceding column and succeeding row of the native square. -/

@[expose] public section

namespace C183Blocks
noncomputable section

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- Coordinates of the full disjoint blocks tiled along the two torus axes. -/
abbrev BlockIndex (L b : ℕ) := Fin (L/b) × Fin (L/b)
open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- Vertex coordinates within a square block of side length `b`. -/
abbrev LocalVertex (b : ℕ) := Fin b × Fin b
open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- Indices of plaquettes whose four vertices lie inside a block of side length `b`. -/
abbrev LocalOrigin (b : ℕ) := Fin (b-1) × Fin (b-1)

variable {L b : ℕ} [NeZero L]

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- Place one local coordinate on a torus axis at offset `k.val * b`. -/
def blockAxis (k : Fin (L / b)) (i : Fin b) : ZMod L := ((k.val*b+i.val:ℕ):ZMod L)

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
omit [NeZero L] in
theorem block_axis_nat_index_lt (k : Fin (L / b)) (i : Fin b) : k.val*b+i.val<L := by
  calc
    k.val*b+i.val < (k.val+1)*b := by rw [Nat.add_mul,one_mul]; omega
    _≤(L/b)*b := Nat.mul_le_mul_right b (by have h := k.isLt; omega)
    _≤L := Nat.div_mul_le_self _ _

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
omit [NeZero L] in
theorem actual_block_axis_injective :
    Function.Injective (fun z : Fin (L/b)×Fin b=>blockAxis z.1 z.2) := by
  intro ⟨k,i⟩ ⟨k',i'⟩ h
  change blockAxis k i=blockAxis k' i' at h
  have e := congrArg ZMod.val h
  unfold blockAxis at e
  rw [ZMod.val_natCast_of_lt (block_axis_nat_index_lt k i),
    ZMod.val_natCast_of_lt (block_axis_nat_index_lt k' i')] at e
  change k.val*b+i.val=k'.val*b+i'.val at e
  have sep (k₁ k₂ : Fin (L/b)) (u v : Fin b) (lt : k₁.val<k₂.val) :
      k₁.val*b+u.val<k₂.val*b+v.val := by
    calc
      _<(k₁.val+1)*b := by rw [Nat.add_mul,one_mul]; omega
      _≤k₂.val*b := Nat.mul_le_mul_right b (by omega)
      _≤_ := Nat.le_add_right _ _
  have kk : k.val=k'.val := by
    rcases lt_trichotomy k.val k'.val with l|eq|r
    · exact False.elim ((ne_of_lt (sep k k' i i' l)) e)
    · exact eq
    · exact False.elim ((ne_of_lt (sep k' k i' i r)) e.symm)
  have ke : k=k' := Fin.ext kk
  subst k'
  have hval : i.val=i'.val := Nat.add_left_cancel e
  have hi : i=i' := Fin.ext hval
  exact Prod.ext rfl hi

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- Embed the local vertex coordinates into the chosen block of the torus. -/
def placedVertex (k : BlockIndex L b) (i : LocalVertex b) : Site L :=
  (blockAxis k.1 i.1,blockAxis k.2 i.2)

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
omit [NeZero L] in
theorem actual_placed_vertex_injective :
    Function.Injective (fun ki : BlockIndex L b×LocalVertex b=>placedVertex (L:=L) ki.1 ki.2) := by
  intro ⟨k,i⟩ ⟨l,j⟩ h
  change placedVertex k i=placedVertex l j at h
  have h1 : (k.1,i.1)=(l.1,j.1) := actual_block_axis_injective (L:=L) (congrArg Prod.fst h)
  have h2 : (k.2,i.2)=(l.2,j.2) := actual_block_axis_injective (L:=L) (congrArg Prod.snd h)
  have hk : k=l := by
    apply Prod.ext
    · exact congrArg (fun z : Fin (L/b)×Fin b=>z.1) h1
    · exact congrArg (fun z : Fin (L/b)×Fin b=>z.1) h2
  have hi : i=j := by
    apply Prod.ext
    · exact congrArg (fun z : Fin (L/b)×Fin b=>z.2) h1
    · exact congrArg (fun z : Fin (L/b)×Fin b=>z.2) h2
  exact Prod.ext hk hi

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- The lower endpoint in `Fin b` of the unit interval indexed by `i`. -/
def localLower (i : Fin (b - 1)) : Fin b := ⟨i.val,by have h:=i.isLt; omega⟩
open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- The upper endpoint in `Fin b` of the unit interval indexed by `i`. -/
def localUpper (i : Fin (b - 1)) : Fin b := ⟨i.val+1,by have h:=i.isLt; omega⟩

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
omit [NeZero L] in
theorem block_axis_lower_upper (k : Fin (L / b)) (i : Fin (b - 1)) :
    blockAxis k (localUpper i)=blockAxis k (localLower i)+1 := by
  unfold blockAxis
  change ((k.val*b+(i.val+1):ℕ):ZMod L)=((k.val*b+i.val:ℕ):ZMod L)+1
  rw [←Nat.cast_one (R:=ZMod L),←Nat.cast_add,Nat.add_assoc]

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- The lower-right vertex used as the native plaquette anchor. -/
def localAnchorVertex (j : LocalOrigin b) : LocalVertex b := (localUpper j.1,localLower j.2)

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- The local vertex selected by the horizontal and vertical bits of a corner. -/
def localCornerVertex (j : LocalOrigin b) (c : Corner) : LocalVertex b :=
  (if c.1 then localUpper j.1 else localLower j.1,
    if c.2 then localUpper j.2 else localLower j.2)

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- The torus site of a local plaquette's anchor in the chosen block. -/
def placedOrigin (k : BlockIndex L b) (j : LocalOrigin b) : Site L :=
  placedVertex k (localAnchorVertex j)

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
omit [NeZero L] in
theorem physical_placed_origin_corner (k : BlockIndex L b) (j : LocalOrigin b) (c : Corner) :
    physicalCorner (placedOrigin (L:=L) k j) c=placedVertex k (localCornerVertex j c) := by
  obtain ⟨u,v⟩ := c
  cases u <;> cases v <;>
    simp [physicalCorner,placedOrigin,localAnchorVertex,placedVertex,localCornerVertex,
      block_axis_lower_upper]

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
omit [NeZero L] in
theorem actual_placed_origin_injective :
    Function.Injective (fun kj : BlockIndex L b×LocalOrigin b=>placedOrigin (L:=L) kj.1 kj.2) := by
  intro ⟨k,i⟩ ⟨l,j⟩ h
  change placedVertex k (localAnchorVertex i)=placedVertex l (localAnchorVertex j) at h
  have eq : (k,localAnchorVertex i)=(l,localAnchorVertex j) := actual_placed_vertex_injective h
  have eq' := congrArg Prod.snd eq
  have h1 := congrArg (fun z : LocalVertex b=>z.1.val) eq'
  have h2 := congrArg (fun z : LocalVertex b=>z.2.val) eq'
  change i.1.val+1=j.1.val+1 at h1
  change i.2.val=j.2.val at h2
  have hk : k=l := congrArg Prod.fst eq
  have hx : i.1=j.1 := Fin.ext (Nat.add_right_cancel h1)
  have hy : i.2=j.2 := Fin.ext h2
  exact Prod.ext hk (Prod.ext hx hy)

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- The origins of all plaquettes contained in the full disjoint blocks. -/
def keptOrigins (L b : ℕ) : Finset (Site L) :=
  (univ:Finset (BlockIndex L b×LocalOrigin b)).image (fun z=>placedOrigin z.1 z.2)

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
theorem exact_actual_kept_origin_count (L b : ℕ) :
    (keptOrigins L b).card=(L/b)^2*(b-1)^2 := by
  unfold keptOrigins
  rw [card_image_of_injective _ actual_placed_origin_injective,card_univ]
  simp [Fintype.card_prod,pow_two]

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- The signed sum of the four products of three spins at a local plaquette. -/
def localCubicPlaquette (j : LocalOrigin b) (w : LocalVertex b → Bool) : ℝ :=
  ∑ c : Corner,(cubicSign c/8)*∏ d∈univ.erase c,spin (w (localCornerVertex j d))

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- The sum of the cubic plaquette terms wholly inside one block. -/
def localBlockSum (w : LocalVertex b → Bool) : ℝ := ∑ j : LocalOrigin b,localCubicPlaquette j w

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
/-- Restrict a torus mark word to the vertices of the chosen block. -/
def readPhysicalBlock (a : Site L → Bool) (k : BlockIndex L b) (i : LocalVertex b) : Bool :=
  a (placedVertex k i)

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
omit [NeZero L] in
theorem actual_physical_cubic_placings_match (L3 : 3 ≤ L) (a : Site L → Bool) (k : BlockIndex L b)
    (j : LocalOrigin b) :
    cubicPlaquette (placedOrigin k j) a=localCubicPlaquette j (readPhysicalBlock a k) := by
  unfold cubicPlaquette localCubicPlaquette
  refine sum_congr rfl (fun c _=>congrArg ((cubicSign c/8)*·) ?_)
  unfold physicalCharacter physicalTriple
  rw [prod_image (fun d _ e _ h=>true_physical_corner_injective L3 _ h)]
  apply prod_congr rfl
  intro d _
  rw [physical_placed_origin_corner]
  rfl

open Classical Finset C183Dipole C183Gradient C183Screened C183Fair C183X in
omit [NeZero L] in
theorem true_retained_cubic_equals_block_sum (L3 : 3 ≤ L) (a : Site L → Bool) :
    cubicSubsetSum (keptOrigins L b) a=
      ∑ k : BlockIndex L b, localBlockSum (readPhysicalBlock a k) := by
  unfold cubicSubsetSum keptOrigins
  rw [sum_image (fun _ _ _ _ h=>actual_placed_origin_injective h),Fintype.sum_prod_type]
  unfold localBlockSum
  simp_rw [actual_physical_cubic_placings_match L3]

end
end C183Blocks
