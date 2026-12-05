/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Compat.Rooted

/-! Native color sum in the compatible-family coordinates themselves.
Activities use the standalone physical pocket and the fixed background;
the only other-pocket dependence is the exact ordered nesting factor.
This is a finite identity, with no connected-log expansion assumed. -/

@[expose] public section

namespace C183Compat
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- Reads the grid value at the physical anchor of a pocket. -/
def anchorRead (u g : Grid L) : F₂ :=
  g (physicalAnchor u).1 (physicalAnchor u).2

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem flat_anchor_read (u g : Grid L) (flat : gradient g (gridRoot u) = 0) :
    anchorRead u g=launch g (gridRoot u) := by
  rcases physical_anchor_is_endpoint u with h|h
  · unfold anchorRead launch
    rw [h]
  · unfold anchorRead
    rw [h]
    rw [gradient_head_minus_launch] at flat
    exact sub_eq_zero.mp flat

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The field contribution to the pocket exponent, summed over its cut bonds. -/
def pocketTheta (β t : ℝ) (a : Mark L) (u : Grid L) : ℝ :=
  β*t*∑ e∈gridCuts u,bondRead a (gridSpin u) e

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The perimeter Boltzmann factor times the even part of the pocket field weight. -/
def pocketEven (β J t : ℝ) (a : Mark L) (u : Grid L) : ℝ :=
  Real.exp (-2*β*J*((gridCuts u).card:ℝ))*Real.cosh (pocketTheta β t a u)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The perimeter factor times the odd pocket field weight and the background sign at its anchor. -/
def pocketOdd (β J t : ℝ) (a B : Mark L) (u : Grid L) : ℝ :=
  flipSign (anchorRead u (bits B)) *
    (Real.exp (-2*β*J*((gridCuts u).card:ℝ))*Real.sinh (pocketTheta β t a u))

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The sign from reading the outer grid at the inner pocket anchor. -/
def orderedNesting (outer inner : Grid L) : ℝ := flipSign (anchorRead inner outer)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The pocket activity for the chosen color, including all other pockets in the odd case. -/
def pocketColored (β J t : ℝ) (a B : Mark L) (F : Finset (Grid L))
    (u : Grid L) (c : Bool) : ℝ :=
  if c then pocketOdd β J t a B u * ∏ v∈F.erase u,orderedNesting v u
  else pocketEven β J t a u

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The finite color sum of products of pocket activities for a family. -/
def compatibleColorPolynomial (β J t : ℝ) (a B : Mark L) (F : Finset (Grid L)) : ℝ :=
  ∑ sig : (↥F)→Bool, ∏ u : (↥F),pocketColored β J t a B F u.val (sig u)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- Identifies short walls with the members of their canonical pocket family. -/
def shortGridEquiv (s : Mark L) {R : ℕ} (r : R ≤ L) {F : Finset (Grid L)}
    (h : shortFamily s r = F) : Short s R ≃ ↥F :=
  Equiv.ofBijective
    (fun c=>⟨shortGrid s r c,h ▸ mem_image.mpr ⟨c,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ eq=>short_grid_injective s r (congrArg Subtype.val eq),by
      intro u
      have um : u.val∈shortFamily s r := h.symm ▸ u.property
      obtain ⟨c,_,ce⟩ := mem_image.mp um
      exact ⟨c,Subtype.ext ce⟩⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem short_grid_equiv_val (s : Mark L) {R : ℕ} (r : R ≤ L) {F : Finset (Grid L)}
    (h : shortFamily s r = F) (c : Short s R) :
    (shortGridEquiv s r h c).val=shortGrid s r c := rfl

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem external_grid_in_compatible_coordinates {B : Mark L} {F : Finset (Grid L)}
    {R : ℕ} {r : R ≤ L} (h : Compatible B r F) (long : longOnly R B)
    (c : Short (restorePhysical B F) R) :
    externalGrid (restorePhysical B F) r c=
      bits B+∑ v∈F.erase (shortGrid (restorePhysical B F) r c),v := by
  let u := shortGrid (restorePhysical B F) r c
  have hu : u∈F :=
    (restore_all_and_only_short_components h long) ▸ mem_image.mpr ⟨c,mem_univ _,rfl⟩
  have add := sum_erase_add F (fun v : Grid L=>v) hu
  unfold externalGrid
  rw [restore_bits]
  change bits B+∑ v∈F,v-u=_
  rw [←add]
  abel

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem compatible_own_external_sign {B : Mark L} {F : Finset (Grid L)}
    {R : ℕ} {r : R ≤ L} (h : Compatible B r F) (long : longOnly R B)
    (c : Short (restorePhysical B F) R) :
    let s := restorePhysical B F
    let u := shortGrid s r c
    externalSign s r c = flipSign (anchorRead u (bits B)) *
      ∏ v∈F.erase u,orderedNesting v u := by
  intro s u
  have hr : gridRoot u∈wallBonds s c.val := by
    rw [←grid_cuts_short s r c]
    exact grid_root_mem (show canonicalShort r u from ⟨s,c,rfl⟩)
  have flat := external_flat s r c hr (meet_refl _)
  have ext := own_external_launch s r c hr
  rw [←flat_anchor_read u _ flat] at ext
  rw [←ext,external_grid_in_compatible_coordinates h long c]
  simp only [anchorRead,orderedNesting,Pi.add_apply,Finset.sum_apply,flip_sign_add,flip_sign_finset]
  rfl

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem compatible_local_color_sum (β J t : ℝ) (a : Mark L)
    {B : Mark L} {F : Finset (Grid L)} {R : ℕ} {r : R ≤ L}
    (h : Compatible B r F) (long : longOnly R B)
    (c : Short (restorePhysical B F) R) :
    let s := restorePhysical B F
    let u := shortGrid s r c
    Real.exp (pieceEnergy β J t a s (wallBonds s c.val)) =
      ∑ b : Bool,pocketColored β J t a B F u b := by
  intro s u
  have theta : shortTheta β t a s r c=pocketTheta β t a u := by
    unfold shortTheta pocketTheta
    rw [show u=shortGrid s r c from rfl,grid_cuts_short]
    rfl
  have support : wallBonds s c.val=gridCuts u := (grid_cuts_short s r c).symm
  rw [native_piece_short_theta β J t a s r c,theta,support]
  have split := exp_signed_split (-2*β*J*((gridCuts u).card:ℝ)) (pocketTheta β t a u)
    (launch (externalGrid s r c) (rootBond s c.val))
  change Real.exp (-2*β*J*((gridCuts u).card:ℝ)+externalSign s r c*pocketTheta β t a u)=
    Real.exp (-2*β*J*((gridCuts u).card:ℝ))*
      (Real.cosh (pocketTheta β t a u)+externalSign s r c*Real.sinh (pocketTheta β t a u)) at split
  rw [split,compatible_own_external_sign h long c,Fintype.sum_bool]
  simp only [pocketColored,pocketOdd,pocketEven,Bool.false_eq_true,ite_false,ite_true]
  ring

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem native_family_color_is_ordered_pair_polynomial (β J t : ℝ) (a : Mark L)
    {B : Mark L} {F : Finset (Grid L)} {R : ℕ} {r : R ≤ L}
    (h : Compatible B r F) (long : longOnly R B) :
    familyColor β J t a B r F=compatibleColorPolynomial β J t a B F := by
  let s := restorePhysical B F
  have bg : longBackground s r=B := restore_exact_long_background h long
  have fg : shortFamily s r=F := restore_all_and_only_short_components h long
  unfold familyColor compatibleColorPolynomial
  change colorPoly β J t a s B r=_
  rw [←bg, color_sum_is_actual_short_boltzmann, bg, short_piece_energy_sum, Real.exp_sum,
    ←Fintype.prod_sum]
  apply Fintype.prod_equiv (shortGridEquiv s r fg)
  intro c
  rw [short_grid_equiv_val]
  exact compatible_local_color_sum β J t a h long c

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem native_mixed_partition_exact_colored_compatible_gas (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (long : longOnly R B) :
    nativeMixedShortΞ β J t a B r=
      ∑ F∈compatibleFamilies B r,compatibleColorPolynomial β J t a B F := by
  rw [native_compatible_mixed_partition β J t a B r long]
  apply sum_congr rfl
  intro F h
  exact native_family_color_is_ordered_pair_polynomial β J t a ((mem_filter.mp h).2) long

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem physical_mixed_pressure_exact_colored_compatible_gas (β J t : ℝ) (a s : Mark L)
    {R : ℕ} (r : R ≤ L) :
    shortPressure β J t a (longBackground s r) r=
      Real.log (∑ F∈compatibleFamilies (longBackground s r) r,
        compatibleColorPolynomial β J t a (longBackground s r) F) := by
  unfold shortPressure
  rw [native_mixed_partition_exact_colored_compatible_gas β J t a _ r
    (long_background_has_no_short s r)]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The ordered nesting sign for odd inner color and the neutral factor for even color. -/
def orderedColorFactor (outer inner : Grid L) (odd : Bool) : ℝ :=
  if odd then orderedNesting outer inner else 1

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The two ordered color factors for separated pockets, with zero for a forbidden pair. -/
def physicalPairFactor (u v : Grid L) (b c : Bool) : ℝ :=
  if separated (gridCuts u) (gridCuts v) then
    orderedColorFactor u v c * orderedColorFactor v u b else 0

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem ordered_color_factor_sign (u v : Grid L) (c : Bool) :
    orderedColorFactor u v c=1 ∨ orderedColorFactor u v c= -1 := by
  cases c
  · exact Or.inl rfl
  · change flipSign (anchorRead v u)=1 ∨ flipSign (anchorRead v u)= -1
    by_cases a : anchorRead v u=0
    · exact Or.inl (a ▸ flip_sign_zero)
    · rw [nonzero_bit_eq_one a]
      exact Or.inr (by norm_num [flipSign,paritySign_one])

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem physical_pair_factor_symmetric (u v : Grid L) (b c : Bool) :
    physicalPairFactor u v b c=physicalPairFactor v u c b := by
  have eq : separated (gridCuts u) (gridCuts v) ↔ separated (gridCuts v) (gridCuts u) :=
    ⟨separated_symm,separated_symm⟩
  by_cases q : separated (gridCuts u) (gridCuts v)
  · simp [physicalPairFactor,q,eq.mp q,mul_comm]
  · simp [physicalPairFactor,q,show ¬separated (gridCuts v) (gridCuts u) from fun h=>q (eq.mpr h)]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem physical_pair_mayer_values (u v : Grid L) (b c : Bool) :
    physicalPairFactor u v b c-1=0 ∨ physicalPairFactor u v b c-1= -1 ∨
      physicalPairFactor u v b c-1= -2 := by
  unfold physicalPairFactor
  split
  · rcases ordered_color_factor_sign u v c with a|a <;>
      rcases ordered_color_factor_sign v u b with d|d <;> norm_num [a,d]
  · norm_num

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem repeated_contour_pair_is_forbidden {R : ℕ} {r : R ≤ L}
    {u : Grid L} (can : canonicalShort r u) (b c : Bool) :
    physicalPairFactor u u b c=0 := by
  obtain ⟨e,he⟩ := canonical_support_nonempty can
  have bad : ¬separated (gridCuts u) (gridCuts u) :=
    fun h=>h e he e he (meet_refl e)
  simp [physicalPairFactor,bad]

end
end C183Compat
