/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Compat.Components

/-! All, not just pre-enumerated, mutually non-touching canonical compact
pockets can be added to an ordinary long-only periodic background. Their
true quotient component supports survive the addition with no spurious
components, including when the background has winding components. -/

@[expose] public section

namespace C183Compat
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The spin configuration obtained by decoding a binary grid site by site. -/
def gridSpin (u : Grid L) : Mark L := fun x y=>decode (u x y)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The cut bonds of the spin configuration decoded from a grid. -/
def gridCuts (u : Grid L) : Finset (Bond L) := cutBonds (gridSpin u)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
omit [NeZero L] in
theorem grid_spin_bits (u : Grid L) : bits (gridSpin u)=u := by
  funext x y
  exact bval_decode _

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem mem_grid_cuts (u : Grid L) (e : Bond L) : e∈gridCuts u ↔ gradient u e≠0 := by
  rw [gridCuts,mem_cut]
  change gradient (bits (gridSpin u)) e≠0 ↔ _
  rw [grid_spin_bits]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem grid_cuts_short (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) :
    gridCuts (shortGrid s r c)=wallBonds s c.val :=
  short_grid_cuts s r c

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The grid is the canonical filling of some short wall. -/
def canonicalShort {R : ℕ} (r : R ≤ L) (u : Grid L) : Prop :=
  ∃ (s : Mark L) (c : Short s R),shortGrid s r c=u

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- A short pocket described by its nonempty connected cut support and coordinate vanishing. -/
def intrinsicShort (R : ℕ) (u : Grid L) : Prop :=
  (gridCuts u).Nonempty ∧ Frontier (bondGraph L) (gridCuts u) ∧ (gridCuts u).card<R ∧
  ∀ x y,x∉(gridCuts u).image (fun e=>e.2.1) ∨ y∉(gridCuts u).image (fun e=>e.2.2) →
    u x y=0

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem canonical_iff_intrinsic_compact_contour {R : ℕ} (r : R ≤ L) (u : Grid L) :
    canonicalShort r u ↔ intrinsicShort R u := by
  constructor
  · rintro ⟨s,c,rfl⟩
    unfold intrinsicShort
    rw [grid_cuts_short]
    exact ⟨wall_nonempty s c.val,wall_frontier s c.val,c.property,
      (pocket_spec s c.val (c.property.trans_le r)).2.2⟩
  · rintro ⟨ne,fr,small,vanish⟩
    obtain ⟨c,hc⟩ := closed_connected_cut_is_wall (gridSpin u) (gridCuts u) ne fr
      (fun _ h=>h) (fun _ _ _ h _=>h)
    have sc : (wallBonds (gridSpin u) c).card<R := hc.symm ▸ small
    have grad (e : Bond L) : gradient u e=C183Walls.restrict (gridSpin u) c e := by
      unfold C183Walls.restrict
      rw [hc]
      by_cases m : e∈gridCuts u
      · rw [ite_eq_left m]
        change gradient u e=gradient (bits (gridSpin u)) e
        rw [grid_spin_bits]
      · rw [ite_eq_right m]
        by_contra bad
        exact m ((mem_grid_cuts _ _).mpr bad)
    refine ⟨gridSpin u,⟨c,sc⟩,?_⟩
    change pocket (gridSpin u) c (sc.trans_le r)=u
    apply pocket_unique (gridSpin u) c (sc.trans_le r) _ _ (pocket_spec _ _ _)
    refine ⟨?_,?_,?_⟩
    · funext x y
      exact grad (false,(x,y))
    · funext x y
      exact grad (true,(x,y))
    · simpa only [columns,rows,hc] using vanish

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- A family of canonical short pockets separated from one another and from the background cuts. -/
structure Compatible (B : Mark L) {R : ℕ} (r : R ≤ L) (F : Finset (Grid L)) : Prop where
  /-- Each family member is a canonical short pocket. -/
  canonical : ∀ u∈F,canonicalShort r u
  /-- Distinct pockets have separated cut sets. -/
  separatedPair : ∀ u∈F,∀ v∈F,u≠v → separated (gridCuts u) (gridCuts v)
  /-- Each pocket cut set is separated from the background cuts. -/
  clearLong : ∀ u∈F,separated (gridCuts u) (cutBonds B)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem native_family_compatible (s : Mark L) {R : ℕ} (r : R ≤ L) :
    Compatible (longBackground s r) r (shortFamily s r) := by
  constructor
  · intro u hu
    obtain ⟨c,_,rfl⟩ := mem_image.mp hu
    exact ⟨s,c,rfl⟩
  · intro u hu v hv ne
    obtain ⟨c,_,rfl⟩ := mem_image.mp hu
    obtain ⟨d,_,rfl⟩ := mem_image.mp hv
    rw [grid_cuts_short,grid_cuts_short]
    intro e he f hf
    exact different_actual_walls_do_not_touch s
      (fun eq=>ne (congrArg (shortGrid s r) (Subtype.ext eq))) he hf
  · intro u hu e he f hf m
    obtain ⟨c,_,rfl⟩ := mem_image.mp hu
    rw [grid_cuts_short] at he
    rw [long_background_cuts] at hf
    obtain ⟨fn,big⟩ := (mem_filter.mp hf).2
    let d := wallOf s ⟨f,fn⟩
    have fd : f∈wallBonds s d := (mem_wall _ _ _).mpr ⟨fn,rfl⟩
    have nd : c.val≠d := fun eq=>(not_le_of_gt c.property) (eq.symm ▸ big)
    exact different_actual_walls_do_not_touch s nd he fd m

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
omit [NeZero L] in
theorem restore_bits (B : Mark L) (F : Finset (Grid L)) :
    bits (restorePhysical B F)=bits B+∑ u∈F,u := by
  funext x y
  exact bval_decode _

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
omit [NeZero L] in
theorem restore_flux (B : Mark L) (F : Finset (Grid L)) (e : Bond L) :
    flux (restorePhysical B F) e=flux B e+∑ u∈F,gradient u e := by
  change gradient (bits (restorePhysical B F)) e=gradient (bits B) e+_
  rw [restore_bits]
  have q : gradient (bits B + ∑ u∈F,u) e =
      gradient (bits B) e + gradient (∑ u∈F,u) e := by
    cases h : e.1 <;> simp [gradient,h,vertical,horizontal,Pi.add_apply] <;> abel
  rw [q,gradient_sum]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem restore_exact_cut_union {B : Mark L} {R : ℕ} {r : R ≤ L} {F : Finset (Grid L)}
    (h : Compatible B r F) :
    cutBonds (restorePhysical B F)=cutBonds B ∪ F.biUnion gridCuts := by
  ext e
  rw [mem_cut,restore_flux,mem_union,mem_biUnion]
  by_cases ex : ∃ u∈F,e∈gridCuts u
  · obtain ⟨u,hu,q⟩ := ex
    have b : flux B e=0 := by
      by_contra n
      exact h.clearLong u hu e q e ((mem_cut _ _).mpr n) (meet_refl e)
    have nn := (mem_grid_cuts u e).mp q
    have singly : (∑ v∈F,gradient v e)=gradient u e := by
      refine sum_eq_single_of_mem u hu (fun v hv ne=>?_ )
      by_contra nv
      exact h.separatedPair u hu v hv ne.symm e q e ((mem_grid_cuts _ _).mpr nv) (meet_refl e)
    rw [b,zero_add,singly]
    exact ⟨fun _=>Or.inr ⟨u,hu,q⟩,fun _=>nn⟩
  · have z : (∑ v∈F,gradient v e)=0 := by
      apply sum_eq_zero
      intro v hv
      by_contra n
      exact ex ⟨v,hv,(mem_grid_cuts _ _).mpr n⟩
    rw [z,add_zero,←mem_cut]
    simp [ex]

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem canonical_support_nonempty {R : ℕ} {r : R ≤ L} {u : Grid L}
    (h : canonicalShort r u) : (gridCuts u).Nonempty := by
  obtain ⟨s,c,rfl⟩ := h
  rw [grid_cuts_short]
  exact wall_nonempty _ _

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem canonical_short_of_support_equality {R : ℕ} {r : R ≤ L} {u v : Grid L}
    (cu : canonicalShort r u) (cv : canonicalShort r v)
    (he : gridCuts u = gridCuts v) : u=v := by
  obtain ⟨s,c,rfl⟩ := cu
  obtain ⟨q,d,rfl⟩ := cv
  rw [grid_cuts_short,grid_cuts_short] at he
  exact equal_wall_support_same_pocket he _ _

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem background_component_unchanged {B : Mark L} {R : ℕ} {r : R ≤ L} {F : Finset (Grid L)}
    (h : Compatible B r F) (c : Wall B) :
    ∃ d : Wall (restorePhysical B F),wallBonds (restorePhysical B F) d=wallBonds B c := by
  apply closed_connected_cut_is_wall _ _ (wall_nonempty B c) (wall_frontier B c)
  · intro e he
    rw [restore_exact_cut_union h,mem_union]
    exact Or.inl (wall_support_subset B c he)
  · intro e ec f hf m
    rw [restore_exact_cut_union h,mem_union,mem_biUnion] at hf
    rcases hf with inB|⟨u,hu,uc⟩
    · exact wall_closed_under_contact B c ec inB m
    · exact (h.clearLong u hu f uc e (wall_support_subset B c ec) (meet_symm m)).elim

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem added_component_unchanged {B : Mark L} {R : ℕ} {r : R ≤ L} {F : Finset (Grid L)}
    (h : Compatible B r F) {u : Grid L} (hu : u ∈ F) :
    ∃ c : Short (restorePhysical B F) R,
      wallBonds (restorePhysical B F) c.val=gridCuts u ∧ shortGrid (restorePhysical B F) r c=u := by
  obtain ⟨s,c,original⟩ := h.canonical u hu
  have uc : gridCuts u=wallBonds s c.val := by rw [←original,grid_cuts_short]
  have frc : Frontier (bondGraph L) (gridCuts u) := uc.symm ▸ wall_frontier s c.val
  have nnc : (gridCuts u).Nonempty := uc.symm ▸ wall_nonempty s c.val
  obtain ⟨d,newd⟩ := closed_connected_cut_is_wall (restorePhysical B F) (gridCuts u) nnc frc
      (by intro e he; rw [restore_exact_cut_union h,mem_union,mem_biUnion]; exact Or.inr ⟨u,hu,he⟩)
      (by
        intro e he f hf m
        rw [restore_exact_cut_union h,mem_union,mem_biUnion] at hf
        rcases hf with bg|⟨v,hv,vc⟩
        · exact (h.clearLong u hu e he f bg m).elim
        · by_cases eq : u=v
          · exact eq.symm ▸ vc
          · exact (h.separatedPair u hu v hv eq e he f vc m).elim)
  have ds : (wallBonds (restorePhysical B F) d).card<R := by rw [newd,uc]; exact c.property
  refine ⟨⟨d,ds⟩,newd,?_⟩
  exact (equal_wall_support_same_pocket (newd.trans uc) _ _).trans original

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem restore_all_and_only_short_components {B : Mark L} {R : ℕ} {r : R ≤ L}
    {F : Finset (Grid L)} (h : Compatible B r F) (long : longOnly R B) :
    shortFamily (restorePhysical B F) r=F := by
  let s := restorePhysical B F
  ext u
  constructor
  · intro hmem
    obtain ⟨c,_,rfl⟩ := mem_image.mp hmem
    obtain ⟨e,ec⟩ := wall_nonempty s c.val
    have ea := wall_support_subset s c.val ec
    rw [show s=restorePhysical B F from rfl,restore_exact_cut_union h,mem_union,mem_biUnion] at ea
    obtain ⟨en,cq⟩ := (mem_wall _ _ _).mp ec
    rcases ea with eb|⟨v,hv,ev⟩
    · have ebn := (mem_cut _ _).mp eb
      let b := wallOf B ⟨e,ebn⟩
      obtain ⟨d,hd⟩ := background_component_unchanged h b
      have ed : e∈wallBonds s d := by
        rw [hd]
        exact (mem_wall _ _ _).mpr ⟨ebn,rfl⟩
      obtain ⟨_,dq⟩ := (mem_wall _ _ _).mp ed
      have cb : wallBonds s c.val=wallBonds B b := by rw [cq.symm.trans dq,hd]
      exact ((not_le_of_gt c.property) (cb.symm ▸ long b)).elim
    · obtain ⟨d,dc,gv⟩ := added_component_unchanged h hv
      have ed : e∈wallBonds s d.val := by rw [dc]; exact ev
      obtain ⟨_,dq⟩ := (mem_wall _ _ _).mp ed
      have eq : c=d := Subtype.ext (cq.symm.trans dq)
      rw [eq,gv]
      exact hv
  · intro hu
    obtain ⟨c,_,eq⟩ := added_component_unchanged h hu
    exact mem_image.mpr ⟨c,mem_univ _,eq⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem restore_exact_long_background {B : Mark L} {R : ℕ} {r : R ≤ L}
    {F : Finset (Grid L)} (h : Compatible B r F) (long : longOnly R B) :
    longBackground (restorePhysical B F) r=B := by
  have f := short_fill_by_distinct_pockets (restorePhysical B F) r
  rw [restore_all_and_only_short_components h long] at f
  have bg := long_background_bits (restorePhysical B F) r
  rw [f,restore_bits,add_sub_cancel_right] at bg
  funext x y
  apply bval_inj
  exact congrFun (congrFun bg x) y

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
/-- The finite collection of pocket families compatible with the given background. -/
def compatibleFamilies (B : Mark L) {R : ℕ} (r : R ≤ L) : Finset (Finset (Grid L)) :=
  univ.filter (Compatible B r)

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem native_exact_compatible_families (B : Mark L) {R : ℕ} (r : R ≤ L)
    (long : longOnly R B) : allowedPhysicalFamilies B r=compatibleFamilies B r := by
  ext F
  rw [only_actual_families]
  unfold compatibleFamilies
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨s,hs,hF⟩
    rw [←hs,←hF]
    exact native_family_compatible s r
  · intro Fq
    exact ⟨restorePhysical B F,restore_exact_long_background Fq long,
      restore_all_and_only_short_components Fq long⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183X C183Dipole in
theorem native_compatible_mixed_partition (β J t : ℝ) (a B : Mark L) {R : ℕ}
    (r : R ≤ L) (long : longOnly R B) :
    nativeMixedShortΞ β J t a B r=∑ F∈compatibleFamilies B r,familyColor β J t a B r F := by
  rw [finite_mixed_pressure_on_true_families,native_exact_compatible_families B r long]

end
end C183Compat
