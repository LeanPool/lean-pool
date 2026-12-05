/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Color.Core

/-! Exact periodic occurrence activities and their signs. The odd color
of a short wall receives one minus for each other short pocket covering
its launch point. Long-loop signs come from the actual long-only spin,
not from a compact filling of a long or winding component. -/

@[expose] public section

namespace C183Color
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The wall pocket below the size cutoff, with zero substituted for a long wall. -/
def fillIfShort (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Wall s) : Grid L :=
  if sh : (wallBonds s c).card<R then pocket s c (sh.trans_le r) else 0

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem external_grid_other_pockets (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) :
    externalGrid s r c =
      bits (longBackground s r)+ ∑ g∈(univ.erase c.val),fillIfShort s r g := by
  have hg : fillIfShort s r c.val=shortGrid s r c := by
    simp [fillIfShort,c.property,shortGrid]
  have eq := sum_erase_add univ (fillIfShort s r) (mem_univ c.val)
  change _+_=shortFilling s r at eq
  rw [hg] at eq
  unfold externalGrid
  rw [←long_background_recover s r,←eq]
  abel

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem different_actual_walls_do_not_touch (s : Mark L) {c d : Wall s} (ne : c ≠ d)
    {e f : Bond L} (he : e ∈ wallBonds s c) (hf : f ∈ wallBonds s d) : ¬meet e f := by
  intro m
  obtain ⟨en,ec⟩ := (mem_wall _ _ _).mp he
  obtain ⟨fn,fd⟩ := (mem_wall _ _ _).mp hf
  let E : Active s := ⟨e,en⟩
  let F : Active s := ⟨f,fn⟩
  have q : Relation.EqvGen (fun x y : Active s=>meet x.val y.val) E F := .rel _ _ m
  have a : wallOf s E=wallOf s F := Quotient.sound q
  exact ne (ec.symm.trans (a.trans fd))

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem other_short_pocket_constant_at_selected_wall (s : Mark L) {R : ℕ}
    (r : R ≤ L) {c d : Short s R} (ne : c ≠ d) {e f : Bond L}
    (he : e ∈ wallBonds s c.val) (hf : f ∈ wallBonds s c.val) :
    launch (shortGrid s r d) e=launch (shortGrid s r d) f := by
  apply launch_constant_on_wall (c:=c.val) _ s _ he hf
  intro e' he' f' mm
  rw [gradient_shortGrid]
  have miss : f'∉wallBonds s d.val := fun hd=>
    different_actual_walls_do_not_touch s (fun er=>ne (Subtype.ext er)) he' hd mm
  exact ite_eq_right miss

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem long_only_spin_constant_at_short_wall (s : Mark L) {R : ℕ}
    (r : R ≤ L) (c : Short s R) {e f : Bond L}
    (he : e ∈ wallBonds s c.val) (hf : f ∈ wallBonds s c.val) :
    launch (bits (longBackground s r)) e=launch (bits (longBackground s r)) f := by
  apply launch_constant_on_wall (c:=c.val) _ s _ he hf
  intro e' he' f' mm
  change flux (longBackground s r) f'=0
  by_contra! n
  have h : f'∈cutBonds (longBackground s r) := (mem_cut _ _).mpr n
  rw [long_background_cuts] at h
  obtain ⟨fActive,large⟩ := (mem_filter.mp h).2
  let d := wallOf s ⟨f',fActive⟩
  have df : f'∈wallBonds s d := (mem_wall _ _ _).mpr ⟨fActive,rfl⟩
  have nd : c.val≠d := fun eq=> (not_le_of_gt c.property) (eq.symm ▸ large)
  exact different_actual_walls_do_not_touch s nd he' df mm

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The flip sign read from the background at the launching site of a bond. -/
def basedSign (B : Mark L) (e : Bond L) : ℝ := flipSign (launch (bits B) e)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- Product of the signs contributed by the other short pockets at the root bond. -/
def surroundingSign (s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) : ℝ :=
  ∏ g∈(univ.erase c.val),flipSign (launch (fillIfShort s r g) (rootBond s c.val))

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem sign_is_background_times_surroundings (s : Mark L) {R : ℕ}
    (r : R ≤ L) (c : Short s R) :
    externalSign s r c=basedSign (longBackground s r) (rootBond s c.val)*surroundingSign s r c := by
  unfold externalSign basedSign surroundingSign launch
  rw [external_grid_other_pockets]
  simp only [Pi.add_apply,Finset.sum_apply,flip_sign_add,flip_sign_finset]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The field contribution to a short wall exponent, evaluated on its pocket spins. -/
def shortTheta (β t : ℝ) (a s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) : ℝ :=
  β*t*∑ e∈wallBonds s c.val,bondRead a (pocketSpin s r c) e

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The wall-length Boltzmann factor times the even part of the short wall field weight. -/
def evenActivity (β J t : ℝ) (a s : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) : ℝ :=
  Real.exp (-2*β*J*((wallBonds s c.val).card:ℝ))*Real.cosh (shortTheta β t a s r c)

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The signed odd part of the short wall weight for a specified background. -/
def oddActivity (β J t : ℝ) (a s B : Mark L) {R : ℕ} (r : R ≤ L) (c : Short s R) : ℝ :=
  basedSign B (rootBond s c.val) *
    (Real.exp (-2*β*J*((wallBonds s c.val).card:ℝ))*Real.sinh (shortTheta β t a s r c))

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem native_piece_short_theta (β J t : ℝ) (a s : Mark L) {R : ℕ} (r : R ≤ L)
    (c : Short s R) :
    pieceEnergy β J t a s (wallBonds s c.val)=
      -2*β*J*((wallBonds s c.val).card:ℝ)+externalSign s r c*shortTheta β t a s r c := by
  have e : (∑ e∈wallBonds s c.val,bondRead a s e)=
      ∑ e∈wallBonds s c.val,externalSign s r c*bondRead a (pocketSpin s r c) e :=
    sum_congr rfl (fun _ he=>own_actual_jump a s r c he)
  unfold pieceEnergy shortTheta
  rw [e,←mul_sum]
  ring

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem exp_signed_split (a b : ℝ) (u : F₂) :
    Real.exp (a+flipSign u*b)=Real.exp a*(Real.cosh b+flipSign u*Real.sinh b) := by
  rw [Real.exp_add]
  congr 1
  fin_cases u
  · have e : (flipSign ((0:F₂)))=1 := flip_sign_zero
    change Real.exp (flipSign (0:F₂)*b)=Real.cosh b+flipSign (0:F₂)*Real.sinh b
    rw [e,one_mul,one_mul,Real.cosh_add_sinh]
  · have e : (flipSign ((1:F₂)))= -1 := by norm_num [flipSign,paritySign_one]
    change Real.exp (flipSign (1:F₂)*b)=Real.cosh b+flipSign (1:F₂)*Real.sinh b
    rw [e,neg_one_mul,neg_one_mul,←sub_eq_add_neg,Real.cosh_sub_sinh]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem actual_two_color_wall (β J t : ℝ) (a s : Mark L) {R : ℕ} (r : R ≤ L)
    (c : Short s R) :
    Real.exp (pieceEnergy β J t a s (wallBonds s c.val)) =
      evenActivity β J t a s r c+
        oddActivity β J t a s (longBackground s r) r c*surroundingSign s r c := by
  rw [native_piece_short_theta β J t a s r c]
  have eq := exp_signed_split (-2*β*J*((wallBonds s c.val).card:ℝ))
    (shortTheta β t a s r c) (launch (externalGrid s r c) (rootBond s c.val))
  change Real.exp (-2*β*J*((wallBonds s c.val).card:ℝ)+externalSign s r c*shortTheta β t a s r c)=_
    at eq
  rw [eq]
  change _ * (Real.cosh _ + externalSign s r c*Real.sinh _)=_
  rw [sign_is_background_times_surroundings]
  unfold evenActivity oddActivity
  ring

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
/-- The launching sites of the horizontal bonds of a short wall. -/
def shortLocalMarkSites (s : Mark L) {R : ℕ} (c : Short s R) : Finset (Point L) :=
  ((wallBonds s c.val).filter (fun e=>e.1=false)).image Prod.snd

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem only_horizontal_marks_affect_short_theta (β t : ℝ) (a b s : Mark L)
    {R : ℕ} (r : R ≤ L) (c : Short s R)
    (agreeMarks : ∀ x ∈ shortLocalMarkSites s c, a x.1 x.2 = b x.1 x.2) :
    shortTheta β t a s r c=shortTheta β t b s r c := by
  unfold shortTheta
  congr 1
  apply sum_congr rfl
  intro e he
  cases z : e.1
  · have h : e.2∈shortLocalMarkSites s c :=
      mem_image.mpr ⟨e,mem_filter.mpr ⟨he,z⟩,rfl⟩
    simp [bondRead,z,agreeMarks e.2 h]
  · simp [bondRead,z]

open Classical Finset C183Cold C183Walls C183Skeleton C183Aniso C183X C183Dipole in
theorem literal_color_locality (β J t : ℝ) (a b s B : Mark L)
    {R : ℕ} (r : R ≤ L) (c : Short s R)
    (agreeMarks : ∀ x ∈ shortLocalMarkSites s c, a x.1 x.2 = b x.1 x.2) :
    evenActivity β J t a s r c=evenActivity β J t b s r c ∧
    oddActivity β J t a s B r c=oddActivity β J t b s B r c := by
  have eq := only_horizontal_marks_affect_short_theta β t a b s r c agreeMarks
  simp only [evenActivity,oddActivity,eq,and_self]

end
end C183Color
