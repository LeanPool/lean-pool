/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.BoundaryCount

/-! Coordinate changes between row copies and variable blocks. Each unsigned
position belongs to one pair of opposite disks. Within one row, a positive
occurrence is paired with each negative occurrence of the same variable,
with a single extra positive occurrence on the diagonal. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

/-- Positions of a given color and sign in a row as originally written. -/
abbrev Row.Occ (r : Row G m) (j : Fin m) (s : ℤ) :=
  {p : r.Pos // r.color p = j ∧ r.sign p = s}

theorem Row.exponent_occ (r : Row G m) (j : Fin m) :
    exponent r.word j =
      (Fintype.card (r.Occ j 1) : ℤ) - Fintype.card (r.Occ j (-1)) := by
  have term (p : r.Pos) : (if r.color p = j then r.sign p else 0) =
      (if r.color p = j ∧ r.sign p = 1 then 1 else 0) -
      (if r.color p = j ∧ r.sign p = -1 then 1 else 0) := by
    rcases r.unit p with hp | hp <;> by_cases he : r.color p = j <;> simp [hp, he]
  rw [r.exponent_word]
  simp only [term, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Occ, Fintype.card_subtype]

namespace Letters
variable (rows : Fin m → Row G m) (K : Fin m → Type)

/-- Each positive dart is indexed by a row, a copy and a row position.
The same coordinates on the opposite disk give the corresponding negative dart. -/
abbrev Address := Σ i, K i × (rows i).Pos

/-- Positions with the indicated sign before reversing any disks. -/
abbrev Occurrences (j : Fin m) (s : ℤ) := Σ i, (rows i).Occ j s × K i

/-- One block for each negative occurrence in any row. -/
abbrev Aux (j : Fin m) := Σ i, (rows i).Occ j (-1)

/-- The row index of an auxiliary occurrence. -/
abbrev auxRow (j : Fin m) (a : Aux rows j) : Fin m := a.1

/-- All copies of the row belonging to each auxiliary occurrence. -/
abbrev AuxCopies (j : Fin m) := Σ a : Aux rows j, K (auxRow rows j a)

/-- The two equal summands are the paired positive and negative positions. -/
abbrev Half (j : Fin m) :=
  K j ⊕ AuxCopies rows K j ⊕ AuxCopies rows K j

instance auxCopiesDecidableEq (j : Fin m) [∀ i, DecidableEq (K i)] :
    DecidableEq (AuxCopies rows K j) :=
  @Sigma.instDecidableEqSigma _ _
    (@Sigma.instDecidableEqSigma _ _ inferInstance fun _ => inferInstance)
    fun _ => inferInstance

instance halfDecidableEq (j : Fin m) [∀ i, DecidableEq (K i)] : DecidableEq (Half rows K j) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ (auxCopiesDecidableEq rows K j) (auxCopiesDecidableEq rows K j))

/-- Index a coefficient of the exponent matrix by actual copied letter occurrences. -/
def flatten (j : Fin m) :
    AuxCopies rows K j ≃ Occurrences rows K j (-1) :=
  (Equiv.sigmaAssoc (fun i (_ : (rows i).Occ j (-1)) => K i)).trans
    (Equiv.sigmaCongrRight fun _ => Equiv.sigmaEquivProd _ _)

variable {rows}
  (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
include hw in
theorem count_occ (i j : Fin m) :
    Fintype.card ((rows i).Occ j 1) =
      Fintype.card {_u : Unit // i = j} + Fintype.card ((rows i).Occ j (-1)) := by
  have h := (rows i).exponent_occ j
  rw [hw] at h
  by_cases e : i = j
  · simp [e] at h ⊢
    omega
  · simp [e] at h ⊢
    omega

/-- Pair positive and negative occurrences of a variable for two row indices. -/
def matchOcc (i j : Fin m) :
    ({_u : Unit // i = j} ⊕ (rows i).Occ j (-1)) ≃ (rows i).Occ j 1 :=
  Fintype.equivOfCardEq ((Fintype.card_sum).trans (count_occ hw i j).symm)

/-- Index the unpaired diagonal occurrences left by the identity exponent condition. -/
def diagonal (j : Fin m) :
    K j ≃ (Σ i, {_u : Unit // i = j} × K i) where
  toFun k := ⟨j, ⟨(), rfl⟩, k⟩
  invFun x := x.2.1.property ▸ x.2.2
  left_inv _ := rfl
  right_inv := by rintro ⟨i, ⟨⟨⟩, rfl⟩, k⟩; rfl

/-- The unmatched diagonal positions and all matched positions account
for exactly the positive occurrences. The choices depend only on positions. -/
def positive (j : Fin m) :
    (K j ⊕ Occurrences rows K j (-1)) ≃ Occurrences rows K j 1 :=
  ((diagonal K j).sumCongr (Equiv.refl _)).trans
    ((Equiv.sigmaSumDistrib _ _).symm.trans
      (Equiv.sigmaCongrRight fun i =>
        (Equiv.sumProdDistrib _ _ _).symm.trans
          ((matchOcc hw i j).prodCongr (Equiv.refl (K i)))))

theorem positive_extra (j : Fin m) (k : K j) :
    positive K hw j (.inl k) =
      ⟨j, matchOcc hw j j (.inl ⟨(),rfl⟩), k⟩ := rfl

theorem positive_pair (j i : Fin m) (p : (rows i).Occ j (-1)) (k : K i) :
    positive K hw j (.inr ⟨i,p,k⟩) =
      ⟨i, matchOcc hw i j (.inr p), k⟩ := rfl

/-- Forget the fixed color and sign of an occurrence. -/
def forget {j : Fin m} {s : ℤ} (x : Occurrences rows K j s) : Address rows K :=
  ⟨x.1, x.2.2, x.2.1.val⟩

/-- Recover a disk index from its tagged copy address. -/
def untag (r : Fin m → Row G m) :
    (Σ j, Occurrences r K j 1 ⊕ Occurrences r K j (-1)) ≃ Address r K where
  toFun x := Sum.elim (forget K) (forget K) x.2
  invFun x := ⟨(r x.1).color x.2.2, if h : (r x.1).sign x.2.2 = 1 then
    .inl ⟨x.1, ⟨x.2.2, rfl, h⟩, x.2.1⟩ else
    .inr ⟨x.1, ⟨x.2.2, rfl, ((r x.1).unit _).resolve_left h⟩, x.2.1⟩⟩
  left_inv := by
    rintro ⟨j, ⟨i,⟨p,hc,hs⟩,k⟩ | ⟨i,⟨p,hc,hs⟩,k⟩⟩
    · subst j
      simp [forget, hs]
    · subst j
      simp [forget, hs]
  right_inv := by
    rintro ⟨i,k,p⟩
    dsimp
    split <;> rfl

/-- The first two blocks give positive occurrences. The last gives negative
occurrences, in the same order as their partners in the second block. -/
def byColor : (Σ j, Half rows K j) ≃ Address rows K :=
  (Equiv.sigmaCongrRight fun j =>
    ((Equiv.refl (K j)).sumCongr ((flatten rows K j).sumCongr (flatten rows K j))).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        ((positive K hw j).sumCongr (Equiv.refl _)))).trans (untag K rows)

theorem byColor_extra (j : Fin m) (k : K j) :
    byColor K hw ⟨j, .inl k⟩ = ⟨j, k, (matchOcc hw j j (.inl ⟨(),rfl⟩)).val⟩ := rfl

theorem byColor_first (j i : Fin m) (p : (rows i).Occ j (-1)) (k : K i) :
    byColor K hw ⟨j, .inr (.inl ⟨⟨i,p⟩,k⟩)⟩ =
      ⟨i, k, (matchOcc hw i j (.inr p)).val⟩ := rfl

theorem byColor_second (j i : Fin m) (p : (rows i).Occ j (-1)) (k : K i) :
    byColor K hw ⟨j, .inr (.inr ⟨⟨i,p⟩,k⟩)⟩ = ⟨i, k, p.val⟩ := rfl

theorem byColor_color (j : Fin m) (x : Half rows K j) :
    let a := byColor K hw ⟨j,x⟩
    (rows a.1).color a.2.2 = j := by
  rcases x with k | ⟨⟨i,p⟩,k⟩ | ⟨⟨i,p⟩,k⟩
  · exact (matchOcc hw j j (.inl ⟨(),rfl⟩)).property.1
  · exact (matchOcc hw i j (.inr p)).property.1
  · exact p.property.1

/-- The address belongs to the positively oriented copy of a row. -/
def forward {K : Fin m → Type} (a : Address rows K) : Prop :=
  (rows a.1).sign a.2.2 = 1

instance {K : Fin m → Type} (a : Address rows K) : Decidable (forward a) :=
  inferInstanceAs (Decidable ((rows a.1).sign a.2.2 = 1))

/-- Choose the disk in the atlas associated with a tagged copied row. -/
def chooseDisk (r : Fin m → Row G m) :
    (Address r K ⊕ Address r K) ≃ (Address r K ⊕ Address r K) :=
  let f : (Address r K ⊕ Address r K) → (Address r K ⊕ Address r K) :=
    Sum.elim (fun a => if forward a then .inl a else .inr a)
      (fun a => if forward a then .inr a else .inl a)
  have h : Function.Involutive f := by
    rintro (a|a) <;> by_cases he : forward a <;> simp [f, he]
  ⟨f, f, h, h⟩

/-- Two signs of each variable, ordered by identical copy coordinates.
The output summands are the two disk orientations. -/
def signed : (Σ j, Half rows K j ⊕ Half rows K j) ≃
    (Address rows K ⊕ Address rows K) :=
  (Equiv.sigmaSumDistrib _ _).trans
    (((byColor K hw).sumCongr (byColor K hw)).trans (chooseDisk K rows))

theorem signed_pos (j : Fin m) (x : Half rows K j) :
    let a := byColor K hw ⟨j,x⟩
    signed K hw ⟨j,.inl x⟩ = if forward a then .inl a else .inr a := rfl

theorem signed_neg (j : Fin m) (x : Half rows K j) :
    let a := byColor K hw ⟨j,x⟩
    signed K hw ⟨j,.inr x⟩ = if forward a then .inr a else .inl a := rfl

end Letters

namespace ClosedDiagram
variable (C : ClosedDiagram rows D V) [Fintype D] [Fintype V]
  (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)

/-- The disks over a fixed equation row and orientation sign. -/
abbrev Fiber (i : Fin m) (s : ℤ) :=
  {v : V // C.atlas.row v = i ∧ C.atlas.orient v = s}

/-- Identify the positively oriented disks over a row with its copy indices. -/
def plus (i : Fin m) : C.Copies i ≃ C.Fiber i 1 :=
  (Fintype.equivFinOfCardEq (α := C.Fiber i 1) (n := diskCount C.atlas.row C.atlas.orient i 1)
    (Fintype.card_subtype _)).symm

/-- Identify the negatively oriented disks over a row with its copy indices. -/
def minus (i : Fin m) : C.Copies i ≃ C.Fiber i (-1) :=
  (Fintype.equivFinOfCardEq (α := C.Fiber i (-1)) (n := diskCount C.atlas.row C.atlas.orient i 1)
    ((Fintype.card_subtype _).trans (C.balance hw i).symm)).symm

/-- Index every disk by a row, a copy number, and an orientation. -/
def diskEquiv : (Σ i, C.Copies i ⊕ C.Copies i) ≃ V := by
  let f : (Σ i, C.Copies i ⊕ C.Copies i) → V := fun x =>
    Sum.elim (fun k => (C.plus x.1 k).val) (fun k => (C.minus hw x.1 k).val) x.2
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_surjective_and_card f).mpr
  constructor
  · intro v
    rcases C.atlas.polarity v with hv | hv
    · let u : C.Fiber (C.atlas.row v) 1 := ⟨v,rfl,hv⟩
      exact ⟨⟨_, .inl ((C.plus _).symm u)⟩,
        congrArg Subtype.val ((C.plus _).apply_symm_apply u)⟩
    · let u : C.Fiber (C.atlas.row v) (-1) := ⟨v,rfl,hv⟩
      exact ⟨⟨_, .inr ((C.minus hw _).symm u)⟩,
        congrArg Subtype.val ((C.minus hw _).apply_symm_apply u)⟩
  · have h := C.signed_vertex_count hw
    rw [Nat.card_eq_fintype_card] at h
    simp only [Fintype.card_sigma, Fintype.card_sum, Finset.sum_add_distrib,
      Copies, Fintype.card_fin, h, two_mul]

theorem diskEquiv_row (i : Fin m) (k : C.Copies i ⊕ C.Copies i) :
    C.atlas.row (C.diskEquiv hw ⟨i,k⟩) = i := by
  cases k with
  | inl k => exact (C.plus i k).property.1
  | inr k => exact (C.minus hw i k).property.1

theorem diskEquiv_pos (i : Fin m) (k : C.Copies i) :
    C.atlas.orient (C.diskEquiv hw ⟨i,.inl k⟩) = 1 :=
  (C.plus i k).property.2

theorem diskEquiv_neg (i : Fin m) (k : C.Copies i) :
    C.atlas.orient (C.diskEquiv hw ⟨i,.inr k⟩) = -1 :=
  (C.minus hw i k).property.2

open Letters

/-- Recover the tagged copy of a disk once its row index is specified. -/
def retag {i : Fin m} {v : V} (h : C.atlas.row v = i) :
    (rows i).Pos ≃ (rows (C.atlas.row v)).Pos :=
  finCongr (congrArg (fun j => (rows j).n + 1) h.symm)

/-- Row coordinates give the two oppositely oriented copies of a row in
the same order, so the operator exchanging copies acts position by position. -/
def addressEquiv : (Address rows C.Copies ⊕ Address rows C.Copies) ≃ D :=
  let e : (Address rows C.Copies ⊕ Address rows C.Copies) ≃
      (Σ i, (C.Copies i ⊕ C.Copies i) × (rows i).Pos) :=
    (Equiv.sigmaSumDistrib _ _).symm.trans
      (Equiv.sigmaCongrRight fun _ => (Equiv.sumProdDistrib _ _ _).symm)
  let f : (Σ i, (C.Copies i ⊕ C.Copies i) × (rows i).Pos) ≃
      (Σ x : (Σ i, C.Copies i ⊕ C.Copies i), (rows x.1).Pos) :=
    (Equiv.sigmaCongrRight fun _ => (Equiv.sigmaEquivProd _ _).symm).trans
      (Equiv.sigmaAssoc (fun i (_ : C.Copies i ⊕ C.Copies i) => (rows i).Pos)).symm
  let g : (Σ x : (Σ i, C.Copies i ⊕ C.Copies i), (rows x.1).Pos) ≃
      (Σ v, (rows (C.atlas.row v)).Pos) :=
    Equiv.sigmaCongr (C.diskEquiv hw) (fun x => C.retag (C.diskEquiv_row hw x.1 x.2))
  ((e.trans f).trans g).trans (Equiv.ofBijective C.atlas.disk ⟨C.atlas.disk.injective, C.cover⟩)

omit [Fintype D] [Fintype V] in
private theorem retag_disk {i : Fin m} {v : V} (h : C.atlas.row v = i)
    {s : ℤ} (hs : C.atlas.orient v = s) (p : (rows i).Pos) :
    let d := fun j => C.atlas.disk ⟨v, C.retag h j⟩
    C.ribbon.color (d p) = (rows i).color p ∧
    C.ribbon.sign (d p) = s * (rows i).sign p ∧
    C.ribbon.coeff (d p) = (if s = 1 then (rows i).coeff p else
      ((rows i).coeff ((rows i).prev p))⁻¹) ∧
    C.ribbon.σ (d p) = d (if s = 1 then (rows i).next p else (rows i).prev p) := by
  subst i s
  exact ⟨C.atlas.color v p, C.atlas.sign v p, C.atlas.corner v p, C.atlas.next v p⟩

theorem address_pos (i : Fin m) (k : C.Copies i) (p : (rows i).Pos) :
    let d := fun j => C.addressEquiv hw (.inl ⟨i,k,j⟩)
    C.ribbon.color (d p) = (rows i).color p ∧
    C.ribbon.sign (d p) = (rows i).sign p ∧
    C.ribbon.coeff (d p) = (rows i).coeff p ∧
    C.ribbon.σ (d p) = d ((rows i).next p) := by
  have h := C.retag_disk (C.diskEquiv_row hw i (.inl k)) (C.diskEquiv_pos hw i k) p
  simp only [one_mul, ↓reduceIte] at h
  exact h

theorem address_neg (i : Fin m) (k : C.Copies i) (p : (rows i).Pos) :
    let d := fun j => C.addressEquiv hw (.inr ⟨i,k,j⟩)
    C.ribbon.color (d p) = (rows i).color p ∧
    C.ribbon.sign (d p) = -(rows i).sign p ∧
    C.ribbon.coeff (d p) = ((rows i).coeff ((rows i).prev p))⁻¹ ∧
    C.ribbon.σ (d p) = d ((rows i).prev p) := by
  have h := C.retag_disk (C.diskEquiv_row hw i (.inr k)) (C.diskEquiv_neg hw i k) p
  simp only [neg_one_mul, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at h
  exact h

/-- Coordinate system for the final block diagonal matrix. Unused rows
contribute no copies, but all variable blocks remain present. -/
def letterEquiv : (Σ j, Half rows C.Copies j ⊕ Half rows C.Copies j) ≃ D :=
  (signed C.Copies hw).trans (C.addressEquiv hw)

theorem letter_pos (j : Fin m) (x : Half rows C.Copies j) :
    let d := C.letterEquiv hw ⟨j,.inl x⟩
    C.ribbon.color d = j ∧ C.ribbon.sign d = 1 := by
  let a := byColor C.Copies hw ⟨j,x⟩
  have h : (rows a.1).color a.2.2 = j := byColor_color C.Copies hw j x
  change C.ribbon.color (C.addressEquiv hw (signed C.Copies hw ⟨j,.inl x⟩)) = j ∧
    C.ribbon.sign (C.addressEquiv hw (signed C.Copies hw ⟨j,.inl x⟩)) = 1
  rw [signed_pos]
  split
  · rename_i ha
    have hp := C.address_pos hw a.1 a.2.1 a.2.2
    exact ⟨hp.1.trans h, hp.2.1.trans ha⟩
  · rename_i ha
    have hn := C.address_neg hw a.1 a.2.1 a.2.2
    exact ⟨hn.1.trans h, hn.2.1.trans (by rw [((rows a.1).unit _).resolve_left ha, neg_neg])⟩

theorem letter_neg (j : Fin m) (x : Half rows C.Copies j) :
    let d := C.letterEquiv hw ⟨j,.inr x⟩
    C.ribbon.color d = j ∧ C.ribbon.sign d = -1 := by
  let a := byColor C.Copies hw ⟨j,x⟩
  have h : (rows a.1).color a.2.2 = j := byColor_color C.Copies hw j x
  change C.ribbon.color (C.addressEquiv hw (signed C.Copies hw ⟨j,.inr x⟩)) = j ∧
    C.ribbon.sign (C.addressEquiv hw (signed C.Copies hw ⟨j,.inr x⟩)) = -1
  rw [signed_neg]
  split
  · rename_i ha
    have hn := C.address_neg hw a.1 a.2.1 a.2.2
    exact ⟨hn.1.trans h, hn.2.1.trans (congrArg Neg.neg ha)⟩
  · rename_i ha
    have hp := C.address_pos hw a.1 a.2.1 a.2.2
    exact ⟨hp.1.trans h, hp.2.1.trans (((rows a.1).unit _).resolve_left ha)⟩

theorem band_partner (j : Fin m) (x : Half rows C.Copies j) :
    ∃ y : Half rows C.Copies j, C.ribbon.θ (C.letterEquiv hw ⟨j,.inl x⟩) =
      C.letterEquiv hw ⟨j,.inr y⟩ := by
  obtain ⟨⟨k,y|y⟩, e⟩ := (C.letterEquiv hw).surjective
    (C.ribbon.θ (C.letterEquiv hw ⟨j,.inl x⟩))
  · have hs := congrArg C.ribbon.sign e
    rw [C.ribbon.opposite, (C.letter_pos hw k y).2, (C.letter_pos hw j x).2] at hs
    omega
  · have hc := congrArg C.ribbon.color e
    rw [C.ribbon.sameColor, (C.letter_neg hw k y).1, (C.letter_pos hw j x).1] at hc
    subst k
    exact ⟨y,e.symm⟩

/-- In the two halves for a variable, the band involution is a permutation
from the positive half to the negative half, followed on return by its inverse. -/
def bands (j : Fin m) : Equiv.Perm (Half rows C.Copies j) := by
  let f := fun x => (C.band_partner hw j x).choose
  apply Equiv.ofBijective f
  refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,rfl⟩
  intro x y he
  have h := (C.band_partner hw j x).choose_spec
  change C.ribbon.θ _ = C.letterEquiv hw ⟨j,.inr (f x)⟩ at h
  rw [he, ← (C.band_partner hw j y).choose_spec] at h
  have hx := (C.letterEquiv hw).injective (C.ribbon.θ.injective h)
  exact Sum.inl.inj (eq_of_heq (Sigma.mk.inj hx).2)

theorem bands_pos (j : Fin m) (x : Half rows C.Copies j) :
    C.ribbon.θ (C.letterEquiv hw ⟨j,.inl x⟩) =
      C.letterEquiv hw ⟨j,.inr (C.bands hw j x)⟩ :=
  (C.band_partner hw j x).choose_spec

theorem bands_neg (j : Fin m) (x : Half rows C.Copies j) :
    C.ribbon.θ (C.letterEquiv hw ⟨j,.inr x⟩) =
      C.letterEquiv hw ⟨j,.inl ((C.bands hw j).symm x)⟩ := by
  have h := C.bands_pos hw j ((C.bands hw j).symm x)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, C.ribbon.involutive]

end ClosedDiagram
end IdentitySystem.Diagrams
