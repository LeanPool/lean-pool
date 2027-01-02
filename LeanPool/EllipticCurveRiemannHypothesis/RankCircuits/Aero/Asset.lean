/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bose.Device
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.QPrice

/-! # Assets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

open scoped Classical in
/-- Unscored device. -/
@[simps] abbrev baseDev {S X A : Type} (L : Layout S X) (f : X → A) :
    Device S A where
  X := X
  loc := L
  w := fun _ => 0
  isScore := .const _ _
  val := f

open scoped Classical in
/-- QPrice with an extension to devices. -/
structure Market (S K : Type) [Field K] where
  /-- The real absolute value on `K` underlying the market. -/
  v : AbsoluteValue K ℝ
  /-- The Boolean parameter `na` of the price `q`. -/
  na : Bool
  /-- The real parameter `k` of the price `q`. -/
  k : ℝ
  /-- The price on layouts that the market extends. -/
  q : QPrice S v na k
  /-- The extended real worth of each device. -/
  worth : Device S K → EReal
  base {X} [Finite X] (L : Layout S X) (f) :
    worth (baseDev L f) = embedBot (q.val L f)
  prod (D E) : worth (D.prod E) = worth D + worth E
  bonus (D c) : worth (D.bonus c) = worth D + c
  iso {D E} (e : D.X ≃ E.X) (h : D.loc.Local E.loc e)
    (hv : ∀ x, D.val x = E.val (e x))
    (hw : ∀ x, D.w x = E.w (e x)) :
    worth D = worth E

  kernel {A X Y} [AddCommMonoid A] [Module K A] [Fintype X] [Fintype Y]
    {L : Layout S X} {M : Layout S Y} {f : X → A} {g : Y → A}
    (G : X × Y → K) (hp : (L.prod M).Pure G)
    (hc : ∀ x, ColumnBound v na 1 (fun y => G (x,y)))
    (hg : ∀ y, g y = ∑ x, G (x,y) • f x)
    (R : Reader S K A) :
    worth (read R (baseDev M g)) ≤ worth (read R (baseDev L f))

variable {S K A : Type} [Field K] (P : Market S K)

open scoped Classical in
/-- Implementation: quotient by contextual value. Package opaquely,
to keep elaborator/kernel from reducing into devices unnecessarily. -/
structure Floor (P : Market S K) (A : Type) [AddCommMonoid A] [Module K A] where
  /-- The partially ordered type of contextual values of devices. -/
  carrier : Type 1
  /-- The partial order on the carrier of contextual values. -/
  [order : PartialOrder carrier]
  /-- The surjective map sending a device to its value in the carrier. -/
  mint : Device S A → carrier
  /-- The evaluation of a carrier element by a reader, as an extended real. -/
  run : Reader S K A → carrier → EReal
  onto : Function.Surjective mint
  formula (R D) : run R (mint D) = P.worth (read R D)
  le {x y} : x ≤ y ↔ ∀ R, run R x ≤ run R y

theorem nonempty_floor (P : Market S K) (A : Type) [AddCommMonoid A] [Module K A] :
    Nonempty (Floor P A) :=
  ⟨{
    carrier := Set.range fun D : Device S A => fun R => P.worth (read R D)
    mint D := ⟨_,D,rfl⟩
    run R x := x.val R
    onto := by rintro ⟨_,D,rfl⟩; exact ⟨_,rfl⟩
    formula _ _ := rfl
    le := Iff.rfl
  }⟩

/-- A chosen `Floor` of the market over the module `A`. -/
@[no_expose] noncomputable def venue (P : Market S K) (A : Type) [AddCommMonoid A] [Module K A] :
    Floor P A :=
  Classical.choice (nonempty_floor P A)

open scoped Classical in
/-- Asset: a device, retaining only its contextual prices. -/
def Asset (P : Market S K) (A : Type) [AddCommMonoid A] [Module K A] : Type 1 :=
  (venue P A).carrier

section
variable [AddCommMonoid A] [Module K A]

open scoped Classical in
instance : PartialOrder (Asset P A) := (venue P A).order

open scoped Classical in
/-- Value as paired with a reader. -/
def run {P : Market S K} (R : Reader S K A) (x : Asset P A) : EReal :=
  (venue P A).run R x

open scoped Classical in
/-- The asset as represented by this device. -/
def mint (D : Device S A) : Asset P A :=
  (venue P A).mint D

open scoped Classical in
@[simp] lemma run_mint (R : Reader S K A) (D) :
    run R (mint P D) = P.worth (read R D) := (venue P A).formula R D

open scoped Classical in
lemma mint_surj : Function.Surjective (mint P (A := A)) := (venue P A).onto

variable {P}

open scoped Classical in
@[elab_as_elim] lemma mint_ind {motive : Asset P A → Prop} (x : Asset P A)
    (mint : ∀ D, motive (mint P D)) : motive x := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  exact mint D

open scoped Classical in
/-- A chosen representative of the asset `x`, a preimage under `mint`. -/
def Asset.dev (x : Asset P A) := (mint_surj P x).choose

open scoped Classical in
@[simp] lemma mint_dev (x : Asset P A) : mint P x.dev = x := (mint_surj P x).choose_spec

open scoped Classical in
lemma asset_ext {x y : Asset P A} (h : ∀ R, run R x = run R y) : x = y :=
  le_antisymm ((venue P A).le.mpr fun r => (h r).le) ((venue P A).le.mpr fun r => (h r).ge)

open scoped Classical in
lemma asset_le {x y : Asset P A} (h : ∀ R, run R x ≤ run R y) : x ≤ y := (venue P A).le.mpr h

open scoped Classical in
@[gcongr] lemma run_le_run (R : Reader S K A) {x y : Asset P A} (h : x ≤ y) :
    run R x ≤ run R y := (venue P A).le.mp h R

open scoped Classical in
lemma mint_eq {D E : Device S A} (e : D.X ≃ E.X)
    (hl : D.loc.Local E.loc e)
    (hv : ∀ x, D.val x = E.val (e x))
    (hw : ∀ x, D.w x = E.w (e x)) : mint P D = mint P E := by
  apply asset_ext
  intro R
  rw [run_mint,run_mint]
  refine P.iso (.prodCongr (.refl _) e) (fun s _ _ h => ⟨h.1,hl s h.2⟩) ?_ ?_
  · simp [hv]
  · simp [hw]

open scoped Classical in
/-- Evaluate via linear functional. -/
def charge (L : A →ₗ[K] K) : Asset P A →o EReal :=
  ⟨run (Device.pure L), fun _ _ => run_le_run _⟩

open scoped Classical in
lemma charge_mint (L : A →ₗ[K] K) (D) :
    charge L (mint P D) = P.worth (D.map L) := by
  change run (Device.pure L) (mint P D) = _
  rw [run_mint]
  exact P.iso (.punitProd D.X) (fun _ _ _ h => h.2) (fun _ => rfl)
    (fun _ => zero_add _)

end

variable [CommSemiring A] [Algebra K A]

open scoped Classical in
private lemma mint_comm (D E : Device S A) :
    mint P (D.prod E) = mint P (E.prod D) :=
  mint_eq (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => mul_comm ..) (fun _ => add_comm ..)

open scoped Classical in
lemma run_extend (R : Reader S K A) (D E) :
    run R (mint P (D.prod E)) = run (extend R D) (mint P E) := by
  rw [run_mint,run_mint]
  exact P.iso (Equiv.prodAssoc ..).symm
    (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
    (fun _ => rfl) (fun _ => (add_assoc ..).symm)

open scoped Classical in
private lemma mint_congr {D E D' E' : Device S A}
    (h : mint P D = mint P D') (g : mint P E = mint P E') :
    mint P (D.prod E) = mint P (D'.prod E') := by
  apply asset_ext
  intro R
  rw [run_extend, g, ← run_extend, mint_comm _ D, mint_comm _ D',
    run_extend, run_extend, h]

open scoped Classical in
instance : Zero (Asset P A) := ⟨mint P (Device.pure 1)⟩
open scoped Classical in
instance : Add (Asset P A) := ⟨fun x y => mint P (x.dev.prod y.dev)⟩

open scoped Classical in
@[simp] lemma mint_zero : mint P (Device.pure (1:A)) = 0 := rfl
open scoped Classical in
@[simp] lemma mint_prod (D E : Device S A) :
    mint P (D.prod E) = mint P D + mint P E :=
  (mint_congr P (mint_dev _) (mint_dev _)).symm

open scoped Classical in
instance : AddCommMonoid (Asset P A) where
  nsmul := nsmulRec
  zero_add x := by
    induction x using mint_ind with | mint D =>
    rw [← mint_zero,← mint_prod]
    exact mint_eq (.punitProd _) (fun _ _ _ h => h.2)
      (fun _ => one_mul _) (fun _ => zero_add _)
  add_zero x := by
    induction x using mint_ind with | mint D =>
    rw [← mint_zero,← mint_prod]
    exact mint_eq (.prodPUnit _) (fun _ _ _ h => h.1)
      (fun _ => mul_one _) (fun _ => add_zero _)
  add_comm x y := by
    obtain ⟨D,rfl⟩ := mint_surj P x
    obtain ⟨E,rfl⟩ := mint_surj P y
    simpa using mint_comm P D E

  add_assoc x y z := by
    obtain ⟨D,rfl⟩ := mint_surj P x
    obtain ⟨E,rfl⟩ := mint_surj P y
    obtain ⟨F,rfl⟩ := mint_surj P z
    simp only [← mint_prod]
    exact mint_eq (.prodAssoc ..) (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
      (fun _ => mul_assoc ..) (fun _ => add_assoc ..)

open scoped Classical in
lemma run_mint_add (R : Reader S K A) (D) (x : Asset P A) :
    run R (mint P D + x) = run (extend R D) x := by
  obtain ⟨E,rfl⟩ := mint_surj P x
  rw [← mint_prod, run_extend]

open scoped Classical in
instance : IsOrderedAddMonoid (Asset P A) where
  add_le_add_left x y h z := by
    obtain ⟨D,rfl⟩ := mint_surj P z
    apply asset_le
    intro R
    rw [add_comm x,add_comm y,run_mint_add,run_mint_add]
    exact run_le_run _ h

open scoped Classical in
@[simp] lemma mint_pi {I : Type} [Fintype I] (D : I → Device S A) :
    mint P (Device.pi D) = ∑ i, mint P (D i) := by
  rcases isEmpty_or_nonempty I with h|⟨⟨i⟩⟩
  · rw [Finset.univ_eq_empty,Finset.sum_empty,← mint_zero]
    exact mint_eq (Equiv.ofUnique ..) (fun _ _ _ _ => trivial) (by simp) (by simp)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, ← mint_pi (fun j : {j // j ≠ i} => D j),
    ← mint_prod]
  exact mint_eq (.piSplitAt i (fun j => (D j).X)) (fun _ _ _ h => ⟨h i,fun j => h j⟩)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ i)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun h => h rfl)

variable {P}

open scoped Classical in
/-- Cash. -/
def coin : ℝ →+ Asset P A where
  toFun c := mint P ((Device.pure 1).bonus c)
  map_zero' := by
    rw [← mint_zero]
    exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => add_zero _)
  map_add' c d := by
    rw [← mint_prod]
    exact mint_eq (Equiv.prodPUnit _).symm (fun _ _ _ _ => ⟨trivial,trivial⟩)
      (fun _ => (one_mul _).symm) (by simp)

open scoped Classical in
lemma mint_bonus (D : Device S A) (c) :
    mint P (D.bonus c) = mint P D + coin c := by
  change _ = _ + mint P _
  rw [← mint_prod]
  exact mint_eq (Equiv.prodPUnit _).symm (fun _ _ _ h => ⟨h,trivial⟩)
    (fun _ => (mul_one _).symm) (fun _ => congrArg (_ + ·) (zero_add _).symm)

open scoped Classical in
@[simp] lemma run_coin (R : Reader S K A) (x : Asset P A) (c) :
    run R (x + coin c) = run R x + c := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  rw [← mint_bonus,run_mint,run_mint,← P.bonus]
  exact P.iso (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => (add_assoc ..).symm)

open scoped Classical in
@[simp] lemma charge_coin (L : A →ₗ[K] K) (x : Asset P A) (c) :
    charge L (x + coin c) = charge L x + c :=
  run_coin ..

open scoped Classical in
@[gcongr] lemma coin_mono : Monotone (coin (P := P) (A := A)) := by
  intro c d h
  apply asset_le
  intro R
  rw [← zero_add (coin c), ← zero_add (coin d), run_coin, run_coin]
  exact add_le_add le_rfl (EReal.coe_le_coe h)

open scoped Classical in
lemma coin_move {x y : Asset P A} (c : ℝ) :
    x + coin c ≤ y ↔ x ≤ y + coin (-c) := by
  constructor
  · intro h
    simpa [add_assoc, ← map_add] using add_le_add_left h (coin (-c))
  intro h
  simpa [add_assoc, ← map_add] using add_le_add_left h (coin c)

open scoped Classical in
lemma coin_cancel {x y : Asset P A} (c : ℝ) :
    x + coin c ≤ y + coin c ↔ x ≤ y := by rw [coin_move]; simp [add_assoc, ← map_add]

end OAI.NumberTheory.RankCircuits.Aero
