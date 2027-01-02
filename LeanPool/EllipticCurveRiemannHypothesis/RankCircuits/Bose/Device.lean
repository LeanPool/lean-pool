/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.ScoreSector

/-! # Scored devices, their prices and constructions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open scoped Classical in
/-- A scored tensor. -/
structure Device (S A : Type) where
  /-- The index type on which the layout, weight and values of the device are defined. -/
  X : Type
  /-- The layout of the index type `X` over `S`. -/
  loc : Layout S X
  /-- The real weight function on `X`, which is a score for the layout `loc`. -/
  w : X → ℝ
  isScore : loc.IsScore w
  /-- The value in `A` attached to each element of `X`. -/
  val : X → A

open scoped Classical in
/-- A device whose values are linear functionals on `A`. -/
abbrev Reader (S K A : Type) [Field K] [AddCommMonoid A] [Module K A] :=
  Device S (A →ₗ[K] K)

namespace Device

open scoped Classical in
/-- Map of coefficients. -/
@[simps!]
abbrev map (D : Device S A) (f : A → B) : Device S B :=
  { D with val := fun x => f (D.val x) }

open scoped Classical in
/-- Constant device with trivial layout. -/
@[simps]
abbrev pure (a : A) : Device S A where
  X := Unit
  loc := .subsingle S Unit
  w := fun _ => 0
  isScore := .const _ _
  val := fun _ => a

open scoped Classical in
/-- Single leg. -/
@[simps]
abbrev atom {X : Type} (s : S) (w : X → ℝ) (f : X → A) : Device S A where
  X := X
  loc := .atom s X
  w := w
  isScore := Layout.isScore_atom s w
  val := f

open scoped Classical in
/-- Product, mapping coefficients. -/
@[simps]
abbrev join (D : Device S A) (E : Device S B) (f : A → B → C) : Device S C where
  X := D.X × E.X
  loc := D.loc.prod E.loc
  w := fun p => D.w p.1 + E.w p.2
  isScore := D.isScore.prod E.isScore
  val := fun p => f (D.val p.1) (E.val p.2)

open scoped Classical in
/-- The device joining `D` and `E` by multiplying their values. -/
@[simps! X w val]
abbrev prod [Mul A] (D E : Device S A) : Device S A := D.join E (· * ·)

open scoped Classical in
/-- The product device over a finite family, adding scores and multiplying values. -/
@[simps]
abbrev pi [CommMonoid A] {I : Type} [Fintype I] (D : I → Device S A) :
    Device S A where
  X := ∀ i, (D i).X
  loc := .pi fun i => (D i).loc
  w := fun x => ∑ i, (D i).w (x i)
  isScore := .pi fun i => (D i).isScore
  val := fun x => ∏ i, (D i).val (x i)

open scoped Classical in
/-- The device `D` with the constant `c` added to its score. -/
@[simps]
abbrev bonus (D : Device S A) (c : ℝ) : Device S A :=
  { D with
    w := fun x => D.w x + c
    isScore := D.isScore.add (.const _ _) }

open scoped Classical in
/-- Price of a device. -/
def price (D : Device S K) : EReal :=
  P.sector D.loc D.w D.val

open scoped Classical in
lemma price_eq {D E : Device S K} (e : D.X ≃ E.X)
    (hl : D.loc.Local E.loc e)
    (he : ∀ x, D.val x = E.val (e x))
    (hw : ∀ x, D.w x = E.w (e x)) :
    D.price P = E.price P :=
  P.sector_equiv e hl he hw

open scoped Classical in
lemma price_prod (D E : Device S K) :
    (D.prod E).price P = D.price P + E.price P :=
  P.sector_tmul D.isScore E.isScore D.val E.val

open scoped Classical in
lemma price_bonus (D : Device S K) (c : ℝ) :
    (D.bonus c).price P = D.price P + c :=
  P.sector_add_const ..

section Read

variable [AddCommMonoid A] [Module K A]

open scoped Classical in
/-- The device obtained by applying the functional values of the reader `R` to the values of `D`. -/
@[simps! X w val]
abbrev read (R : Reader S K A) (D : Device S A) : Device S K :=
  R.join D (fun l x => l x)

open scoped Classical in
/-- Price of pairing with a reader. -/
def bill (R : Reader S K A) (D : Device S A) : EReal :=
  (read R D).price P

open scoped Classical in
/-- Contextual preorder. -/
structure Le (D E : Device S A) : Prop where
  test : ∀ R, bill P R D ≤ bill P R E

open scoped Classical in
/-- Equivalence in the contextual preorder. -/
structure Same (D E : Device S A) : Prop where
  test : ∀ R, bill P R D = bill P R E

variable {P} {D E F : Device S A}

open scoped Classical in
@[refl] lemma Le.refl (D : Device S A) : Le P D D := ⟨fun _ => le_rfl⟩
open scoped Classical in
lemma Le.trans (h : Le P D E) (i : Le P E F) : Le P D F :=
  ⟨fun r => (h.test r).trans (i.test r)⟩

open scoped Classical in
lemma Le.antisymm (h : Le P D E) (i : Le P E D) : Same P D E :=
  ⟨fun r => (h.test r).antisymm (i.test r)⟩
open scoped Classical in
lemma Same.le (h : Same P D E) : Le P D E := ⟨fun r => (h.test r).le⟩
open scoped Classical in
lemma Same.ge (h : Same P D E) : Le P E D := ⟨fun r => (h.test r).ge⟩
open scoped Classical in
@[refl] lemma Same.refl (D : Device S A) : Same P D D := ⟨fun _ => rfl⟩
open scoped Classical in
lemma Same.trans (h : Same P D E) (i : Same P E F) : Same P D F :=
  ⟨fun r => (h.test r).trans (i.test r)⟩
open scoped Classical in
lemma Same.symm (h : Same P D E) : Same P E D := ⟨fun r => (h.test r).symm⟩

open scoped Classical in
lemma Le.map [AddCommMonoid B] [Module K B] (h : Le P D E)
    {H : Type*} [FunLike H A B] [LinearMapClass H K A B] (f : H) :
    Le P (D.map f) (E.map f) := by
  refine ⟨fun r => ?_⟩
  exact h.test (r.map fun l => l.comp (LinearMap.ofClass f))

open scoped Classical in
lemma Same.map [AddCommMonoid B] [Module K B] (h : Same P D E)
    {H : Type*} [FunLike H A B] [LinearMapClass H K A B] (f : H) :
    Same P (D.map f) (E.map f) :=
  (h.le.map f).antisymm (h.ge.map f)

open scoped Classical in
lemma bill_bonus (R : Reader S K A) (D : Device S A) (c : ℝ) :
    bill P R (D.bonus c) = bill P R D + c := by
  unfold bill
  rw [← price_bonus]
  refine price_eq P (.refl (R.X × D.X)) (fun _ _ _ h => h) (fun _ => rfl) ?_
  simp [add_assoc]

open scoped Classical in
lemma Le.bonus (h : Le P D E) (c : ℝ) : Le P (D.bonus c) (E.bonus c) := by
  refine ⟨fun r => ?_⟩
  rw [bill_bonus, bill_bonus]
  exact add_le_add (h.test r) le_rfl

open scoped Classical in
lemma same_equiv (e : D.X ≃ E.X) (hl : D.loc.Local E.loc e)
    (he : ∀ x, D.val x = E.val (e x))
    (hw : ∀ x, D.w x = E.w (e x)) :
    Same P D E := by
  refine ⟨fun r => ?_⟩
  unfold bill
  refine price_eq P (Equiv.prodCongr (.refl _) e) (fun s _ _ h => ⟨h.1,hl s h.2⟩) ?_ ?_
  · simp [he]
  · simp [hw]

open scoped Classical in
lemma le_mul (f : D.X → E.X) (g : D.X → K) (hl : D.loc.Local E.loc f)
    (hg : D.loc.Pure g)
    (he : ∀ x, D.val x = g x • E.val (f x))
    (hw : ∀ x, g x ≠ 0 → D.w x + Real.log (v (g x)) ≤ E.w (f x)) :
    Le P D E := by
  refine ⟨fun r => ?_⟩
  unfold bill price
  refine P.sector_le_of_pull_mul (read r E).isScore
    (f := fun p => (p.1, f p.2)) (fun s _ _ h => ⟨h.1,hl s h.2⟩)
    (hg.pull (r.loc.local_snd D.loc)) ?_ ?_
  · simp [he, mul_comm]
  · rintro ⟨i,x⟩ h
    simp only [add_assoc]
    exact add_le_add le_rfl (hw _ (fun hz => h (by simp [he,hz])))

open scoped Classical in
lemma le_of (f : D.X → E.X) (hl : D.loc.Local E.loc f)
    (he : ∀ x, D.val x = E.val (f x))
    (hw : ∀ x, D.w x ≤ E.w (f x)) :
    Le P D E :=
  le_mul f (fun _ => 1) hl (D.loc.pure_const _) (by simpa) (by simpa)

open scoped Classical in
lemma le_sum {Y : Type} {L : Layout S Y} (hfin : L.supp.Finite)
    (f : D.X × Y → E.X) (g : D.X × Y → K) (hl : (D.loc.prod L).Local E.loc f)
    (hg : (D.loc.prod L).Pure g)
    (s : D.X → Finset Y)
    (hz : ∀ x y, y ∉ s x → g (x, y) = 0 ∨ E.val (f (x, y)) = 0)
    (he : ∀ x, D.val x = ∑ y ∈ s x, g (x, y) • E.val (f (x, y)))
    (hw : ∀ x, g x ≠ 0 → E.val (f x) ≠ 0 → D.w x.1 + Real.log (v (g x)) ≤ E.w (f x)) :
    Le P D E := by
  refine ⟨fun r => ?_⟩
  unfold bill price
  have hs (p : (read r D).X) :
      (Function.support fun y => (read r E).val (p.1,f (p.2,y)) * g (p.2,y)) ⊆ ↑(s p.2) :=
    by
      intro y hy
      by_contra h
      apply hy
      rcases hz _ _ h with h0 | h0 <;> simp [h0]
  refine P.sector_le_of_pull_contract_finsum hfin
    (fun p => (p.1.1,f (p.1.2,p.2))) (fun p => g (p.1.2,p.2))
    (read r E).isScore
    (fun i _ _ h => ⟨h.1.1, hl i ⟨h.1.2,h.2⟩⟩)
    ?_ ?_ ?_ ?_
  · exact hg.pull (fun i _ _ h => ⟨h.1.2,h.2⟩)
  · intro p
    exact (s p.2).finite_toSet.subset (hs p)
  · intro p
    rw [finsum_eq_sum_of_support_subset _ (hs p)]
    simp [he, mul_comm]
  · intro i hv hi
    have hn : E.val (f (i.1.2,i.2)) ≠ 0 := fun h => hv (by simp [h])
    simpa [add_assoc] using add_le_add (le_refl (r.w i.1.1)) (hw _ hi hn)

end Read

variable [CommSemiring A] [Algebra K A]

open scoped Classical in
/-- Consume one device in a reader. -/
@[simps! X w val_apply]
abbrev extend (R : Reader S K A) (D : Device S A) : Reader S K A :=
  R.join D fun l x => l.comp (LinearMap.mulLeft K x)

open scoped Classical in
lemma bill_prod (R : Reader S K A) (D E : Device S A) :
    bill P R (D.prod E) = bill P (extend R D) E := by
  unfold bill
  refine price_eq P (Equiv.prodAssoc ..).symm
    (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩) (fun _ => rfl)
    (fun _ => (add_assoc ..).symm)

open scoped Classical in
lemma prod_comm (D E : Device S A) : Same P (D.prod E) (E.prod D) :=
  same_equiv (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => mul_comm ..) (fun _ => add_comm ..)

open scoped Classical in
lemma prod_assoc (D E F : Device S A) :
    Same P ((D.prod E).prod F) (D.prod (E.prod F)) :=
  same_equiv (.prodAssoc ..) (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
    (fun _ => mul_assoc ..) (fun _ => add_assoc ..)

open scoped Classical in
lemma prod_one (D : Device S A) : Same P (D.prod (pure 1)) D :=
  same_equiv (.prodPUnit _) (fun _ _ _ h => h.1)
    (fun _ => mul_one _) (fun _ => add_zero _)

open scoped Classical in
lemma one_prod (D : Device S A) : Same P ((pure 1).prod D) D :=
  (prod_comm ..).trans (prod_one ..)

open scoped Classical in
lemma prod_bonus (D E : Device S A) (c : ℝ) :
    Same P (D.prod (E.bonus c)) ((D.prod E).bonus c) :=
  same_equiv (.refl _) (fun _ _ _ h => h)
    (fun _ => rfl) (fun _ => (add_assoc ..).symm)

open scoped Classical in
lemma bonus_prod (D E : Device S A) (c : ℝ) :
    Same P ((D.bonus c).prod E) ((D.prod E).bonus c) :=
  same_equiv (.refl _) (fun _ _ _ h => h)
    (fun _ => rfl) (fun _ => add_right_comm ..)

variable {P} {D E D' E' : Device S A}

open scoped Classical in
lemma Le.prod_right (h : Le P E E') (D : Device S A) : Le P (D.prod E) (D.prod E') := by
  refine ⟨fun r => ?_⟩
  rw [bill_prod,bill_prod]
  exact h.test _

open scoped Classical in
lemma Le.prod_left (h : Le P D D') (E : Device S A) : Le P (D.prod E) (D'.prod E) :=
  (prod_comm ..).le.trans ((h.prod_right _).trans (prod_comm ..).le)

open scoped Classical in
lemma Le.prod (h : Le P D D') (i : Le P E E') : Le P (D.prod E) (D'.prod E') :=
  (h.prod_left E).trans (i.prod_right _)

open scoped Classical in
lemma Same.prod (h : Same P D D') (i : Same P E E') : Same P (D.prod E) (D'.prod E') :=
  (h.le.prod i.le).antisymm (h.ge.prod i.ge)

end Device

end OAI.NumberTheory.RankCircuits.Bose
