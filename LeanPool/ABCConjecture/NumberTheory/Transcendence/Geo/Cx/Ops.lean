/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.Cx.Pairing
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Pi

/-!
# Basic constructions: products, single

* `X.prod Y`: use `prod.fst`, `prod.snd`, `prod.mk`, not `.1` or raw
  pairs. Thus `ext` + `simp` works on the projections.
  `prod.π₁` and `prod.π₂` are the corresponding cochain maps.
* `pi X`: likewise `pi.eval`, `pi.mk`.
* `single n A`: `A` concentrated in degree `n`. Use `single.val`
  (coordinate, defined any degree), `single.mk n` (in degree n).
  `single.lift` for mapping into, `single.desc` for mapping out.

Cohomology computed by `HEquiv` in each namespace (`prod`, `pi`,
`single`).
-/

@[expose] public section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {R S : Type*} [Ring R] [Ring S] {i j k : ℤ}

/-! ## Binary product -/

/-- The product of two complexes with componentwise differential. -/
@[implicit_reducible] def prod (X : Cx) (Y : Cx) : Cx where
  E i := .of (X.E i × Y.E i)
  d h := (X.d h).prodMap (Y.d h)
  d_d _ _ x := Prod.ext (X.d_d _ _ x.1) (Y.d_d _ _ x.2)

instance [X.Scalar R] [Y.Scalar R] : (X.prod Y).Scalar R where
  inst i := inferInstanceAs (Module R (X.E i × Y.E i))
  d_smul _ _ _ := Prod.ext (d_smul ..) (d_smul ..)

namespace prod

/-- Form a degreewise element of the product from its two components. -/
def mk (x : X.E i) (y : Y.E i) : (X.prod Y).E i := (x,y)

/-- The first projection from the degreewise product. -/
def fst : (X.prod Y).E i →+ X.E i := AddMonoidHom.fst _ _
/-- The second projection from the degreewise product. -/
def snd : (X.prod Y).E i →+ Y.E i := AddMonoidHom.snd _ _

@[ext]
lemma ext {x y : (X.prod Y).E i} (h₁ : fst x = fst y) (h₂ : snd x = snd y) : x = y :=
  Prod.ext h₁ h₂

@[simp] lemma fst_mk (x : X.E i) (y : Y.E i) : fst (mk x y) = x := rfl
@[simp] lemma snd_mk (x : X.E i) (y : Y.E i) : snd (mk x y) = y := rfl
@[simp] lemma mk_eta (x : (X.prod Y).E i) : mk (fst x) (snd x) = x := rfl

@[simp] lemma fst_d (h : i + 1 = j) (x : (X.prod Y).E i) :
    fst ((X.prod Y).d h x) = X.d h (fst x) := rfl
@[simp] lemma snd_d (h : i + 1 = j) (x : (X.prod Y).E i) :
    snd ((X.prod Y).d h x) = Y.d h (snd x) := rfl

@[simp] lemma fst_smul [X.Scalar R] [Y.Scalar R] (r : R) (x : (X.prod Y).E i) :
    fst (r • x) = r • fst x := rfl
@[simp] lemma snd_smul [X.Scalar R] [Y.Scalar R] (r : R) (x : (X.prod Y).E i) :
    snd (r • x) = r • snd x := rfl

/-- The cochain projection to the first factor of the product. -/
def π₁ (X : Cx) (Y : Cx) : X.prod Y ⟶ₖ X where
  f _ := fst
  comm _ _ := rfl
/-- The cochain projection to the second factor of the product. -/
def π₂ (X : Cx) (Y : Cx) : X.prod Y ⟶ₖ Y where
  f _ := snd
  comm _ _ := rfl

@[simp] lemma π₁_f : (π₁ X Y).f i = fst := rfl
@[simp] lemma π₂_f : (π₂ X Y).f i = snd := rfl

@[simp] lemma cycle_fst {x : (X.prod Y).E i} (hx : (X.prod Y).Cycle x) : X.Cycle (fst x) :=
  hx.map (π₁ X Y)
@[simp] lemma cycle_snd {x : (X.prod Y).E i} (hx : (X.prod Y).Cycle x) : Y.Cycle (snd x) :=
  hx.map (π₂ X Y)

lemma cycle_iff (x : (X.prod Y).E i) :
    (X.prod Y).Cycle x ↔ X.Cycle (fst x) ∧ Y.Cycle (snd x) :=
  ⟨fun h => ⟨cycle_fst h, cycle_snd h⟩, fun h => ext h.1 h.2⟩

@[simp] lemma cycle_mk (x : X.E i) (y : Y.E i) :
    (X.prod Y).Cycle (mk x y) ↔ X.Cycle x ∧ Y.Cycle y :=
  cycle_iff _

/-- Combine two cochain maps with a common source into a map to the product. -/
def lift (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) : Z ⟶ₖ X.prod Y where
  f i := (f.f i).prod (g.f i)
  comm h x := ext (f.comm h x) (g.comm h x)

@[simp] lemma lift_f_apply (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) (z : Z.E i) :
    (lift f g).f i z = mk (f.f i z) (g.f i z) := rfl
@[simp] lemma π₁_lift (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) : (π₁ _ _).comp (lift f g) = f := rfl
@[simp] lemma π₂_lift (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) : (π₂ _ _).comp (lift f g) = g := rfl

/-- Include the first factor into the product by taking zero in the second. -/
def inl (X : Cx) (Y : Cx) : X ⟶ₖ X.prod Y := lift (Hom.id X) 0
/-- Include the second factor into the product by taking zero in the first. -/
def inr (X : Cx) (Y : Cx) : Y ⟶ₖ X.prod Y := lift 0 (Hom.id Y)

@[simp] lemma inl_f_apply (x : X.E i) : (inl X Y).f i x = mk x 0 := rfl
@[simp] lemma inr_f_apply (y : Y.E i) : (inr X Y).f i y = mk 0 y := rfl

/-- Apply the two given cochain maps in the two factors of the product. -/
def map {X' : Cx} {Y' : Cx} (f : X ⟶ₖ X') (g : Y ⟶ₖ Y') :
    X.prod Y ⟶ₖ X'.prod Y' :=
  lift (f.comp (π₁ _ _)) (g.comp (π₂ _ _))

@[simp] lemma fst_map {X' : Cx} {Y' : Cx} (f : X ⟶ₖ X') (g : Y ⟶ₖ Y') (z : (X.prod Y).E i) :
    fst ((map f g).f i z) = f.f i (fst z) := rfl
@[simp] lemma snd_map {X' : Cx} {Y' : Cx} (f : X ⟶ₖ X') (g : Y ⟶ₖ Y') (z : (X.prod Y).E i) :
    snd ((map f g).f i z) = g.f i (snd z) := rfl

section
variable [X.Scalar R] [Y.Scalar R]

@[simp] lemma linear_π₁ : (π₁ X Y).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_π₂ : (π₂ X Y).Linear R := fun _ _ _ => rfl

lemma semilinear_lift [Z.Scalar S] {f : Z ⟶ₖ X} {g : Z ⟶ₖ Y} {σ : S →+* R}
    (hf : f.Semilinear σ) (hg : g.Semilinear σ) : (lift f g).Semilinear σ :=
  fun i r x => ext (hf i r x) (hg i r x)

lemma linear_lift [Z.Scalar R] {f : Z ⟶ₖ X} {g : Z ⟶ₖ Y}
    (hf : f.Linear R) (hg : g.Linear R) : (lift f g).Linear R :=
  semilinear_lift hf.semi hg.semi

@[simp] lemma linear_inl : (inl X Y).Linear R := linear_lift Hom.linear_id Hom.linear_zero
@[simp] lemma linear_inr : (inr X Y).Linear R := linear_lift Hom.linear_zero Hom.linear_id

end

lemma bdry_iff (x : (X.prod Y).E i) :
    (X.prod Y).Bdry x ↔ X.Bdry (fst x) ∧ Y.Bdry (snd x) :=
  ⟨fun h => ⟨h.map (π₁ X Y), h.map (π₂ X Y)⟩, by
    rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    exact ⟨mk y z, ext hy hz⟩⟩

/-- Identify cohomology of the product with the product of cohomologies. -/
def HEquiv (X : Cx) (Y : Cx) (i : ℤ) : (X.prod Y).H i ≃+ (X.H i × Y.H i) :=
  AddEquiv.ofBijective (((π₁ X Y).H i).prod ((π₂ X Y).H i)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a
      obtain ⟨x, hx, rfl⟩ := cl_surj a
      simp [hx, Prod.ext_iff, cl_eq_zero hx, bdry_iff,
        cl_eq_zero (cycle_fst hx), cl_eq_zero (cycle_snd hx)]
    · rintro ⟨a,b⟩
      obtain ⟨x, hx, rfl⟩ := cl_surj a
      obtain ⟨y, hy, rfl⟩ := cl_surj b
      exact ⟨(X.prod Y).cl (mk x y), by simp [hx,hy]⟩)

lemma HEquiv_apply (a : (X.prod Y).H i) :
    HEquiv X Y i a = ((π₁ _ _).H i a, (π₂ _ _).H i a) := rfl

lemma H_ext {a b : (X.prod Y).H i}
    (h₁ : (π₁ _ _).H i a = (π₁ _ _).H i b)
    (h₂ : (π₂ _ _).H i a = (π₂ _ _).H i b) : a = b :=
  (HEquiv X Y i).injective (Prod.ext h₁ h₂)

instance [Subsingleton (X.E i)] [Subsingleton (Y.E i)] :
    Subsingleton ((X.prod Y).E i) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

end prod

/-! ## Products -/

variable {ι : Type*}

/-- The indexed product complex with pointwise differential. -/
@[implicit_reducible] def pi (X : ι → Cx) : Cx where
  E i := .of (∀ a, (X a).E i)
  d h := AddMonoidHom.pi (fun a => ((X a).d h).comp (Pi.evalAddMonoidHom _ a))
  d_d _ _ _ := funext (fun _ => d_d ..)

namespace pi

variable {X : ι → Cx.{u}}

instance [∀ a, (X a).Scalar R] : (pi X).Scalar R where
  inst i := inferInstanceAs (Module R (∀ a, (X a).E i))
  d_smul _ _ _ := funext (fun _ => d_smul ..)

/-- Regard a family of homogeneous elements as an element of the product in that degree. -/
def mk (x : ∀ a, (X a).E i) : (pi X).E i := x

/-- Evaluate a degreewise product element at the specified index. -/
def eval (a : ι) : (pi X).E i →+ (X a).E i := Pi.evalAddMonoidHom _ a

@[ext] lemma ext {x y : (pi X).E i} (h : ∀ a, eval a x = eval a y) : x = y := funext h

@[simp] lemma eval_mk (x : ∀ a, (X a).E i) (a : ι) : eval a (mk x) = x a := rfl
@[simp] lemma mk_eta (x : (pi X).E i) : mk (fun a => eval a x) = x := rfl

@[simp] lemma eval_d (h : i + 1 = j) (x : (pi X).E i) (a : ι) :
    eval a ((pi X).d h x) = (X a).d h (eval a x) := rfl
@[simp] lemma eval_smul [∀ a, (X a).Scalar R] (r : R) (x : (pi X).E i) (a : ι) :
    eval a (r • x) = r • eval a x := rfl

/-- The cochain projection of the indexed product onto one factor. -/
def π (X : ι → Cx) (a : ι) : pi X ⟶ₖ X a where
  f _ := eval a
  comm _ _ := rfl
@[simp] lemma π_f (a : ι) : (π X a).f i = eval a := rfl

/-- Assemble cochain maps from a common source into a map to the indexed product. -/
def lift (f : ∀ a, Y ⟶ₖ X a) : Y ⟶ₖ pi X where
  f i := AddMonoidHom.pi (fun a => (f a).f i)
  comm h x := ext fun a => (f a).comm h x

@[simp] lemma eval_lift (f : ∀ a, Y ⟶ₖ X a) (x : Y.E i) (a : ι) :
    eval a ((lift f).f i x) = (f a).f i x := rfl
@[simp] lemma π_lift (f : ∀ a, Y ⟶ₖ X a) (a : ι) : (π X a).comp (lift f) = f a := rfl

/-- Apply a family of cochain maps to the respective factors of the indexed product. -/
def map {X' : ι → Cx} (f : ∀ a, X a ⟶ₖ X' a) : pi X ⟶ₖ pi X' :=
  lift fun a => (f a).comp (π X a)

@[simp] lemma eval_map {X' : ι → Cx} (f : ∀ a, X a ⟶ₖ X' a) (x : (pi X).E i) (a : ι) :
    eval a ((map f).f i x) = (f a).f i (eval a x) := rfl

section
variable [∀ a, (X a).Scalar R]

@[simp] lemma linear_π (a : ι) : (π X a).Linear R := fun _ _ _ => rfl
lemma semilinear_lift [Y.Scalar S] {σ : S →+* R} {f : ∀ a, Y ⟶ₖ X a}
    (hf : ∀ a, (f a).Semilinear σ) : (lift f).Semilinear σ :=
  fun i r x => ext fun a => hf a i r x

lemma linear_lift [Y.Scalar R] {f : ∀ a, Y ⟶ₖ X a}
    (hf : ∀ a, (f a).Linear R) : (lift f).Linear R :=
  semilinear_lift fun a => (hf a).semi

end

@[simp] lemma cycle_eval {x : (pi X).E i} (hx : (pi X).Cycle x) (a : ι) :
    (X a).Cycle (eval a x) :=
  hx.map (π X a)

lemma cycle_iff (x : (pi X).E i) :
    (pi X).Cycle x ↔ ∀ a, (X a).Cycle (eval a x) :=
  ⟨cycle_eval, fun h => ext h⟩

lemma bdry_iff (x : (pi X).E i) :
    (pi X).Bdry x ↔ ∀ a, (X a).Bdry (eval a x) := by
  refine ⟨fun h a => h.map (π X a), fun h => ?_⟩
  choose y hy using h
  exact ⟨mk y, ext hy⟩

/-- Identify the cohomology of the indexed product with the indexed product of the cohomologies.
-/
def HEquiv (X : ι → Cx) (i : ℤ) : (pi X).H i ≃+ (∀ a, (X a).H i) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun a => (π X a).H i) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro m
      obtain ⟨x, hx, rfl⟩ := cl_surj m
      intro h
      rw [cl_eq_zero hx, bdry_iff]
      intro a
      rw [← cl_eq_zero (cycle_eval hx a)]
      exact ((π X a).H_cl hx).symm.trans (congrFun h a)
    · intro m
      choose x hx hx' using fun a => cl_surj (m a)
      have hc : (pi X).Cycle (mk x) := (cycle_iff _).mpr hx
      exact ⟨(pi X).cl (mk x), funext fun a => ((π X a).H_cl hc).trans (hx' a)⟩)

@[simp] lemma HEquiv_apply (m : (pi X).H i) (a : ι) :
    HEquiv X i m a = (π X a).H i m := rfl

lemma H_ext {m n : (pi X).H i} (h : ∀ a, (π X a).H i m = (π X a).H i n) : m = n :=
  (HEquiv X i).injective (funext h)

@[simp] lemma π_lift_H (f : ∀ a, Y ⟶ₖ X a) (m : Y.H i) (a : ι) :
    (π X a).H i ((lift f).H i m) = (f a).H i m := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_lift]

@[simp] lemma π_map_H {X' : ι → Cx} (f : ∀ a, X a ⟶ₖ X' a) (m : (pi X).H i) (a : ι) :
    (π X' a).H i ((map f).H i m) = (f a).H i ((π X a).H i m) := by simp [map]

lemma qiso_map {X' : ι → Cx} {f : ∀ a, X a ⟶ₖ X' a}
    (hf : ∀ a, (f a).Qiso) : (map f).Qiso := by
  intro i
  constructor
  · intro x y h
    apply H_ext
    intro a
    apply (hf a i).1
    rw [← π_map_H, ← π_map_H, h]
  · intro y
    choose x hx using fun a => (hf a i).2 ((π X' a).H i y)
    obtain ⟨m, rfl⟩ := (HEquiv X i).surjective x
    exact ⟨m, H_ext fun a => (π_map_H ..).trans (hx a)⟩

instance [∀ a, Subsingleton ((X a).E i)] : Subsingleton ((pi X).E i) :=
  ⟨fun _ _ => ext (fun _ => Subsingleton.elim _ _)⟩

end pi

/-! ## Single -/

/-- Support subgroup (all if p, zero otherwise). -/
@[implicit_reducible] def supported (p : Prop) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ¬p → x = 0}
  zero_mem' := fun _ => rfl
  add_mem' hx hy hn := by rw [hx hn, hy hn, add_zero]
  neg_mem' hx hn := by rw [hx hn, neg_zero]

/-- The whole module when the support proposition holds and the zero submodule otherwise. -/
@[implicit_reducible] def supportedSubmodule (R : Type*) [Ring R]
    (p : Prop) (A : Type*) [AddCommGroup A] [Module R A] : Submodule R A where
  __ := supported p A
  smul_mem' _ _ hx hn := by rw [hx hn, smul_zero]

/-- A group in degree n. -/
@[implicit_reducible] def single (n : ℤ) (A : Type*) [AddCommGroup A] : Cx where
  E i := .of (supported (i = n) A)
  d _ := 0
  d_d _ _ _ := rfl

namespace single

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {n : ℤ}

instance [Module R A] : (single n A).Scalar R where
  inst i := inferInstanceAs (Module R (supportedSubmodule R (i=n) A))
  d_smul _ r _ := Subtype.ext (smul_zero (A := A) r).symm

/-- Coordinate, valid any degree. -/
def val : (single n A).E i →+ A := (supported (i = n) A).subtype

lemma val_zero_of_ne (x : (single n A).E i) (h : i ≠ n) : val x = 0 := x.property h

@[ext]
lemma ext {x y : (single n A).E i} (h : val x = val y) : x = y := Subtype.ext h

@[simp] lemma val_smul [Module R A] (r : R) (x : (single n A).E i) :
    val (r • x) = r • val x := rfl

lemma subsingleton (h : i ≠ n) : Subsingleton ((single n A).E i) :=
  ⟨fun x y => ext ((val_zero_of_ne x h).trans (val_zero_of_ne y h).symm)⟩

lemma isGE : (single n A).IsGE n := fun _ h => subsingleton h.ne
lemma isLE : (single n A).IsLE n := fun _ h => subsingleton h.ne'

/-- Construct an element of the single-term complex with the required vanishing away from its
support degree. -/
def mk' (x : A) (h : i ≠ n → x = 0) : (single n A).E i := ⟨x, h⟩
@[simp] lemma val_mk' (x : A) (h : i ≠ n → x = 0) : val (mk' x h) = x := rfl

/-- Identify an element of the group with a term of the single-term complex in its support
degree. -/
def mk (n : ℤ) : A →+ (single n A).E n where
  toFun x := mk' x fun hn => (hn rfl).elim
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma val_mk (n : ℤ) (x : A) : val (mk n x) = x := rfl
@[simp] lemma mk_val (x : (single n A).E n) : mk n (val x) = x := rfl

@[simp] lemma d (h : i + 1 = j) : (single n A).d h = 0 := rfl
lemma cycle (x : (single n A).E i) : (single n A).Cycle x := rfl
@[simp] lemma bdry (x : (single n A).E i) : (single n A).Bdry x ↔ x = 0 := by
  simp [Bdry, eq_comm]

/-- Apply an additive homomorphism to the supported term of a single-term complex. -/
def map (n : ℤ) (f : A →+ B) : single n A ⟶ₖ single n B where
  f _ := {
    toFun := fun x => mk' (f (val x)) (fun h => by rw [val_zero_of_ne x h, map_zero])
    map_zero' := ext (map_zero f)
    map_add' _ _ := ext (map_add f _ _) }
  comm _ _ := by ext; simp

@[simp] lemma val_map (f : A →+ B) (x : (single n A).E i) :
    val ((map n f).f i x) = f (val x) := rfl
@[simp] lemma map_mk (f : A →+ B) (x : A) :
    (map n f).f n (mk n x) = mk n (f x) := rfl
@[simp] lemma map_id : map n (AddMonoidHom.id A) = Hom.id _ := rfl
@[simp] lemma map_comp (f : A →+ B) (g : B →+ C) :
    map n (g.comp f) = (map n g).comp (map n f) := rfl

lemma semilinear_map [Module R A] [Module S B] {σ : R →+* S} {f : A →+ B}
    (h : ∀ (r : R) x, f (r • x) = σ r • f x) : (map n f).Semilinear σ :=
  fun _ r x => ext (h r (val x))

lemma linear_map [Module R A] [Module R B] {f : A →+ B}
    (h : ∀ (r : R) x, f (r • x) = r • f x) : (map n f).Linear R :=
  semilinear_map (σ := RingHom.id R) h

/-- Map the single-term complex to cycles in another complex in its support degree. -/
def desc (f : A →+ X.E n) (hf : ∀ a, X.Cycle (f a)) : single n A ⟶ₖ X where
  f i := if h : i = n then h.symm ▸ f.comp (val (i := n) (n := n)) else 0
  comm {i j} h x := by
    rw [d, AddMonoidHom.zero_apply, map_zero]
    by_cases hi : i = n
    · subst i
      rw [dite_eq_left rfl]
      exact (hf _).d_zero h
    · simp [hi]

@[simp] lemma desc_f (f : A →+ X.E n) (hf : ∀ a, X.Cycle (f a)) :
    (desc f hf).f n = f.comp val := by
  unfold desc; simp

lemma desc_ext {f g : single n A ⟶ₖ X} (h : ∀ x, f.f n (mk n x) = g.f n (mk n x)) : f = g := by
  ext i x
  by_cases hi : i = n
  · subst i; exact h (val x)
  · have := subsingleton (A := A) hi
    rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Map to a single-term complex using an additive map that kills boundaries in its support
degree. -/
def lift (f : X.E n →+ A) (hf : ∀ x, X.Bdry x → f x = 0) : X ⟶ₖ single n A where
  f i := if h : i = n then h.symm ▸ (mk n).comp f else 0
  comm {i j} h x := by
    rw [d, AddMonoidHom.zero_apply]
    by_cases hj : j = n
    · subst hj; simp [hf]
    · simp [hj]

@[simp] lemma lift_f (f : X.E n →+ A) (hf : ∀ x, X.Bdry x → f x = 0) :
    (lift f hf).f n = (mk n).comp f := by
  unfold lift; simp

lemma lift_ext {f g : X ⟶ₖ single n A} (h : ∀ x, val (f.f n x) = val (g.f n x)) : f = g := by
  apply Hom.ext
  intro i x
  by_cases hi : i = n
  · subst i; exact ext (h x)
  · have := subsingleton (A := A) hi
    exact Subsingleton.elim _ _

/-- Identify the cohomology in the support degree of a single-term complex with its underlying
group. -/
def HEquiv (n : ℤ) (A : Type*) [AddCommGroup A] : (single n A).H n ≃+ A := by
  let f := (single n A).desc (fun x : (single n A).E n => val x)
    (by simp) (by simp)
  exact {
    f with
    invFun := fun a => (single n A).cl (mk n a)
    left_inv := by
      intro a
      obtain ⟨x, hx, rfl⟩ := cl_surj a
      simp [f, cycle]
    right_inv := by intro a; simp [f, cycle] }

@[simp] lemma HEquiv_cl (x : (single n A).E n) :
    HEquiv n A ((single n A).cl x) = val x := by
  simp [HEquiv, cycle]

lemma HEquiv_symm_apply (a : A) :
    (HEquiv n A).symm a = (single n A).cl (mk n a) := rfl

@[simp] lemma HEquiv_smul [Module R A] (r : R) (x : (single n A).H n) :
    HEquiv n A (r • x) = r • HEquiv n A x := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  rw [← cl_smul _ hx, HEquiv_cl, HEquiv_cl, val_smul]

/-- The pairing of single-term complexes induced by a biadditive map of their supported groups.
-/
def pairing {m l : ℤ} (h : m + n = l) (f : A →+ B →+ C) :
    Pairing (single m A) (single n B) (single l C) where
  f {i j k} g := biAdd
    (fun x y => mk' (f (val x) (val y)) (by
      intro hk
      by_cases hi : i = m
      · rw [val_zero_of_ne y (by omega), map_zero]
      · simp [val_zero_of_ne x hi]))
    (by intros; ext; simp) (by intros; ext; simp)
  leibniz _ _ _ _ _ _ := by ext; simp

@[simp] lemma val_pairing {m l : ℤ} (h : m + n = l) (f : A →+ B →+ C) (g : i + j = k)
    (x : (single m A).E i) (y : (single n B).E j) :
    val ((pairing h f).f g x y) = f (val x) (val y) := rfl

/-- Multiplication pairing. -/
def mul (R : Type*) [Ring R] : Pairing (single 0 R) (single 0 R) (single 0 R) :=
  pairing rfl (biAdd (· * ·) add_mul mul_add)

@[simp] lemma val_mul (g : i + j = k) (x : (single 0 R).E i) (y : (single 0 R).E j) :
    val ((mul R).f g x y) = val x * val y := rfl

lemma mul_dga : (mul R).DGA (mk 0 1) where
  assoc := by unfold Pairing.Assoc; intros; ext; simp [mul_assoc]
  cycle_one := cycle _
  one_mul _ := by ext; simp
  mul_one _ := by ext; simp

lemma flip_mul {R : Type*} [CommRing R] : (mul R).flip = mul R := by
  ext i j k h x y
  by_cases hi : i = 0
  · subst i; simp [mul_comm]
  · simp [val_zero_of_ne x hi]

lemma bilinear_mul {R : Type*} [CommRing R] : (mul R).Bilinear R := by
  constructor
  · intro i j k h r x y; ext; simp [mul_assoc]
  · intro i j k h r x y; ext; simp [mul_left_comm]

end single

end OAI.NumberTheory.Transcendence.Cx
