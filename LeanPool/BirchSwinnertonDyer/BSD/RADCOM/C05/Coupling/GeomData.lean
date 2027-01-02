/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Geom
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Copower

/-! Objects, arrows, and tensor multiplication at finite stages of geometric walls. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Geom
open Filter Sheet Sheet.Arr
open scoped TensorProduct

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]
variable (G : Geom T C) (n : ℕ) {s t u : Finset ℕ} {A B H : HMat ℕ}
variable {x y z : T.A} {p q : Wall ℤ}

open scoped Classical in
/-- An object `X` with a linear map from the level space into morphisms `G.R n s ⟶ X` that exhibits
`X` as a copower. -/
structure Data (G : Geom T C) (n : ℕ) (s : Finset ℕ) (A : HMat ℕ) where
  /-- The object exhibited as a copower by the map `g`. -/
  X : C.Ob
  /-- The linear map from the level space into morphisms from `G.R n s` to `X`. -/
  g : G.V n s A →ₗ[KB] (G.R n s).Hom X
  cop : Copower g

open scoped Classical in
/-- The arrow assigned by `d.g` to `x` if `x` lies in the level space, and the zero arrow otherwise.
-/
def Data.gen {G : Geom T C} {n : ℕ} (d : Data G n s A) (x : T.A) : C.Arr :=
  if h : x ∈ G.V n s A then (d.g ⟨x, h⟩).arr else (G.R n s).zero d.X

open scoped Classical in
/-- A chosen copower datum for the level space, preferring one with unit object whose generator at
`1` is the identity. -/
def data (n : ℕ) (s : Finset ℕ) (A : HMat ℕ) : Data G n s A :=
  if h : ∃ d : Data G n s A, d.X = 1 ∧ d.gen 1 = (1 : C.Ob).id then h.choose
  else Classical.choice (by
    obtain ⟨X,g,k⟩ := Copower.exists_gen KB (G.V n s A) (G.R n s)
    exact ⟨⟨X,g,k⟩⟩)

open scoped Classical in
/-- The object of the chosen copower datum at level `n`, axes `s` and width `A`. -/
def X (s A) := (G.data n s A).X
open scoped Classical in
/-- The generator arrows of the chosen copower datum, indexed by elements of `T.A`. -/
def gen (s A) := (G.data n s A).gen

open scoped Classical in
theorem gen_on (s A x) : G.gen n s A x :ₒ G.R n s ⟶ G.X n s A := by
  unfold gen Data.gen X
  split <;> wt

open scoped Classical in
theorem gen_coe (v : G.V n s A) : G.gen n s A v = ((G.data n s A).g v).arr :=
  dite_eq_left v.property

open scoped Classical in
theorem gen_mem (hx : x ∈ G.V n s A) :
    G.gen n s A x = ((G.data n s A).g ⟨x,hx⟩).arr :=
  dite_eq_left hx

open scoped Classical in
theorem gen_add (hx : x ∈ G.V n s A) (hy : y ∈ G.V n s A) :
    G.gen n s A (x+y) = G.gen n s A x + G.gen n s A y := by
  rw [G.gen_mem n (Submodule.add_mem _ hx hy), G.gen_mem n hx, G.gen_mem n hy]
  exact congrArg Ob.Hom.arr ((G.data n s A).g.map_add ⟨x,hx⟩ ⟨y,hy⟩)

open scoped Classical in
theorem gen_smul (a : KB) (hx : x ∈ G.V n s A) :
    G.gen n s A (a • x) = a • G.gen n s A x := by
  have h := (G.data n s A).g.map_smul a ⟨x,hx⟩
  rw [G.gen_mem n (Submodule.smul_mem _ a hx), G.gen_mem n hx]
  exact congrArg Ob.Hom.arr h

open scoped Classical in
theorem ext {f g : C.Arr} {Z : C.Ob}
    (hf : f :ₒ G.X n s A ⟶ Z)
    (hg : g :ₒ G.X n s A ⟶ Z)
    (h : ∀ x ∈ G.V n s A,
      f ⊚ (G.gen n s A x) =
        g ⊚ (G.gen n s A x)) :
    f = g :=
  (G.data n s A).cop.ext hf hg
    fun x ↦ by
      simpa only [gen_coe] using h _ x.property

open scoped Classical in
theorem ext₂ {f g : C.Arr} {Z : C.Ob}
    (hf : f :ₒ G.X n s A * G.X n t B ⟶ Z)
    (hg : g :ₒ G.X n s A * G.X n t B ⟶ Z)
    (h : ∀ x ∈ G.V n s A, ∀ y ∈ G.V n t B,
      f ⊚ (G.gen n s A x * G.gen n t B y) =
        g ⊚ (G.gen n s A x * G.gen n t B y)) :
    f = g :=
  (G.data n s A).cop.ext₂ (G.data n t B).cop hf hg
    fun x y ↦ by
      simpa only [gen_coe] using h _ x.property _ y.property

open scoped Classical in
theorem ext₃ {f g : C.Arr} {Z : C.Ob}
    (hf : f :ₒ G.X n s A * G.X n t B * G.X n u H ⟶ Z)
    (hg : g :ₒ G.X n s A * G.X n t B * G.X n u H ⟶ Z)
    (h : ∀ x ∈ G.V n s A, ∀ y ∈ G.V n t B, ∀ z ∈ G.V n u H,
      f ⊚ (G.gen n s A x * G.gen n t B y * G.gen n u H z) =
        g ⊚ (G.gen n s A x * G.gen n t B y * G.gen n u H z)) :
    f = g :=
  (G.data n s A).cop.ext₃ (G.data n t B).cop (G.data n u H).cop hf hg
    fun x y z ↦ by
      simpa only [gen_coe] using h _ x.property _ y.property _ z.property

open scoped Classical in
theorem rk (hs : ↑s ⊆ G.pool) (a : (D s).Valid A) :
    ∀ᶠ n in G.F, (G.X n s A).rk = (A.restr s).detP := by
  filter_upwards [G.vDim hs a, G.npos] with n d hn
  rw [X, (G.data n s A).cop.rk, d, G.dimR n hs, mul_right_comm,
    mul_inv_cancel₀ (by positivity), one_mul]

open scoped Classical in
theorem unit [T.Laws] : ∀ᶠ n in G.F,
    1 ∈ G.V n ∅ 0 ∧ G.X n ∅ 0 = 1 ∧ G.gen n ∅ 0 1 = (1 : C.Ob).id := by
  filter_upwards [G.one] with n ⟨b,hb⟩
  have h : ∃ d : Data G n ∅ 0, d.X = 1 ∧ d.gen 1 = (1 : C.Ob).id := by
    obtain ⟨g,cop,c⟩ := Copower.exists_single (G.R n ∅) b
    refine ⟨⟨_,g,cop⟩, G.R_empty n, ?_⟩
    rw [← hb, Data.gen, dite_eq_left (b ()).property]
    change (g (b ())).arr = _
    rw [c, Ob.Hom.arr_one, G.R_empty]
  refine ⟨hb ▸ (b ()).property, ?_⟩
  unfold X gen
  rw [data, dite_eq_left h]; exact h.choose_spec

open scoped Classical in
/-- Criterion for the correct arrow of multiplication by a section. -/
structure Acts (s : Finset ℕ) (A B : HMat ℕ) (x : T.A) (f : C.Arr) : Prop where
  on : f :ₒ G.X n s A ⟶ G.X n s B
  mem {y : T.A} : y ∈ G.V n s A → x*y ∈ G.V n s B

  comp_gen {y : T.A} : y ∈ G.V n s A →
    f ⊚ G.gen n s A y = G.gen n s B (x*y)

open scoped Classical in
/-- A chosen arrow from width `A` to width `B` satisfying `G.Acts` for `x`, or the zero arrow if
none exists. -/
def act (s A B x) :=
  if h : ∃ f, G.Acts n s A B x f then h.choose else (G.X n s A).zero (G.X n s B)

open scoped Classical in
theorem acts [T.Laws] (hs : ↑s ⊆ G.pool) (a : (D s).Valid A) (b : (D s).Valid B) :
    ∀ᶠ n in G.F, ∀ x ∈ T.level n B, G.Acts n s A (A+B) x (G.act n s A (A+B) x) := by
  filter_upwards [G.stable hs a b] with n m x hx
  let l : G.V n s A →ₗ[KB] G.V n s (A+B) :=
    (((LinearMap.mul KB T.A) x).comp (G.V n s A).subtype).codRestrict _
      fun y ↦ m x hx y y.property
  obtain ⟨f, on, r⟩ := (G.data n s A).cop.desc ((G.data n s (A+B)).g.comp l)
  have h : ∃ f, G.Acts n s A (A+B) x f := by
    refine ⟨f, on, fun hy ↦ m x hx _ hy, fun hy ↦ ?_⟩
    rw [G.gen_mem n hy, G.gen_mem n (m x hx _ hy)]
    exact r _
  rw [act, dite_eq_left h]
  exact h.choose_spec

open scoped Classical in
/-- The property that `f` is an isomorphism realizing multiplication of level sections, compatibly
with generators and `G.mu`. -/
structure Splits (s t : Finset ℕ) (A B : HMat ℕ) (f : C.Arr) : Prop where
  on : f :ₒ G.X n s A * G.X n t B ⟶ G.X n (s ∪ t) (A+B)
  mu_on : G.mu n s t :ₒ G.R n s * G.R n t ⟶ G.R n (s ∪ t)
  iso : f.Iso
  mem {x y : T.A} : x ∈ G.V n s A → y ∈ G.V n t B → x*y ∈ G.V n (s ∪ t) (A+B)
  comp_gen {x y : T.A} : x ∈ G.V n s A → y ∈ G.V n t B →
    f ⊚ G.gen n s A x * G.gen n t B y =
      G.gen n (s ∪ t) (A+B) (x*y) ⊚ G.mu n s t

open scoped Classical in
/-- A chosen arrow satisfying `G.Splits` for the given data, or `G.mu n s t` if none exists. -/
def mul (s t A B) :=
  if h : ∃ f, G.Splits n s t A B f then h.choose else G.mu n s t

open scoped Classical in
theorem splits [T.Laws] [C.Compatible KB]
    (hs : ↑s ⊆ G.pool) (ht : ↑t ⊆ G.pool) (st : Disjoint s t)
    (a : (D s).Valid A) (b : (D t).Valid B) :
    ∀ᶠ n in G.F, G.Splits n s t A B (G.mul n s t A B) := by
  filter_upwards [G.kunneth hs ht st a b, G.split hs ht st a b] with n ⟨e,em⟩ m
  obtain ⟨k,c,p⟩ := (G.data n s A).cop.tensor (G.data n t B).cop
  obtain ⟨f,o,i,g⟩ := c.desc_iso (G.data n (s ∪ t) (A+B)).cop
    (G.mu_on n hs ht st) (G.mu_iso n hs ht st) e
  have h : ∃ f, G.Splits n s t A B f := by
    refine ⟨f,o,G.mu_on n hs ht st,i,fun hx hy ↦ m _ hx _ hy, ?_⟩
    intro x y hx hy
    rw [G.gen_mem n hx, G.gen_mem n hy, ← p, g, ← G.gen_coe, em]
  rw [mul, dite_eq_left h]; exact h.choose_spec

open scoped Classical in
/-- The wall arrow for `p`: the action of the element `G.σ n p` from width `A` to `A + p.wt`. -/
def d (s) (p : Wall ℤ) (A) := G.act n s A (A + p.wt) (G.σ n p)
open scoped Classical in
/-- The marking map sending `x` to its action from width `A` to width `A + H`. -/
def mark (s : Finset ℕ) : MarkMap T C := fun H A x ↦ G.act n s A (A+H) x

open scoped Classical in
/-- The padded system at level `n` with the geometric objects, wall arrows, markings and
multiplication. -/
def W : Padded T C where
  wall s := ⟨G.X n s, G.d n s⟩
  mark := G.mark n
  mul := G.mul n

open scoped Classical in
omit [C.Linear KB] in
theorem wall (hs : ↑s ⊆ G.pool) (hp : (D s).Step p) :
    ∀ᶠ n in G.F, G.σ n p ∈ T.level n p.wt :=
  (G.inp.wall (G.col hs) hp).filter_mono G.le

open scoped Classical in
theorem Dacts [T.Laws] (hs : ↑s ⊆ G.pool) (a : (D s).Valid A) (hp : (D s).Step p) :
    ∀ᶠ n in G.F, G.Acts n s A (A + p.wt) (G.σ n p) (G.d n s p A) := by
  filter_upwards [G.acts hs a hp.wt, G.wall hs hp] with n g h using g _ h

open scoped Classical in
theorem Macts [T.Laws] (hs : ↑s ⊆ G.pool) (a : (D s).Valid A)
    (b : (D s).Valid B) (hx : x ∈ T.H B) :
    ∀ᶠ n in G.F, G.Acts n s A (A+B) x (G.mark n s B A x) := by
  filter_upwards [G.acts hs a b, G.exhaust hs b hx] with n g h using g _ h

end OAI.NumberTheory.BSD.RADCOM.C05.Geom
