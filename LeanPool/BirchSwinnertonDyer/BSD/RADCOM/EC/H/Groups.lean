/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Bundle
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Families

/-!
# Čech cohomology groups and maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}

namespace Cech

/-- Čech coefficients: sections on intersections. -/
def cf (V : Bundle X m) (T : ι → X.Sub) : Coeff A ι where
  val w := (V.pull (meet T w).ι).sects
  res {_ _ v w} h :=
    (V.pull (meet T v).ι).Γpull ((meet T w).incl (meet T v) (meet_anti T h))
  res_self _ := rfl
  res_res _ _ _ := rfl

/-- The Čech complex. -/
def complex (V : Bundle X m) (T : ι → X.Sub) : Cx A := (cf V T).cx

variable {T : ι → X.Sub} {S : κ → X.Sub} {g : κ → ι}

/-- Coefficient map on refinement. -/
def cfRef (V : Bundle X m) (h : Refines S T g) : (cf V T).Hom (cf V S) g where
  val w := (V.pull (meet T (g ∘ w)).ι).Γpull ((meet S w).incl _ (h.meet_le w))
  natural _ _ := rfl

/-- Pullback of Čech coefficient systems of a bundle along `u`. -/
def cfPull (V : Bundle X m) (T : ι → X.Sub) (u : Y ⟶ X) :
    (cf V T).Hom (cf (V.pull u) (pull T u)) id where
  val w := (V.pull (meet T w).ι).Γpull ((meet T w).pullHom u)
  natural _ _ := rfl

/-- Base change of Čech coefficient systems of a bundle. -/
def cfBase (V : Bundle X m) (T : ι → X.Sub) (φ : A →+* B) :
    (cf V T).Map (cf (V.base φ) (base T φ)) φ id where
  val w := (V.pull (meet T w).ι).Γbase φ
  natural _ _ := rfl

variable {V : Bundle X m} {W : Bundle X p} {f : Matrix p m X.Fn}

/-- The morphism of Čech coefficient systems induced by a bundle map. -/
def cfMap (T : ι → X.Sub) (hf : f ∈ V.hom W) :
    (cf V T).Hom (cf W T) id where
  val w := Bundle.Γmap (Bundle.comap_mem (meet T w).ι hf)
  natural {_ _ v w} h x := by
    let r := (meet T w).incl (meet T v) (meet_anti T h)
    exact Subtype.ext (Matrix.map_mul (f := r.comap) (L := f.map (meet T v).ι.comap) (M := x.val))

/-- The degree-zero Čech cocycle of a section. -/
def zSection (V : Bundle X m) (T : ι → X.Sub) :
    V.sects →ₗ[A] (complex V T).Z 0 where
  toFun s := ⟨fun w => V.Γpull (meet T w).ι s, by
    refine LinearMap.mem_ker.mpr ?_
    funext w
    exact ((cf V T).δ_one _ w).trans (sub_eq_zero.mpr rfl)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-!
Opaque wrappers to make groups and maps cheap to compare: e.g.
`HC V T n` is a copy, with specified linear equivalence, of
`(complex V T).H n`. Keeping its representation opaque avoids
costly definitional equality comparisons through the cocycle
quotient and the dependent complex data.
-/

/-- A module in a fixed universe equivalent to the Čech cohomology of the bundle on the family `T`.
-/
structure HCModel (V : Bundle X m) (T : ι → X.Sub) (n : ℕ) where
  /-- The type serving as the model of Čech cohomology. -/
  Obj : Type 1
  /-- The additive group structure on the model `Obj`. -/
  [add : AddCommGroup Obj]
  /-- The `A`-module structure on the model `Obj`. -/
  [mod : Module A Obj]
  /-- The linear equivalence from the model to the Čech cohomology. -/
  equiv : Obj ≃ₗ[A] (complex V T).H n

/-- A chosen model of Čech cohomology. -/
@[no_expose] noncomputable def hcModel (V : Bundle X m) (T : ι → X.Sub) (n : ℕ) : HCModel V T n :=
  Classical.choice ⟨{
  Obj := (complex V T).H n
  equiv := LinearEquiv.refl _ _
}⟩
/-- Čech cohomology of a bundle for a family of subspaces. -/
def HC (V : Bundle X m) (T : ι → X.Sub) (n : ℕ) := (hcModel V T n).Obj

variable {n : ℕ}

instance : AddCommGroup (HC V T n) := (hcModel V T n).add
instance : Module A (HC V T n) := (hcModel V T n).mod

/-- The equivalence between `HC` and the cohomology of the Čech complex. -/
def equiv (V : Bundle X m) (T : ι → X.Sub) (n : ℕ) :
    HC V T n ≃ₗ[A] (complex V T).H n :=
  (hcModel V T n).equiv

/-- The class in `HC` of a Čech cocycle. -/
def cl (V : Bundle X m) (T : ι → X.Sub) (n : ℕ) :
    (complex V T).Z n →ₗ[A] HC V T n :=
  (equiv V T n).symm.toLinearMap.comp ((complex V T).cl n)

lemma equiv_cl (x : (complex V T).Z n) :
    equiv V T n (cl V T n x) = (complex V T).cl n x :=
  (equiv V T n).apply_symm_apply _

lemma cl_surj : Surjective (cl V T n) :=
  (equiv V T n).symm.surjective.comp ((complex V T).cl_surj n)

lemma cl_inj_zero : Injective (cl V T 0) :=
  (equiv V T 0).symm.injective.comp (complex V T).cl_zero_inj

section Transport

variable {Y' : Space B} {W' : Bundle Y' p} {R : κ → Y'.Sub} {φ : A →+* B}

/-- Transport of a chain map between two Čech complexes to cohomology. -/
def trans (a : (complex V T).Map φ (complex W' R)) (n : ℕ) :
    HC V T n →ₛₗ[φ] HC W' R n :=
  (equiv W' R n).symm.toLinearMap.comp ((a.h n).comp (equiv V T n).toLinearMap)

lemma equiv_trans (a : (complex V T).Map φ (complex W' R)) (x : HC V T n) :
    equiv W' R n (trans a n x) = a.h n (equiv V T n x) :=
  (equiv W' R n).apply_symm_apply _

lemma trans_cl (a : (complex V T).Map φ (complex W' R)) (x : (complex V T).Z n) :
    trans a n (cl V T n x) = cl W' R n (a.z n x) :=
  (equiv W' R n).injective (by rw [equiv_trans, equiv_cl, equiv_cl, Cx.Map.h_cl])

lemma trans_bijective {a : (complex V T).Map φ (complex W' R)} :
    Bijective (trans a n) ↔ Bijective (a.h n) :=
  ((equiv W' R n).symm.bijective.of_comp_iff' _).trans
    ((equiv V T n).bijective.of_comp_iff _)

end Transport

/-- The map of Čech complexes induced by a refinement of families. -/
def cxRef (V : Bundle X m) (h : Refines S T g) :
    (complex V T).Hom (complex V S) :=
  (cfRef V h).cx

/-- A linear map on `HC` equal to the map induced by refinement. -/
abbrev RefModel (V : Bundle X m) (h : Refines S T g) (n : ℕ) :=
  { val : HC V T n →ₗ[A] HC V S n // val = trans (cxRef V h) n }

/-- A chosen model of the refinement map on cohomology. -/
@[no_expose] noncomputable def useRef (V : Bundle X m) (h : Refines S T g) (n : ℕ) :
    RefModel V h n :=
  Classical.choice ⟨⟨_,rfl⟩⟩
/-- Refinement map. -/
def cRef (V : Bundle X m) (h : Refines S T g) (n : ℕ) :
    HC V T n →ₗ[A] HC V S n :=
  (useRef V h n).val

lemma cRef_eq (V : Bundle X m) (h : Refines S T g) (n : ℕ) :
    cRef V h n = trans (cxRef V h) n :=
  (useRef V h n).property

/-- The pullback map of Čech complexes along `u`. -/
def cxPull (V : Bundle X m) (T : ι → X.Sub) (u : Y ⟶ X) :
    (complex V T).Hom (complex (V.pull u) (pull T u)) :=
  (cfPull V T u).cx

/-- A linear map on `HC` equal to the map induced by pullback. -/
abbrev PullModel (V : Bundle X m) (T : ι → X.Sub) (u : Y ⟶ X) (n : ℕ) :=
  { val : HC V T n →ₗ[A] HC (V.pull u) (pull T u) n // val = trans (cxPull V T u) n }

/-- A chosen model of the pullback map on `HC`. -/
@[no_expose] noncomputable def usePull (V : Bundle X m) (T : ι → X.Sub) (u : Y ⟶ X) (n : ℕ) :
    PullModel V T u n :=
  Classical.choice ⟨⟨_,rfl⟩⟩
/-- Pullback map on Čech cohomology. -/
def cPull (V : Bundle X m) (T : ι → X.Sub) (u : Y ⟶ X) (n : ℕ) :
    HC V T n →ₗ[A] HC (V.pull u) (pull T u) n :=
  (usePull V T u n).val

lemma cPull_eq (V : Bundle X m) (T : ι → X.Sub) (u : Y ⟶ X) (n : ℕ) :
    cPull V T u n = trans (cxPull V T u) n :=
  (usePull V T u n).property

/-- The base change map of Čech complexes. -/
def cxBase (V : Bundle X m) (T : ι → X.Sub) (φ : A →+* B) :
    (complex V T).Map φ (complex (V.base φ) (base T φ)) :=
  (cfBase V T φ).cx

/-- A semilinear map on `HC` equal to the map induced by base change. -/
abbrev BaseModel (V : Bundle X m) (T : ι → X.Sub) (φ : A →+* B) (n : ℕ) :=
  { val : HC V T n →ₛₗ[φ] HC (V.base φ) (base T φ) n // val = trans (cxBase V T φ) n }

/-- A chosen model of the base change map on `HC`. -/
@[no_expose] noncomputable def useBase (V : Bundle X m) (T : ι → X.Sub) (φ : A →+* B) (n : ℕ) :
    BaseModel V T φ n :=
  Classical.choice ⟨⟨_,rfl⟩⟩
/-- Base extension map. -/
def cBase (V : Bundle X m) (T : ι → X.Sub) (φ : A →+* B) (n : ℕ) :
    HC V T n →ₛₗ[φ] HC (V.base φ) (base T φ) n :=
  (useBase V T φ n).val

lemma cBase_eq (V : Bundle X m) (T : ι → X.Sub) (φ : A →+* B) (n : ℕ) :
    cBase V T φ n = trans (cxBase V T φ) n :=
  (useBase V T φ n).property

/-- The map of Čech complexes induced by a bundle map. -/
def cxMap (T : ι → X.Sub) (hf : f ∈ V.hom W) :
    (complex V T).Hom (complex W T) :=
  (cfMap T hf).cx

/-- A linear map on `HC` equal to the map induced by a bundle map. -/
abbrev MapModel (T : ι → X.Sub) (hf : f ∈ V.hom W) (n : ℕ) :=
  { val : HC V T n →ₗ[A] HC W T n // val = trans (cxMap T hf) n }

/-- A chosen model of the map on `HC` induced by a bundle map. -/
@[no_expose] noncomputable def useMap (T : ι → X.Sub) (hf : f ∈ V.hom W) (n : ℕ) :
    MapModel T hf n :=
  Classical.choice ⟨⟨_,rfl⟩⟩
/-- Action by a bundle map. -/
def cMap (T : ι → X.Sub) (hf : f ∈ V.hom W) (n : ℕ) :
    HC V T n →ₗ[A] HC W T n :=
  (useMap T hf n).val

lemma cMap_eq (T : ι → X.Sub) (hf : f ∈ V.hom W) (n : ℕ) :
    cMap T hf n = trans (cxMap T hf) n :=
  (useMap T hf n).property

/-- A linear map from global sections to degree zero `HC` sending a section to its cocycle class. -/
structure SectionModel (V : Bundle X m) (T : ι → X.Sub) where
  /-- The linear map sending global sections to degree zero cohomology. -/
  val : V.sects →ₗ[A] HC V T 0
  eqn (s) : val s = cl V T 0 (zSection V T s)

/-- A chosen model of the map from sections to degree zero cohomology. -/
@[no_expose] noncomputable def useSection (V : Bundle X m) (T : ι → X.Sub) : SectionModel V T :=
  Classical.choice ⟨⟨(cl V T 0).comp (zSection V T), fun _ => rfl⟩⟩
/-- Class of a section in degree zero. -/
def cSection (V : Bundle X m) (T : ι → X.Sub) :
    V.sects →ₗ[A] HC V T 0 := (useSection V T).val

lemma cSection_eq (s : V.sects) :
    cSection V T s = cl V T 0 (zSection V T s) :=
  (useSection V T).eqn _

end Cech
end OAI.NumberTheory.BSD.RADCOM.AG
