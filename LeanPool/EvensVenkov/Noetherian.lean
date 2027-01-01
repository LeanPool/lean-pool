/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.Shapiro

/-! # Noetherianity and finite generation from restriction -/

@[expose] public section

/- Composition across all degrees -/

namespace OMA.EV

open CategoryTheory Abelian
open scoped DirectSum

noncomputable section

universe u

variable {A : Type u} [Ring A]
/-- The direct sum over every nonnegative degree of the Ext groups between two modules. -/
abbrev TotalExt (X Y : ModuleCat.{u} A) := ⨁ n, Ext X Y n

variable {X Y Z W : ModuleCat.{u} A}

/-- Composition with both arguments allowed to be inhomogeneous. -/
def totalYoneda : TotalExt X Y →+ TotalExt Y Z →+ TotalExt X Z :=
  DirectSum.toAddMonoid fun i => AddMonoidHom.flip <|
    DirectSum.toAddMonoid fun j => AddMonoidHom.flip <|
      (DirectSum.of _ (i+j)).compHom.comp (Ext.bilinearComp X Y Z i j (i+j) rfl)

theorem totalYoneda_of {i j : ℕ} (a : Ext X Y i) (b : Ext Y Z j)
    {n : ℕ} (h : i + j = n) :
    totalYoneda (DirectSum.of _ i a) (DirectSum.of _ j b) = DirectSum.of _ n (a.comp b h) := by
  subst n
  simp [totalYoneda]

theorem totalYoneda_assoc (a : TotalExt X Y) (b : TotalExt Y Z) (c : TotalExt Z W) :
    totalYoneda (totalYoneda a b) c = totalYoneda a (totalYoneda b c) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | of i x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | of j y =>
      induction c using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | of l z =>
        rw [totalYoneda_of x y rfl, totalYoneda_of y z rfl,
          totalYoneda_of _ z rfl, totalYoneda_of x _ (Nat.add_assoc i j l).symm,
          Ext.comp_assoc x y z rfl rfl rfl]

theorem totalYoneda_mul (a b : TotalExt X X) : totalYoneda a b = a*b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb, add_mul]
  | of i x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb, mul_add]
    | of j y => exact (totalYoneda_of x y rfl).trans (DirectSum.of_mul_of x y).symm

theorem totalYoneda_one (a : TotalExt X Y) :
    totalYoneda a (1 : TotalExt Y Y) = a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | of i x =>
    rw [DirectSum.one_def, Ext.gOne_eq, totalYoneda_of x _ (add_zero i), Ext.comp_mk₀_id]

/-- A commutative coefficient ring acts on the target of extensions by postcomposition. -/
abbrev yonedaTargetModule (C : Type*) [CommRing C] (X Y : ModuleCat.{u} A)
    [Algebra C (TotalExt Y Y)] : Module C (TotalExt X Y) where
  smul c x := totalYoneda x (algebraMap C _ c)
  one_smul x := by
    change totalYoneda x (algebraMap C _ 1) = x
    rw [map_one, totalYoneda_one]
  mul_smul a b x := by
    change totalYoneda x (algebraMap C _ (a*b)) =
      totalYoneda (totalYoneda x (algebraMap C _ b)) (algebraMap C _ a)
    rw [mul_comm a b, map_mul, ← totalYoneda_mul, totalYoneda_assoc]
  smul_zero c := by change totalYoneda 0 (algebraMap C _ c) = 0; simp
  smul_add c x y := by change totalYoneda (x+y) _ = _; rw [map_add]; rfl
  add_smul c d x := by change totalYoneda x (algebraMap C _ (c+d)) = _; rw [map_add, map_add]; rfl
  zero_smul x := by change totalYoneda x (algebraMap C _ 0) = 0; rw [map_zero, map_zero]

/-- Precomposition is linear for the action on the target. -/
def totalYonedaPre (C : Type*) [CommRing C] [Algebra C (TotalExt Z Z)] (a : TotalExt X Y) :
    letI := yonedaTargetModule C X Z
    letI := yonedaTargetModule C Y Z
    TotalExt Y Z →ₗ[C] TotalExt X Z := by
  letI := yonedaTargetModule C X Z
  letI := yonedaTargetModule C Y Z
  exact { totalYoneda a with map_smul' := fun c b => (totalYoneda_assoc a b
    (algebraMap C _ c)).symm }

/-- Composition with a degree-zero morphism can be read component by component. -/
theorem totalYoneda_zero_apply (f : X ⟶ Y) (b : TotalExt Y Z) (n : ℕ) :
    totalYoneda (DirectSum.of _ 0 (Ext.mk₀ f)) b n = (Ext.mk₀ f).comp (b n) (zero_add _) := by
  have H : totalYoneda (DirectSum.of _ 0 (Ext.mk₀ f)) =
      DirectSum.map (fun m => (Ext.mk₀ f).precomp Z (zero_add m)) := by
    apply DirectSum.addHom_ext
    intro j y
    rw [DirectSum.map_of]
    exact totalYoneda_of _ y (zero_add j)
  rw [H]
  rfl

/-- Exactness after passing from the contravariant long exact sequence to direct sums.
The zero-degree endpoint uses surjectivity of the arrow onto the quotient. -/
theorem totalYoneda_exact {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (Z : ModuleCat.{u} A) (x : TotalExt S.X₃ Z) :
    totalYoneda (DirectSum.of _ 0 (Ext.mk₀ S.g)) x = 0 ↔
    ∃ y : TotalExt S.X₁ Z, totalYoneda (DirectSum.of _ 1 hS.extClass) y = x := by
  classical
  have : Epi S.g := hS.epi_g
  constructor
  · intro hx
    have hz (n : ℕ) : (Ext.mk₀ S.g).comp (x n) (zero_add n) = 0 := by
      rw [← totalYoneda_zero_apply, hx]
      rfl
    have hcomp (n : ℕ) : ∃ y : TotalExt S.X₁ Z,
        totalYoneda (DirectSum.of _ 1 hS.extClass) y = DirectSum.of _ n (x n) := by
      cases n with
      | zero =>
        have : x 0 = 0 := Ext.precomp_mk₀_injective_of_epi Z S.g
          (show (Ext.mk₀ S.g).precomp Z _ (x 0) = (Ext.mk₀ S.g).precomp Z _ 0 from
            (hz 0).trans (map_zero _).symm)
        exact ⟨0, by rw [this, map_zero, map_zero]⟩
      | succ n =>
        obtain ⟨b,hb⟩ := Ext.contravariant_sequence_exact₃ hS Z _ (hz (n+1)) (Nat.add_comm 1 n)
        exact ⟨DirectSum.of _ n b, by rw [totalYoneda_of _ b (Nat.add_comm 1 n), hb]⟩
    choose y hy using hcomp
    exact ⟨∑ n ∈ x.support, y n, by simp only [map_sum, hy, DirectSum.sum_support_of]⟩
  · rintro ⟨y, rfl⟩
    rw [← totalYoneda_assoc, totalYoneda_of _ _ (zero_add 1), hS.comp_extClass, map_zero,
      map_zero, AddMonoidHom.zero_apply]

end
end OMA.EV

/- Coefficient actions on total extensions -/

noncomputable section

namespace OMA.EV

open CategoryTheory Abelian
open scoped DirectSum

universe u v

variable {A : Type u} [Ring A] {B : Type v} [Ring B]
variable {X Y : ModuleCat.{u} A} {U V : ModuleCat.{v} B}

/-- Compatibility with postcomposition can be checked on pairs of homogeneous classes. -/
theorem totalShapiro_postcomp (e : ∀ n, Ext X Y n ≃+ Ext U V n)
    (r : ∀ n, Ext Y Y n →+ Ext V V n)
    (he : ∀ i j (a : Ext X Y i) (b : Ext Y Y j),
      e (i + j) (a.comp b rfl) = (e i a).comp (r j b) rfl)
    (x : TotalExt X Y) (z : TotalExt Y Y) :
    DirectSum.congrAddEquiv e (totalYoneda x z) =
      totalYoneda (DirectSum.congrAddEquiv e x) (DirectSum.map r z) := by
  change DirectSum.map (fun n => (e n).toAddMonoidHom) (totalYoneda x z) =
    totalYoneda (DirectSum.map (fun n => (e n).toAddMonoidHom) x) (DirectSum.map r z)
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add, AddMonoidHom.add_apply] using congrArg₂ (· + ·) hx hy
  | of i a =>
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z t hz ht => simpa only [map_add] using congrArg₂ (· + ·) hz ht
    | of j b => simp only [totalYoneda_of a b rfl, DirectSum.map_of,
        AddEquiv.coe_toAddMonoidHom, totalYoneda_of (e i a) (r j b) rfl, he]

/-- Totalize a degreewise Shapiro equivalence. The scalars on the two sides are required
to correspond under restriction; the coefficient ring itself need not be concentrated in one
cohomological degree. -/
def totalShapiroLinearEquiv (C : Type*) [CommRing C]
    [Algebra C (TotalExt Y Y)] [Algebra C (TotalExt V V)]
    (e : ∀ n, Ext X Y n ≃+ Ext U V n) (r : ∀ n, Ext Y Y n →+ Ext V V n)
    (he : ∀ i j (a : Ext X Y i) (b : Ext Y Y j),
      e (i + j) (a.comp b rfl) = (e i a).comp (r j b) rfl)
    (hc : ∀ c : C, DirectSum.map r (algebraMap C (TotalExt Y Y) c) =
      algebraMap C (TotalExt V V) c) :
    letI := yonedaTargetModule C X Y
    letI := yonedaTargetModule C U V
    TotalExt X Y ≃ₗ[C] TotalExt U V := by
  letI := yonedaTargetModule C X Y
  letI := yonedaTargetModule C U V
  exact {
    toAddEquiv := DirectSum.congrAddEquiv e
    map_smul' c x := (totalShapiro_postcomp e r he x (algebraMap C _ c)).trans
      (congrArg (totalYoneda (DirectSum.congrAddEquiv e x)) (hc c)) }

/-- On the endomorphism algebra, postcomposition by central scalars agrees with the original
algebra's scalar action. -/
theorem yonedaTargetModule_self_eq (C : Type*) [CommRing C] (V : ModuleCat.{v} B)
    [Algebra C (TotalExt V V)] :
    yonedaTargetModule C V V = (inferInstance : Module C (TotalExt V V)) := by
  apply Module.ext'
  intro c x
  exact (totalYoneda_mul x (algebraMap C _ c)).trans
    ((Algebra.commutes c x).symm.trans (Algebra.smul_def c x).symm)

/-- Transfer Noetherianity from the subgroup cohomology algebra to the extension module
over the larger group. -/
theorem totalShapiro_isNoetherian (C : Type*) [CommRing C]
    [Algebra C (TotalExt Y Y)] [Algebra C (TotalExt V V)]
    (e : ∀ n, Ext X Y n ≃+ Ext V V n) (r : ∀ n, Ext Y Y n →+ Ext V V n)
    (he : ∀ i j (a : Ext X Y i) (b : Ext Y Y j),
      e (i + j) (a.comp b rfl) = (e i a).comp (r j b) rfl)
    (hc : ∀ c : C, DirectSum.map r (algebraMap C (TotalExt Y Y) c) =
      algebraMap C (TotalExt V V) c) [hn : IsNoetherian C (TotalExt V V)] :
    letI := yonedaTargetModule C X Y
    IsNoetherian C (TotalExt X Y) := by
  let := yonedaTargetModule C X Y
  let E := totalShapiroLinearEquiv C e r he hc
  have h : @IsNoetherian C (TotalExt V V) _ _ (yonedaTargetModule C V V) := by
    rw [yonedaTargetModule_self_eq]
    exact hn
  let := yonedaTargetModule C V V
  exact isNoetherian_of_linearEquiv E.symm

/-- Identify restriction on a total Ext group from its values on homogeneous inputs.
This converts compatibility with a bundled restriction homomorphism into the scalar condition
of `totalShapiroLinearEquiv`. -/
theorem map_eq_of_homogeneous_restriction (r : ∀ n, Ext Y Y n →+ Ext V V n)
    (ρ : TotalExt Y Y →+ TotalExt V V)
    (hρ : ∀ n (z : Ext Y Y n), ρ (DirectSum.of _ n z) = DirectSum.of _ n (r n z)) :
    DirectSum.map r = ρ := by
  apply DirectSum.addHom_ext
  intro i x
  exact (DirectSum.map_of r i x).trans (hρ i x).symm

/-- Finite generation can be transported along total Shapiro without a Noetherian hypothesis. -/
theorem totalShapiro_moduleFinite (C : Type*) [CommRing C]
    [Algebra C (TotalExt Y Y)] [Algebra C (TotalExt V V)]
    (e : ∀ n, Ext X Y n ≃+ Ext V V n) (r : ∀ n, Ext Y Y n →+ Ext V V n)
    (he : ∀ i j (a : Ext X Y i) (b : Ext Y Y j),
      e (i + j) (a.comp b rfl) = (e i a).comp (r j b) rfl)
    (hc : ∀ c : C, DirectSum.map r (algebraMap C (TotalExt Y Y) c) =
      algebraMap C (TotalExt V V) c) [hf : Module.Finite C (TotalExt V V)] :
    letI := yonedaTargetModule C X Y
    Module.Finite C (TotalExt X Y) := by
  let := yonedaTargetModule C X Y
  let E := totalShapiroLinearEquiv C e r he hc
  have h : @Module.Finite C (TotalExt V V) _ _ (yonedaTargetModule C V V) := by
    rw [yonedaTargetModule_self_eq]
    exact hf
  let := yonedaTargetModule C V V
  exact Module.Finite.equiv E.symm

end OMA.EV

end

/- Lifting generators from the quotient by a positive-degree class -/

namespace OMA.EV

open scoped DirectSum
noncomputable section

variable {k : Type*} [Field k] {D : ℕ → Type*} [∀ i, AddCommGroup (D i)]
    [DirectSum.GRing D] [∀ i, Module k (D i)] [DirectSum.GAlgebra k D]

/-- Projection onto a homogeneous component followed by inclusion in the direct sum. -/
abbrev piece (n : ℕ) : (⨁ i, D i) →ₗ[k] (⨁ i, D i) :=
  (DirectSum.lof k _ D n).comp (DirectSum.component k _ D n)

omit [DirectSum.GRing D] [DirectSum.GAlgebra k D] in
theorem piece_self (n : ℕ) (x : D n) :
    piece (k := k) n (DirectSum.of D n x) = DirectSum.of D n x :=
  congrArg (DirectSum.of D n) (DirectSum.of_eq_same n x)

theorem piece_of_mem (S : Subalgebra k (⨁ i, D i)) {j : ℕ} {a : D j}
    (ha : DirectSum.of D j a ∈ S) (n : ℕ) : piece (k := k) n (DirectSum.of D j a) ∈ S := by
  obtain rfl | hj := eq_or_ne j n
  · rwa [piece_self]
  · change DirectSum.of D n (DirectSum.of D j a n) ∈ S
    rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), map_zero]
    exact S.zero_mem

/-- Elements whose homogeneous components all belong to a specified subalgebra. -/
def componentSubalgebra (S : Subalgebra k (⨁ i, D i)) : Subalgebra k (⨁ i, D i) where
  carrier := {x | ∀ n, piece (k := k) n x ∈ S}
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one, DirectSum.one_def,
      ← DirectSum.lof_eq_of k, ← map_smul, DirectSum.lof_eq_of]
    apply piece_of_mem
    rw [← DirectSum.lof_eq_of k, map_smul, DirectSum.lof_eq_of, ← DirectSum.one_def]
    exact S.smul_mem S.one_mem c
  zero_mem' n := by simp
  one_mem' := by
    rw [DirectSum.one_def]
    exact piece_of_mem S (by rw [← DirectSum.one_def]; exact S.one_mem)
  add_mem' hx hy n := by rw [map_add]; exact S.add_mem (hx n) (hy n)
  mul_mem' {x y} hx hy n := by
    classical
    rw [DirectSum.mul_eq_sum_support_ghas_mul, map_sum]
    apply S.sum_mem
    intro ij _
    apply piece_of_mem
    rw [← DirectSum.of_mul_of]
    exact S.mul_mem (hx ij.1) (hy ij.2)

/-- Finite-cokernel criterion for a graded algebra. The ring C of scalars may be inhomogeneous.
A finite list spanning the quotient by multiplication by v supplies the additional generators. -/
theorem finiteType_of_finite_period_quotient
    (C : Type*) [CommRing C] [Algebra k C] [Algebra C (⨁ n, D n)]
    [IsScalarTower k C (⨁ n, D n)] [Algebra.FiniteType k C]
    {d : ℕ} (hd : 0 < d) (v : D d)
    (hq : Module.Finite C ((⨁ n, D n) ⧸ LinearMap.range
      (LinearMap.mulLeft C (DirectSum.of D d v)))) : Algebra.FiniteType k (⨁ n, D n) := by
  classical
  let R := ⨁ n, D n
  let w : R := DirectSum.of D d v
  let L : Submodule C R := LinearMap.range (LinearMap.mulLeft C w)
  obtain ⟨a, ha⟩ := (inferInstance : Algebra.FiniteType k C).out
  obtain ⟨m, basisQ, hspan⟩ := @Module.Finite.exists_fin C (R ⧸ L) _ _ _ hq
  choose lifts hlifts using fun i => L.mkQ_surjective (basisQ i)
  let s := (insert w (a.image (algebraMap C R))) ∪ Finset.univ.image lifts
  let t := s.biUnion fun z => z.support.image fun n => DirectSum.of D n (z n)
  let S := Algebra.adjoin k (t : Set R)
  let U := componentSubalgebra S
  have hs {z : R} (hz : z ∈ s) : z ∈ U := by
    intro n
    by_cases hn : n ∈ z.support
    · exact Algebra.subset_adjoin (Finset.mem_biUnion.mpr
        ⟨z, hz, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩)
    · change DirectSum.of D n (z n) ∈ S
      rw [DFinsupp.notMem_support_iff.mp hn, map_zero]
      exact S.zero_mem
  have hcoeff (c : C) : algebraMap C R c ∈ U := by
    let f := IsScalarTower.toAlgHom k C R
    have hle : Algebra.adjoin k (a : Set C) ≤ U.comap f := by
      apply Algebra.adjoin_le
      intro b hb
      exact hs (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)))
    exact hle (ha ▸ Algebra.mem_top)
  let V : Submodule C R :=
    { carrier := U
      zero_mem' := U.zero_mem
      add_mem' := U.add_mem
      smul_mem' := fun c z hz => by
        rw [Algebra.smul_def]; exact U.mul_mem (hcoeff c) hz }
  have htop : V.map L.mkQ = ⊤ := by
    apply top_unique
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨lifts i, hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      hlifts i⟩
  have hw : w ∈ S := by
    have := hs (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) d
    simpa only [w, piece_self] using this
  have hall (n : ℕ) (x : D n) : DirectSum.of D n x ∈ S := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let b := DirectSum.of D n x
      obtain ⟨u, hu, he⟩ := (show L.mkQ b ∈ V.map L.mkQ from htop ▸ Submodule.mem_top)
      obtain ⟨z, hz⟩ : b - u ∈ L := (Submodule.Quotient.eq L).mp he.symm
      have hdecomp : b = u + w * z := by
        change w * z = b - u at hz
        rw [hz, add_sub_cancel]
      have hadd : piece (k := k) n (w*z) ∈ S := by
        clear hdecomp hz
        induction z using DirectSum.induction_on with
        | zero => simp
        | add a b ha hb => rw [mul_add, map_add]; exact S.add_mem ha hb
        | of j y =>
          change piece (k := k) n (DirectSum.of D d v * DirectSum.of D j y) ∈ S
          by_cases hj : d + j = n
          · rw [DirectSum.of_mul_of]
            apply piece_of_mem
            rw [← DirectSum.of_mul_of]
            exact S.mul_mem hw (ih j (by omega) y)
          · rw [DirectSum.of_mul_of]
            change DirectSum.of D n (DirectSum.of D (d+j) _ n) ∈ S
            rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), map_zero]
            exact S.zero_mem
      have hb : piece (k := k) n b ∈ S := hdecomp ▸ (by rw [map_add]; exact S.add_mem (hu n) hadd)
      simpa only [b, piece_self] using hb
  refine ⟨t, top_unique fun z hz => ?_⟩
  clear hz
  induction z using DirectSum.induction_on with
  | zero => exact S.zero_mem
  | of n x => exact hall n x
  | add x y hx hy => exact S.add_mem hx hy

end
end OMA.EV

/- Sylow restriction and induction on the order of a p-group -/

namespace OMA.EV

open Bialgebra

universe u

local instance restrictionHasExt (k' G' : Type u) [Field k'] [Group G'] :
    CategoryTheory.HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

/-- Restriction of the Yoneda algebra of the counit module to a subgroup. -/
noncomputable def cohomologyRestriction (k : Type u) [Field k] {G : Type u} [Group G]
    (H : Subgroup G) :
    cohomologyRing k (MonoidAlgebra k G) →ₐ[k] cohomologyRing k (MonoidAlgebra k H) :=
  ((groupAlgebraCohomologyEquivRep k H).symm.toAlgHom.comp (repCohomologyRes H)).comp
    (groupAlgebraCohomologyEquivRep k G).toAlgHom

theorem cohomologyRestriction_injective (k : Type u) [Field k] {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (hi : (H.index : k) ≠ 0) :
    Function.Injective (cohomologyRestriction k H) :=
  (groupAlgebraCohomologyEquivRep k H).symm.injective.comp
    ((repCohomologyRes_injective H hi).comp (groupAlgebraCohomologyEquivRep k G).injective)

/-- Sylow descent only needs finiteness over central elements in the image of restriction. -/
theorem finiteType_of_sylow (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {G : Type u} [Group G] [Finite G] (P : Sylow p G)
    (hP : Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k P)))
    (hres : FiniteOverCentralImage (cohomologyRestriction k P.toSubgroup)) :
    Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k G)) :=
  finiteType_of_finiteOverCentralImage _ (cohomologyRestriction_injective k P.toSubgroup
    (fun h => P.not_dvd_index ((CharP.cast_eq_zero_iff k p _).mp h))) hP hres

/-- A finite noncyclic p-group has a strictly smaller normal subgroup of index p. -/
theorem normal_step_subgroup {p : ℕ} [hp : Fact p.Prime]
    (P : Type u) [Group P] [Finite P] (hP : IsPGroup p P) (hn : ¬ IsCyclic P) :
    ∃ M : Subgroup P, M.Normal ∧ M.index = p ∧ Nat.card M < Nat.card P := by
  obtain ⟨n, hcard⟩ := hP.exists_card_eq
  cases n with
  | zero =>
    have ht : Subsingleton P := (Nat.card_eq_one_iff_unique.mp (by simpa using hcard)).1
    exact (hn (by infer_instance)).elim
  | succ n =>
    obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := P) p
      (show p ^ n ∣ Nat.card P by rw [hcard, pow_succ]; exact dvd_mul_right _ _)
    have hindex : M.index = p := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.out.pos (n := n))
      simpa only [hM, hcard, pow_succ'] using M.index_mul_card
    have hlarge : 1 < Nat.card P := by rw [hcard]; exact Nat.one_lt_pow (by omega) hp.out.one_lt
    have hmin := Nat.minFac_prime hlarge.ne'
    have hd := (Nat.minFac_dvd (Nat.card P)).trans (dvd_of_eq hcard)
    have hmin' : (Nat.card P).minFac = p := (Nat.prime_dvd_prime_iff_eq hmin hp.out).mp
      (hmin.dvd_of_dvd_pow hd)
    refine ⟨M, M.normal_of_index_eq_minFac_card (hindex.trans hmin'.symm), hindex, ?_⟩
    rw [hM, hcard]
    exact Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self n)

/-- The modular induction step left to prove, stated only for a noncyclic p-group and a normal
subgroup with cyclic quotient of order p. -/
def PrimeIndexStep.{v} : Prop :=
  ∀ (k : Type v) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (P : Type v) [Group P] [Finite P], IsPGroup p P → ¬ IsCyclic P →
    ∀ (M : Subgroup P), M.Normal → M.index = p →
      Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k M)) →
      Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k P))

/-- In the non-p-group case it suffices to find central coefficients in the Sylow restriction
image over which the cohomology of the Sylow subgroup is finite. -/
def SylowCentralFiniteness.{v} : Prop :=
  ∀ (k : Type v) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (G : Type v) [Group G] [Finite G], p ∣ Nat.card G → ¬ IsPGroup p G →
    ∀ (P : Sylow p G), Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k P)) →
      FiniteOverCentralImage (cohomologyRestriction k P.toSubgroup)

theorem finiteType_pGroup (step : PrimeIndexStep.{u})
    (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (P : Type u) [Group P] [Finite P] (hP : IsPGroup p P) :
    Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k P)) := by
  by_cases hcyc : IsCyclic P
  · exact finiteType_of_isCyclic k P
  · obtain ⟨M, hN, hi, hlt⟩ := normal_step_subgroup P hP hcyc
    exact step k p P hP hcyc M hN hi (finiteType_pGroup step k p M (hP.to_subgroup M))
termination_by Nat.card P

/-- Conditional form of the requested theorem, with the Maschke, cyclic, induction and
injectivity arguments discharged. -/
theorem solution_of_primeIndex_and_sylow (step : PrimeIndexStep.{u})
    (central : SylowCentralFiniteness.{u}) :
    (∀ (k : Type u) [Field k] (G : Type u) [Group G] [Finite G], Algebra.FiniteType k
      (Bialgebra.cohomologyRing k (MonoidAlgebra k G))) := by
  intro k _ G _ _
  by_cases hz : (Nat.card G : k) = 0
  · let p := ringChar k
    have hd : p ∣ Nat.card G := (ringChar.spec k _).mp hz
    have hp : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right
      (fun he => Nat.card_pos.ne' (by simpa [he] using hd))⟩
    by_cases hG : IsPGroup p G
    · exact finiteType_pGroup step k p G hG
    · let P : Sylow p G := Classical.arbitrary _
      have hP := finiteType_pGroup step k p P P.isPGroup
      exact finiteType_of_sylow k P hP (central k p G hd hG P hP)
  · exact finiteType_of_card_ne_zero k G hz

end OMA.EV

/- Common central coefficients for restriction -/

namespace OMA.EV

open scoped DirectSum
open Polynomial

section Parameters

variable {k : Type*} [Field k] (P H : ℕ → Type*) [∀ n, AddCommGroup (P n)]
  [∀ n, AddCommGroup (H n)] [DirectSum.GRing P] [DirectSum.GRing H]
  [∀ n, Module k (P n)] [∀ n, Module k (H n)] [DirectSum.GAlgebra k P] [DirectSum.GAlgebra k H]
  (f : (⨁ n, P n) →ₐ[k] (⨁ n, H n))

/-- A degree-preserving map restricts to the subalgebras generated by even components. -/
def mapEvenSubalgebra (hf : ∀ n (x : P n), ∃ y : H n,
    f (DirectSum.of P n x) = DirectSum.of H n y) :
    evenSubalgebra (k := k) P →ₐ[k] evenSubalgebra (k := k) H :=
  (f.comp (evenSubalgebra (k := k) P).val).codRestrict _ fun x => by
    have h : evenSubalgebra (k := k) P ≤ (evenSubalgebra (k := k) H).comap f := by
      apply Algebra.adjoin_le
      rintro a ⟨n, hn, z, rfl⟩
      obtain ⟨y, hy⟩ := hf n z
      exact Algebra.subset_adjoin ⟨n, hn, y, hy⟩
    exact h x.property

/-- Scalar action on an associative ring furnished by a map into its center. -/
abbrev algebraOfCenterMap {C B : Type*} [CommRing C] [Ring B] [Algebra k C] [Algebra k B]
    (j : C →ₐ[k] Subalgebra.center k B) : Algebra C B :=
  ((Subalgebra.center k B).val.comp j).toRingHom.toAlgebra' fun c b =>
    ((Subalgebra.mem_center_iff.mp (j c).property) b).symm

private theorem scalarTower_of_centerMap {C B : Type*} [CommRing C] [Ring B]
    [Algebra k C] [Algebra k B] (j : C →ₐ[k] Subalgebra.center k B) :
    letI := algebraOfCenterMap j
    IsScalarTower k C B := by
  let := algebraOfCenterMap j
  exact IsScalarTower.of_algebraMap_eq fun c =>
    (((Subalgebra.center k B).val.comp j).commutes c).symm

private theorem isNoetherian_of_finite_centerMap {C B : Type*} [CommRing C] [Ring B]
    [Algebra k C] [Algebra k B] (j : C →ₐ[k] Subalgebra.center k B)
    (hC : Algebra.FiniteType k C) (hB : letI := algebraOfCenterMap j; Module.Finite C B) :
    letI := algebraOfCenterMap j
    IsNoetherian C B := by
  let := algebraOfCenterMap j
  exact @isNoetherian_of_isNoetherianRing_of_finite C B _ _ _
    (Algebra.FiniteType.isNoetherianRing k C) hB

/-- A finite set of norm-polynomial coefficients in the parent even ring gives a single
finite-type commutative parameter algebra. Its two central actions agree under restriction,
and the subgroup ring is finite over this algebra. -/
theorem exists_even_parameters [Algebra.FiniteType k (⨁ n, H n)]
    (hP : EvenClassesCommute P) (hH : EvenClassesCommute H)
    (hf : ∀ n (x : P n), ∃ y : H n, f (DirectSum.of P n x) = DirectSum.of H n y)
    (hnorm : ∀ b : evenSubalgebra (k := k) H,
      (∃ n, Even n ∧ ∃ x : H n, b.val = DirectSum.of H n x) →
      ∃ F : Polynomial (evenSubalgebra (k := k) P), F.Monic ∧
        X + C b ∣ F.map (mapEvenSubalgebra P H f hf).toRingHom) :
    let := evenSubalgebraCommRing (k := k) P hP
    ∃ T : Subalgebra k (evenSubalgebra (k := k) P), Algebra.FiniteType k T ∧
      ∃ p : T →ₐ[k] Subalgebra.center k (⨁ n, P n),
      ∃ q : T →ₐ[k] Subalgebra.center k (⨁ n, H n),
        (∀ t : T, (p t).val = t.val.val) ∧
        (∀ t : T, (q t).val = f (p t).val) ∧
        (∀ t : T, (q t).val ∈ evenSubalgebra (k := k) H) ∧
        (letI := algebraOfCenterMap q
         Module.Finite T (⨁ n, H n)) := by
  let EP := evenSubalgebra (k := k) P
  let EH := evenSubalgebra (k := k) H
  let : CommRing EP := evenSubalgebraCommRing P hP
  let : CommRing EH := evenSubalgebraCommRing H hH
  let g := mapEvenSubalgebra P H f hf
  obtain ⟨s, hs, hgen⟩ := exists_even_homogeneous_generators (k := k) H hH
  obtain ⟨T, hT, hE⟩ := exists_finite_restriction_of_fixedCoset_factors g s hgen
    (fun b hb => hnorm b (hs b hb))
  let jP := Subalgebra.inclusion (evenSubalgebra_le_center (k := k) P hP)
  let jH := Subalgebra.inclusion (evenSubalgebra_le_center (k := k) H hH)
  let p := jP.comp T.val
  let r := g.comp T.val
  let q := jH.comp r
  refine ⟨T, hT, p, q, fun _ => rfl, fun _ => rfl, fun t => (r t).property, ?_⟩
  let : Algebra T EH := r.toRingHom.toAlgebra
  have : Module.Finite T EH := RingHom.finite_algebraMap.mp hE
  let : Algebra EH (⨁ n, H n) := algebraOfCenterMap jH
  let : Algebra T (⨁ n, H n) := algebraOfCenterMap q
  have ht : IsScalarTower T EH (⨁ n, H n) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite EH (⨁ n, H n) := (evenSubalgebra_finiteType_and_moduleFinite H hH).2
  exact @Module.Finite.trans T EH _ _ _ _ _ _ _ ht ‹_› ‹_›

end Parameters

section GroupRestriction

open CategoryTheory Abelian Bialgebra
universe u

local instance groupRestrictionHasExt (k' G' : Type u) [Field k'] [Group G'] :
    HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

theorem groupAlgebraCohomologyEquivRep_of (k G : Type u) [Field k] [Group G]
    (n : ℕ) (x : Ext (trivialModuleCat k (MonoidAlgebra k G)) (trivialModuleCat k
      (MonoidAlgebra k G)) n) :
    groupAlgebraCohomologyEquivRep k G (DirectSum.of _ n x) =
      DirectSum.of _ n (groupAlgebraExtEquivRepExt k G n x) :=
  DirectSum.toAddMonoid_of (fun i => ((DirectSum.lof k ℕ _ i).comp
    (groupAlgebraExtEquivRepExt k G i).toLinearMap).toAddMonoidHom) n x

/-- Restrict a homogeneous extension via the equivalence between representations
and modules over the group algebra. -/
noncomputable def restrictionDegree (k : Type u) [Field k] {G : Type u} [Group G]
    (S : Subgroup G) (n : ℕ) :
    Ext (trivialModuleCat k (MonoidAlgebra k G)) (trivialModuleCat k (MonoidAlgebra k G)) n →ₗ[k]
      Ext (trivialModuleCat k (MonoidAlgebra k S)) (trivialModuleCat k (MonoidAlgebra k S)) n :=
  (groupAlgebraExtEquivRepExt k S n).symm.toLinearMap.comp <|
    ((Rep.resFunctor (k := k) S.subtype).mapExtLinearMap k
      (Rep.trivial k G k) (Rep.trivial k G k) n).comp (groupAlgebraExtEquivRepExt k G n).toLinearMap

/-- On a homogeneous element, restriction of the ring is precisely restriction of the extension. -/
theorem cohomologyRestriction_of (k : Type u) [Field k] {G : Type u} [Group G]
    (S : Subgroup G) (n : ℕ)
    (x : Ext (trivialModuleCat k (MonoidAlgebra k G)) (trivialModuleCat k (MonoidAlgebra k G)) n) :
    cohomologyRestriction k S (DirectSum.of _ n x) = DirectSum.of _ n
      (restrictionDegree k S n x) := by
  let r (j : ℕ) : Ext (Rep.trivial k G k) (Rep.trivial k G k) j →ₗ[k]
      Ext (Rep.trivial k S k) (Rep.trivial k S k) j := (Rep.resFunctor (k :=
        k) S.subtype).mapExtLinearMap k
    (Rep.trivial k G k) (Rep.trivial k G k) j
  let z := groupAlgebraExtEquivRepExt k G n x
  change _ = DirectSum.of _ n ((groupAlgebraExtEquivRepExt k S n).symm (r n z))
  apply (groupAlgebraCohomologyEquivRep k S).injective
  change (groupAlgebraCohomologyEquivRep k S) ((groupAlgebraCohomologyEquivRep k S).symm
    ((repCohomologyRes S) ((groupAlgebraCohomologyEquivRep k G) (DirectSum.of _ n x)))) = _
  rw [AlgEquiv.apply_symm_apply, groupAlgebraCohomologyEquivRep_of,
    groupAlgebraCohomologyEquivRep_of,
    LinearEquiv.apply_symm_apply]
  exact repCohomologyResHom_of (k := k) S.subtype n z

/-- Restriction of the group-algebra cohomology ring preserves homogeneous degrees. -/
theorem cohomologyRestriction_degree (k : Type u) [Field k] {G : Type u} [Group G]
    (S : Subgroup G) (n : ℕ)
    (x : Ext (trivialModuleCat k (MonoidAlgebra k G)) (trivialModuleCat k (MonoidAlgebra k G)) n) :
    ∃ y : Ext (trivialModuleCat k (MonoidAlgebra k S)) (trivialModuleCat k (MonoidAlgebra k S)) n,
      cohomologyRestriction k S (DirectSum.of _ n x) = DirectSum.of _ n y :=
  ⟨restrictionDegree k S n x, cohomologyRestriction_of k S n x⟩

end GroupRestriction

end OMA.EV

/- Shapiro for the inflated regular module -/

namespace OMA.EV

open CategoryTheory Abelian Bialgebra
open scoped MonoidAlgebra

section ModuleShapiro

universe u

local instance moduleShapiroHasExt (k' G' : Type u) [Field k'] [Group G'] :
    HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

local instance moduleShapiroAdditive (k' G' : Type u) [Field k'] [Group G'] :
    (Rep.ofModuleMonoidAlgebra.{u} (k := k') (G := G')).Additive :=
  moduleRepAdditive k' G'

local instance moduleShapiroLinear (k' G' : Type u) [Field k'] [Group G'] :
    (Rep.ofModuleMonoidAlgebra.{u} (k := k') (G := G')).Linear k' :=
  moduleRepLinear k' G'
variable {k G : Type u} [Field k] [Group G] (S : Subgroup G) [S.Normal] [S.FiniteIndex]

/-- The inflated regular representation viewed as a module over the group algebra. -/
noncomputable abbrev quotientMiddle := inflatedRegular k (QuotientGroup.mk' S)

/-- Comparison from Ext of group-algebra modules to Ext of representations. -/
noncomputable def quotientExtToRep (n : ℕ) :
    Ext (quotientMiddle (k := k) S) (trivialModuleCat k k[G]) n ≃ₗ[k]
      Ext (Rep.ind S.subtype (Rep.trivial k S k)) (Rep.trivial k G k) n :=
  (moduleRepExtEquiv k G _ _ n).trans
    (extCongr k (quotientIndTrivialIso (k := k) S) (trivialRepIso k G) n)

/-- Compute extensions out of the inflated quotient regular module by restriction to the
  subgroup. -/
noncomputable def quotientModuleShapiro (n : ℕ) :
    Ext (inflatedRegular k (QuotientGroup.mk' S)) (trivialModuleCat k k[G]) n ≃ₗ[k]
      Ext (trivialModuleCat k k[S]) (trivialModuleCat k k[S]) n :=
  (quotientExtToRep S n).trans
    ((indShapiroEquiv S (Rep.trivial k S k) (Rep.trivial k G k) n).trans
      (groupAlgebraExtEquivRepExt k S n).symm)

theorem quotientExtToRep_comp {i j : ℕ}
    (x : Ext (quotientMiddle (k := k) S) (trivialModuleCat k k[G]) i)
    (z : Ext (trivialModuleCat k k[G]) (trivialModuleCat k k[G]) j) :
    quotientExtToRep S (i+j) (x.comp z rfl) =
      (quotientExtToRep S i x).comp (groupAlgebraExtEquivRepExt k G j z) rfl := by
  change extCongr k _ _ _ ((x.comp z rfl).mapExactFunctor _) = _
  rw [Ext.mapExactFunctor_comp, extCongr_comp _ _ (trivialRepIso k G) _]
  rfl

/-- The degreewise Shapiro isomorphism intertwines the right Yoneda action with restriction. -/
theorem quotientModuleShapiro_comp {i j : ℕ}
    (x : Ext (inflatedRegular k (QuotientGroup.mk' S)) (trivialModuleCat k k[G]) i)
    (z : Ext (trivialModuleCat k k[G]) (trivialModuleCat k k[G]) j) :
    quotientModuleShapiro S (i+j) (x.comp z rfl) =
      (quotientModuleShapiro S i x).comp (restrictionDegree k S j z) rfl := by
  apply (groupAlgebraExtEquivRepExt k S (i+j)).injective
  have hq (n : ℕ) (a : Ext (quotientMiddle (k := k) S) (trivialModuleCat k k[G]) n) :
      groupAlgebraExtEquivRepExt k S n (quotientModuleShapiro S n a) =
        indShapiroEquiv S (Rep.trivial k S k) (Rep.trivial k G k) n (quotientExtToRep S n a) :=
    (groupAlgebraExtEquivRepExt k S n).apply_symm_apply _
  have hr : groupAlgebraExtEquivRepExt k S j (restrictionDegree k S j z) =
      (groupAlgebraExtEquivRepExt k G j z).mapExactFunctor (Rep.resFunctor S.subtype) :=
    (groupAlgebraExtEquivRepExt k S j).apply_symm_apply _
  rw [hq, groupAlgebraExtEquivRepExt_comp, hq, hr, quotientExtToRep_comp]
  exact indShapiroEquiv_comp S _ _

end ModuleShapiro

end OMA.EV

/- Noetherianity of the permutation-module extensions -/

namespace OMA.EV

open CategoryTheory Abelian Bialgebra
open scoped DirectSum

universe u

/-- Postcomposition by the coefficient ring makes the Ext of the quotient permutation module
Noetherian whenever the subgroup cohomology is Noetherian for the restricted scalars. -/
theorem permutationExt_isNoetherian (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G)
    [H.Normal] [H.FiniteIndex] (C : Type*) [CommRing C]
    [Algebra C (cohomologyRing k (MonoidAlgebra k G))]
    [Algebra C (cohomologyRing k (MonoidAlgebra k H))]
    [IsNoetherian C (cohomologyRing k (MonoidAlgebra k H))]
    (hc : ∀ c : C, cohomologyRestriction k H (algebraMap C _ c) = algebraMap C _ c) :
    letI := yonedaTargetModule C (inflatedRegular k (QuotientGroup.mk' H))
      (trivialModuleCat k (MonoidAlgebra k G))
    IsNoetherian C (TotalExt (inflatedRegular k (QuotientGroup.mk' H))
      (trivialModuleCat k (MonoidAlgebra k G))) := by
  let e := fun n => (quotientModuleShapiro (k := k) H n).toAddEquiv
  let r := fun n => (restrictionDegree k H n).toAddMonoidHom
  have hres : DirectSum.map r = (cohomologyRestriction k H).toRingHom.toAddMonoidHom :=
    map_eq_of_homogeneous_restriction r _ fun i z => cohomologyRestriction_of k H i z
  apply totalShapiro_isNoetherian C e r
  · exact fun _ _ a b => quotientModuleShapiro_comp H a b
  · intro c
    rw [hres]
    exact hc c

end OMA.EV

/- Finite generation from the two connecting maps -/

namespace OMA.EV

open CategoryTheory Abelian
open scoped DirectSum

universe u

theorem twoStep_exact_second {A : Type u} [Ring A] {X T : ModuleCat.{u} A}
    (P : TwoStepExtension X T) (Z : ModuleCat.{u} A) (x : TotalExt P.I Z) :
    (∃ y : TotalExt X Z, totalYoneda (DirectSum.of _ 1 P.second.extClass) y = x) ↔
      totalYoneda (DirectSum.of _ 0 (Ext.mk₀ P.d)) x = 0 :=
  (totalYoneda_exact (A := A) (S := ShortComplex.mk P.j P.d P.jd) P.second Z x).symm

theorem twoStep_exact_first {A : Type u} [Ring A] {X T : ModuleCat.{u} A}
    (P : TwoStepExtension X T) (Z : ModuleCat.{u} A) (x : TotalExt X Z) :
    (∃ y : TotalExt P.I Z, totalYoneda (DirectSum.of _ 1 P.first.extClass) y = x) ↔
      totalYoneda (DirectSum.of _ 0 (Ext.mk₀ P.ε)) x = 0 :=
  (totalYoneda_exact (A := A) (S := ShortComplex.mk P.i P.ε P.iε) P.first Z x).symm

theorem finite_twoStep_cokernel {A : Type u} [Ring A] {X T : ModuleCat.{u} A}
    (P : TwoStepExtension X T) (C : Type*) [CommRing C] [Algebra C (TotalExt X X)]
    (hT : letI := yonedaTargetModule C T X
          IsNoetherian C (TotalExt T X)) :
    Module.Finite C ((TotalExt X X) ⧸ (LinearMap.mulLeft C
      (DirectSum.of _ 2 P.period : TotalExt X X)).range) := by
  let R := TotalExt X X
  let s : TotalExt P.I X := DirectSum.of _ 1 P.second.extClass
  let t : TotalExt X P.I := DirectSum.of _ 1 P.first.extClass
  let u : TotalExt T P.I := DirectSum.of _ 0 (Ext.mk₀ P.d)
  let v : TotalExt T X := DirectSum.of _ 0 (Ext.mk₀ P.ε)
  let w : TotalExt X X := DirectSum.of _ 2 P.period
  let leftMul : R →ₗ[C] R := LinearMap.mulLeft C w
  change Module.Finite C (R ⧸ leftMul.range)
  let : Module C (TotalExt P.I X) := yonedaTargetModule C P.I X
  let : Module C (TotalExt T X) := yonedaTargetModule C T X
  have hN : IsNoetherian C (TotalExt T X) := hT
  have hscalar (c : C) (x : R) : c • x = totalYoneda x (algebraMap C R c) := by
    rw [totalYoneda_mul, Algebra.smul_def, Algebra.commutes]
  let f : R →ₗ[C] TotalExt P.I X :=
    { totalYoneda s with
      map_smul' := fun c x => by
        exact (congrArg (totalYoneda s) (hscalar c x)).trans
          (totalYoneda_assoc s x (algebraMap C R c)).symm }
  let g : TotalExt P.I X →ₗ[C] R :=
    { totalYoneda t with
      map_smul' := fun c x => by
        exact (totalYoneda_assoc t x (algebraMap C R c)).symm.trans
          (hscalar c (totalYoneda t x)).symm }
  let e : R →ₗ[C] TotalExt T X :=
    { totalYoneda v with
      map_smul' := fun c x => by
        exact (congrArg (totalYoneda v) (hscalar c x)).trans
          (totalYoneda_assoc v x (algebraMap C R c)).symm }
  let l : TotalExt P.I X →ₗ[C] TotalExt T X := totalYonedaPre C u
  have hf : f.range = l.ker := by
    apply SetLike.ext
    intro x
    change (∃ y : R, totalYoneda s y = x) ↔ totalYoneda u x = 0
    exact twoStep_exact_second P X x
  have hg : g.range = e.ker := by
    apply SetLike.ext
    intro x
    change (∃ y : TotalExt P.I X, totalYoneda t y = x) ↔ totalYoneda v x = 0
    exact twoStep_exact_first P X x
  have hprod : g.comp f = leftMul := by
    apply LinearMap.ext
    intro x
    change totalYoneda t (totalYoneda s x) = w * x
    rw [← totalYoneda_assoc]
    have ht : totalYoneda t s = w := totalYoneda_of P.first.extClass P.second.extClass rfl
    rw [ht, totalYoneda_mul]
  rw [← hprod]
  exact finite_cokernel_of_two_obstructions f g l e hf hg

/-- The extension by the cyclic quotient gives finite generation once Ext out of the
permutation module is Noetherian over a finite-type coefficient ring. -/
theorem finiteType_of_twoStep_noetherian {k A : Type u} [Field k] [Ring A] [Bialgebra k A]
    {T : ModuleCat.{u} A} (P : TwoStepExtension (Bialgebra.trivialModuleCat k A) T)
    (C : Type*) [CommRing C] [Algebra k C] [Algebra C (Bialgebra.cohomologyRing k A)]
    [IsScalarTower k C (Bialgebra.cohomologyRing k A)] [Algebra.FiniteType k C]
    (hT : letI := yonedaTargetModule C T (Bialgebra.trivialModuleCat k A)
          IsNoetherian C (TotalExt T (Bialgebra.trivialModuleCat k A))) :
    Algebra.FiniteType k (Bialgebra.cohomologyRing k A) := by
  apply finiteType_of_finite_period_quotient C (d := 2) (by decide) P.period
  exact finite_twoStep_cokernel P C hT

end OMA.EV

/- Reduction to even centrality and the norm polynomial -/

namespace OMA.EV

open CategoryTheory Abelian Bialgebra Polynomial
open scoped DirectSum

universe u

/-- Compatible central parameters in a parent and subgroup, as required for both the
prime-index and the Sylow arguments. -/
def HasCentralRestrictionScalars {k A B : Type u} [Field k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C), Algebra.FiniteType k C ∧
    ∃ p : C →ₐ[k] Subalgebra.center k A,
    ∃ q : C →ₐ[k] Subalgebra.center k B,
      (∀ c : C, (q c).val = f (p c).val) ∧
      (letI := algebraOfCenterMap q
       Module.Finite C B)

/-- Common central scalars for the Yoneda restriction map. -/
def HasRestrictionParameters (k : Type u) [Field k] {G : Type u} [Group G]
    (H : Subgroup G) : Prop :=
  HasCentralRestrictionScalars (cohomologyRestriction k H)

theorem finiteOverCentralImage_of_centralScalars
    {k A B C : Type*} [Field k] [Ring A] [Ring B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] B)
    (q : C →ₐ[k] Subalgebra.center k B) (hq : ∀ c, (q c).val ∈ f.range)
    (hfin : letI := algebraOfCenterMap q; Module.Finite C B) : FiniteOverCentralImage f := by
  let Z := centralImage f
  let j : C →ₐ[k] Z := q.codRestrict Z hq
  let cz : Algebra C Z := j.toRingHom.toAlgebra
  let zb : Algebra Z B := algebraOfCenterMap (k := k) (C := Z) (B := B) Z.val
  let cb : Algebra C B := algebraOfCenterMap q
  have tower := @IsScalarTower.of_algebraMap_eq C Z B _ _ _ cz zb cb (fun _ => rfl)
  exact @Module.Finite.of_restrictScalars_finite C Z B _ _ _ _ _ _ tower hfin

private theorem HasCentralRestrictionScalars.finiteOverCentralImage
    {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (scalars : HasCentralRestrictionScalars f) :
    FiniteOverCentralImage f := by
  obtain ⟨C, _, _, _, p, q, hcomm, hfin⟩ := scalars
  exact finiteOverCentralImage_of_centralScalars f q (fun c => ⟨(p c).val, (hcomm c).symm⟩) hfin

theorem finiteOverCentralImage_of_parameters
    (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G)
    (par : HasRestrictionParameters k H) : FiniteOverCentralImage (cohomologyRestriction k H) := by
  exact HasCentralRestrictionScalars.finiteOverCentralImage (cohomologyRestriction k H) par

/-- A finite cyclic quotient of prime order gives a two-step extension whose obstructions
land in the cohomology of the subgroup, with the same central coefficients. -/
theorem finiteType_of_primeIndex_parameters (k : Type u) [Field k] {G : Type u} [Group G]
    [Finite G] (H : Subgroup G) [H.Normal] (hi : H.index.Prime)
      (par : HasRestrictionParameters k H) :
    Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k G)) := by
  obtain ⟨C, _, _, hC, p, q, hcomm, hfin⟩ := par
  let R := cohomologyRing k (MonoidAlgebra k G)
  let B := cohomologyRing k (MonoidAlgebra k H)
  let : Algebra C R := algebraOfCenterMap p
  let : Algebra C B := algebraOfCenterMap q
  have ht := scalarTower_of_centerMap (k := k) (C := C) (B := R) p
  have hNB := isNoetherian_of_finite_centerMap (k := k) (C := C) (B := B) q hC hfin
  apply finiteType_of_twoStep_noetherian (primeIndexExtension k H hi) C
  exact permutationExt_isNoetherian k H C fun c => (hcomm c).symm

/-- A common sufficient input for the two group-theoretic reduction steps.
Only the normal prime-index and Sylow instances of the hypothesis are used. -/
theorem solution_of_restrictionParameters
    (par : ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (G : Type u) [Group G] [Finite G] (H : Subgroup G),
      Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k H)) → HasRestrictionParameters k H) :
    (∀ (k : Type u) [Field k] (G : Type u) [Group G] [Finite G], Algebra.FiniteType k
      (Bialgebra.cohomologyRing k (MonoidAlgebra k G))) := by
  apply solution_of_primeIndex_and_sylow
  · intro k _ p hp _ G _ _ _ _ H hnormal hi hH
    exact finiteType_of_primeIndex_parameters k H (hi.symm ▸ hp.out) (par k p G H hH)
  · intro k _ p _ _ G _ _ _ _ P hP
    exact finiteOverCentralImage_of_parameters k P.toSubgroup (par k p G P.toSubgroup hP)

/-- Even-centrality is stated for the original ModuleCat Yoneda product. -/
abbrev GroupEvenCentral (k G : Type u) [Field k] [Group G] : Prop :=
  EvenClassesCommute (cohomologyDegree k (MonoidAlgebra k G))

/-- Restriction on the even subalgebras, for the Yoneda restriction map. -/
noncomputable def resEven (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G) :
    evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k G)) →ₐ[k]
    evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k H)) :=
  mapEvenSubalgebra (cohomologyDegree k (MonoidAlgebra k G))
    (cohomologyDegree k (MonoidAlgebra k H)) (cohomologyRestriction k H)
    (cohomologyRestriction_degree k H)

/-- Each homogeneous even class downstairs gives a linear factor of a restricted monic
polynomial with even coefficients upstairs. -/
def GradedFixedCosetFactors (k : Type u) [Field k] (P D : ℕ → Type u)
    [∀ n, AddCommGroup (P n)] [∀ n, AddCommGroup (D n)]
    [DirectSum.GRing P] [DirectSum.GRing D] [∀ n, Module k (P n)] [∀ n, Module k (D n)]
    [DirectSum.GAlgebra k P] [DirectSum.GAlgebra k D]
    (restriction : evenSubalgebra (k := k) P →ₐ[k] evenSubalgebra (k := k) D) : Prop :=
  ∀ b : evenSubalgebra (k := k) D,
    (∃ n, Even n ∧ ∃ x : D n, b.val = DirectSum.of D n x) →
    ∃ F : Polynomial (evenSubalgebra (k := k) P), F.Monic ∧
      X + Polynomial.C b ∣ F.map restriction.toRingHom

/-- The norm polynomial property for the Yoneda restriction map of a subgroup. -/
def FixedCosetFactors (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  GradedFixedCosetFactors k (cohomologyDegree k (MonoidAlgebra k G))
    (cohomologyDegree k (MonoidAlgebra k H)) (resEven k H)

theorem parameters_of_graded_factors
    (k : Type u) [Field k] (P D : ℕ → Type u) [∀ n, AddCommGroup (P n)]
    [∀ n, AddCommGroup (D n)] [DirectSum.GRing P] [DirectSum.GRing D]
    [∀ n, Module k (P n)] [∀ n, Module k (D n)] [DirectSum.GAlgebra k P] [DirectSum.GAlgebra k D]
    (f : (⨁ n, P n) →ₐ[k] (⨁ n, D n)) (hg : EvenClassesCommute P) (hh : EvenClassesCommute D)
    (graded : ∀ n (x : P n), ∃ y : D n, f (DirectSum.of _ n x) = DirectSum.of _ n y)
    [Algebra.FiniteType k (⨁ n, D n)]
    (hnorm : GradedFixedCosetFactors k P D (mapEvenSubalgebra P D f graded)) :
    HasCentralRestrictionScalars f := by
  let := evenSubalgebraCommRing (k := k) P hg
  obtain ⟨T, hT, p, q, _, h, _, hf⟩ := exists_even_parameters P D f hg hh graded hnorm
  exact ⟨T, inferInstance, inferInstance, hT, p, q, h, hf⟩

theorem parameters_of_fixedCosetFactors (k : Type u) [Field k] {G : Type u} [Group G]
    (H : Subgroup G) (hg : GroupEvenCentral k G) (hh : GroupEvenCentral k H)
    (hH : Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k H)))
    (hnorm : FixedCosetFactors k H) : HasRestrictionParameters k H := by
  change HasCentralRestrictionScalars (cohomologyRestriction k H)
  exact @parameters_of_graded_factors k _ (cohomologyDegree k (MonoidAlgebra k G))
    (cohomologyDegree k (MonoidAlgebra k H)) _ _ _ _ _ _ _ _
    (cohomologyRestriction k H) hg hh (cohomologyRestriction_degree k H) hH hnorm

/-- Evens–Venkov follows from the homogeneous sign rule in even degrees and the fixed-coset
factor of the norm polynomial. Both hypotheses are needed only in modular characteristic.
The prime-index induction uses exact sequences and does not require a spectral sequence. -/
theorem solution_of_evenCentral_and_norm
    (evenCentral : ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (G : Type u) [Group G] [Finite G], GroupEvenCentral k G)
    (norm : ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (G : Type u) [Group G] [Finite G] (H : Subgroup G), FixedCosetFactors k H) :
    (∀ (k : Type u) [Field k] (G : Type u) [Group G] [Finite G], Algebra.FiniteType k
      (Bialgebra.cohomologyRing k (MonoidAlgebra k G))) := by
  apply solution_of_restrictionParameters
  intro k _ p _ _ G _ _ H hH
  exact parameters_of_fixedCosetFactors k H (evenCentral k p G) (evenCentral k p H) hH
    (norm k p G H)

end OMA.EV
