/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.Analysis.Quaternion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Covering.Quotient
public import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Spaces.ClosedHalfPlane
public import LeanPool.TopologyByExample.Spaces.HalfOpenInterval
public import LeanPool.TopologyByExample.Spaces.Plane
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RealProjectivePlane
public import LeanPool.TopologyByExample.Spaces.Sphere
public import LeanPool.TopologyByExample.Spaces.Torus
public import LeanPool.TopologyByExample.Spaces.UnitInterval
public import LeanPool.TopologyByExample.Theorems.CWComplexExclusions
public import LeanPool.TopologyByExample.Theorems.CWComplexOperators
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupBoost
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupExamples
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupExamples2
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
public import LeanPool.TopologyByExample.Theorems.PolishSpacesSphereRP2
public import LeanPool.TopologyByExample.Theorems.SingularHomologyMayerVietoris

/-!
# CW-complex manifold landmarks, Hurewicz exclusions, `S³`, and `ℝP³`

This file provides:

1. **Five general Hurewicz and homology exclusion theorems** in `TopologyByExample.CWComplexes`:
   * `rationallyAcyclic_torsionFreeHomology_acyclic`
   * `cw_connected_abelianFundamentalGroup_trivialFirstHomology_not_subsingleton_simplyConnected`
   * `cw_connected_abPi1_fgH_not_subsingleton_fgPi1`
   * `cw_connected_abPi1_tfH_not_subsingleton_tfPi1`
   * `cw_connected_finiteFundamentalGroup_torsionFreeHomology_not_subsingleton_trivialFirstHomology`
2. **New landmark spaces** in `TopologyByExample`:
   * `ThreeSphere` (`S³`), defined as the unit sphere in the quaternions `Quaternion ℝ`, giving
     compact Hausdorff topological group structure and a homeomorphism to `EuclSphere 3`.
   * `RealProjectiveThreeSpace` (`ℝP³`), defined as the quotient group
     `ThreeSphere ⧸ antipodalSubgroup`, giving compact Hausdorff topological group structure and a
     2-sheeted quotient covering map `ThreeSphere → RealProjectiveThreeSpace`.
3. **Complete CW-complex and algebraic-topology study properties** in
   `TopologyByExample.CWManifolds` for `Unit`, `unitInterval`, `Set.Ico (0 : ℝ) 1`, `ℝ`, `ℝ × ℝ`,
   `ClosedHalfPlane`, `Circle`, `Circle × Circle`, `Sphere`, `ThreeSphere`,
   `RealProjectiveThreeSpace`, and `RealProjectivePlane`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology Metric
open Convexity
open scoped unitInterval HSpaces LinearAlgebra.Projectivization

universe u v

/-! ### Part 1: Five general Hurewicz and homology exclusion theorems -/

namespace TopologyByExample.CWComplexes

section ConcreteHomologyHelpers

/-- Concrete `R`-module of `(m + 1)`-cycles on `X`. -/
abbrev concreteZSucc (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (m : ℕ) :
    Submodule R (ConcreteChain R X (m + 1)) :=
  LinearMap.ker (concreteBoundary R X m)

/-- The concrete boundary map `C_{m+2}(X; R) →ₗ[R] Z_{m+1}(X; R)`. -/
def concreteDSuccToZ (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (m : ℕ) :
    ConcreteChain R X (m + 2) →ₗ[R] concreteZSucc R X m :=
  (concreteBoundary R X (m + 1)).codRestrict (concreteZSucc R X m) fun c ↦ by
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (concreteBoundary_comp_concreteBoundary R X m) c

/-- Concrete `(m + 1)`-boundaries inside `Z_{m+1}(X; R)`. -/
abbrev concreteBSucc (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (m : ℕ) :
    Submodule R (concreteZSucc R X m) :=
  LinearMap.range (concreteDSuccToZ R X m)

/-- Concrete `(m + 1)`-th singular homology `Z_{m+1}(X; R) / B_{m+1}(X; R)`. -/
abbrev ConcreteHSucc (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (m : ℕ) : Type u :=
  letI : AddCommGroup (concreteZSucc R X m) := inferInstance
  letI : Module R (concreteZSucc R X m) := inferInstance
  concreteZSucc R X m ⧸ concreteBSucc R X m

/-- Linear equivalence between `SingularHomology R X (m + 1)` and `ConcreteHSucc R X m`. -/
def singularHomologySuccEquivConcrete (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (m : ℕ) : SingularHomology R X (m + 1) ≃ₗ[R] ConcreteHSucc R X m := by
  let K := concreteSingularChainComplex R X
  let e1 : SingularHomology R X (m + 1) ≅ K.homology (m + 1) :=
    singularHomologyIsoConcrete R X (m + 1)
  let e2 : K.homology (m + 1) ≅ (K.sc' (m + 2) (m + 1) m).homology :=
    ShortComplex.homologyMapIso (K.isoSc' (m + 2) (m + 1) m (by simp) (by simp))
  let e3 : (K.sc' (m + 2) (m + 1) m).homology ≅
      (K.sc' (m + 2) (m + 1) m).moduleCatLeftHomologyData.H :=
    (K.sc' (m + 2) (m + 1) m).moduleCatHomologyIso
  have hker : LinearMap.ker ((K.sc' (m + 2) (m + 1) m).g.hom) = concreteZSucc R X m := by
    change LinearMap.ker ((K.d (m + 1) m).hom) = concreteZSucc R X m
    rw [concreteSingularChainComplex_d_succ]
    rfl
  let eK : LinearMap.ker ((K.sc' (m + 2) (m + 1) m).g.hom) ≃ₗ[R] concreteZSucc R X m :=
    LinearEquiv.ofEq _ _ hker
  have hrange :
      (LinearMap.range (K.sc' (m + 2) (m + 1) m).moduleCatToCycles).map eK.toLinearMap =
        concreteBSucc R X m := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, hcz⟩
      refine ⟨c, ?_⟩
      apply Subtype.ext
      have hd : (K.sc' (m + 2) (m + 1) m).f.hom c = concreteBoundary R X (m + 1) c := by
        change (K.d (m + 2) (m + 1)).hom c = concreteBoundary R X (m + 1) c
        rw [concreteSingularChainComplex_d_succ]
        rfl
      have hval : ((K.sc' (m + 2) (m + 1) m).f.hom c) = z := congrArg Subtype.val hcz
      exact hd.symm.trans hval
    · rintro ⟨c, hc⟩
      refine ⟨(K.sc' (m + 2) (m + 1) m).moduleCatToCycles c, ⟨c, rfl⟩, ?_⟩
      apply Subtype.ext
      have hd : (K.sc' (m + 2) (m + 1) m).f.hom c = concreteBoundary R X (m + 1) c := by
        change (K.d (m + 2) (m + 1)).hom c = concreteBoundary R X (m + 1) c
        rw [concreteSingularChainComplex_d_succ]
        rfl
      have hval : concreteBoundary R X (m + 1) c = z := congrArg Subtype.val hc
      exact hd.trans hval
  let eQ : (K.sc' (m + 2) (m + 1) m).moduleCatLeftHomologyData.H ≃ₗ[R] ConcreteHSucc R X m :=
    Submodule.Quotient.equiv _ _ eK hrange
  exact ((e1 ≪≫ e2 ≪≫ e3).toLinearEquiv).trans eQ

/-- Two concrete `(m + 1)`-cycles are homologous iff their difference is a boundary. -/
theorem concreteHSucc_mk_eq_iff (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (m : ℕ) (a b : concreteZSucc R X m) :
    (Submodule.Quotient.mk a : ConcreteHSucc R X m) = Submodule.Quotient.mk b ↔
      a.val - b.val ∈ LinearMap.range (concreteBoundary R X (m + 1)) := by
  rw [Submodule.Quotient.eq]
  simp only [concreteBSucc, concreteDSuccToZ, LinearMap.mem_range, LinearMap.codRestrict_apply,
    Subtype.ext_iff, AddSubgroupClass.coe_sub]

/-- Cast an integral concrete singular chain to a rational concrete singular chain. -/
def castChainIntToRat {X : Type u} [TopologicalSpace X] (n : ℕ) :
    ConcreteChain ℤ X n →ₗ[ℤ] ConcreteChain ℚ X n :=
  Finsupp.mapRange.linearMap (Int.castAddHom ℚ).toIntLinearMap

/-- `castChainIntToRat` sends a single generator `c · σ` to `(c : ℚ) · σ`. -/
@[simp]
lemma castChainIntToRat_single {X : Type u} [TopologicalSpace X] (n : ℕ)
    (s : C(StdSimplex ℝ (Fin (n + 1)), X)) (r : ℤ) :
    castChainIntToRat n (Finsupp.single s r) = Finsupp.single s (r : ℚ) := by
  simp [castChainIntToRat, Finsupp.mapRange_single]

/-- The coefficient extension `castChainIntToRat` from `ℤ` to `ℚ` is injective. -/
lemma castChainIntToRat_injective {X : Type u} [TopologicalSpace X] (n : ℕ) :
    Injective (castChainIntToRat (X := X) n) := by
  intro c₁ c₂ h
  ext s
  have hs : (c₁ s : ℚ) = (c₂ s : ℚ) := congrArg (fun f : ConcreteChain ℚ X n ↦ f s) h
  exact Int.cast_injective hs

/-- `castChainIntToRat` commutes with the concrete singular boundary map. -/
lemma concreteBoundary_castChainIntToRat {X : Type u} [TopologicalSpace X] (n : ℕ)
    (c : ConcreteChain ℤ X (n + 1)) :
    concreteBoundary ℚ X n (castChainIntToRat (n + 1) c) =
      castChainIntToRat n (concreteBoundary ℤ X n c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun s r ↦ ?_
  simp only [castChainIntToRat_single, concreteBoundary_single, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finsupp.smul_single, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

/-- Multiply a rational number by `k` as an integer when its denominator divides `k`. -/
private def ratScaleInt (k : ℕ) (q : ℚ) : ℤ :=
  ((k / q.den : ℕ) : ℤ) * q.num

private lemma ratScaleInt_zero (k : ℕ) : ratScaleInt k 0 = 0 := by
  simp [ratScaleInt]

private lemma ratScaleInt_cast {k : ℕ} {q : ℚ} (hd : q.den ∣ k) :
    ((ratScaleInt k q : ℤ) : ℚ) = (k : ℚ) * q := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz q)
  have hmul : q.den * (k / q.den) = k := Nat.mul_div_cancel' hd
  have hmulQ : (q.den : ℚ) * ((k / q.den : ℕ) : ℚ) = (k : ℚ) := by exact_mod_cast hmul
  rw [ratScaleInt, Int.cast_mul, Int.cast_natCast]
  conv_rhs => rw [← Rat.num_div_den q]
  field_simp [hden_ne]
  linear_combination q.num * hmulQ

/-- Clearing denominators: if the rational cast of an integral `(m + 1)`-cycle is a rational
boundary, then a positive integer multiple of the cycle is an integral boundary. -/
theorem exists_pos_nsmul_mem_range_boundary_of_rat {X : Type u} [TopologicalSpace X] (m : ℕ)
    (z : ConcreteChain ℤ X (m + 1))
    (hQ : castChainIntToRat (m + 1) z ∈ LinearMap.range (concreteBoundary ℚ X (m + 1))) :
    ∃ k : ℕ, k ≠ 0 ∧ k • z ∈ LinearMap.range (concreteBoundary ℤ X (m + 1)) := by
  obtain ⟨cQ, hcQ⟩ := hQ
  let k : ℕ := ∏ s ∈ cQ.support, (cQ s).den
  have hk_ne : k ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    exact Rat.den_nz (cQ s)
  let cZ : ConcreteChain ℤ X (m + 2) := cQ.mapRange (ratScaleInt k) (ratScaleInt_zero k)
  have hcZ_cast : castChainIntToRat (m + 2) cZ = (k : ℚ) • cQ := by
    ext s
    change ((ratScaleInt k (cQ s) : ℤ) : ℚ) = (k : ℚ) * cQ s
    by_cases hs : s ∈ cQ.support
    · exact ratScaleInt_cast (Finset.dvd_prod_of_mem (fun t ↦ (cQ t).den) hs)
    · have h0 : cQ s = 0 := Finsupp.notMem_support_iff.mp hs
      simp [h0, ratScaleInt_zero]
  refine ⟨k, hk_ne, cZ, ?_⟩
  apply castChainIntToRat_injective (m + 1)
  rw [← concreteBoundary_castChainIntToRat, hcZ_cast, map_smul, hcQ]
  ext s
  simp [castChainIntToRat]

end ConcreteHomologyHelpers

section FiveExclusionTheorems

variable {X : Type u} [TopologicalSpace X]

/-- **Theorem 1:** A rationally acyclic space with torsion-free integral singular homology is
integrally acyclic. -/
theorem rationallyAcyclic_torsionFreeHomology_acyclic
    [hQ : RationallyAcyclicSpace X] [hTF : TorsionFreeHomologySpace X] : AcyclicSpace X := by
  refine ⟨hQ.pathConnected, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let eZ := singularHomologySuccEquivConcrete ℤ X m
  let eQ := singularHomologySuccEquivConcrete ℚ X m
  have hQsub : Subsingleton (ConcreteHSucc ℚ X m) := by
    have : Subsingleton (SingularHomology ℚ X (m + 1)) := hQ.vanish (m + 1) (by omega)
    exact eQ.symm.toEquiv.subsingleton
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ a : SingularHomology ℤ X (m + 1), a = 0 by rw [h0 x, h0 y]
  intro a
  rcases Submodule.Quotient.mk_surjective (concreteBSucc ℤ X m) (eZ a) with ⟨⟨z, hz⟩, hza⟩
  have hzQ : concreteBoundary ℚ X m (castChainIntToRat (m + 1) z) = 0 := by
    rw [concreteBoundary_castChainIntToRat, LinearMap.mem_ker.mp hz, map_zero]
  have hmkQ :
      (Submodule.Quotient.mk (p := concreteBSucc ℚ X m) ⟨castChainIntToRat (m + 1) z, hzQ⟩ :
          ConcreteHSucc ℚ X m) =
        Submodule.Quotient.mk (p := concreteBSucc ℚ X m) 0 :=
    Subsingleton.elim _ _
  rw [concreteHSucc_mk_eq_iff, Submodule.coe_zero, sub_zero] at hmkQ
  obtain ⟨k, hk, cZ, hcZ⟩ := exists_pos_nsmul_mem_range_boundary_of_rat m z hmkQ
  have hka : k • a = 0 := by
    apply eZ.injective
    rw [map_nsmul, map_zero, ← hza]
    change k • (concreteBSucc ℤ X m).mkQ ⟨z, hz⟩ = (concreteBSucc ℤ X m).mkQ 0
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.mkQ_apply, concreteHSucc_mk_eq_iff]
    simpa using ⟨cZ, hcZ⟩
  exact hTF.out (m + 1) a k hk hka

/-- **Theorem 2:** A connected non-subsingleton CW-complex with abelian fundamental group and
trivial first integral homology is simply connected. -/
theorem cw_connected_abelianFundamentalGroup_trivialFirstHomology_not_subsingleton_simplyConnected
    [CWComplexSpace X] [PreconnectedSpace X] [AbelianFundamentalGroupSpace X]
    [TrivialFirstHomologySpace X] (h : ¬Subsingleton X) : SimplyConnectedSpace X := by
  have : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact h inferInstance
  have : PathConnectedSpace X := cw_connected_nonempty_pathConnected
  exact pathConnected_abelianFundamentalGroup_trivialFirstHomology_simplyConnected

/-- For any basepoint `x` in a path-connected space with abelian fundamental group, `π₁(X, x)` is
isomorphic to `Multiplicative (SingularHomology ℤ X 1)`. -/
def abelianFundamentalGroupMulEquivH1 [PathConnectedSpace X]
    [hab : AbelianFundamentalGroupSpace X] (x : X) :
    FundamentalGroup X x ≃* Multiplicative (SingularHomology ℤ X 1) := by
  let : CommGroup (FundamentalGroup X x) :=
    { (inferInstance : Group (FundamentalGroup X x)) with
      mul_comm := hab.out x }
  let abEquiv : FundamentalGroup X x ≃* Group.Abelianization (FundamentalGroup X x) :=
    { toFun := Group.Abelianization.of
      invFun := Group.Abelianization.lift (MonoidHom.id (FundamentalGroup X x))
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl
      map_mul' := map_mul Group.Abelianization.of }
  exact abEquiv.trans (hurewiczH1 x)

/-- Every finitely generated `ℤ`-module has finitely generated multiplicative group. -/
private theorem group_fg_multiplicative_of_module_finite {M : Type*} [AddCommGroup M]
    [Module ℤ M] [hM : Module.Finite ℤ M] : Group.FG (Multiplicative M) := by
  classical
  obtain ⟨S, hS⟩ := hM.fg_top
  rw [Group.fg_iff]
  refine ⟨(S.image Multiplicative.ofAdd : Set (Multiplicative M)), ?_,
    (S.image Multiplicative.ofAdd).finite_toSet⟩
  rw [eq_top_iff]
  intro g _
  have hmem : Multiplicative.toAdd g ∈ Submodule.span ℤ (S : Set M) := by
    rw [hS]; trivial
  have hsub : ∀ m ∈ Submodule.span ℤ (S : Set M),
      Multiplicative.ofAdd m ∈ Subgroup.closure ((S.image Multiplicative.ofAdd : Finset _) :
        Set (Multiplicative M)) := by
    intro m hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro x hx
      apply Subgroup.subset_closure
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
    · exact Subgroup.one_mem _
    · intro x y _ _ hx hy
      exact Subgroup.mul_mem _ hx hy
    · intro r x _ hx
      have hmod : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
      cases hmod
      exact Subgroup.zpow_mem _ hx r
  exact hsub (Multiplicative.toAdd g) hmem

/-- **Theorem 3:** A connected non-subsingleton CW-complex with abelian fundamental group and
finitely generated integral homology has finitely generated fundamental group. -/
theorem cw_connected_abPi1_fgH_not_subsingleton_fgPi1
    [CWComplexSpace X] [PreconnectedSpace X] [AbelianFundamentalGroupSpace X]
    [hFG : FinitelyGeneratedHomologySpace X] (h : ¬Subsingleton X) :
    FinitelyGeneratedFundamentalGroupSpace X := by
  have : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact h inferInstance
  have : PathConnectedSpace X := cw_connected_nonempty_pathConnected
  have : Module.Finite ℤ (SingularHomology ℤ X 1) := hFG.fg 1
  have : Group.FG (Multiplicative (SingularHomology ℤ X 1)) :=
    group_fg_multiplicative_of_module_finite
  refine ⟨fun x ↦ ?_⟩
  let φ := (abelianFundamentalGroupMulEquivH1 (X := X) x).symm
  exact Group.fg_of_surjective (f := φ.toMonoidHom) φ.surjective

/-- **Theorem 4:** A connected non-subsingleton CW-complex with abelian fundamental group and
torsion-free integral homology has torsion-free fundamental group. -/
theorem cw_connected_abPi1_tfH_not_subsingleton_tfPi1
    [CWComplexSpace X] [PreconnectedSpace X] [AbelianFundamentalGroupSpace X]
    [hTF : TorsionFreeHomologySpace X] (h : ¬Subsingleton X) :
    TorsionFreeFundamentalGroupSpace X := by
  have : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact h inferInstance
  have : PathConnectedSpace X := cw_connected_nonempty_pathConnected
  refine ⟨fun x g n hn hgn ↦ ?_⟩
  let φ := abelianFundamentalGroupMulEquivH1 (X := X) x
  apply φ.injective
  rw [map_one]
  have hpow : (φ g) ^ n = 1 := by rw [← map_pow, hgn, map_one]
  have hnsmul : n • Multiplicative.toAdd (φ g) = 0 := hpow
  have h0 : Multiplicative.toAdd (φ g) = 0 := hTF.out 1 (Multiplicative.toAdd (φ g)) n hn hnsmul
  exact h0

/-- **Theorem 5:** A connected non-subsingleton CW-complex with finite fundamental group and
torsion-free integral homology has trivial first integral homology. -/
theorem
    cw_connected_finiteFundamentalGroup_torsionFreeHomology_not_subsingleton_trivialFirstHomology
    [CWComplexSpace X] [PreconnectedSpace X] [hFin : FiniteFundamentalGroupSpace X]
    [hTF : TorsionFreeHomologySpace X] (h : ¬Subsingleton X) :
    TrivialFirstHomologySpace X := by
  have : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact h inferInstance
  have : PathConnectedSpace X := cw_connected_nonempty_pathConnected
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : Finite (FundamentalGroup X x₀) := hFin.out x₀
  have : Finite (Group.Abelianization (FundamentalGroup X x₀)) :=
    Finite.of_surjective _ (Group.Abelianization.surjective_of _)
  have : Finite (Multiplicative (SingularHomology ℤ X 1)) :=
    Finite.of_equiv _ (hurewiczH1 x₀).toEquiv
  have : Finite (SingularHomology ℤ X 1) :=
    Finite.of_equiv _ Multiplicative.toAdd
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  suffices h0 : ∀ z : SingularHomology ℤ X 1, z = 0 by rw [h0 a, h0 b]
  intro z
  have hpos : 0 < addOrderOf z := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite z)
  exact hTF.out 1 z (addOrderOf z) (Nat.ne_of_gt hpos) (addOrderOf_nsmul_eq_zero z)

end FiveExclusionTheorems

end TopologyByExample.CWComplexes

/-! ### Part 2: `ThreeSphere` (`S³`) and `RealProjectiveThreeSpace` (`ℝP³`) -/

namespace TopologyByExample

/-- The 3-sphere `S³`, realised as the unit sphere in the quaternions `Quaternion ℝ`. It carries a
natural compact Hausdorff topological group structure via quaternion multiplication. -/
abbrev ThreeSphere : Type := Metric.sphere (0 : Quaternion ℝ) 1

/-- Explicit homeomorphism between `ThreeSphere` and the Euclidean 3-sphere `EuclSphere 3`,
induced by `Quaternion.linearIsometryEquivTuple`. -/
def threeSphereHomeomorphEuclSphere3 : ThreeSphere ≃ₜ EuclSphere 3 :=
  Quaternion.linearIsometryEquivTuple.toHomeomorph.subtype fun q ↦ by
    simp only [mem_sphere_zero_iff_norm]
    change ‖q‖ = 1 ↔ ‖Quaternion.linearIsometryEquivTuple q‖ = 1
    rw [LinearIsometryEquiv.norm_map]

/-- The central antipodal subgroup `{1, -1}` of `ThreeSphere`. -/
def antipodalSubgroup : Subgroup ThreeSphere where
  carrier := {1, -1}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul (-1))
    · exact Or.inr (mul_one (-1))
    · exact Or.inl (Subtype.ext (by change (-1 : Quaternion ℝ) * (-1) = 1; norm_num))
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (Subtype.ext (by change (-1 : Quaternion ℝ)⁻¹ = -1; norm_num))

/-- Membership in `antipodalSubgroup` means equality with `1` or `-1`. -/
@[simp]
lemma mem_antipodalSubgroup {q : ThreeSphere} : q ∈ antipodalSubgroup ↔ q = 1 ∨ q = -1 :=
  Iff.rfl

instance antipodalSubgroup_normal : antipodalSubgroup.Normal where
  conj_mem n hn g := by
    rcases hn with rfl | rfl
    · simp
    · right
      apply Subtype.ext
      change (g : Quaternion ℝ) * (-1) * (g : Quaternion ℝ)⁻¹ = -1
      rw [mul_neg_one, neg_mul, mul_inv_cancel₀ (ne_zero_of_mem_unit_sphere g)]

/-- `antipodalSubgroup` is finite. -/
lemma antipodalSubgroup_finite : (antipodalSubgroup : Set ThreeSphere).Finite :=
  (Set.finite_singleton (-1 : ThreeSphere)).insert 1

/-- `antipodalSubgroup` is closed in `ThreeSphere`. -/
lemma antipodalSubgroup_isClosed : IsClosed (antipodalSubgroup : Set ThreeSphere) :=
  antipodalSubgroup_finite.isClosed

/-- `antipodalSubgroup` has the discrete topology. -/
lemma antipodalSubgroup_isDiscrete : IsDiscrete (antipodalSubgroup : Set ThreeSphere) :=
  antipodalSubgroup_finite.isDiscrete

/-- In `ThreeSphere`, `1 ≠ -1`. -/
lemma threeSphere_one_ne_neg_one : (1 : ThreeSphere) ≠ -1 := by
  intro h
  have hre := congrArg (fun q : ThreeSphere ↦ (q.val : Quaternion ℝ).re) h
  norm_num at hre

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Group isomorphism `antipodalSubgroup ≃* Multiplicative (ZMod 2)`. -/
def antipodalSubgroupMulEquiv : antipodalSubgroup ≃* Multiplicative (ZMod 2) := by
  classical
  exact
    { toFun := fun g ↦ if g.val = 1 then Multiplicative.ofAdd (0 : ZMod 2)
        else Multiplicative.ofAdd (1 : ZMod 2)
      invFun := fun z ↦ if Multiplicative.toAdd z = 0 then ⟨1, Or.inl rfl⟩ else ⟨-1, Or.inr rfl⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        rcases hg with rfl | rfl
        · simp
        · simp [threeSphere_one_ne_neg_one.symm]
      right_inv := fun z ↦ by
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd z) with h0 | h1
        · have hz : z = Multiplicative.ofAdd (0 : ZMod 2) := Multiplicative.toAdd.injective h0
          subst hz; simp
        · have hz : z = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
          subst hz; simp [threeSphere_one_ne_neg_one.symm]
      map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp
        · simp [threeSphere_one_ne_neg_one.symm]
        · simp [threeSphere_one_ne_neg_one.symm]
        · have hne : (-1 : ThreeSphere) ≠ 1 := threeSphere_one_ne_neg_one.symm
          have hmul : (-1 : ThreeSphere) * -1 = 1 :=
            Subtype.ext (by change (-1 : Quaternion ℝ) * (-1) = 1; norm_num)
          change (if ((-1 : ThreeSphere) * -1) = 1 then Multiplicative.ofAdd (0 : ZMod 2)
              else Multiplicative.ofAdd (1 : ZMod 2)) =
            (if (-1 : ThreeSphere) = 1 then Multiplicative.ofAdd (0 : ZMod 2)
              else Multiplicative.ofAdd (1 : ZMod 2)) *
            (if (-1 : ThreeSphere) = 1 then Multiplicative.ofAdd (0 : ZMod 2)
              else Multiplicative.ofAdd (1 : ZMod 2))
          simp only [hmul, ↓reduceIte, hne]
          apply Multiplicative.toAdd.injective
          decide }

/-- Real projective 3-space `ℝP³`, realised as the quotient topological group
`ThreeSphere ⧸ antipodalSubgroup` (isomorphic to `SO(3)`). -/
abbrev RealProjectiveThreeSpace : Type := ThreeSphere ⧸ antipodalSubgroup

/-- The quotient map `S³ → ℝP³`. -/
abbrev threeSphereToRP3 : ThreeSphere → RealProjectiveThreeSpace :=
  QuotientGroup.mk

instance realProjectiveThreeSpace_t2Space : T2Space RealProjectiveThreeSpace := by
  have : IsClosed (antipodalSubgroup : Set ThreeSphere) := antipodalSubgroup_isClosed
  have : T3Space RealProjectiveThreeSpace := inferInstance
  exact inferInstance

instance realProjectiveThreeSpace_compactSpace : CompactSpace RealProjectiveThreeSpace :=
  QuotientGroup.mk_surjective.compactSpace continuous_quotient_mk'

/-- The quotient map `S³ → ℝP³` is a 2-sheeted quotient covering map with deck group
`antipodalSubgroup.op ≃* Multiplicative (ZMod 2)`. -/
theorem isQuotientCoveringMap_threeSphereToRP3 :
    IsQuotientCoveringMap threeSphereToRP3 antipodalSubgroup.op :=
  antipodalSubgroup.isQuotientCoveringMap antipodalSubgroup_isDiscrete

/-- The quotient map `S³ → ℝP³` is a covering map. -/
theorem isCoveringMap_threeSphereToRP3 : IsCoveringMap threeSphereToRP3 :=
  isQuotientCoveringMap_threeSphereToRP3.isCoveringMap

/-- Two points of `ThreeSphere` have the same image in `ℝP³` iff they are equal or antipodal. -/
lemma threeSphereToRP3_eq_iff (p q : ThreeSphere) :
    threeSphereToRP3 p = threeSphereToRP3 q ↔ p = q ∨ p.val = -q.val := by
  rw [QuotientGroup.eq, mem_antipodalSubgroup]
  constructor
  · rintro (h | h)
    · left
      exact inv_mul_eq_one.mp h
    · right
      have h1 : (p.val : Quaternion ℝ)⁻¹ * q.val = -1 := congrArg Subtype.val h
      have h2 := congrArg (fun x : Quaternion ℝ ↦ p.val * x) h1
      rw [← mul_assoc, mul_inv_cancel₀ (ne_zero_of_mem_unit_sphere p), one_mul, mul_neg_one] at h2
      exact neg_eq_iff_eq_neg.mp h2.symm
  · rintro (rfl | h)
    · left; simp
    · right
      apply Subtype.ext
      change (p.val : Quaternion ℝ)⁻¹ * q.val = -1
      rw [h, inv_neg, neg_mul, inv_mul_cancel₀ (ne_zero_of_mem_unit_sphere q)]

/-- Scalar action helper for `Multiplicative (ZMod 2)` on `EuclSphere n`. -/
def antipodalSMul (n : ℕ) (g : Multiplicative (ZMod 2)) (x : EuclSphere n) : EuclSphere n :=
  if Multiplicative.toAdd g = 0 then x
  else ⟨-x.val, by simp [mem_sphere_zero_iff_norm.mp x.property]⟩

/-- The antipodal action of `Multiplicative (ZMod 2)` on `EuclSphere n`. -/
@[instance_reducible]
def antipodalAction (n : ℕ) : MulAction (Multiplicative (ZMod 2)) (EuclSphere n) where
  smul := antipodalSMul n
  one_smul x := by
    change antipodalSMul n 1 x = x
    simp [antipodalSMul]
  mul_smul g₁ g₂ x := by
    change antipodalSMul n (g₁ * g₂) x = antipodalSMul n g₁ (antipodalSMul n g₂ x)
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g₁) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g₂) with h2 | h2
    · have h12 : Multiplicative.toAdd (g₁ * g₂) = 0 := by
        change Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0; rw [h1, h2]; decide
      simp [antipodalSMul, h1, h2, h12]
    · have h12 : Multiplicative.toAdd (g₁ * g₂) = 1 := by
        change Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 1; rw [h1, h2]; decide
      simp [antipodalSMul, h1, h2, h12]
    · have h12 : Multiplicative.toAdd (g₁ * g₂) = 1 := by
        change Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 1; rw [h1, h2]; decide
      simp [antipodalSMul, h1, h2, h12]
    · have h12 : Multiplicative.toAdd (g₁ * g₂) = 0 := by
        change Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0; rw [h1, h2]; decide
      apply Subtype.ext
      simp [antipodalSMul, h1, h2, h12]

/-- The sphere-to-projective-plane projection `S² → ℝP²` is a 2-sheeted quotient covering map. -/
theorem isQuotientCoveringMap_ofSphere :
    @IsQuotientCoveringMap (EuclSphere 2) RealProjectivePlane _ _
      RealProjectivePlane.ofSphere (Multiplicative (ZMod 2)) _ (antipodalAction 2) := by
  let : MulAction (Multiplicative (ZMod 2)) (EuclSphere 2) := antipodalAction 2
  have : T2Space RealProjectivePlane := RealProjectivePlane.t2Space
  have hquot : IsQuotientMap RealProjectivePlane.ofSphere :=
    (RealProjectivePlane.continuous_ofSphere.isClosedMap).isQuotientMap
      RealProjectivePlane.continuous_ofSphere RealProjectivePlane.surjective_ofSphere
  refine
    { toIsQuotientMap := hquot
      continuous_const_smul := fun g ↦ by
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g) with hg | hg
        · have hfun : (fun x : EuclSphere 2 ↦ antipodalSMul 2 g x) = id := by
            funext x; simp [antipodalSMul, hg]
          change Continuous (fun x : EuclSphere 2 ↦ antipodalSMul 2 g x)
          rw [hfun]; exact continuous_id
        · have hfun : (fun x : EuclSphere 2 ↦ antipodalSMul 2 g x) = fun x ↦ ⟨-x.val, by
              simp [mem_sphere_zero_iff_norm.mp x.property]⟩ := by
            funext x; simp [antipodalSMul, hg]
          change Continuous (fun x : EuclSphere 2 ↦ antipodalSMul 2 g x)
          rw [hfun]; exact (continuous_subtype_val.neg).subtype_mk _
      apply_eq_iff_mem_orbit := fun {e₁ e₂} ↦ by
        rw [RealProjectivePlane.ofSphere_eq_iff]
        constructor
        · rintro (rfl | h)
          · exact ⟨1, one_smul _ _⟩
          · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
            apply Subtype.ext
            change (if (1 : ZMod 2) = 0 then e₂.val else -e₂.val) = e₁.val
            simpa using h.symm
        · rintro ⟨g, hg⟩
          rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g) with h0 | h1
          · left
            have : g • e₂ = e₂ := by
              change (if Multiplicative.toAdd g = 0 then e₂ else _) = e₂; simp [h0]
            exact (this.symm.trans hg).symm
          · right
            have hsmul : (g • e₂).val = -e₂.val := by
              change (if Multiplicative.toAdd g = 0 then e₂ else _).val = -e₂.val
              simp [h1]
            have hval := congrArg Subtype.val hg
            exact (hsmul.symm.trans hval).symm
      disjoint := fun e ↦ ?_ }
  refine ⟨Metric.ball e 1, Metric.ball_mem_nhds e zero_lt_one, fun g ⟨y, ⟨x, hx, hgx⟩, hy⟩ ↦ ?_⟩
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g) with h0 | h1
  · exact Multiplicative.toAdd.injective h0
  · exfalso
    have hsmul : (g • x).val = -x.val := by
      change (if Multiplicative.toAdd g = 0 then x else _).val = -x.val
      simp [h1]
    have hxy : y.val = -x.val := (congrArg Subtype.val hgx).symm.trans hsmul
    have hx' : dist x.val e.val < 1 := hx
    have hy' : dist y.val e.val < 1 := hy
    have hdist : dist x.val (-x.val) = 2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat,
        mem_sphere_zero_iff_norm.mp x.property, mul_one]
    have htri : dist x.val (-x.val) ≤ dist x.val e.val + dist e.val (-x.val) := dist_triangle _ _ _
    rw [dist_comm e.val (-x.val), ← hxy] at htri
    rw [← hxy] at hdist
    linarith

/-- The projection `S² → ℝP²` is a covering map. -/
theorem isCoveringMap_ofSphere : IsCoveringMap RealProjectivePlane.ofSphere :=
  @IsQuotientCoveringMap.isCoveringMap _ _ _ _ _ _ _ (antipodalAction 2)
    isQuotientCoveringMap_ofSphere

end TopologyByExample

/-! ### Part 3: General sphere and projective-space geometry (CW, `π₁`, non-asphericity) -/

namespace TopologyByExample.CWManifolds

section BoxToBall

/-- Norm-preserving map `(Fin n → ℝ) → EuclideanSpace ℝ (Fin n)`, rescaling each nonzero vector so
its `L²` norm equals its `L∞` norm. -/
def boxToBallFun (n : ℕ) (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  if v = 0 then 0 else (‖v‖ / ‖WithLp.toLp 2 v‖) • WithLp.toLp 2 v

/-- Inverse norm-preserving map `EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)`. -/
def ballToBoxFun (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  if w = 0 then 0 else (‖w‖ / ‖WithLp.ofLp w‖) • WithLp.ofLp w

/-- `boxToBallFun` preserves norms from `ℓ^∞` to `ℓ^2`. -/
lemma boxToBallFun_norm (n : ℕ) (v : Fin n → ℝ) :
    ‖boxToBallFun n v‖ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [boxToBallFun, hv]
  · have h2 : ‖WithLp.toLp 2 v‖ ≠ 0 := by
      intro h0
      apply hv
      have : WithLp.toLp 2 v = 0 := norm_eq_zero.mp h0
      exact congrArg WithLp.ofLp this
    simp only [boxToBallFun, hv, ↓reduceIte, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact div_mul_cancel₀ _ h2

/-- `ballToBoxFun` preserves norms from `ℓ^2` to `ℓ^∞`. -/
lemma ballToBoxFun_norm (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖ballToBoxFun n w‖ = ‖w‖ := by
  by_cases hw : w = 0
  · simp [ballToBoxFun, hw]
  · have hinf : ‖WithLp.ofLp w‖ ≠ 0 := by
      intro h0
      apply hw
      have : WithLp.ofLp w = 0 := norm_eq_zero.mp h0
      exact (WithLp.equiv 2 (Fin n → ℝ)).injective this
    simp only [ballToBoxFun, hw, ↓reduceIte, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact div_mul_cancel₀ _ hinf

/-- `ballToBoxFun` is left inverse to `boxToBallFun`. -/
lemma ballToBoxFun_boxToBallFun (n : ℕ) (v : Fin n → ℝ) :
    ballToBoxFun n (boxToBallFun n v) = v := by
  by_cases hv : v = 0
  · simp [boxToBallFun, ballToBoxFun, hv]
  · have hposInf : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h2ne : ‖WithLp.toLp 2 v‖ ≠ 0 := by
      intro h0
      exact hv (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
    have hpos2 : 0 < ‖WithLp.toLp 2 v‖ := lt_of_le_of_ne (norm_nonneg _) h2ne.symm
    have hne : boxToBallFun n v ≠ 0 := by
      intro h0
      have := boxToBallFun_norm n v
      rw [h0, norm_zero] at this
      exact hposInf.ne this
    have hc : 0 < ‖v‖ / ‖WithLp.toLp 2 v‖ := div_pos hposInf hpos2
    have hof : WithLp.ofLp (boxToBallFun n v) = (‖v‖ / ‖WithLp.toLp 2 v‖) • v := by
      simp [boxToBallFun, hv]
    have hof_norm : ‖WithLp.ofLp (boxToBallFun n v)‖ = (‖v‖ / ‖WithLp.toLp 2 v‖) * ‖v‖ := by
      rw [hof, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    simp only [ballToBoxFun, hne, ↓reduceIte, boxToBallFun_norm]
    rw [hof_norm, hof, smul_smul]
    have hmul : ‖v‖ / (‖v‖ / ‖WithLp.toLp 2 v‖ * ‖v‖) * (‖v‖ / ‖WithLp.toLp 2 v‖) = 1 := by
      field_simp [hposInf.ne', hpos2.ne']
    rw [hmul, one_smul]

/-- `boxToBallFun` is left inverse to `ballToBoxFun`. -/
lemma boxToBallFun_ballToBoxFun (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    boxToBallFun n (ballToBoxFun n w) = w := by
  by_cases hw : w = 0
  · simp [boxToBallFun, ballToBoxFun, hw]
  · have hpos2 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hinfNe : ‖WithLp.ofLp w‖ ≠ 0 := by
      intro h0
      exact hw ((WithLp.equiv 2 (Fin n → ℝ)).injective (norm_eq_zero.mp h0))
    have hposInf : 0 < ‖WithLp.ofLp w‖ := lt_of_le_of_ne (norm_nonneg _) hinfNe.symm
    have hne : ballToBoxFun n w ≠ 0 := by
      intro h0
      have := ballToBoxFun_norm n w
      rw [h0, norm_zero] at this
      exact hpos2.ne this
    have hc : 0 < ‖w‖ / ‖WithLp.ofLp w‖ := div_pos hpos2 hposInf
    have hto : WithLp.toLp 2 (ballToBoxFun n w) = (‖w‖ / ‖WithLp.ofLp w‖) • w := by
      simp [ballToBoxFun, hw]
    have hto_norm : ‖WithLp.toLp 2 (ballToBoxFun n w)‖ = (‖w‖ / ‖WithLp.ofLp w‖) * ‖w‖ := by
      rw [hto, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    simp only [boxToBallFun, hne, ↓reduceIte, ballToBoxFun_norm]
    rw [hto_norm, hto, smul_smul]
    have hmul : ‖w‖ / (‖w‖ / ‖WithLp.ofLp w‖ * ‖w‖) * (‖w‖ / ‖WithLp.ofLp w‖) = 1 := by
      field_simp [hpos2.ne', hposInf.ne']
    rw [hmul, one_smul]

/-- `boxToBallFun` is continuous. -/
lemma continuous_boxToBallFun (n : ℕ) : Continuous (boxToBallFun n) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx ↦ ?_⟩
    have h0 : boxToBallFun n 0 = 0 := by simp [boxToBallFun]
    rw [h0, dist_zero_right, boxToBallFun_norm]
    simpa [dist_zero_right] using hx
  · have h2 : ‖WithLp.toLp 2 v‖ ≠ 0 := fun h0 ↦
      hv (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
    have hcont : ContinuousAt (fun x : Fin n → ℝ ↦
        (‖x‖ / ‖WithLp.toLp 2 x‖) • WithLp.toLp 2 x) v := by
      have hto : Continuous (fun x : Fin n → ℝ ↦ WithLp.toLp 2 x) :=
        PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)
      exact ((continuous_norm.continuousAt.div (hto.norm.continuousAt) h2).smul hto.continuousAt)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hv] with x hx
    simp [boxToBallFun, hx]

/-- `ballToBoxFun` is continuous. -/
lemma continuous_ballToBoxFun (n : ℕ) : Continuous (ballToBoxFun n) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx ↦ ?_⟩
    have h0 : ballToBoxFun n 0 = 0 := by simp [ballToBoxFun]
    rw [h0, dist_zero_right, ballToBoxFun_norm]
    simpa [dist_zero_right] using hx
  · have hinf : ‖WithLp.ofLp w‖ ≠ 0 := fun h0 ↦
      hw ((WithLp.equiv 2 (Fin n → ℝ)).injective (norm_eq_zero.mp h0))
    have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ / ‖WithLp.ofLp x‖) • WithLp.ofLp x) w := by
      have hof : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.ofLp x) :=
        PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)
      exact ((continuous_norm.continuousAt.div (hof.norm.continuousAt) hinf).smul hof.continuousAt)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with x hx
    simp [ballToBoxFun, hx]

/-- Norm-preserving homeomorphism `(Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n)`. -/
def boxToBallHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := boxToBallFun n
  invFun := ballToBoxFun n
  left_inv := ballToBoxFun_boxToBallFun n
  right_inv := boxToBallFun_ballToBoxFun n
  continuous_toFun := continuous_boxToBallFun n
  continuous_invFun := continuous_ballToBoxFun n

/-- `boxToBallHomeomorph` preserves norms. -/
@[simp]
lemma boxToBallHomeomorph_norm (n : ℕ) (v : Fin n → ℝ) :
    ‖boxToBallHomeomorph n v‖ = ‖v‖ :=
  boxToBallFun_norm n v

/-- The inverse of `boxToBallHomeomorph` preserves norms. -/
@[simp]
lemma boxToBallHomeomorph_symm_norm (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖(boxToBallHomeomorph n).symm w‖ = ‖w‖ :=
  ballToBoxFun_norm n w

end BoxToBall

section SphereCWAndHomotopy

/-- The south pole `(0, …, 0, -1)` of `EuclSphere n`. -/
def euclSphereSouthPole (n : ℕ) : EuclSphere n :=
  ⟨WithLp.toLp 2 (Fin.snoc (fun _ : Fin n ↦ (0 : ℝ)) (-1)), by
    rw [euclSphere_mem_iff, Fin.sum_univ_castSucc]
    simp⟩

/-- Characteristic map from the closed Euclidean `n`-ball (defined on all of `EuclideanSpace ℝ
(Fin n)` by clamping `‖w‖ ≤ 1`) to `EuclSphere n`, sending `∂Dⁿ` to `euclSphereSouthPole n`. -/
def sphereBallMapAux (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  let r : ℝ := min 1 ‖w‖
  let u : EuclideanSpace ℝ (Fin n) := if ‖w‖ ≤ 1 then w else ‖w‖⁻¹ • w
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (fun i : Fin n ↦ 2 * Real.sqrt (1 - r ^ 2) * u i) (1 - 2 * r ^ 2))

/-- `sphereBallMapAux` lands in the unit sphere `EuclSphere n`. -/
lemma sphereBallMapAux_mem (n : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    sphereBallMapAux n w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [euclSphere_mem_iff, Fin.sum_univ_castSucc]
  simp only [sphereBallMapAux, Fin.snoc_castSucc, Fin.snoc_last]
  set r : ℝ := min 1 ‖w‖
  have hr0 : 0 ≤ r := le_min zero_le_one (norm_nonneg w)
  have hr1 : r ≤ 1 := min_le_left _ _
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hnorm_u : ‖if ‖w‖ ≤ 1 then w else ‖w‖⁻¹ • w‖ = r := by
    by_cases hw : ‖w‖ ≤ 1
    · simp [hw, r]
    · have hw1 : 1 < ‖w‖ := lt_of_not_ge hw
      have hw0 : ‖w‖ ≠ 0 := by linarith
      simp only [hw, ↓reduceIte, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0, r,
        min_eq_left hw1.le]
  have hsum : (∑ i : Fin n,
      (2 * Real.sqrt (1 - r ^ 2) * (if ‖w‖ ≤ 1 then w else ‖w‖⁻¹ • w) i) ^ 2) =
      4 * (1 - r ^ 2) * r ^ 2 := by
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ)
      (if ‖w‖ ≤ 1 then w else ‖w‖⁻¹ • w)
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    calc (∑ i : Fin n,
            (2 * Real.sqrt (1 - r ^ 2) * (if ‖w‖ ≤ 1 then w else ‖w‖⁻¹ • w) i) ^ 2)
        = (2 * Real.sqrt (1 - r ^ 2)) ^ 2 *
            ∑ i : Fin n, ((if ‖w‖ ≤ 1 then w else ‖w‖⁻¹ • w) i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (4 * (1 - r ^ 2)) * ‖if ‖w‖ ≤ 1 then w else ‖w‖⁻¹ • w‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h1r, ← hsq]; ring
      _ = 4 * (1 - r ^ 2) * r ^ 2 := by rw [hnorm_u]
  rw [hsum]
  ring

/-- The characteristic map `Dⁿ → EuclSphere n` (taking `v : Fin n → ℝ` via `boxToBallHomeomorph`),
sending `Metric.sphere 0 1` to `euclSphereSouthPole n`. -/
def euclSphereCellMap (n : ℕ) (v : Fin n → ℝ) : EuclSphere n :=
  ⟨sphereBallMapAux n (boxToBallHomeomorph n v), sphereBallMapAux_mem n _⟩

/-- `euclSphereCellMap` is continuous on the closed unit ball. -/
lemma continuousOn_euclSphereCellMap (n : ℕ) :
    ContinuousOn (euclSphereCellMap n) (Metric.closedBall 0 1) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin n ↦
        2 * Real.sqrt (1 - ‖w‖ ^ 2) * w i) (1 - 2 * ‖w‖ ^ 2))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; fun_prop
    · simp only [Fin.snoc_castSucc]
      have hj : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ w j) :=
        PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
      fun_prop
  have hval : ContinuousOn (fun v : Fin n → ℝ ↦ (euclSphereCellMap n v).val)
      (Metric.closedBall 0 1) := by
    refine (hcont.comp (boxToBallHomeomorph n).continuous).continuousOn.congr fun v hv ↦ ?_
    have hv1 : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    simp [euclSphereCellMap, sphereBallMapAux, hv1]
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hval).subtype_mk _)

/-- Explicit inverse of `euclSphereCellMap n` on `EuclSphere n \ {euclSphereSouthPole n}`. -/
def euclSphereCellInv (n : ℕ) (x : EuclSphere n) : Fin n → ℝ :=
  (boxToBallHomeomorph n).symm (WithLp.toLp 2 fun i : Fin n ↦
    x.val i.castSucc / Real.sqrt (2 * (1 + x.val (Fin.last n))))

/-- A point of `EuclSphere n` has last coordinate `-1` iff it is the south pole. -/
lemma euclSphere_last_eq_neg_one_iff {n : ℕ} (x : EuclSphere n) :
    x.val (Fin.last n) = -1 ↔ x = euclSphereSouthPole n := by
  constructor
  · intro hlast
    have hsum := euclSphere_norm_sq x
    rw [Fin.sum_univ_castSucc, hlast] at hsum
    have h0 : ∑ i : Fin n, (x.val i.castSucc) ^ 2 = 0 := by linarith
    have hzero : ∀ i : Fin n, x.val i.castSucc = 0 := fun i ↦ by
      have hle : (x.val i.castSucc) ^ 2 ≤ ∑ j : Fin n, (x.val j.castSucc) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n ↦ (x.val j.castSucc) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      nlinarith
    apply Subtype.ext
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [euclSphereSouthPole, hlast]
    · simp [euclSphereSouthPole, hzero j]
  · rintro rfl
    simp [euclSphereSouthPole]

/-- Any point of `EuclSphere n` other than the south pole has last coordinate `> -1`. -/
lemma euclSphere_neg_one_lt_last {n : ℕ} {x : EuclSphere n}
    (hx : x ≠ euclSphereSouthPole n) : -1 < x.val (Fin.last n) := by
  have hle : (x.val (Fin.last n)) ^ 2 ≤ 1 := by
    have hsum := euclSphere_norm_sq x
    have hsingle : (x.val (Fin.last n)) ^ 2 ≤ ∑ i : Fin (n + 1), (x.val i) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ (x.val j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ _)
    linarith
  have hge : -1 ≤ x.val (Fin.last n) := by nlinarith
  exact lt_of_le_of_ne hge fun heq ↦ hx ((euclSphere_last_eq_neg_one_iff x).mp heq.symm)

/-- Partial equivalence for the top `n`-cell of `EuclSphere n`. -/
def euclSphereCellPartialEquiv (n : ℕ) :
    PartialEquiv (Fin n → ℝ) (EuclSphere n) where
  toFun := euclSphereCellMap n
  invFun := euclSphereCellInv n
  source := Metric.ball 0 1
  target := {euclSphereSouthPole n}ᶜ
  map_source' v hv := by
    have hv1 : ‖boxToBallHomeomorph n v‖ < 1 := by
      rw [boxToBallHomeomorph_norm]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    intro heq
    have hlast := (euclSphere_last_eq_neg_one_iff _).mpr heq
    simp only [euclSphereCellMap, sphereBallMapAux, Fin.snoc_last, min_eq_right hv1.le] at hlast
    nlinarith [norm_nonneg (boxToBallHomeomorph n v)]
  map_target' x hx := by
    have hgt : -1 < x.val (Fin.last n) := euclSphere_neg_one_lt_last hx
    have hpos : 0 < 2 * (1 + x.val (Fin.last n)) := by linarith
    rw [Metric.mem_ball, dist_zero_right]
    simp only [euclSphereCellInv, boxToBallHomeomorph_symm_norm]
    have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦
        x.val i.castSucc / Real.sqrt (2 * (1 + x.val (Fin.last n))))‖ ^ 2 < 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
      have hsum := euclSphere_norm_sq x
      rw [Fin.sum_univ_castSucc] at hsum
      have hnum : ∑ i : Fin n, (x.val i.castSucc) ^ 2 = 1 - (x.val (Fin.last n)) ^ 2 := by linarith
      rw [hnum, div_lt_one hpos]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n ↦
      x.val i.castSucc / Real.sqrt (2 * (1 + x.val (Fin.last n)))))]
  left_inv' v hv := by
    have hv1 : ‖boxToBallHomeomorph n v‖ < 1 := by
      rw [boxToBallHomeomorph_norm]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    set w := boxToBallHomeomorph n v
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hsqrt : Real.sqrt (2 * (1 + (1 - 2 * ‖w‖ ^ 2))) = 2 * Real.sqrt (1 - ‖w‖ ^ 2) := by
      have h1 : 2 * (1 + (1 - 2 * ‖w‖ ^ 2)) = 2 ^ 2 * (1 - ‖w‖ ^ 2) := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hden : 2 * Real.sqrt (1 - ‖w‖ ^ 2) ≠ 0 := by positivity
    change (boxToBallHomeomorph n).symm _ = v
    rw [Homeomorph.symm_apply_eq]
    ext i
    simp only [euclSphereCellMap, sphereBallMapAux, Fin.snoc_castSucc, Fin.snoc_last,
      min_eq_right hv1.le, hv1.le, ↓reduceIte, w]
    rw [hsqrt, mul_div_cancel_left₀ _ hden]
  right_inv' x hx := by
    have hgt : -1 < x.val (Fin.last n) := euclSphere_neg_one_lt_last hx
    have hpos : 0 < 2 * (1 + x.val (Fin.last n)) := by linarith
    set w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
      x.val i.castSucc / Real.sqrt (2 * (1 + x.val (Fin.last n)))
    have hw_sq : ‖w‖ ^ 2 = (1 - x.val (Fin.last n)) / 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [w, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
      have hsum := euclSphere_norm_sq x
      rw [Fin.sum_univ_castSucc] at hsum
      have hnum : ∑ i : Fin n, (x.val i.castSucc) ^ 2 = 1 - (x.val (Fin.last n)) ^ 2 := by linarith
      rw [hnum]
      have h1 : 1 + x.val (Fin.last n) ≠ 0 := by linarith
      field_simp [hpos.ne', h1]
      ring
    have hw1 : ‖w‖ ≤ 1 := by
      have h1 : (1 - x.val (Fin.last n)) / 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg w]
    have h1w : 1 - ‖w‖ ^ 2 = (1 + x.val (Fin.last n)) / 2 := by linarith
    have hsqrt : 2 * Real.sqrt (1 - ‖w‖ ^ 2) = Real.sqrt (2 * (1 + x.val (Fin.last n))) := by
      rw [h1w]
      have h2 : 2 * (1 + x.val (Fin.last n)) = 2 ^ 2 * ((1 + x.val (Fin.last n)) / 2) := by ring
      rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    apply Subtype.ext
    ext k
    have hbtb : boxToBallHomeomorph n (euclSphereCellInv n x) = w := by
      simp [euclSphereCellInv, w]
    simp only [euclSphereCellMap, hbtb, sphereBallMapAux, min_eq_right hw1, hw1, ↓reduceIte]
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [Fin.snoc_last]; linarith
    · simp only [Fin.snoc_castSucc, hsqrt, w]
      exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hpos)

private lemma euclSphereCellMap_eq_southPole_of_mem_sphere {n : ℕ} {v : Fin n → ℝ}
    (hv : v ∈ Metric.sphere (0 : Fin n → ℝ) 1) :
    euclSphereCellMap n v = euclSphereSouthPole n := by
  have hv1 : ‖boxToBallHomeomorph n v‖ = 1 := by
    rw [boxToBallHomeomorph_norm]
    simpa [Metric.mem_sphere, dist_zero_right] using hv
  apply Subtype.ext
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [euclSphereCellMap, sphereBallMapAux, euclSphereSouthPole, hv1]; norm_num
  · simp [euclSphereCellMap, sphereBallMapAux, euclSphereSouthPole, hv1]

/-- Explicit 2-cell CW-complex structure on `EuclSphere n` (`n ≥ 1`): one `0`-cell
`{euclSphereSouthPole n}` and one `n`-cell `EuclSphere n \ {euclSphereSouthPole n}`. -/
@[instance_reducible]
def euclSphereCWComplex (n : ℕ) (hn : 1 ≤ n) :
    Topology.CWComplex (Set.univ : Set (EuclSphere n)) := by
  classical
  let Cell : ℕ → Type := fun k ↦ PLift (k = 0 ∨ k = n)
  let map0 : PartialEquiv (Fin 0 → ℝ) (EuclSphere n) :=
    { toFun := fun _ ↦ euclSphereSouthPole n
      invFun := fun _ ↦ Fin.elim0
      source := Metric.ball 0 1
      target := {euclSphereSouthPole n}
      map_source' := fun _ _ ↦ rfl
      map_target' := fun _ _ ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖(Fin.elim0 : Fin 0 → ℝ)‖ = 0 := by simp [Pi.norm_def]
        linarith
      left_inv' := fun v _ ↦ by ext i; exact i.elim0
      right_inv' := fun x hx ↦ hx.symm }
  let mapCell (k : ℕ) (c : Cell k) : PartialEquiv (Fin k → ℝ) (EuclSphere n) :=
    if h0 : k = 0 then h0 ▸ map0
    else if hkn : k = n then hkn ▸ euclSphereCellPartialEquiv n
    else False.elim (c.down.elim h0 hkn)
  have hmap0 : ∀ c : Cell 0, mapCell 0 c = map0 := fun _ ↦ by simp [mapCell]
  have hmapn : ∀ c : Cell n, mapCell n c = euclSphereCellPartialEquiv n := fun _ ↦ by
    have hn0 : n ≠ 0 := by omega
    simp [mapCell, hn0]
  exact Topology.CWComplex.mk
    (cell := Cell)
    (map := mapCell)
    (source_eq := fun k c ↦ by
      rcases c.down with rfl | rfl
      · rw [hmap0 c]
      · rw [hmapn c]; rfl)
    (continuousOn := fun k c ↦ by
      rcases c.down with rfl | rfl
      · rw [hmap0 c]; exact continuousOn_const
      · rw [hmapn c]; exact continuousOn_euclSphereCellMap k)
    (continuousOn_symm := fun k c ↦ by
      rcases c.down with rfl | rfl
      · rw [hmap0 c]; exact continuousOn_const
      · rw [hmapn c]
        change ContinuousOn (euclSphereCellInv k) {euclSphereSouthPole k}ᶜ
        refine (boxToBallHomeomorph k).symm.continuous.comp_continuousOn ?_
        refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
        refine continuousOn_pi.mpr fun i ↦ ?_
        have hnum : ContinuousOn (fun x : EuclSphere k ↦ x.val i.castSucc)
            {euclSphereSouthPole k}ᶜ :=
          ((PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) i.castSucc).comp
            continuous_subtype_val).continuousOn
        have hden : ContinuousOn (fun x : EuclSphere k ↦
            Real.sqrt (2 * (1 + x.val (Fin.last k)))) {euclSphereSouthPole k}ᶜ := by
          have hl : Continuous (fun x : EuclSphere k ↦ x.val (Fin.last k)) :=
            (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).comp
              continuous_subtype_val
          exact (Continuous.sqrt (continuous_const.mul (continuous_const.add hl))).continuousOn
        exact hnum.div hden fun x hx ↦
          Real.sqrt_ne_zero'.mpr (by linarith [euclSphere_neg_one_lt_last hx]))
    (pairwiseDisjoint' := by
      rintro ⟨k₁, c₁⟩ _ ⟨k₂, c₂⟩ _ hne
      dsimp only [Function.onFun]
      rcases c₁.down with rfl | rfl <;> rcases c₂.down with rfl | rfl
      · exfalso; apply hne; cases c₁; cases c₂; rfl
      · rw [hmap0 c₁, hmapn c₂, Set.disjoint_left]
        rintro x ⟨w, _, rfl⟩ ⟨v, hv, hx⟩
        have hmem : (euclSphereCellPartialEquiv k₂) v ∈ ({euclSphereSouthPole k₂}ᶜ : Set _) :=
          (euclSphereCellPartialEquiv k₂).map_source hv
        exact hmem hx
      · rw [hmapn c₁, hmap0 c₂, Set.disjoint_left]
        rintro x ⟨v, hv, rfl⟩ ⟨w, _, hx⟩
        have hmem : (euclSphereCellPartialEquiv k₁) v ∈ ({euclSphereSouthPole k₁}ᶜ : Set _) :=
          (euclSphereCellPartialEquiv k₁).map_source hv
        exact hmem hx.symm
      · exfalso; apply hne; cases c₁; cases c₂; rfl)
    (mapsTo' := fun k c ↦ by
      rcases c.down with rfl | rfl
      · refine ⟨fun _ ↦ ∅, fun v hv ↦ ?_⟩
        rw [Metric.mem_sphere, dist_zero_right] at hv
        have : ‖v‖ = 0 := by simp [Pi.norm_def]
        linarith
      · let c0 : Cell 0 := PLift.up (Or.inl rfl)
        refine ⟨fun m ↦ if hm : m = 0 then {hm ▸ c0} else ∅, fun v hv ↦ ?_⟩
        rw [hmapn c]
        refine Set.mem_iUnion₂.mpr ⟨0, hn, Set.mem_iUnion₂.mpr ⟨c0, by simp, ?_⟩⟩
        rw [hmap0 c0]
        refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
        exact (euclSphereCellMap_eq_southPole_of_mem_sphere hv).symm)
    (closed' := fun A _ hA ↦ by
      let c0 : Cell 0 := PLift.up (Or.inl rfl)
      let cn : Cell n := PLift.up (Or.inr rfl)
      have hcov : A = (A ∩ mapCell 0 c0 '' Metric.closedBall 0 1) ∪
          (A ∩ mapCell n cn '' Metric.closedBall 0 1) := by
        ext x
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_image]
        constructor
        · intro hxA
          by_cases hs : x = euclSphereSouthPole n
          · left
            refine ⟨hxA, 0, Metric.mem_closedBall_self zero_le_one, ?_⟩
            rw [hmap0 c0]; exact hs.symm
          · right
            refine ⟨hxA, (euclSphereCellPartialEquiv n).symm x,
              Metric.ball_subset_closedBall ((euclSphereCellPartialEquiv n).map_target hs), ?_⟩
            rw [hmapn cn]
            exact (euclSphereCellPartialEquiv n).right_inv hs
        · rintro (⟨hxA, _⟩ | ⟨hxA, _⟩) <;> exact hxA
      rw [hcov]
      exact (hA 0 c0).union (hA n cn))
    (union' := by
      let c0 : Cell 0 := PLift.up (Or.inl rfl)
      let cn : Cell n := PLift.up (Or.inr rfl)
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      by_cases hs : x = euclSphereSouthPole n
      · refine ⟨0, c0, 0, Metric.mem_closedBall_self zero_le_one, ?_⟩
        rw [hmap0 c0]; exact hs.symm
      · refine ⟨n, cn, (euclSphereCellPartialEquiv n).symm x,
          Metric.ball_subset_closedBall ((euclSphereCellPartialEquiv n).map_target hs), ?_⟩
        rw [hmapn cn]
        exact (euclSphereCellPartialEquiv n).right_inv hs)

/-- Every Euclidean sphere `EuclSphere n` (`n ≥ 1`) is a CW-complex. -/
theorem euclSphere_cwComplexSpace (n : ℕ) (hn : 1 ≤ n) : CWComplexSpace (EuclSphere n) :=
  ⟨inferInstance, ⟨euclSphereCWComplex n hn⟩⟩

/-- Every Euclidean sphere `EuclSphere n` of dimension `n ≥ 2` has covering dimension `> 1`. -/
theorem euclSphere_not_coveringDimLe_one (n : ℕ) (hn : 2 ≤ n) :
    ¬CoveringDimLe (EuclSphere n) 1 := by
  intro hdim
  let cw : Topology.CWComplex (Set.univ : Set (EuclSphere n)) :=
    euclSphereCWComplex n (by omega)
  have hemp : IsEmpty (cw.cell n) :=
    @CWComplexes.cw_coveringDimLe_isEmpty_cell_gt _ _ _ cw 1 hdim n (by omega)
  exact hemp.false (PLift.up (Or.inr rfl))

/-- Every Euclidean sphere `EuclSphere n` (`n ≥ 2`) is not aspherical: the collapsing map
`(Fin n → I) → EuclSphere n` cannot be nullhomotopic rel `Cube.boundary (Fin n)`, as otherwise
`id_{EuclSphere n}` would be nullhomotopic, contradicting `H_n(EuclSphere n; ℤ) ≃ₗ[ℤ] ℤ`. -/
theorem euclSphere_not_aspherical (n : ℕ) (hn : 2 ≤ n) : ¬AsphericalSpace (EuclSphere n) := by
  intro hasph
  let s₀ : EuclSphere n := euclSphereSouthPole n
  let toBox : (Fin n → I) → (Fin n → ℝ) := fun u i ↦ 2 * (u i : ℝ) - 1
  have htoBox_cont : Continuous toBox :=
    continuous_pi fun i ↦ (continuous_const.mul (continuous_subtype_val.comp
      (continuous_apply i))).sub continuous_const
  have htoBox_closed : ∀ u : Fin n → I, toBox u ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro u
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(u i).property.1, (u i).property.2]
  let q : C(Fin n → I, EuclSphere n) :=
    ⟨fun u ↦ euclSphereCellMap n (toBox u),
      (continuousOn_euclSphereCellMap n).comp_continuous htoBox_cont htoBox_closed⟩
  have hq_bdry : ∀ u ∈ Cube.boundary (Fin n), q u = s₀ := by
    rintro u ⟨i, hi⟩
    apply euclSphereCellMap_eq_southPole_of_mem_sphere
    rw [Metric.mem_sphere, dist_zero_right]
    apply le_antisymm
    · simpa [Metric.mem_closedBall, dist_zero_right] using htoBox_closed u
    · calc (1 : ℝ) = |toBox u i| := by
            rcases hi with hi | hi
            · simp [toBox, hi]
            · simp [toBox, hi]; norm_num
        _ = ‖toBox u i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖toBox u‖ := norm_le_pi_norm (toBox u) i
  have hq_surj : Surjective q := by
    intro x
    by_cases hx : x = s₀
    · refine ⟨fun _ ↦ 0, ?_⟩
      rw [hx]
      exact hq_bdry (fun _ ↦ 0) ⟨⟨0, by omega⟩, Or.inl rfl⟩
    · set v := euclSphereCellInv n x
      have hv : v ∈ Metric.ball (0 : Fin n → ℝ) 1 := (euclSphereCellPartialEquiv n).map_target hx
      have hv_lt : ∀ i : Fin n, |v i| < 1 := fun i ↦
        lt_of_le_of_lt (norm_le_pi_norm v i) (by simpa [Metric.mem_ball, dist_zero_right] using hv)
      let u : Fin n → I := fun i ↦
        ⟨(v i + 1) / 2, by linarith [(abs_lt.mp (hv_lt i)).1],
          by linarith [(abs_lt.mp (hv_lt i)).2]⟩
      refine ⟨u, ?_⟩
      have htu : toBox u = v := by ext i; dsimp [toBox, u]; ring
      change euclSphereCellMap n (toBox u) = x
      rw [htu]
      exact (euclSphereCellPartialEquiv n).right_inv hx
  have hq_eq : ∀ u₁ u₂ : Fin n → I, q u₁ = q u₂ →
      u₁ = u₂ ∨ (u₁ ∈ Cube.boundary (Fin n) ∧ u₂ ∈ Cube.boundary (Fin n)) := by
    intro u₁ u₂ hEq
    by_cases h1 : u₁ ∈ Cube.boundary (Fin n)
    · right
      refine ⟨h1, ?_⟩
      by_contra h2
      have hv2 : toBox u₂ ∈ Metric.ball (0 : Fin n → ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
        intro i
        rw [Real.norm_eq_abs, abs_lt]
        have hi0 : u₂ i ≠ 0 := fun h0 ↦ h2 ⟨i, Or.inl h0⟩
        have hi1 : u₂ i ≠ 1 := fun h1' ↦ h2 ⟨i, Or.inr h1'⟩
        have hpos : 0 < (u₂ i : ℝ) := lt_of_le_of_ne (u₂ i).property.1
          (fun h ↦ hi0 (Subtype.ext h.symm))
        have hlt1 : (u₂ i : ℝ) < 1 := lt_of_le_of_ne (u₂ i).property.2
          (fun h ↦ hi1 (Subtype.ext h))
        constructor <;> linarith
      have hne := (euclSphereCellPartialEquiv n).map_source hv2
      exact hne (hEq.symm.trans (hq_bdry u₁ h1))
    · by_cases h2 : u₂ ∈ Cube.boundary (Fin n)
      · exfalso
        have hv1 : toBox u₁ ∈ Metric.ball (0 : Fin n → ℝ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
          intro i
          rw [Real.norm_eq_abs, abs_lt]
          have hi0 : u₁ i ≠ 0 := fun h0 ↦ h1 ⟨i, Or.inl h0⟩
          have hi1 : u₁ i ≠ 1 := fun h1' ↦ h1 ⟨i, Or.inr h1'⟩
          have hpos : 0 < (u₁ i : ℝ) := lt_of_le_of_ne (u₁ i).property.1
            (fun h ↦ hi0 (Subtype.ext h.symm))
          have hlt1 : (u₁ i : ℝ) < 1 := lt_of_le_of_ne (u₁ i).property.2
            (fun h ↦ hi1 (Subtype.ext h))
          constructor <;> linarith
        exact (euclSphereCellPartialEquiv n).map_source hv1 (hEq.trans (hq_bdry u₂ h2))
      · left
        have hv1 : toBox u₁ ∈ Metric.ball (0 : Fin n → ℝ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
          intro i
          rw [Real.norm_eq_abs, abs_lt]
          have hi0 : u₁ i ≠ 0 := fun h0 ↦ h1 ⟨i, Or.inl h0⟩
          have hi1 : u₁ i ≠ 1 := fun h1' ↦ h1 ⟨i, Or.inr h1'⟩
          have hpos : 0 < (u₁ i : ℝ) := lt_of_le_of_ne (u₁ i).property.1
            (fun h ↦ hi0 (Subtype.ext h.symm))
          have hlt1 : (u₁ i : ℝ) < 1 := lt_of_le_of_ne (u₁ i).property.2
            (fun h ↦ hi1 (Subtype.ext h))
          constructor <;> linarith
        have hv2 : toBox u₂ ∈ Metric.ball (0 : Fin n → ℝ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
          intro i
          rw [Real.norm_eq_abs, abs_lt]
          have hi0 : u₂ i ≠ 0 := fun h0 ↦ h2 ⟨i, Or.inl h0⟩
          have hi1 : u₂ i ≠ 1 := fun h1' ↦ h2 ⟨i, Or.inr h1'⟩
          have hpos : 0 < (u₂ i : ℝ) := lt_of_le_of_ne (u₂ i).property.1
            (fun h ↦ hi0 (Subtype.ext h.symm))
          have hlt1 : (u₂ i : ℝ) < 1 := lt_of_le_of_ne (u₂ i).property.2
            (fun h ↦ hi1 (Subtype.ext h))
          constructor <;> linarith
        have hbox : toBox u₁ = toBox u₂ :=
          (euclSphereCellPartialEquiv n).injOn hv1 hv2 hEq
        ext i
        have hi := congrFun hbox i
        dsimp [toBox] at hi
        linarith
  have hsub : Subsingleton (HomotopyGroup.Pi n (EuclSphere n) s₀) := hasph.out s₀ n hn
  let f₀ : GenLoop (Fin n) (EuclSphere n) s₀ := ⟨q, hq_bdry⟩
  let c₀ : GenLoop (Fin n) (EuclSphere n) s₀ := GenLoop.const
  have hhom : ContinuousMap.HomotopicRel f₀.val c₀.val (Cube.boundary (Fin n)) :=
    Quotient.exact (@Subsingleton.elim (HomotopyGroup.Pi n (EuclSphere n) s₀) hsub ⟦f₀⟧ ⟦c₀⟧)
  obtain ⟨H⟩ := hhom
  let pq : I × (Fin n → I) → I × EuclSphere n := fun p ↦ (p.1, q p.2)
  have hpq_cont : Continuous pq := continuous_fst.prodMk (q.continuous.comp continuous_snd)
  have hpq_surj : Surjective pq := fun ⟨t, x⟩ ↦ by
    obtain ⟨u, hu⟩ := hq_surj x
    exact ⟨(t, u), Prod.ext rfl hu⟩
  have hpq_quot : IsQuotientMap pq := (hpq_cont.isClosedMap).isQuotientMap hpq_cont hpq_surj
  have hH_const : ∀ p₁ p₂ : I × (Fin n → I), pq p₁ = pq p₂ → H p₁ = H p₂ := by
    rintro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ hEq
    rcases Prod.mk.inj hEq with ⟨rfl, hqu⟩
    rcases hq_eq u₁ u₂ hqu with rfl | ⟨h1, h2⟩
    · rfl
    · exact (H.prop' t₁ u₁ h1).trans (hq_bdry u₁ h1) |>.trans
        ((H.prop' t₁ u₂ h2).trans (hq_bdry u₂ h2)).symm
  let Hbar : I × EuclSphere n → EuclSphere n := fun p ↦ H (p.1, (hq_surj p.2).choose)
  have hHbar_eq : ∀ (t : I) (u : Fin n → I), Hbar (t, q u) = H (t, u) := fun t u ↦
    hH_const (t, (hq_surj (q u)).choose) (t, u)
      (Prod.ext rfl (hq_surj (q u)).choose_spec)
  have hHbar_cont : Continuous Hbar := by
    rw [hpq_quot.continuous_iff]
    convert H.continuous using 1
    funext ⟨t, u⟩
    exact hHbar_eq t u
  have hcontr : ContractibleSpace (EuclSphere n) := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨s₀, ⟨{
      toContinuousMap := ⟨Hbar, hHbar_cont⟩
      map_zero_left := fun x ↦ by
        obtain ⟨u, rfl⟩ := hq_surj x
        rw [hHbar_eq]
        exact H.map_zero_left u
      map_one_left := fun x ↦ by
        obtain ⟨u, rfl⟩ := hq_surj x
        rw [hHbar_eq]
        exact H.map_one_left u }⟩⟩
  have hsubH : Subsingleton (SingularHomology ℤ (EuclSphere n) n) :=
    contractible_singularHomology_subsingleton ℤ (by omega)
  have hsubZ : Subsingleton ℤ :=
    (singularHomologyEuclSphereTopEquiv ℤ n (by omega)).symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-- Helper: two paths with the same endpoints staying inside a simply connected subset `W` are
homotopic in the ambient space `X`. -/
private lemma path_homotopic_of_subset_simplyConnected {X : Type u} [TopologicalSpace X]
    {W : Set X} [SimplyConnectedSpace W] {a b : X} (p q : Path a b)
    (hpW : ∀ t : I, p t ∈ W) (hqW : ∀ t : I, q t ∈ W) : p.Homotopic q := by
  have haW : a ∈ W := by simpa [p.source] using hpW 0
  have hbW : b ∈ W := by simpa [p.target] using hpW 1
  let pW : Path (⟨a, haW⟩ : W) ⟨b, hbW⟩ :=
    { toFun := fun t ↦ ⟨p t, hpW t⟩
      continuous_toFun := p.continuous.subtype_mk hpW
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let qW : Path (⟨a, haW⟩ : W) ⟨b, hbW⟩ :=
    { toFun := fun t ↦ ⟨q t, hqW t⟩
      continuous_toFun := q.continuous.subtype_mk hqW
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact (SimplyConnectedSpace.paths_homotopic pW qW).map ⟨Subtype.val, continuous_subtype_val⟩

/-- Helper: every loop at a basepoint `x₀ ∈ U ∩ V` is nullhomotopic when `U`, `V` are open simply
connected sets covering `X` with `U ∩ V` path-connected. -/
private lemma loop_nullhomotopic_of_open_simplyConnected_cover {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V) (hUV : U ∪ V = Set.univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] [PathConnectedSpace X]
    {x₀ : X} (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V) (δ : Path x₀ x₀) :
    δ.Homotopic (Path.refl x₀) := by
  have hcov : (Set.univ : Set I) ⊆ ⋃ b : Bool, if b then δ ⁻¹' U else δ ⁻¹' V := by
    intro t _
    rcases (hUV ▸ trivial : δ t ∈ U ∪ V) with hU | hV
    · exact Set.mem_iUnion.mpr ⟨true, hU⟩
    · exact Set.mem_iUnion.mpr ⟨false, hV⟩
  have hopen : ∀ b : Bool, IsOpen (if b then δ ⁻¹' U else δ ⁻¹' V) := fun b ↦ by
    cases b
    · exact hVo.preimage δ.continuous
    · exact hUo.preimage δ.continuous
  obtain ⟨r, hrpos, hr⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hrpos]
  have hstep : (1 : ℝ) / (N : ℝ) < r := by
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hrpos).mp hN
    linarith
  classical
  let α (x : X) : Path x₀ x :=
    if hx : x = x₀ then hx ▸ Path.refl x₀
    else if hUVx : x ∈ U ∩ V then
      (PathConnectedSpace.somePath (⟨x₀, hx₀U, hx₀V⟩ : (U ∩ V : Set X)) ⟨x, hUVx⟩).map
        continuous_subtype_val
    else if hUx : x ∈ U then
      (PathConnectedSpace.somePath (⟨x₀, hx₀U⟩ : U) ⟨x, hUx⟩).map continuous_subtype_val
    else if hVx : x ∈ V then
      (PathConnectedSpace.somePath (⟨x₀, hx₀V⟩ : V) ⟨x, hVx⟩).map continuous_subtype_val
    else PathConnectedSpace.somePath x₀ x
  have hα_in_U : ∀ x, x ∈ U → ∀ t : I, α x t ∈ U := fun x hxU t ↦ by
    by_cases hx : x = x₀
    · subst hx; simp [α, hx₀U]
    · by_cases hUVx : x ∈ U ∩ V
      · simp only [α, hx, hUVx, ↓reduceDIte, Path.map_coe, Function.comp_apply]
        exact ((PathConnectedSpace.somePath (⟨x₀, hx₀U, hx₀V⟩ : (U ∩ V : Set X))
          ⟨x, hUVx⟩) t).property.1
      · simp only [α, hx, hUVx, hxU, ↓reduceDIte, Path.map_coe, Function.comp_apply]
        exact ((PathConnectedSpace.somePath (⟨x₀, hx₀U⟩ : U) ⟨x, hxU⟩) t).property
  have hα_in_V : ∀ x, x ∈ V → ∀ t : I, α x t ∈ V := fun x hxV t ↦ by
    by_cases hx : x = x₀
    · subst hx; simp [α, hx₀V]
    · by_cases hUVx : x ∈ U ∩ V
      · simp only [α, hx, hUVx, ↓reduceDIte, Path.map_coe, Function.comp_apply]
        exact ((PathConnectedSpace.somePath (⟨x₀, hx₀U, hx₀V⟩ : (U ∩ V : Set X))
          ⟨x, hUVx⟩) t).property.2
      · have hxU : x ∉ U := fun h ↦ hUVx ⟨h, hxV⟩
        simp only [α, hx, hUVx, hxU, hxV, ↓reduceDIte, Path.map_coe, Function.comp_apply]
        exact ((PathConnectedSpace.somePath (⟨x₀, hx₀V⟩ : V) ⟨x, hxV⟩) t).property
  have hα0 : α x₀ = Path.refl x₀ := by simp [α]
  let pt (m : ℕ) (hm : m ≤ N) : I :=
    ⟨(m : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N),
      div_le_one_of_le₀ (Nat.cast_le.mpr hm) (Nat.cast_nonneg N)⟩
  let pref (m : ℕ) (hm : m ≤ N) : Path x₀ (δ (pt m hm)) :=
    { toFun := fun t ↦ δ ⟨((m : ℝ) / (N : ℝ)) * (t : ℝ),
        mul_nonneg (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) t.property.1,
        CWComplexes.mul_le_one_of_nonneg
          (div_le_one_of_le₀ (Nat.cast_le.mpr hm) (Nat.cast_nonneg N))
          t.property.1 t.property.2⟩
      continuous_toFun :=
        δ.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)
      source' := (congrArg δ (Subtype.ext (by simp))).trans δ.source
      target' := congrArg δ (Subtype.ext (by simp [pt])) }
  have hind : ∀ (m : ℕ) (hm : m ≤ N),
      (⟦pref m hm⟧ : Path.Homotopic.Quotient x₀ (δ (pt m hm))) = ⟦α (δ (pt m hm))⟧ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hδ0 : δ (pt 0 hm) = x₀ := (congrArg δ (Subtype.ext (by simp [pt]))).trans δ.source
      have hpref0 : ∀ t : I, pref 0 hm t = x₀ :=
        fun t ↦ (congrArg δ (Subtype.ext (by simp))).trans δ.source
      have hcast : ∀ {z : X} (hz : z = x₀) (p : Path x₀ z),
          (∀ t, p t = x₀) → (⟦p⟧ : Path.Homotopic.Quotient x₀ z) = ⟦α z⟧ := by
        rintro z rfl p hp
        rw [hα0]
        exact Quotient.sound (by rw [show p = Path.refl z from Path.ext (funext hp)])
      exact hcast hδ0 (pref 0 hm) hpref0
    | succ m ih =>
      intro hm
      have hm' : m ≤ N := Nat.le_of_succ_le hm
      let seg : Path (δ (pt m hm')) (δ (pt (m + 1) hm)) :=
        { toFun := fun t ↦ δ ⟨((m : ℝ) + (t : ℝ)) / (N : ℝ),
            div_nonneg (add_nonneg (Nat.cast_nonneg m) t.property.1) (Nat.cast_nonneg N),
            div_le_one_of_le₀ (by
              have : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
              linarith [t.property.2]) (Nat.cast_nonneg N)⟩
          continuous_toFun := δ.continuous.comp
            (((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _)
          source' := congrArg δ (Subtype.ext (by simp [pt]))
          target' := congrArg δ (Subtype.ext (by simp [pt, Nat.cast_add])) }
      have hreparam : (⟦pref (m + 1) hm⟧ : Path.Homotopic.Quotient x₀ (δ (pt (m + 1) hm))) =
          Path.Homotopic.Quotient.trans ⟦pref m hm'⟧ ⟦seg⟧ := by
        let φ₁ : Path (0 : I) (pt (m + 1) hm) :=
          { toFun := fun t ↦ ⟨(((m + 1 : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ),
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N)) t.property.1,
              CWComplexes.mul_le_one_of_nonneg
                (div_le_one_of_le₀ (Nat.cast_le.mpr hm) (Nat.cast_nonneg N))
                t.property.1 t.property.2⟩
            continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
            source' := Subtype.ext (by simp)
            target' := Subtype.ext (by simp [pt]) }
        let φ₂ : Path (0 : I) (pt m hm') :=
          { toFun := fun t ↦ ⟨((m : ℝ) / (N : ℝ)) * (t : ℝ),
              mul_nonneg (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg N)) t.property.1,
              CWComplexes.mul_le_one_of_nonneg
                (div_le_one_of_le₀ (Nat.cast_le.mpr hm') (Nat.cast_nonneg N))
                t.property.1 t.property.2⟩
            continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
            source' := Subtype.ext (by simp)
            target' := Subtype.ext (by simp [pt]) }
        let φ₃ : Path (pt m hm') (pt (m + 1) hm) :=
          { toFun := fun t ↦ ⟨((m : ℝ) + (t : ℝ)) / (N : ℝ),
              div_nonneg (add_nonneg (Nat.cast_nonneg m) t.property.1) (Nat.cast_nonneg N),
              div_le_one_of_le₀ (by
                have : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
                linarith [t.property.2]) (Nat.cast_nonneg N)⟩
            continuous_toFun :=
              ((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _
            source' := Subtype.ext (by simp [pt])
            target' := Subtype.ext (by simp [pt, Nat.cast_add]) }
        have : ContractibleSpace I :=
          (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩
        have : SimplyConnectedSpace I := SimplyConnectedSpace.ofContractible I
        have hX := (SimplyConnectedSpace.paths_homotopic φ₁ (φ₂.trans φ₃)).map δ.toContinuousMap
        have heq1 : φ₁.map δ.continuous = (pref (m + 1) hm).cast δ.source rfl := rfl
        have heq2 : (φ₂.trans φ₃).map δ.continuous =
            ((pref m hm').trans seg).cast δ.source rfl := by
          ext t
          simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.cast_coe]
          split_ifs <;> rfl
        have hcast_eq : ∀ {a b : X} (ha : b = a) (p q : Path a (δ (pt (m + 1) hm))),
            (p.cast ha rfl).Homotopic (q.cast ha rfl) → p.Homotopic q := by
          rintro a _ rfl p q h; exact h
        exact Quotient.sound (hcast_eq δ.source _ _ (heq1 ▸ heq2 ▸ hX))
      rw [hreparam, ih hm']
      obtain ⟨b, hb⟩ := hr (pt m hm') trivial
      have hseg_ball : ∀ t : I,
          (⟨((m : ℝ) + (t : ℝ)) / (N : ℝ),
            div_nonneg (add_nonneg (Nat.cast_nonneg m) t.property.1) (Nat.cast_nonneg N),
            div_le_one_of_le₀ (by
              have : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
              linarith [t.property.2]) (Nat.cast_nonneg N)⟩ : I) ∈ Metric.ball (pt m hm') r := by
        intro t
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hsub : ((m : ℝ) + (t : ℝ)) / (N : ℝ) - (m : ℝ) / (N : ℝ) = (t : ℝ) / (N : ℝ) := by
          ring
        change |((m : ℝ) + (t : ℝ)) / (N : ℝ) - (m : ℝ) / (N : ℝ)| < r
        rw [hsub, abs_of_nonneg (div_nonneg t.property.1 (Nat.cast_nonneg N))]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right t.property.2 (Nat.cast_nonneg N)) hstep
      cases b with
      | true =>
        have hsegU : ∀ t : I, seg t ∈ U := fun t ↦ hb (hseg_ball t)
        have hstartU : δ (pt m hm') ∈ U := by simpa [seg.source] using hsegU 0
        have hendU : δ (pt (m + 1) hm) ∈ U := by simpa [seg.target] using hsegU 1
        refine Quotient.sound (path_homotopic_of_subset_simplyConnected (W := U) _ _ ?_
          (hα_in_U _ hendU))
        intro t; simp only [Path.trans_apply]; split_ifs
        · exact hα_in_U _ hstartU _
        · exact hsegU _
      | false =>
        have hsegV : ∀ t : I, seg t ∈ V := fun t ↦ hb (hseg_ball t)
        have hstartV : δ (pt m hm') ∈ V := by simpa [seg.source] using hsegV 0
        have hendV : δ (pt (m + 1) hm) ∈ V := by simpa [seg.target] using hsegV 1
        refine Quotient.sound (path_homotopic_of_subset_simplyConnected (W := V) _ _ ?_
          (hα_in_V _ hendV))
        intro t; simp only [Path.trans_apply]; split_ifs
        · exact hα_in_V _ hstartV _
        · exact hsegV _
  have hNend := hind N le_rfl
  have hδ1 : δ (pt N le_rfl) = x₀ :=
    (congrArg δ (Subtype.ext (div_self (Nat.cast_ne_zero.mpr hNpos.ne')))).trans δ.target
  have hprefN : ∀ t : I, pref N le_rfl t = δ t := fun t ↦
    congrArg δ (Subtype.ext (by
      change ((N : ℝ) / (N : ℝ)) * (t : ℝ) = (t : ℝ)
      rw [div_self (Nat.cast_ne_zero.mpr hNpos.ne'), one_mul]))
  have hfin : ∀ {z : X} (hz : z = x₀) (p : Path x₀ z),
      (∀ t, p t = δ t) → (⟦p⟧ : Path.Homotopic.Quotient x₀ z) = ⟦α z⟧ →
      δ.Homotopic (Path.refl x₀) := by
    rintro z rfl p hp hq
    rw [hα0, show p = δ from Path.ext (funext hp)] at hq
    exact Quotient.exact hq
  exact hfin hδ1 (pref N le_rfl) hprefN hNend

/-- Special Seifert–van Kampen theorem: if `X` is covered by two open simply connected subsets `U`
and `V` whose intersection `U ∩ V` is path-connected, then `X` is simply connected. -/
theorem simplyConnected_of_open_simplyConnected_cover {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V) (hUV : U ∪ V = Set.univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] : SimplyConnectedSpace X := by
  obtain ⟨⟨x₀, hx₀U, hx₀V⟩⟩ := (inferInstance : PathConnectedSpace (U ∩ V : Set X)).nonempty
  have hpcX : PathConnectedSpace X := by
    refine ⟨⟨x₀⟩, fun a b ↦ ?_⟩
    have hjoin : ∀ x : X, Joined x₀ x := fun x ↦ by
      rcases (hUV ▸ trivial : x ∈ U ∪ V) with hxU | hxV
      · obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨x₀, hx₀U⟩ : U) ⟨x, hxU⟩
        exact ⟨γ.map continuous_subtype_val⟩
      · obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨x₀, hx₀V⟩ : V) ⟨x, hxV⟩
        exact ⟨γ.map continuous_subtype_val⟩
    exact (hjoin a).symm.trans (hjoin b)
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpcX, fun y γ ↦ ?_⟩
  let φ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := X) (x₀ := y) (x₁ := x₀)
  have hsub0 : Subsingleton (FundamentalGroup X x₀) := ⟨fun a b ↦ by
    rcases a with ⟨p⟩; rcases b with ⟨q⟩
    congr 1
    refine Quotient.inductionOn₂ p q fun δ₁ δ₂ ↦
      (Quotient.sound
        (loop_nullhomotopic_of_open_simplyConnected_cover hUo hVo hUV hx₀U hx₀V δ₁)).trans
        (Quotient.sound
          (loop_nullhomotopic_of_open_simplyConnected_cover hUo hVo hUV hx₀U hx₀V δ₂)).symm⟩
  have hsubY : Subsingleton (FundamentalGroup X y) := @Equiv.subsingleton _ _ φ.toEquiv hsub0
  have h1 : (End.of ⟦γ⟧ : FundamentalGroup X y) = End.of ⟦Path.refl y⟧ :=
    @Subsingleton.elim _ hsubY _ _
  exact Quotient.exact (congrArg End.asHom h1)

/-- Every Euclidean sphere `EuclSphere (k + 2)` of dimension `≥ 2` is simply connected. -/
theorem euclSphere_simplyConnected (k : ℕ) : SimplyConnectedSpace (EuclSphere (k + 2)) := by
  have : ContractibleSpace (euclSphereLower (k + 1) : Set (EuclSphere (k + 2))) :=
    euclSphereLower_contractible (k + 1)
  have : ContractibleSpace (euclSphereUpper (k + 1) : Set (EuclSphere (k + 2))) :=
    euclSphereUpper_contractible (k + 1)
  have : SimplyConnectedSpace (euclSphereLower (k + 1) : Set (EuclSphere (k + 2))) :=
    SimplyConnectedSpace.ofContractible _
  have : SimplyConnectedSpace (euclSphereUpper (k + 1) : Set (EuclSphere (k + 2))) :=
    SimplyConnectedSpace.ofContractible _
  have : PathConnectedSpace (EuclSphere (k + 1)) := euclSphere_pathConnected k
  have : PathConnectedSpace
      ((euclSphereLower (k + 1) ∩ euclSphereUpper (k + 1) : Set (EuclSphere (k + 2))) : Type) :=
    pathConnectedSpace_of_homotopyEquiv (euclSphereInterHomotopyEquiv (k + 1))
  exact simplyConnected_of_open_simplyConnected_cover (isOpen_euclSphereLower (k + 1))
    (isOpen_euclSphereUpper (k + 1)) (euclSphereLower_union_upper (k + 1))

end SphereCWAndHomotopy

section ProjectiveCW

/-- Upper `k`-hemisphere inclusion `closedBall 0 1 ⊆ ℝ^k → EuclSphere n` for `k ≤ n`. -/
def projHemiAux (n k : ℕ) (_hk : k ≤ n) (w : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  let r : ℝ := min 1 ‖w‖
  let u : EuclideanSpace ℝ (Fin k) := if ‖w‖ ≤ 1 then w else ‖w‖⁻¹ • w
  WithLp.toLp 2 fun j : Fin (n + 1) ↦
    if hj : j.val < k then u ⟨j.val, hj⟩
    else if j.val = k then Real.sqrt (1 - r ^ 2)
    else 0

/-- `projHemiAux` lands in the unit sphere `EuclSphere n`. -/
lemma projHemiAux_mem (n k : ℕ) (hk : k ≤ n) (w : EuclideanSpace ℝ (Fin k)) :
    projHemiAux n k hk w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [euclSphere_mem_iff]
  set r : ℝ := min 1 ‖w‖
  set u : EuclideanSpace ℝ (Fin k) := if ‖w‖ ≤ 1 then w else ‖w‖⁻¹ • w
  have hr0 : 0 ≤ r := le_min zero_le_one (norm_nonneg w)
  have hr1 : r ≤ 1 := min_le_left _ _
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hnorm_u : ‖u‖ = r := by
    by_cases hw : ‖w‖ ≤ 1
    · simp [u, hw, r]
    · have hw1 : 1 < ‖w‖ := lt_of_not_ge hw
      have hw0 : ‖w‖ ≠ 0 := by linarith
      simp only [u, hw, ↓reduceIte, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0, r,
        min_eq_left hw1.le]
  let kFin : Fin (n + 1) := ⟨k, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kFin)]
  have hkterm : (projHemiAux n k hk w kFin) ^ 2 = 1 - r ^ 2 := by
    simp only [projHemiAux, kFin, lt_irrefl, ↓reduceDIte, ↓reduceIte]
    exact Real.sq_sqrt h1r
  have hrest : ∑ j ∈ Finset.univ.erase kFin, (projHemiAux n k hk w j) ^ 2 = r ^ 2 := by
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin k ↦ ℝ) u
    simp only [Real.norm_eq_abs, sq_abs, hnorm_u] at hsq
    rw [hsq]
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ j.val < k
    have hsub : S ⊆ Finset.univ.erase kFin := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, kFin]
      omega
    have hzero : ∀ j ∈ Finset.univ.erase kFin, j ∉ S → (projHemiAux n k hk w j) ^ 2 = 0 := by
      intro j hj hjS
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, kFin] at hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjS
      have h1 : ¬(j.val < k) := by omega
      have h2 : j.val ≠ k := hj
      simp [projHemiAux, h1, h2]
    rw [← Finset.sum_subset hsub hzero]
    refine (Finset.sum_bij (fun (j : Fin k) _ ↦ (⟨j.val, by omega⟩ : Fin (n + 1)))
      ?_ ?_ ?_ ?_).symm
    · intro j _; simp [S]
    · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h)
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩
    · intro j _; simp [projHemiAux, u]
  rw [hkterm, hrest]; ring

/-- The `k`-th upper hemisphere map `(Fin k → ℝ) → EuclSphere n` for `k ≤ n`. -/
def projHemi (n k : ℕ) (hk : k ≤ n) (v : Fin k → ℝ) : EuclSphere n :=
  ⟨projHemiAux n k hk (boxToBallHomeomorph k v), projHemiAux_mem n k hk _⟩

/-- `projHemi` is continuous on the closed unit ball. -/
lemma continuousOn_projHemi (n k : ℕ) (hk : k ≤ n) :
    ContinuousOn (projHemi n k hk) (Metric.closedBall 0 1) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin k) ↦
      WithLp.toLp 2 fun j : Fin (n + 1) ↦
        if hj : j.val < k then w ⟨j.val, hj⟩
        else if j.val = k then Real.sqrt (1 - ‖w‖ ^ 2)
        else 0) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceDIte]
      exact PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) ⟨j.val, hj⟩
    · by_cases hjk : j.val = k
      · simp only [hjk, lt_irrefl, ↓reduceDIte, ↓reduceIte]; fun_prop
      · simp only [hj, ↓reduceDIte, hjk, ↓reduceIte]; exact continuous_const
  have hval : ContinuousOn (fun v : Fin k → ℝ ↦ (projHemi n k hk v).val)
      (Metric.closedBall 0 1) := by
    refine (hcont.comp (boxToBallHomeomorph k).continuous).continuousOn.congr fun v hv ↦ ?_
    have hv1 : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    simp [projHemi, projHemiAux, hv1]
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hval).subtype_mk _)

/-- For any nonzero vector `x : EuclSphere n`, there is a largest coordinate index `k ≤ n` with
`x.val k ≠ 0`. -/
lemma exists_max_nonzero_coord {n : ℕ} (x : EuclSphere n) :
    ∃ k : Fin (n + 1), x.val k ≠ 0 ∧ ∀ j : Fin (n + 1), k.val < j.val → x.val j = 0 := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ x.val i ≠ 0
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : Fin (n + 1), x.val i = 0 := fun i ↦ by
      by_contra hne
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hemp] at hi
      exact Finset.notMem_empty i hi
    have hsum := euclSphere_norm_sq x
    simp [hall] at hsum
  let k := S.max' hSne
  refine ⟨k, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, fun j hj ↦ ?_⟩
  by_contra hne
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
  have hle : j ≤ k := Finset.le_max' S j hjS
  exact not_lt_of_ge hle hj

/-- Sign-invariant quadratic matrix coordinates `x_i * x_j` for an antipodal quotient
`q : EuclSphere n → X`. -/
def antipodalQuotientProj {n : ℕ} {X : Type} (q : EuclSphere n → X) (hq_surj : Surjective q)
    (p : X) (i j : Fin (n + 1)) : ℝ :=
  (hq_surj p).choose.val i * (hq_surj p).choose.val j

/-- Evaluation of `antipodalQuotientProj` on `q x`. -/
lemma antipodalQuotientProj_apply {n : ℕ} {X : Type} (q : EuclSphere n → X) (hq_surj : Surjective q)
    (hq_eq : ∀ x y : EuclSphere n, q x = q y ↔ x = y ∨ x.val = -y.val)
    (x : EuclSphere n) (i j : Fin (n + 1)) :
    antipodalQuotientProj q hq_surj (q x) i j = x.val i * x.val j := by
  have hEq := (hq_eq (hq_surj (q x)).choose x).mp (hq_surj (q x)).choose_spec
  rcases hEq with h | h <;> simp [antipodalQuotientProj, h]

/-- Open `k`-cell target in an antipodal quotient `X` of `EuclSphere n`. -/
def antipodalQuotientTarget {n : ℕ} {X : Type} (q : EuclSphere n → X) (hq_surj : Surjective q)
    (k : ℕ) (hk : k ≤ n) : Set X :=
  { p : X | 0 < antipodalQuotientProj q hq_surj p ⟨k, by omega⟩ ⟨k, by omega⟩ ∧
    ∀ j : Fin (n + 1), k < j.val → antipodalQuotientProj q hq_surj p j j = 0 }

/-- Characteristic `PartialEquiv` for the `k`-cell of an antipodal quotient
`q : EuclSphere n → X`. -/
def antipodalQuotientCellMap {n : ℕ} {X : Type} (q : EuclSphere n → X) (hq_surj : Surjective q)
    (hq_eq : ∀ x y : EuclSphere n, q x = q y ↔ x = y ∨ x.val = -y.val)
    (k : ℕ) (hk : k ≤ n) : PartialEquiv (Fin k → ℝ) X where
  toFun v := q (projHemi n k hk v)
  invFun p :=
    (boxToBallHomeomorph k).symm (WithLp.toLp 2 fun i : Fin k ↦
      antipodalQuotientProj q hq_surj p ⟨i.val, by omega⟩ ⟨k, by omega⟩ /
        Real.sqrt (antipodalQuotientProj q hq_surj p ⟨k, by omega⟩ ⟨k, by omega⟩))
  source := Metric.ball 0 1
  target := antipodalQuotientTarget q hq_surj k hk
  map_source' v hv := by
    have hM_q := antipodalQuotientProj_apply q hq_surj hq_eq
    have hv1 : ‖boxToBallHomeomorph k v‖ < 1 := by
      rw [boxToBallHomeomorph_norm]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    have h1 : 0 < 1 - ‖boxToBallHomeomorph k v‖ ^ 2 := by
      nlinarith [norm_nonneg (boxToBallHomeomorph k v)]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [hM_q]
      simp only [projHemi, projHemiAux, lt_irrefl, ↓reduceDIte, ↓reduceIte, min_eq_right hv1.le]
      rw [← sq, Real.sq_sqrt h1.le]
      exact h1
    · rw [hM_q]
      have hlt : ¬(j.val < k) := by omega
      have hne : j.val ≠ k := by omega
      simp [projHemi, projHemiAux, hlt, hne]
  map_target' p := by
    rintro ⟨hp_pos, hp_zero⟩
    have hM_q := antipodalQuotientProj_apply q hq_surj hq_eq
    obtain ⟨x, rfl⟩ := hq_surj p
    rw [hM_q] at hp_pos
    have hxk_ne : x.val ⟨k, by omega⟩ ≠ 0 := by intro h0; simp [h0] at hp_pos
    have hxk_sq_pos : 0 < (x.val ⟨k, by omega⟩) ^ 2 := by positivity
    rw [Metric.mem_ball, dist_zero_right]
    simp only [boxToBallHomeomorph_symm_norm]
    have hsq : ‖WithLp.toLp 2 (fun i : Fin k ↦
        antipodalQuotientProj q hq_surj (q x) ⟨i.val, by omega⟩ ⟨k, by omega⟩ /
          Real.sqrt (antipodalQuotientProj q hq_surj (q x)
            ⟨k, by omega⟩ ⟨k, by omega⟩))‖ ^ 2 < 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, hM_q, div_pow, ← sq, Real.sq_sqrt hxk_sq_pos.le]
      have hterm : ∀ i : Fin k,
          (x.val ⟨i.val, by omega⟩ * x.val ⟨k, by omega⟩) ^ 2 /
            (x.val ⟨k, by omega⟩) ^ 2 = (x.val ⟨i.val, by omega⟩) ^ 2 := fun i ↦ by
        rw [mul_pow, mul_div_cancel_right₀ _ hxk_sq_pos.ne']
      simp_rw [hterm]
      have hsum := euclSphere_norm_sq x
      let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ j.val < k
      have hSsum : ∑ i : Fin k, (x.val ⟨i.val, by omega⟩) ^ 2 = ∑ j ∈ S, (x.val j) ^ 2 :=
        Finset.sum_bij (fun (i : Fin k) _ ↦ (⟨i.val, by omega⟩ : Fin (n + 1)))
          (fun i _ ↦ by simp [S])
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h))
          (fun j hj ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hSsum]
      have hkNotS : (⟨k, by omega⟩ : Fin (n + 1)) ∉ S := by simp [S]
      have hle : ∑ j ∈ insert (⟨k, by omega⟩ : Fin (n + 1)) S, (x.val j) ^ 2 ≤
          ∑ j : Fin (n + 1), (x.val j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      rw [Finset.sum_insert hkNotS, hsum] at hle
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin k ↦
      antipodalQuotientProj q hq_surj (q x) ⟨i.val, by omega⟩ ⟨k, by omega⟩ /
        Real.sqrt (antipodalQuotientProj q hq_surj (q x) ⟨k, by omega⟩ ⟨k, by omega⟩)))]
  left_inv' v hv := by
    have hM_q := antipodalQuotientProj_apply q hq_surj hq_eq
    have hv1 : ‖boxToBallHomeomorph k v‖ < 1 := by
      rw [boxToBallHomeomorph_norm]
      simpa [Metric.mem_ball, dist_zero_right] using hv
    set w := boxToBallHomeomorph k v
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hspos : 0 < Real.sqrt (1 - ‖w‖ ^ 2) := Real.sqrt_pos.mpr h1w
    change (boxToBallHomeomorph k).symm _ = v
    rw [Homeomorph.symm_apply_eq]
    ext i
    change antipodalQuotientProj q hq_surj (q (projHemi n k hk v)) ⟨i.val, by omega⟩ ⟨k, by omega⟩ /
      Real.sqrt
        (antipodalQuotientProj q hq_surj (q (projHemi n k hk v)) ⟨k, by omega⟩ ⟨k, by omega⟩) = w i
    rw [hM_q, hM_q]
    simp only [projHemi, projHemiAux, Fin.is_lt, lt_irrefl, ↓reduceDIte, ↓reduceIte,
      min_eq_right hv1.le, hv1.le, w]
    rw [← sq, Real.sq_sqrt h1w.le, mul_div_cancel_right₀ _ hspos.ne']
  right_inv' p := by
    rintro ⟨hp_pos, hp_zero⟩
    have hM_q := antipodalQuotientProj_apply q hq_surj hq_eq
    obtain ⟨x₀, rfl⟩ := hq_surj p
    rw [hM_q] at hp_pos
    have hxk_ne : x₀.val ⟨k, by omega⟩ ≠ 0 := by intro h0; simp [h0] at hp_pos
    let x : EuclSphere n := if 0 < x₀.val ⟨k, by omega⟩ then x₀
      else ⟨-x₀.val, by simp [mem_sphere_zero_iff_norm.mp x₀.property]⟩
    have hqx : q x = q x₀ := by
      rw [hq_eq]
      by_cases hpos : 0 < x₀.val ⟨k, by omega⟩
      · left; simp [x, hpos]
      · right; simp [x, hpos]
    rw [← hqx]
    have hxk_pos : 0 < x.val ⟨k, by omega⟩ := by
      by_cases hpos : 0 < x₀.val ⟨k, by omega⟩
      · simp [x, hpos]
      · have hlt : x₀.val ⟨k, by omega⟩ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hxk_ne
        change 0 < (if 0 < x₀.val ⟨k, by omega⟩ then x₀
          else ⟨-x₀.val, by simp [mem_sphere_zero_iff_norm.mp x₀.property]⟩).val ⟨k, by omega⟩
        simp [hpos]; linarith
    have hgt_zero : ∀ j : Fin (n + 1), k < j.val → x.val j = 0 := fun j hj ↦ by
      have hz := hp_zero j hj
      rw [← hqx, hM_q] at hz
      exact mul_self_eq_zero.mp hz
    let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i : Fin k ↦ x.val ⟨i.val, by omega⟩
    have hw_eq : boxToBallHomeomorph k ((boxToBallHomeomorph k).symm (WithLp.toLp 2 fun i : Fin k ↦
        antipodalQuotientProj q hq_surj (q x) ⟨i.val, by omega⟩ ⟨k, by omega⟩ /
          Real.sqrt (antipodalQuotientProj q hq_surj (q x) ⟨k, by omega⟩ ⟨k, by omega⟩))) = w := by
      rw [Homeomorph.apply_symm_apply]
      ext i
      change antipodalQuotientProj q hq_surj (q x) ⟨i.val, by omega⟩ ⟨k, by omega⟩ /
        Real.sqrt (antipodalQuotientProj q hq_surj (q x) ⟨k, by omega⟩ ⟨k, by omega⟩) =
        x.val ⟨i.val, by omega⟩
      rw [hM_q, hM_q, ← sq, Real.sqrt_sq hxk_pos.le, mul_div_cancel_right₀ _ hxk_pos.ne']
    have hw_sq : ‖w‖ ^ 2 = 1 - (x.val ⟨k, by omega⟩) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [w, Real.norm_eq_abs, sq_abs]
      have hsum := euclSphere_norm_sq x
      let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ j.val < k
      have hSsum : ∑ i : Fin k, (x.val ⟨i.val, by omega⟩) ^ 2 = ∑ j ∈ S, (x.val j) ^ 2 :=
        Finset.sum_bij (fun (i : Fin k) _ ↦ (⟨i.val, by omega⟩ : Fin (n + 1)))
          (fun i _ ↦ by simp [S])
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h))
          (fun j hj ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hSsum]
      have hzero : ∀ j ∈ Finset.univ, j ∉ insert (⟨k, by omega⟩ : Fin (n + 1)) S →
          (x.val j) ^ 2 = 0 := by
        intro j _ hj
        simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt, Fin.ext_iff] at hj
        rw [hgt_zero j (by omega)]; ring
      have heq := Finset.sum_subset (Finset.subset_univ _) hzero
      rw [Finset.sum_insert (by simp [S]), hsum] at heq
      linarith
    have hw1 : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
    congr 1; apply Subtype.ext; ext j
    simp only [projHemi, hw_eq, projHemiAux, min_eq_right hw1, hw1, ↓reduceIte]
    by_cases hj : j.val < k
    · simp [hj, w]
    · by_cases hjk : j.val = k
      · rw [show j = ⟨k, by omega⟩ from Fin.ext hjk]
        simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
        rw [show 1 - ‖w‖ ^ 2 = (x.val ⟨k, by omega⟩) ^ 2 by linarith, Real.sqrt_sq hxk_pos.le]
      · simp only [hj, hjk, ↓reduceDIte, ↓reduceIte]
        exact (hgt_zero j (by omega)).symm

/-- Explicit CW-complex structure on any Hausdorff antipodal quotient `q : EuclSphere n → X`
(with one `k`-cell for each `k = 0, …, n`). -/
@[instance_reducible]
def cwComplexOfAntipodalQuotient {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (q : EuclSphere n → X) (hq_cont : Continuous q) (hq_surj : Surjective q)
    (hq_eq : ∀ x y : EuclSphere n, q x = q y ↔ x = y ∨ x.val = -y.val) :
    Topology.CWComplex (Set.univ : Set X) := by
  classical
  have hquot : IsQuotientMap q := (hq_cont.isClosedMap).isQuotientMap hq_cont hq_surj
  have hM_q := antipodalQuotientProj_apply q hq_surj hq_eq
  have hM_cont : ∀ i j : Fin (n + 1),
      Continuous (fun p : X ↦ antipodalQuotientProj q hq_surj p i j) := fun i j ↦ by
    rw [hquot.continuous_iff]
    have hfun : (fun p : X ↦ antipodalQuotientProj q hq_surj p i j) ∘ q =
        fun x : EuclSphere n ↦ x.val i * x.val j := funext fun x ↦ hM_q x i j
    rw [hfun]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i).comp continuous_subtype_val).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).comp continuous_subtype_val)
  let Cell (k : ℕ) : Type := PLift (k ≤ n)
  let mapCell (k : ℕ) (c : Cell k) : PartialEquiv (Fin k → ℝ) X :=
    antipodalQuotientCellMap q hq_surj hq_eq k c.down
  have hmem_open : ∀ p : X, ∃ (k : ℕ) (hk : k ≤ n),
      p ∈ antipodalQuotientTarget q hq_surj k hk := by
    intro p
    obtain ⟨x, rfl⟩ := hq_surj p
    obtain ⟨k, hkx, hkmax⟩ := exists_max_nonzero_coord x
    refine ⟨k.val, Nat.le_of_lt_succ k.isLt, ?_, fun j hj ↦ ?_⟩
    · rw [hM_q, show (⟨k.val, by omega⟩ : Fin (n + 1)) = k from Fin.ext rfl]
      exact mul_self_pos.mpr hkx
    · rw [hM_q, hkmax j hj, mul_zero]
  exact Topology.CWComplex.mk
    (cell := Cell)
    (map := mapCell)
    (source_eq := fun _ _ ↦ rfl)
    (continuousOn := fun k c ↦ hq_cont.comp_continuousOn (continuousOn_projHemi n k c.down))
    (continuousOn_symm := fun k c ↦ by
      refine (boxToBallHomeomorph k).symm.continuous.comp_continuousOn ?_
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
      refine continuousOn_pi.mpr fun i ↦ ?_
      refine (hM_cont _ _).continuousOn.div ((hM_cont _ _).sqrt.continuousOn) fun p hp ↦ ?_
      exact Real.sqrt_ne_zero'.mpr hp.1)
    (pairwiseDisjoint' := by
      rintro ⟨k₁, c₁⟩ _ ⟨k₂, c₂⟩ _ hne
      have hk1 : k₁ ≤ n := c₁.down
      have hk2 : k₂ ≤ n := c₂.down
      have hk_ne : k₁ ≠ k₂ := fun h ↦ by subst h; cases c₁; cases c₂; exact hne rfl
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro p ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hp₂⟩
      have h1 : mapCell k₁ c₁ v₁ ∈ antipodalQuotientTarget q hq_surj k₁ c₁.down :=
        (mapCell k₁ c₁).map_source hv₁
      have h2 : mapCell k₁ c₁ v₁ ∈ antipodalQuotientTarget q hq_surj k₂ c₂.down :=
        hp₂ ▸ (mapCell k₂ c₂).map_source hv₂
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · exact h2.1.ne' (h1.2 ⟨k₂, by omega⟩ hlt)
      · exact h1.1.ne' (h2.2 ⟨k₁, by omega⟩ hgt))
    (mapsTo' := fun k c ↦ by
      refine ⟨fun m ↦ if hm : m ≤ n then {PLift.up hm} else ∅, fun v hv ↦ ?_⟩
      have hv1 : ‖boxToBallHomeomorph k v‖ = 1 := by
        rw [boxToBallHomeomorph_norm]
        simpa [Metric.mem_sphere, dist_zero_right] using hv
      set x := projHemi n k c.down v
      obtain ⟨m, hmx, hmmax⟩ := exists_max_nonzero_coord x
      have hmk : m.val < k := by
        by_contra hge
        push Not at hge
        by_cases hmeq : m.val = k
        · apply hmx; simp [x, projHemi, projHemiAux, hmeq, hv1]
        · apply hmx
          have h1 : ¬(m.val < k) := by omega
          simp [x, projHemi, projHemiAux, h1, hmeq]
      have hmn : m.val ≤ n := Nat.le_of_lt_succ m.isLt
      have hpt : q x ∈ antipodalQuotientTarget q hq_surj m.val hmn := by
        refine ⟨?_, fun j hj ↦ ?_⟩
        · rw [hM_q, show (⟨m.val, by omega⟩ : Fin (n + 1)) = m from Fin.ext rfl]
          exact mul_self_pos.mpr hmx
        · rw [hM_q, hmmax j hj, mul_zero]
      refine Set.mem_iUnion₂.mpr ⟨m.val, hmk,
        Set.mem_iUnion₂.mpr ⟨PLift.up hmn, by simp [hmn], ?_⟩⟩
      exact ⟨(mapCell m.val (PLift.up hmn)).symm (q x),
        Metric.ball_subset_closedBall ((mapCell m.val (PLift.up hmn)).map_target hpt),
        (mapCell m.val (PLift.up hmn)).right_inv hpt⟩)
    (closed' := fun A _ hA ↦ by
      have hcov : A = ⋃ m : Fin (n + 1),
          (A ∩ mapCell m.val (PLift.up (Nat.le_of_lt_succ m.isLt)) '' Metric.closedBall 0 1) := by
        ext p
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro hpA
          obtain ⟨k, hk, hpt⟩ := hmem_open p
          exact ⟨⟨k, by omega⟩, hpA,
            (mapCell k (PLift.up hk)).symm p,
            Metric.ball_subset_closedBall ((mapCell k (PLift.up hk)).map_target hpt),
            (mapCell k (PLift.up hk)).right_inv hpt⟩
        · rintro ⟨_, hpA, _⟩; exact hpA
      rw [hcov]
      exact isClosed_iUnion_of_finite fun m ↦ hA m.val (PLift.up (Nat.le_of_lt_succ m.isLt)))
    (union' := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨k, hk, hpt⟩ := hmem_open p
      exact ⟨k, PLift.up hk, (mapCell k (PLift.up hk)).symm p,
        Metric.ball_subset_closedBall ((mapCell k (PLift.up hk)).map_target hpt),
        (mapCell k (PLift.up hk)).right_inv hpt⟩)

/-- Any Hausdorff antipodal quotient `EuclSphere n → X` is a CW-complex. -/
theorem cwComplexSpace_of_antipodalQuotient {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (q : EuclSphere n → X) (hq_cont : Continuous q) (hq_surj : Surjective q)
    (hq_eq : ∀ x y : EuclSphere n, q x = q y ↔ x = y ∨ x.val = -y.val) :
    CWComplexSpace X :=
  ⟨inferInstance, ⟨cwComplexOfAntipodalQuotient q hq_cont hq_surj hq_eq⟩⟩

/-- Any Hausdorff antipodal quotient `EuclSphere n → X` with `n ≥ 2` has covering dimension
strictly greater than `1`. -/
theorem not_coveringDimLe_one_of_antipodalQuotient {n : ℕ} (hn : 2 ≤ n) {X : Type}
    [TopologicalSpace X] [T2Space X] (q : EuclSphere n → X) (hq_cont : Continuous q)
    (hq_surj : Surjective q)
    (hq_eq : ∀ x y : EuclSphere n, q x = q y ↔ x = y ∨ x.val = -y.val) :
    ¬CoveringDimLe X 1 := by
  intro hdim
  let cw := cwComplexOfAntipodalQuotient q hq_cont hq_surj hq_eq
  have hemp : IsEmpty (cw.cell 2) :=
    @CWComplexes.cw_coveringDimLe_isEmpty_cell_gt _ _ _ cw 1 hdim 2 (by omega)
  exact hemp.false (PLift.up hn)

end ProjectiveCW

end TopologyByExample.CWManifolds

/-! ### Part 4: Homology of `ℝP²` and `ℝP³` via Mayer–Vietoris -/

namespace TopologyByExample.CWManifolds

section CircleSquaring

/-- Naturality of `singularHomologySuccEquivConcrete` on a concrete cycle `a`. -/
theorem singularHomologySuccEquivConcrete_map (R : Type) [CommRing R]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (m : ℕ)
    (a : CWComplexes.concreteZSucc R X m) :
    CWComplexes.singularHomologySuccEquivConcrete R Y m
        (singularHomologyMap R f (m + 1)
          ((CWComplexes.singularHomologySuccEquivConcrete R X m).symm
            (Submodule.Quotient.mk a))) =
      Submodule.Quotient.mk ⟨concreteMapChain R f (m + 1) a.val, by
        rw [LinearMap.mem_ker]
        have hcomp := LinearMap.congr_fun (concreteBoundary_comp_mapChain R f m) a.val
        simp only [LinearMap.comp_apply] at hcomp
        rw [hcomp, LinearMap.mem_ker.mp a.property, map_zero]⟩ := by
  let K := concreteSingularChainComplex R X
  let L := concreteSingularChainComplex R Y
  let ι : K ⟶ L := concreteSingularChainMap R f
  have hnat_conc :
      (singularHomologyIsoConcrete R X (m + 1)).inv ≫
          singularHomologyMap R f (m + 1) ≫ (singularHomologyIsoConcrete R Y (m + 1)).hom =
        HomologicalComplex.homologyMap ι (m + 1) := by
    have hnat := singularChainComplexIsoConcrete_naturality R f
    have hhom := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ (m + 1)) hnat
    simp only [HomologicalComplex.homologyMap_comp] at hhom
    change (HomologicalComplex.homologyMapIso (singularChainComplexIsoConcrete R X) (m + 1)).inv ≫
        HomologicalComplex.homologyMap
          (((singularChainComplexFunctor (ModuleCat.{u} R)).obj
            (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)) (m + 1) ≫
        (HomologicalComplex.homologyMapIso (singularChainComplexIsoConcrete R Y) (m + 1)).hom = _
    rw [HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_inv, hhom,
      ← Category.assoc, ← HomologicalComplex.homologyMap_comp]
    simp
    rfl
  let sMap : K.sc' (m + 2) (m + 1) m ⟶ L.sc' (m + 2) (m + 1) m :=
    (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) _ (m + 2) (m + 1) m).map ι
  have hnat_sc :
      (ShortComplex.homologyMapIso (K.isoSc' (m + 2) (m + 1) m (by simp) (by simp))).inv ≫
          HomologicalComplex.homologyMap ι (m + 1) ≫
          (ShortComplex.homologyMapIso (L.isoSc' (m + 2) (m + 1) m (by simp) (by simp))).hom =
        ShortComplex.homologyMap sMap := by
    rw [ShortComplex.homologyMapIso_inv, ShortComplex.homologyMapIso_hom]
    change ShortComplex.homologyMap (K.isoSc' (m + 2) (m + 1) m (by simp) (by simp)).inv ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ (m + 1)).map ι) ≫
        ShortComplex.homologyMap (L.isoSc' (m + 2) (m + 1) m (by simp) (by simp)).hom =
      ShortComplex.homologyMap sMap
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    ext <;> simp [sMap, HomologicalComplex.isoSc']
  let eKX : LinearMap.ker ((K.sc' (m + 2) (m + 1) m).g.hom) ≃ₗ[R]
      CWComplexes.concreteZSucc R X m :=
    LinearEquiv.ofEq _ _ (by
      change LinearMap.ker ((K.d (m + 1) m).hom) = CWComplexes.concreteZSucc R X m
      rw [concreteSingularChainComplex_d_succ]; rfl)
  let eKY : LinearMap.ker ((L.sc' (m + 2) (m + 1) m).g.hom) ≃ₗ[R]
      CWComplexes.concreteZSucc R Y m :=
    LinearEquiv.ofEq _ _ (by
      change LinearMap.ker ((L.d (m + 1) m).hom) = CWComplexes.concreteZSucc R Y m
      rw [concreteSingularChainComplex_d_succ]; rfl)
  let eS := (K.sc' (m + 2) (m + 1) m).moduleCatHomologyIso
  let eT := (L.sc' (m + 2) (m + 1) m).moduleCatHomologyIso
  let fMod := eS.inv ≫ ShortComplex.homologyMap sMap ≫ eT.hom
  have hcomm1 : (K.sc' (m + 2) (m + 1) m).moduleCatLeftHomologyData.π ≫ fMod =
      (K.sc' (m + 2) (m + 1) m).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap sMap ≫
        (L.sc' (m + 2) (m + 1) m).moduleCatCyclesIso.hom ≫
          (L.sc' (m + 2) (m + 1) m).moduleCatLeftHomologyData.π := by
    dsimp only [fMod, eS, eT]
    rw [← ShortComplex.moduleCatCyclesIso_inv_π_assoc]
    simp only [ShortComplex.homologyπ_naturality_assoc, ShortComplex.π_moduleCatCyclesIso_hom]
  have hstep : fMod (Submodule.Quotient.mk (eKX.symm a)) =
      Submodule.Quotient.mk (eKY.symm ⟨concreteMapChain R f (m + 1) a.val, by
        rw [LinearMap.mem_ker]
        have hcomp := LinearMap.congr_fun (concreteBoundary_comp_mapChain R f m) a.val
        simp only [LinearMap.comp_apply] at hcomp
        rw [hcomp, LinearMap.mem_ker.mp a.property, map_zero]⟩) := by
    change ((K.sc' (m + 2) (m + 1) m).moduleCatLeftHomologyData.π ≫ fMod) (eKX.symm a) = _
    rw [hcomm1]
    simp only [ConcreteCategory.comp_apply]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    have hi_mor :
        (K.sc' (m + 2) (m + 1) m).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap sMap ≫
            (L.sc' (m + 2) (m + 1) m).moduleCatCyclesIso.hom ≫
              (L.sc' (m + 2) (m + 1) m).moduleCatLeftHomologyData.i =
          (K.sc' (m + 2) (m + 1) m).moduleCatLeftHomologyData.i ≫ sMap.τ₂ := by
      rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
        ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
    have hi := congrArg (fun φ ↦ φ (eKX.symm a)) hi_mor
    simp only [ConcreteCategory.comp_apply] at hi
    exact hi
  -- Now unpack `singularHomologySuccEquivConcrete` using `hnat_conc`, `hnat_sc`, and `hstep`.
  have hcomp_all :
      ((singularHomologyIsoConcrete R X (m + 1) ≪≫
          ShortComplex.homologyMapIso (K.isoSc' (m + 2) (m + 1) m (by simp) (by simp)) ≪≫
          eS).inv ≫
        singularHomologyMap R f (m + 1) ≫
        (singularHomologyIsoConcrete R Y (m + 1) ≪≫
          ShortComplex.homologyMapIso (L.isoSc' (m + 2) (m + 1) m (by simp) (by simp)) ≪≫
          eT).hom) = fMod := by
    calc _ = eS.inv ≫
            (ShortComplex.homologyMapIso (K.isoSc' (m + 2) (m + 1) m (by simp) (by simp))).inv ≫
            ((singularHomologyIsoConcrete R X (m + 1)).inv ≫ singularHomologyMap R f (m + 1) ≫
              (singularHomologyIsoConcrete R Y (m + 1)).hom) ≫
            (ShortComplex.homologyMapIso (L.isoSc' (m + 2) (m + 1) m (by simp) (by simp))).hom ≫
            eT.hom := by simp [Category.assoc]
      _ = eS.inv ≫
            ((ShortComplex.homologyMapIso (K.isoSc' (m + 2) (m + 1) m (by simp) (by simp))).inv ≫
              HomologicalComplex.homologyMap ι (m + 1) ≫
              (ShortComplex.homologyMapIso (L.isoSc' (m + 2) (m + 1) m (by simp) (by simp))).hom) ≫
            eT.hom := by rw [hnat_conc]; simp [Category.assoc]
      _ = fMod := by rw [hnat_sc]
  have heval := congrArg (fun φ ↦ φ (Submodule.Quotient.mk (eKX.symm a))) hcomp_all
  simp only [ConcreteCategory.comp_apply] at heval
  rw [hstep] at heval
  dsimp only [CWComplexes.singularHomologySuccEquivConcrete, LinearEquiv.trans_apply,
    LinearEquiv.trans_symm, LinearEquiv.symm_trans_apply, Iso.toLinearEquiv_apply]
  erw [heval]
  rfl

/-- The squaring map `z ↦ z^2` on `Circle`. -/
def circleSq : C(Circle, Circle) :=
  ⟨fun z ↦ z ^ 2, continuous_pow 2⟩

/-- The standard generator loop `t ↦ exp(2πt)` on `Circle` based at `1`. -/
def circleStdLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp [Circle.exp_two_pi]

private lemma circleStdLoop_map_sq (t : I) :
    circleSq (circleStdLoop t) = (circleStdLoop.trans circleStdLoop) t := by
  change (Circle.exp (2 * Real.pi * (t : ℝ))) ^ 2 = (circleStdLoop.trans circleStdLoop) t
  rw [← Circle.exp_natCast_mul]
  simp only [Path.trans_apply, Nat.cast_ofNat]
  split_ifs with ht
  · change Circle.exp (2 * (2 * Real.pi * (t : ℝ))) =
      Circle.exp (2 * Real.pi * (2 * (t : ℝ)))
    congr 1; ring
  · change Circle.exp (2 * (2 * Real.pi * (t : ℝ))) =
      Circle.exp (2 * Real.pi * (2 * (t : ℝ) - 1))
    have hmul : 2 * Real.pi * (2 * (t : ℝ) - 1) =
        2 * (2 * Real.pi * (t : ℝ)) + (-(2 * Real.pi)) := by
      ring
    rw [hmul, Circle.exp_add, Circle.exp_neg, Circle.exp_two_pi, inv_one, mul_one]

/-- The generator `circleStdLoop` generates `FundamentalGroup Circle 1`. -/
private lemma circleStdLoop_generates_pi1 :
    ∀ g : FundamentalGroup Circle 1,
      ∃ k : ℤ, g = (FundamentalGroup.fromPath ⟦circleStdLoop⟧) ^ k := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨hp⟩
  let e : AddCircle (2 * Real.pi) ≃ₜ Circle := AddCircle.homeomorphCircle'
  have he0 : e.asContinuousMap (0 : AddCircle (2 * Real.pi)) = 1 := by
    change Circle.exp 0 = 1; simp
  have he0' : e.symm.asContinuousMap (1 : Circle) = 0 := by
    change e.symm 1 = 0
    have h0 : e 0 = 1 := he0
    rw [← h0, e.symm_apply_apply]
  let φ : FundamentalGroup (AddCircle (2 * Real.pi)) (0 : AddCircle (2 * Real.pi)) ≃*
      FundamentalGroup Circle 1 :=
    { toFun := FundamentalGroup.mapOfEq e.asContinuousMap he0
      invFun := FundamentalGroup.mapOfEq e.symm.asContinuousMap he0'
      left_inv := fun g ↦ by
        rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
        rcases g with ⟨p⟩
        refine Quotient.inductionOn p fun γ ↦ ?_
        apply congrArg End.of; apply Quotient.sound
        exact ⟨(Path.Homotopy.refl γ).cast (by ext t; exact (e.symm_apply_apply (γ t)).symm) rfl⟩
      right_inv := fun g ↦ by
        rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
        rcases g with ⟨p⟩
        refine Quotient.inductionOn p fun γ ↦ ?_
        apply congrArg End.of; apply Quotient.sound
        exact ⟨(Path.Homotopy.refl γ).cast (Path.ext (funext fun t ↦
          (e.apply_symm_apply (γ t)).symm)) rfl⟩
      map_mul' := map_mul (FundamentalGroup.mapOfEq e.asContinuousMap he0) }
  have hgen : φ (FundamentalGroup.fromPath ⟦AddCircle.zsmulLoop (2 * Real.pi) 0 1⟧) =
      FundamentalGroup.fromPath ⟦circleStdLoop⟧ := by
    change FundamentalGroup.mapOfEq e.asContinuousMap he0
      (FundamentalGroup.fromPath ⟦AddCircle.zsmulLoop (2 * Real.pi) 0 1⟧) = _
    rw [FundamentalGroup.mapOfEq_apply]
    apply congrArg End.of; apply Quotient.sound
    exact ⟨(Path.Homotopy.refl circleStdLoop).cast (Path.ext (funext fun t ↦ by
      change Circle.exp (2 * Real.pi * (t : ℝ)) =
        Circle.exp ((1 : ℤ) • ((t : ℝ) * (2 * Real.pi)) + 0)
      congr 1; simp [mul_comm])) rfl⟩
  intro g
  let w := AddCircle.windingNumberIso (p := 2 * Real.pi) (0 : AddCircle (2 * Real.pi)) (φ.symm g)
  refine ⟨Multiplicative.toAdd w, ?_⟩
  apply φ.symm.injective
  rw [map_zpow, ← hgen, MulEquiv.symm_apply_apply]
  apply (AddCircle.windingNumberIso (p := 2 * Real.pi) (0 : AddCircle (2 * Real.pi))).injective
  rw [map_zpow]
  have hw1 : AddCircle.windingNumberIso (p := 2 * Real.pi) (0 : AddCircle (2 * Real.pi))
      (FundamentalGroup.fromPath ⟦AddCircle.zsmulLoop (2 * Real.pi) 0 1⟧) =
      Multiplicative.ofAdd (1 : ℤ) := by
    apply Multiplicative.toAdd.injective
    exact AddCircle.windingNumber_zsmulLoop (p := 2 * Real.pi) 0 1
  rw [hw1]
  change w = Multiplicative.ofAdd (Multiplicative.toAdd w * (1 : ℤ))
  simp

/-- The squaring map `z ↦ z^2` on `Circle` induces multiplication by `2` on `H₁(Circle; ℤ)`. -/
theorem singularHomologyMap_circleSq_int (x : SingularHomology ℤ Circle 1) :
    singularHomologyMap ℤ circleSq 1 x = (2 : ℤ) • x := by
  let z0 : CWComplexes.concreteZSucc ℤ Circle 0 :=
    ⟨pathChain circleStdLoop, pathChain_mem_concreteZ1 circleStdLoop⟩
  let gZ : SingularHomology ℤ Circle 1 :=
    (CWComplexes.singularHomologySuccEquivConcrete ℤ Circle 0).symm (Submodule.Quotient.mk z0)
  have hsq_gZ : singularHomologyMap ℤ circleSq 1 gZ = (2 : ℤ) • gZ := by
    apply (CWComplexes.singularHomologySuccEquivConcrete ℤ Circle 0).injective
    rw [singularHomologySuccEquivConcrete_map ℤ circleSq 0 z0, map_zsmul,
      LinearEquiv.apply_symm_apply]
    change (Submodule.Quotient.mk _ : CWComplexes.ConcreteHSucc ℤ Circle 0) =
      (2 : ℤ) • Submodule.Quotient.mk z0
    rw [← Submodule.Quotient.mk_smul, CWComplexes.concreteHSucc_mk_eq_iff]
    have hmap_eq : concreteMapChain ℤ circleSq 1 (pathChain circleStdLoop) =
        pathChain (circleStdLoop.trans circleStdLoop) := by
      simp only [pathChain, concreteMapChain_single]
      congr 1
      apply ContinuousMap.ext
      intro s
      exact circleStdLoop_map_sq (StdSimplex.homeomorphI s)
    change concreteMapChain ℤ circleSq 1 (pathChain circleStdLoop) -
        (2 : ℤ) • pathChain circleStdLoop ∈ LinearMap.range (concreteBoundary ℤ Circle 1)
    rw [hmap_eq, two_zsmul]
    obtain ⟨c, hc⟩ := pathChain_add_sub_trans_mem_range_d2 circleStdLoop circleStdLoop
    refine ⟨-c, ?_⟩
    rw [map_neg, hc]
    abel
  -- Show `gZ` generates `H₁(Circle; ℤ)` via `hurewiczH1` and `circleStdLoop_generates_pi1`.
  have hgen : ∃ k : ℤ, x = k • gZ := by
    have : PathConnectedSpace (EuclSphere 1) := euclSphere_pathConnected 0
    have : PathConnectedSpace Circle :=
      pathConnectedSpace_of_homotopyEquiv circleHomeomorphEuclSphereOne.toHomotopyEquiv
    obtain ⟨g, hg⟩ := (Group.Abelianization.surjective_of (FundamentalGroup Circle 1))
      ((hurewiczH1 (1 : Circle)).symm (Multiplicative.ofAdd x))
    obtain ⟨k, rfl⟩ := circleStdLoop_generates_pi1 g
    refine ⟨k, ?_⟩
    have hx_eq : Multiplicative.ofAdd x =
        (hurewiczHom (1 : Circle) (FundamentalGroup.fromPath ⟦circleStdLoop⟧)) ^ k := by
      have h1 := congrArg (hurewiczH1 (1 : Circle)) hg
      rw [MulEquiv.apply_symm_apply, map_zpow] at h1
      rw [← h1, map_zpow]
      rfl
    have hloop_gZ : hurewiczHom (1 : Circle) (FundamentalGroup.fromPath ⟦circleStdLoop⟧) =
        Multiplicative.ofAdd gZ := rfl
    rw [hloop_gZ] at hx_eq
    have hpow : (Multiplicative.ofAdd gZ) ^ k = Multiplicative.ofAdd (k • gZ) := rfl
    exact Multiplicative.ofAdd.injective (hx_eq.trans hpow)
  obtain ⟨k, rfl⟩ := hgen
  rw [map_zsmul, hsq_gZ, smul_comm]

/-- The squaring map `z ↦ z^2` on `Circle` induces multiplication by `2` on `H₁(Circle; ℚ)`. -/
theorem singularHomologyMap_circleSq_rat (x : SingularHomology ℚ Circle 1) :
    singularHomologyMap ℚ circleSq 1 x = (2 : ℚ) • x := by
  let z0 : CWComplexes.concreteZSucc ℤ Circle 0 :=
    ⟨pathChain circleStdLoop, pathChain_mem_concreteZ1 circleStdLoop⟩
  let z0Q : CWComplexes.concreteZSucc ℚ Circle 0 :=
    ⟨CWComplexes.castChainIntToRat 1 z0.val, by
      rw [LinearMap.mem_ker, CWComplexes.concreteBoundary_castChainIntToRat,
        LinearMap.mem_ker.mp z0.property, map_zero]⟩
  let gQ : SingularHomology ℚ Circle 1 :=
    (CWComplexes.singularHomologySuccEquivConcrete ℚ Circle 0).symm (Submodule.Quotient.mk z0Q)
  have hsq_gQ : singularHomologyMap ℚ circleSq 1 gQ = (2 : ℚ) • gQ := by
    apply (CWComplexes.singularHomologySuccEquivConcrete ℚ Circle 0).injective
    rw [singularHomologySuccEquivConcrete_map ℚ circleSq 0 z0Q, map_smul,
      LinearEquiv.apply_symm_apply]
    change (Submodule.Quotient.mk _ : CWComplexes.ConcreteHSucc ℚ Circle 0) =
      (2 : ℚ) • Submodule.Quotient.mk z0Q
    rw [← Submodule.Quotient.mk_smul, CWComplexes.concreteHSucc_mk_eq_iff]
    obtain ⟨c, hc⟩ := pathChain_add_sub_trans_mem_range_d2 circleStdLoop circleStdLoop
    refine ⟨CWComplexes.castChainIntToRat 2 (-c), ?_⟩
    rw [CWComplexes.concreteBoundary_castChainIntToRat, map_neg, hc]
    have hmap_cast : concreteMapChain ℚ circleSq 1 (CWComplexes.castChainIntToRat 1 z0.val) =
        CWComplexes.castChainIntToRat 1 (concreteMapChain ℤ circleSq 1 z0.val) := by
      simp [z0, pathChain, CWComplexes.castChainIntToRat_single]
    have hmap_eq : concreteMapChain ℤ circleSq 1 z0.val =
        pathChain (circleStdLoop.trans circleStdLoop) := by
      simp only [z0, pathChain, concreteMapChain_single]
      congr 1
      apply ContinuousMap.ext
      intro s
      exact circleStdLoop_map_sq (StdSimplex.homeomorphI s)
    change CWComplexes.castChainIntToRat 1 (-(pathChain circleStdLoop + pathChain circleStdLoop -
        pathChain (circleStdLoop.trans circleStdLoop))) =
      concreteMapChain ℚ circleSq 1 (CWComplexes.castChainIntToRat 1 z0.val) -
        (2 : ℚ) • CWComplexes.castChainIntToRat 1 z0.val
    rw [hmap_cast, hmap_eq]
    simp only [map_neg, map_sub, map_add, z0, two_smul]
    abel
  have hgQ_ne : gQ ≠ 0 := by
    intro h0
    have hmk0 : (Submodule.Quotient.mk z0Q : CWComplexes.ConcreteHSucc ℚ Circle 0) =
        Submodule.Quotient.mk 0 := by
      have := congrArg (CWComplexes.singularHomologySuccEquivConcrete ℚ Circle 0) h0
      simpa [gQ] using this
    rw [CWComplexes.concreteHSucc_mk_eq_iff, Submodule.coe_zero, sub_zero] at hmk0
    obtain ⟨k, hk, cZ, hcZ⟩ := CWComplexes.exists_pos_nsmul_mem_range_boundary_of_rat 0 z0.val hmk0
    let gZ : SingularHomology ℤ Circle 1 :=
      (CWComplexes.singularHomologySuccEquivConcrete ℤ Circle 0).symm (Submodule.Quotient.mk z0)
    have hkgZ : k • gZ = 0 := by
      apply (CWComplexes.singularHomologySuccEquivConcrete ℤ Circle 0).injective
      rw [map_nsmul, map_zero, LinearEquiv.apply_symm_apply]
      change k • (CWComplexes.concreteBSucc ℤ Circle 0).mkQ z0 =
        (CWComplexes.concreteBSucc ℤ Circle 0).mkQ 0
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.mkQ_apply,
        CWComplexes.concreteHSucc_mk_eq_iff]
      simpa using ⟨cZ, hcZ⟩
    have hgZ_ne : gZ ≠ 0 := by
      intro hZ0
      have hsub : Subsingleton (SingularHomology ℤ Circle 1) := by
        have : PathConnectedSpace (EuclSphere 1) := euclSphere_pathConnected 0
        have : PathConnectedSpace Circle :=
          pathConnectedSpace_of_homotopyEquiv circleHomeomorphEuclSphereOne.toHomotopyEquiv
        refine ⟨fun a b ↦ ?_⟩
        suffices hzero : ∀ y : SingularHomology ℤ Circle 1, y = 0 by rw [hzero a, hzero b]
        intro y
        obtain ⟨g, hg⟩ := (Group.Abelianization.surjective_of (FundamentalGroup Circle 1))
          ((hurewiczH1 (1 : Circle)).symm (Multiplicative.ofAdd y))
        obtain ⟨m, rfl⟩ := circleStdLoop_generates_pi1 g
        have hy_eq : Multiplicative.ofAdd y =
            (hurewiczHom (1 : Circle) (FundamentalGroup.fromPath ⟦circleStdLoop⟧)) ^ m := by
          have h1 := congrArg (hurewiczH1 (1 : Circle)) hg
          rw [MulEquiv.apply_symm_apply, map_zpow] at h1
          rw [← h1, map_zpow]
          rfl
        have hloop_gZ : hurewiczHom (1 : Circle) (FundamentalGroup.fromPath ⟦circleStdLoop⟧) =
            Multiplicative.ofAdd gZ := rfl
        rw [hloop_gZ, hZ0] at hy_eq
        have h1 : Multiplicative.ofAdd y = Multiplicative.ofAdd (0 : SingularHomology ℤ Circle 1) :=
          hy_eq.trans (one_zpow m)
        exact Multiplicative.ofAdd.injective h1
      have hsubZ : Subsingleton ℤ :=
        (singularHomologyCircleEquiv ℤ).2.1.symm.toEquiv.subsingleton
      exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)
    let eZ := (singularHomologyCircleEquiv ℤ).2.1
    have hke : (k : ℤ) * eZ gZ = 0 := by
      have := congrArg eZ hkgZ
      simpa [map_nsmul] using this
    rcases mul_eq_zero.mp hke with hk0 | hg0
    · exact hk (Int.natCast_eq_zero.mp hk0)
    · exact hgZ_ne (eZ.injective (hg0.trans (map_zero eZ).symm))
  let eQ := (singularHomologyCircleEquiv ℚ).2.1
  have heQ_ne : eQ gQ ≠ 0 := fun h ↦ hgQ_ne (eQ.injective (h.trans (map_zero eQ).symm))
  have hx_eq : x = (eQ x / eQ gQ) • gQ := by
    apply eQ.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ heQ_ne]
  rw [hx_eq, map_smul, hsq_gQ, smul_comm]

end CircleSquaring

section RP2Homology

/-- Whenever `U ∩ V` is path-connected, the degree-`0` Mayer–Vietoris map `mayerVietorisIn R U V 0`
is injective, so `mayerVietorisOut R U V 1` is surjective. -/
theorem mayerVietorisOut_one_surjective_of_pathConnected_inter (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) [PathConnectedSpace (U ∩ V : Set X)] :
    Surjective (mayerVietorisOut R U V 1) := by
  intro z
  apply (mayerVietoris_exact_right R hU hV hUV 0 z).mp
  have hin0 : mayerVietorisIn R U V 0 (mayerVietorisBoundary R hU hV hUV 0 z) = 0 :=
    (mayerVietoris_exact_left R hU hV hUV 0 _).mpr ⟨z, rfl⟩
  have hfst : singularHomologyMap R (mvInclUVToU U V) 0
      (mayerVietorisBoundary R hU hV hUV 0 z) = 0 := congrArg Prod.fst hin0
  have haug := congrArg (singularHomologyZeroAug R (U : Set X)) hfst
  rw [singularHomologyZeroAug_naturality, map_zero] at haug
  apply (pathConnectedSingularHomologyZeroEquiv R).injective
  rw [map_zero]
  exact haug

/-- The open disk `U = { p ∈ ℝP² | x₂ ≠ 0 }`, i.e., `proj p 2 2 > 0`. -/
def rp2OpenU : Set RealProjectivePlane :=
  { p | 0 < RealProjectivePlane.proj p 2 2 }

/-- The open Möbius strip `V = { p ∈ ℝP² | (x₀, x₁) ≠ (0, 0) }`, i.e.,
`proj p 0 0 + proj p 1 1 > 0`. -/
def rp2OpenV : Set RealProjectivePlane :=
  { p | 0 < RealProjectivePlane.proj p 0 0 + RealProjectivePlane.proj p 1 1 }

/-- The affine chart `rp2OpenU` is open in `ℝP²`. -/
lemma isOpen_rp2OpenU : IsOpen rp2OpenU :=
  isOpen_lt continuous_const
    ((continuous_apply 2).comp ((continuous_apply 2).comp RealProjectivePlane.continuous_proj))

/-- The open Möbius band `rp2OpenV` is open in `ℝP²`. -/
lemma isOpen_rp2OpenV : IsOpen rp2OpenV :=
  isOpen_lt continuous_const
    (((continuous_apply 0).comp ((continuous_apply 0).comp RealProjectivePlane.continuous_proj)).add
      ((continuous_apply 1).comp ((continuous_apply 1).comp RealProjectivePlane.continuous_proj)))

/-- The diagonal entries of `RealProjectivePlane.proj` sum to `1`. -/
lemma rp2_proj_trace_eq_one (p : RealProjectivePlane) :
    RealProjectivePlane.proj p 0 0 + RealProjectivePlane.proj p 1 1 +
      RealProjectivePlane.proj p 2 2 = 1 := by
  obtain ⟨x, rfl⟩ := RealProjectivePlane.surjective_ofSphere p
  have hproj : ∀ i j : Fin 3,
      RealProjectivePlane.proj (RealProjectivePlane.ofSphere x) i j = x.val i * x.val j := by
    intro i j
    rw [RealProjectivePlane.ofSphere, RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix,
      mem_sphere_zero_iff_norm.mp x.property]
    simp
  simp only [hproj]
  have hsum := euclSphere_norm_sq x
  rw [Fin.sum_univ_three] at hsum
  nlinarith

/-- `rp2OpenU` and `rp2OpenV` cover `ℝP²`. -/
lemma rp2OpenU_union_rp2OpenV : rp2OpenU ∪ rp2OpenV = Set.univ := by
  ext p
  simp only [Set.mem_union, rp2OpenU, rp2OpenV, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have htr := rp2_proj_trace_eq_one p
  by_contra h
  push Not at h
  linarith

/-- Homeomorphism `rp2OpenU ≃ₜ EuclideanSpace ℝ (Fin 2)` sending `[v] ↦ (v₀/v₂, v₁/v₂)`. -/
def rp2OpenUHomeomorph : (rp2OpenU : Set RealProjectivePlane) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 fun i : Fin 2 ↦
    RealProjectivePlane.proj p.val i.castSucc 2 / RealProjectivePlane.proj p.val 2 2
  invFun y := ⟨Projectivization.mk ℝ !₂[y 0, y 1, 1] (by
      intro h0
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
      simp at h2), by
    change 0 < RealProjectivePlane.proj _ 2 2
    rw [RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix]
    have hpos : 0 < ‖(!₂[y 0, y 1, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
      have hne : (!₂[y 0, y 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
        intro h0
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
        simp at h2
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    simp [hpos]⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := RealProjectivePlane.surjective_ofSphere p
    have hproj : ∀ i j : Fin 3,
        RealProjectivePlane.proj (RealProjectivePlane.ofSphere x) i j = x.val i * x.val j := by
      intro i j
      rw [RealProjectivePlane.ofSphere, RealProjectivePlane.proj_mk,
        RealProjectivePlane.projMatrix, mem_sphere_zero_iff_norm.mp x.property]
      simp
    have hx2_ne : x.val 2 ≠ 0 := by
      intro h0
      have hp' : 0 < RealProjectivePlane.proj (RealProjectivePlane.ofSphere x) 2 2 := hp
      rw [hproj 2 2, h0, mul_zero] at hp'
      exact lt_irrefl 0 hp'
    change Projectivization.mk ℝ _ _ = Projectivization.mk ℝ x.val _
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(x.val 2)⁻¹, ?_⟩
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero,
        Fin.castSucc_zero, hproj 0 2, hproj 2 2]
      field_simp [hx2_ne]
    · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, Fin.castSucc_one, hproj 1 2, hproj 2 2]
      field_simp [hx2_ne]
    · simp only [PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      field_simp [hx2_ne]
  right_inv y := by
    ext i
    change RealProjectivePlane.proj (Projectivization.mk ℝ !₂[y 0, y 1, 1] _) i.castSucc 2 /
      RealProjectivePlane.proj (Projectivization.mk ℝ !₂[y 0, y 1, 1] _) 2 2 = y i
    simp only [RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix]
    have hne : ‖(!₂[y 0, y 1, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≠ 0 := by
      have h0 : (!₂[y 0, y 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; simp at this
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hnum : Continuous (fun p : rp2OpenU ↦ RealProjectivePlane.proj p.val i.castSucc 2) :=
      (continuous_apply 2).comp ((continuous_apply i.castSucc).comp
        (RealProjectivePlane.continuous_proj.comp continuous_subtype_val))
    have hden : Continuous (fun p : rp2OpenU ↦ RealProjectivePlane.proj p.val 2 2) :=
      (continuous_apply 2).comp ((continuous_apply 2).comp
        (RealProjectivePlane.continuous_proj.comp continuous_subtype_val))
    exact hnum.div hden fun p ↦ ne_of_gt p.property
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Projectivization.continuous_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    · exact continuous_const

private lemma rp2OpenU_contractible : ContractibleSpace (rp2OpenU : Set RealProjectivePlane) :=
  rp2OpenUHomeomorph.toHomotopyEquiv.contractibleSpace

/-- Continuous projection `rp2OpenV → Circle` sending `[x₀, x₁, x₂]` to
`((x₀² - x₁²)/(x₀² + x₁²), 2x₀x₁/(x₀² + x₁²))` (equivalently `z ↦ z²` on `S¹/±1`). -/
def rp2OpenVToCircle : C((rp2OpenV : Set RealProjectivePlane), Circle) :=
  ⟨fun p ↦
    let a := RealProjectivePlane.proj p.val 0 0
    let b := RealProjectivePlane.proj p.val 1 1
    let c := RealProjectivePlane.proj p.val 0 1
    let s := a + b
    ⟨⟨(a - b) / s, 2 * c / s⟩, by
      change (⟨(a - b) / s, 2 * c / s⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      have hs : 0 < s := p.property
      have hcab : c ^ 2 = a * b := by
        obtain ⟨x, hx⟩ := RealProjectivePlane.surjective_ofSphere p.val
        have hproj : ∀ i j : Fin 3, RealProjectivePlane.proj p.val i j = x.val i * x.val j := by
          intro i j
          rw [← hx, RealProjectivePlane.ofSphere, RealProjectivePlane.proj_mk,
            RealProjectivePlane.projMatrix, mem_sphere_zero_iff_norm.mp x.property]
          simp
        dsimp only [a, b, c]
        rw [hproj 0 1, hproj 0 0, hproj 1 1]
        ring
      have hsq : ‖(⟨(a - b) / s, 2 * c / s⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only
        have hsne : s ≠ 0 := hs.ne'
        field_simp [hsne]
        linear_combination 4 * hcab
      nlinarith [norm_nonneg (⟨(a - b) / s, 2 * c / s⟩ : ℂ)]⟩, by
    refine Continuous.subtype_mk ?_ _
    have ha : Continuous (fun p : rp2OpenV ↦ RealProjectivePlane.proj p.val 0 0) :=
      (continuous_apply 0).comp ((continuous_apply 0).comp
        (RealProjectivePlane.continuous_proj.comp continuous_subtype_val))
    have hb : Continuous (fun p : rp2OpenV ↦ RealProjectivePlane.proj p.val 1 1) :=
      (continuous_apply 1).comp ((continuous_apply 1).comp
        (RealProjectivePlane.continuous_proj.comp continuous_subtype_val))
    have hc : Continuous (fun p : rp2OpenV ↦ RealProjectivePlane.proj p.val 0 1) :=
      (continuous_apply 1).comp ((continuous_apply 0).comp
        (RealProjectivePlane.continuous_proj.comp continuous_subtype_val))
    have hs : Continuous (fun p : rp2OpenV ↦
        RealProjectivePlane.proj p.val 0 0 + RealProjectivePlane.proj p.val 1 1) := ha.add hb
    have hre : Continuous (fun p : rp2OpenV ↦
        (RealProjectivePlane.proj p.val 0 0 - RealProjectivePlane.proj p.val 1 1) /
          (RealProjectivePlane.proj p.val 0 0 + RealProjectivePlane.proj p.val 1 1)) :=
      (ha.sub hb).div hs fun p ↦ ne_of_gt p.property
    have him : Continuous (fun p : rp2OpenV ↦
        2 * RealProjectivePlane.proj p.val 0 1 /
          (RealProjectivePlane.proj p.val 0 0 + RealProjectivePlane.proj p.val 1 1)) :=
      ((continuous_const (y := (2 : ℝ))).mul hc).div hs fun p ↦ ne_of_gt p.property
    exact Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)⟩

/-- Real part of `rp2OpenVToCircle`. -/
lemma rp2OpenVToCircle_re (p : (rp2OpenV : Set RealProjectivePlane)) :
    ((rp2OpenVToCircle p : Circle) : ℂ).re =
      (RealProjectivePlane.proj p.val 0 0 - RealProjectivePlane.proj p.val 1 1) /
        (RealProjectivePlane.proj p.val 0 0 + RealProjectivePlane.proj p.val 1 1) := rfl

/-- Imaginary part of `rp2OpenVToCircle`. -/
lemma rp2OpenVToCircle_im (p : (rp2OpenV : Set RealProjectivePlane)) :
    ((rp2OpenVToCircle p : Circle) : ℂ).im =
      2 * RealProjectivePlane.proj p.val 0 1 /
        (RealProjectivePlane.proj p.val 0 0 + RealProjectivePlane.proj p.val 1 1) := rfl

/-- Auxiliary vector `(cos(t/2), sin(t/2), 0)` in `ℝ³`. -/
def rp2HalfAngleVec (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (t / 2), Real.sin (t / 2), 0]

/-- `rp2HalfAngleVec t` is never zero. -/
lemma rp2HalfAngleVec_ne_zero (t : ℝ) : rp2HalfAngleVec t ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
  have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
  simp only [rp2HalfAngleVec, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at hc hs
  have h1 := Real.cos_sq_add_sin_sq (t / 2)
  rw [hc, hs] at h1; norm_num at h1

/-- Map `AddCircle (2π) → ℝP²` sending `t mod 2π ↦ [cos(t/2), sin(t/2), 0]`. -/
def addCircleToRP2 : AddCircle (2 * Real.pi) → RealProjectivePlane :=
  Quotient.lift (fun t : ℝ ↦ Projectivization.mk ℝ (rp2HalfAngleVec t) (rp2HalfAngleVec_ne_zero t))
    fun a b hab ↦ by
      have hsub : -a + b ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
        QuotientAddGroup.leftRel_apply.mp hab
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
      have hb : b = a + k * (2 * Real.pi) := by
        have hk' : (k : ℝ) * (2 * Real.pi) = -a + b := by simpa [zsmul_eq_mul] using hk
        linarith
      have hper : Function.Periodic
          (fun t : ℝ ↦ Projectivization.mk ℝ (rp2HalfAngleVec t) (rp2HalfAngleVec_ne_zero t))
          (2 * Real.pi) := fun t ↦ by
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨-1, ?_⟩
        have harg : (t + 2 * Real.pi) / 2 = t / 2 + Real.pi := by ring
        ext i
        fin_cases i
        · simp [rp2HalfAngleVec, harg, Real.cos_add_pi]
        · simp [rp2HalfAngleVec, harg, Real.sin_add_pi]
        · simp [rp2HalfAngleVec]
      rw [hb]
      exact (hper.int_mul k a).symm

/-- Evaluation of `addCircleToRP2` on a real representative. -/
lemma addCircleToRP2_coe (t : ℝ) :
    addCircleToRP2 (t : AddCircle (2 * Real.pi)) =
      Projectivization.mk ℝ (rp2HalfAngleVec t) (rp2HalfAngleVec_ne_zero t) := rfl

/-- `addCircleToRP2` is continuous. -/
lemma continuous_addCircleToRP2 : Continuous addCircleToRP2 := by
  refine continuous_quot_lift _ (Projectivization.continuous_mk ?_ rp2HalfAngleVec_ne_zero)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos.comp (continuous_id.div_const 2)
  · exact Real.continuous_sin.comp (continuous_id.div_const 2)
  · exact continuous_const

/-- `addCircleToRP2` lands in `rp2OpenV`. -/
lemma addCircleToRP2_mem_rp2OpenV (y : AddCircle (2 * Real.pi)) :
    addCircleToRP2 y ∈ rp2OpenV := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [addCircleToRP2_coe]
  change 0 < RealProjectivePlane.proj (Projectivization.mk ℝ (rp2HalfAngleVec t) _) 0 0 +
    RealProjectivePlane.proj (Projectivization.mk ℝ (rp2HalfAngleVec t) _) 1 1
  simp only [RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix]
  have hnorm : ‖rp2HalfAngleVec t‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [rp2HalfAngleVec, Real.cos_sq_add_sin_sq]
  rw [hnorm]
  have h1 := Real.cos_sq_add_sin_sq (t / 2)
  simp only [rp2HalfAngleVec, Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
  nlinarith

/-- Continuous section `Circle → rp2OpenV` sending `exp(t) ↦ [cos(t/2), sin(t/2), 0]`. -/
def circleToRP2OpenV : C(Circle, (rp2OpenV : Set RealProjectivePlane)) :=
  ⟨fun z ↦ ⟨addCircleToRP2 (AddCircle.homeomorphCircle'.symm z),
      addCircleToRP2_mem_rp2OpenV _⟩,
    (continuous_addCircleToRP2.comp AddCircle.homeomorphCircle'.symm.continuous).subtype_mk _⟩

/-- Evaluation of `circleToRP2OpenV` on `AddCircle.homeomorphCircle' t`. -/
lemma circleToRP2OpenV_apply_homeo (t : ℝ) :
    (circleToRP2OpenV (AddCircle.homeomorphCircle' (t : AddCircle (2 * Real.pi)))).val =
      Projectivization.mk ℝ (rp2HalfAngleVec t) (rp2HalfAngleVec_ne_zero t) := by
  change addCircleToRP2
    (AddCircle.homeomorphCircle'.symm
      (AddCircle.homeomorphCircle' (t : AddCircle (2 * Real.pi)))) = _
  rw [AddCircle.homeomorphCircle'.symm_apply_apply, addCircleToRP2_coe]

private lemma rp2OpenVToCircle_comp_circleToRP2OpenV :
    rp2OpenVToCircle.comp circleToRP2OpenV = ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨y, rfl⟩ := AddCircle.homeomorphCircle'.surjective z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hval := circleToRP2OpenV_apply_homeo t
  have hnorm : ‖rp2HalfAngleVec t‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [rp2HalfAngleVec, Real.cos_sq_add_sin_sq]
  have hproj00 : RealProjectivePlane.proj
      (circleToRP2OpenV (AddCircle.homeomorphCircle' (t : AddCircle (2 * Real.pi)))).val 0 0 =
      Real.cos (t / 2) ^ 2 := by
    rw [hval, RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix, hnorm]
    simp [rp2HalfAngleVec, sq]
  have hproj11 : RealProjectivePlane.proj
      (circleToRP2OpenV (AddCircle.homeomorphCircle' (t : AddCircle (2 * Real.pi)))).val 1 1 =
      Real.sin (t / 2) ^ 2 := by
    rw [hval, RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix, hnorm]
    simp [rp2HalfAngleVec, sq]
  have hproj01 : RealProjectivePlane.proj
      (circleToRP2OpenV (AddCircle.homeomorphCircle' (t : AddCircle (2 * Real.pi)))).val 0 1 =
      Real.cos (t / 2) * Real.sin (t / 2) := by
    rw [hval, RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix, hnorm]
    simp [rp2HalfAngleVec]
  have hcos : Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 = Real.cos t := by
    have h := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    have h1 := Real.cos_sq_add_sin_sq (t / 2)
    linarith
  have hsin : 2 * (Real.cos (t / 2) * Real.sin (t / 2)) = Real.sin t := by
    have h := Real.sin_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    linarith
  have hcoe : (AddCircle.homeomorphCircle' (t : AddCircle (2 * Real.pi)) : ℂ) =
      Complex.exp (t * Complex.I) := by
    change ((Circle.exp t : Circle) : ℂ) = Complex.exp (t * Complex.I)
    exact Circle.coe_exp t
  apply Subtype.ext
  apply Complex.ext
  · rw [ContinuousMap.comp_apply, ContinuousMap.id_apply, rp2OpenVToCircle_re]
    rw [hproj00, hproj11, Real.cos_sq_add_sin_sq, div_one, hcos, hcoe]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · rw [ContinuousMap.comp_apply, ContinuousMap.id_apply, rp2OpenVToCircle_im]
    rw [hproj00, hproj11, hproj01, Real.cos_sq_add_sin_sq, div_one, hsin, hcoe]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The straight-line deformation retraction of `rp2OpenV` onto its central circle `ℝP¹`. -/
lemma rp2OpenV_deformation_homotopic :
    ContinuousMap.Homotopic (circleToRP2OpenV.comp rp2OpenVToCircle)
      (ContinuousMap.id (rp2OpenV : Set RealProjectivePlane)) := by
  let S2V : Set (EuclSphere 2) := RealProjectivePlane.ofSphere ⁻¹' rp2OpenV
  have hS2V_open : IsOpen S2V := isOpen_rp2OpenV.preimage RealProjectivePlane.continuous_ofSphere
  let qV : S2V → rp2OpenV := fun x ↦ ⟨RealProjectivePlane.ofSphere x.val, x.property⟩
  have hqV_cont : Continuous qV :=
    (RealProjectivePlane.continuous_ofSphere.comp continuous_subtype_val).subtype_mk _
  have hqV_surj : Surjective qV := fun ⟨p, hp⟩ ↦ by
    obtain ⟨x, rfl⟩ := RealProjectivePlane.surjective_ofSphere p
    exact ⟨⟨x, hp⟩, rfl⟩
  have hqV_open : IsOpenMap qV := by
    intro W hWo
    obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.mp hWo
    have himg : Subtype.val '' (qV '' ((Subtype.val : S2V → EuclSphere 2) ⁻¹' W')) =
        RealProjectivePlane.ofSphere '' (W' ∩ S2V) := by
      ext p
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨_, ⟨⟨x, hxV⟩, hxW', rfl⟩, rfl⟩
        exact ⟨x, ⟨hxW', hxV⟩, rfl⟩
      · rintro ⟨x, ⟨hxW', hxV⟩, rfl⟩
        exact ⟨⟨RealProjectivePlane.ofSphere x, hxV⟩, ⟨⟨x, hxV⟩, hxW', rfl⟩, rfl⟩
    rw [isOpen_induced_iff]
    refine ⟨RealProjectivePlane.ofSphere '' (W' ∩ S2V),
      isCoveringMap_ofSphere.isOpenMap _ (hW'o.inter hS2V_open), ?_⟩
    ext p
    simp only [Set.mem_preimage, ← himg, Set.mem_image, Subtype.val_injective.eq_iff,
      exists_eq_right]
  let pqV : I × S2V → I × rp2OpenV := Prod.map id qV
  have hpqV_quot : IsQuotientMap pqV :=
    (IsOpenMap.id.prodMap hqV_open).isQuotientMap (continuous_id.prodMap hqV_cont)
      (surjective_id.prodMap hqV_surj)
  have hS2V_pos : ∀ x : S2V, 0 < (x.val.val 0) ^ 2 + (x.val.val 1) ^ 2 := by
    intro x
    have hp' : 0 < RealProjectivePlane.proj (RealProjectivePlane.ofSphere x.val) 0 0 +
        RealProjectivePlane.proj (RealProjectivePlane.ofSphere x.val) 1 1 := x.property
    simp only [RealProjectivePlane.ofSphere, RealProjectivePlane.proj_mk,
      RealProjectivePlane.projMatrix, mem_sphere_zero_iff_norm.mp x.val.property,
      one_pow, div_one] at hp'
    nlinarith
  have hvec_ne : ∀ (t : I) (x : S2V),
      (!₂[x.val.val 0, x.val.val 1, (1 - (t : ℝ)) * x.val.val 2] :
        EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro t x h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h00 h01
    have hpos := hS2V_pos x
    rw [h00, h01] at hpos
    norm_num at hpos
  let Hlift (p : I × S2V) : RealProjectivePlane :=
    Projectivization.mk ℝ !₂[p.2.val.val 0, p.2.val.val 1, (1 - (p.1 : ℝ)) * p.2.val.val 2]
      (hvec_ne p.1 p.2)
  have hHlift_cont : Continuous Hlift := by
    refine Projectivization.continuous_mk ?_ (fun (p : I × S2V) ↦ hvec_ne p.1 p.2)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  have hHlift_mem : ∀ p : I × S2V, Hlift p ∈ rp2OpenV := by
    intro p
    change 0 < RealProjectivePlane.proj (Hlift p) 0 0 + RealProjectivePlane.proj (Hlift p) 1 1
    simp only [Hlift, RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix]
    have hpos := hS2V_pos p.2
    have hnorm : 0 < ‖(!₂[p.2.val.val 0, p.2.val.val 1, (1 - (p.1 : ℝ)) * p.2.val.val 2] :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hvec_ne p.1 p.2))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← add_div]
    exact div_pos (by nlinarith) hnorm
  have hHlift_const : ∀ p₁ p₂ : I × S2V, pqV p₁ = pqV p₂ → Hlift p₁ = Hlift p₂ := by
    rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ hEq
    rcases Prod.mk.inj hEq with ⟨rfl, hqx⟩
    have hsp := (RealProjectivePlane.ofSphere_eq_iff x₁.val x₂.val).mp (congrArg Subtype.val hqx)
    rcases hsp with h | h
    · have : x₁ = x₂ := Subtype.ext h
      subst this; rfl
    · dsimp only [Hlift]
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨-1, ?_⟩
      have hi : ∀ i : Fin 3, x₁.val.val i = -x₂.val.val i :=
        fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h
      ext i
      fin_cases i <;> simp [hi]
  let Hbar (p : I × rp2OpenV) : rp2OpenV :=
    ⟨Hlift (p.1, (hqV_surj p.2).choose), hHlift_mem _⟩
  have hHbar_eq : ∀ (t : I) (x : S2V), Hbar (t, qV x) = ⟨Hlift (t, x), hHlift_mem (t, x)⟩ :=
    fun t x ↦ Subtype.ext (hHlift_const (t, (hqV_surj (qV x)).choose) (t, x)
      (Prod.ext rfl (hqV_surj (qV x)).choose_spec))
  have hHbar_cont : Continuous Hbar := by
    rw [hpqV_quot.continuous_iff]
    have hfun : Hbar ∘ pqV = fun p : I × S2V ↦ ⟨Hlift p, hHlift_mem p⟩ := by
      funext ⟨t, x⟩; exact hHbar_eq t x
    rw [hfun]
    exact hHlift_cont.subtype_mk hHlift_mem
  have hHbar_one : ∀ p : rp2OpenV, Hbar (1, p) = circleToRP2OpenV (rp2OpenVToCircle p) := by
    intro p
    obtain ⟨x, rfl⟩ := hqV_surj p
    rw [hHbar_eq]
    apply Subtype.ext
    apply RealProjectivePlane.injective_proj
    have hLHS : ∀ i j : Fin 3,
        RealProjectivePlane.proj (Hlift (1, x)) i j =
          if i = 2 ∨ j = 2 then 0
          else x.val.val i * x.val.val j / (x.val.val 0 ^ 2 + x.val.val 1 ^ 2) := by
      intro i j
      rw [RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix]
      have hnorm : ‖(!₂[x.val.val 0, x.val.val 1, (1 - ((1 : I) : ℝ)) * x.val.val 2] :
          EuclideanSpace ℝ (Fin 3))‖ ^ 2 = x.val.val 0 ^ 2 + x.val.val 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp
      rw [hnorm]
      fin_cases i <;> fin_cases j <;> simp
    set z : Circle := rp2OpenVToCircle (qV x)
    obtain ⟨y, hy⟩ := AddCircle.homeomorphCircle'.surjective z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hRHS_val : (circleToRP2OpenV z).val =
        Projectivization.mk ℝ (rp2HalfAngleVec t) (rp2HalfAngleVec_ne_zero t) := by
      rw [← hy, circleToRP2OpenV_apply_homeo]
    have hnorm_t : ‖rp2HalfAngleVec t‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [rp2HalfAngleVec, Real.cos_sq_add_sin_sq]
    have hcoe_t : (AddCircle.homeomorphCircle' (t : AddCircle (2 * Real.pi)) : ℂ) =
        Complex.exp (t * Complex.I) := by
      change ((Circle.exp t : Circle) : ℂ) = Complex.exp (t * Complex.I)
      exact Circle.coe_exp t
    have hproj : ∀ i j : Fin 3,
        RealProjectivePlane.proj (RealProjectivePlane.ofSphere x.val) i j =
          x.val.val i * x.val.val j := fun i j ↦ by
      rw [RealProjectivePlane.ofSphere, RealProjectivePlane.proj_mk,
        RealProjectivePlane.projMatrix, mem_sphere_zero_iff_norm.mp x.val.property]
      simp
    have hcost : Real.cos t = (x.val.val 0 ^ 2 - x.val.val 1 ^ 2) /
        (x.val.val 0 ^ 2 + x.val.val 1 ^ 2) := by
      have hre := congrArg (fun w : Circle ↦ (w : ℂ).re) hy
      rw [hcoe_t] at hre
      simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
      rw [hre]
      change (RealProjectivePlane.proj (RealProjectivePlane.ofSphere x.val) 0 0 -
          RealProjectivePlane.proj (RealProjectivePlane.ofSphere x.val) 1 1) /
        (RealProjectivePlane.proj (RealProjectivePlane.ofSphere x.val) 0 0 +
          RealProjectivePlane.proj (RealProjectivePlane.ofSphere x.val) 1 1) = _
      rw [hproj 0 0, hproj 1 1]; ring
    have hsint : Real.sin t = 2 * (x.val.val 0 * x.val.val 1) /
        (x.val.val 0 ^ 2 + x.val.val 1 ^ 2) := by
      have him := congrArg (fun w : Circle ↦ (w : ℂ).im) hy
      rw [hcoe_t] at him
      simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
      rw [him]
      change 2 * RealProjectivePlane.proj (RealProjectivePlane.ofSphere x.val) 0 1 /
        (RealProjectivePlane.proj (RealProjectivePlane.ofSphere x.val) 0 0 +
          RealProjectivePlane.proj (RealProjectivePlane.ofSphere x.val) 1 1) = _
      rw [hproj 0 0, hproj 1 1, hproj 0 1]; ring
    have hpos : x.val.val 0 ^ 2 + x.val.val 1 ^ 2 ≠ 0 := (hS2V_pos x).ne'
    have hcos_sq : Real.cos (t / 2) ^ 2 = (1 + Real.cos t) / 2 := by
      have h := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h; linarith
    have hsin_sq : Real.sin (t / 2) ^ 2 = (1 - Real.cos t) / 2 := by
      have h := Real.cos_sq_add_sin_sq (t / 2); linarith
    have hcs : Real.cos (t / 2) * Real.sin (t / 2) = Real.sin t / 2 := by
      have h := Real.sin_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h; linarith
    ext i j
    rw [hLHS i j, hRHS_val, RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix, hnorm_t]
    by_cases hij : i = 2 ∨ j = 2
    · rcases hij with rfl | rfl <;> simp [rp2HalfAngleVec]
    · fin_cases i <;> fin_cases j <;>
        try exact (hij (by decide)).elim
      · simp only [rp2HalfAngleVec, Fin.zero_eta, Fin.isValue, Fin.reduceEq, Matrix.cons_val_zero,
          or_self, ↓reduceIte, Nat.reduceAdd, div_one]
        rw [show Real.cos (t / 2) * Real.cos (t / 2) = Real.cos (t / 2) ^ 2 by ring, hcos_sq, hcost]
        field_simp [hpos]; ring
      · simp only [rp2HalfAngleVec, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one, or_self, ↓reduceIte, Nat.reduceAdd, div_one]
        rw [hcs, hsint]; field_simp [hpos]
      · simp only [rp2HalfAngleVec, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one, or_self, ↓reduceIte, Nat.reduceAdd, div_one]
        rw [mul_comm (Real.sin (t / 2)), hcs, hsint]; field_simp [hpos]
      · simp only [rp2HalfAngleVec, Fin.mk_one, Fin.isValue, Fin.reduceEq, Matrix.cons_val_one,
          Matrix.cons_val_zero, or_self, ↓reduceIte, Nat.reduceAdd, div_one]
        rw [show Real.sin (t / 2) * Real.sin (t / 2) = Real.sin (t / 2) ^ 2 by ring, hsin_sq, hcost]
        field_simp [hpos]; ring
  exact ⟨ContinuousMap.Homotopy.symm
    { toContinuousMap := ⟨Hbar, hHbar_cont⟩
      map_zero_left := fun p ↦ by
        obtain ⟨x, rfl⟩ := hqV_surj p
        rw [hHbar_eq]
        apply Subtype.ext
        change Projectivization.mk ℝ !₂[x.val.val 0, x.val.val 1, (1 - 0) * x.val.val 2] _ =
          Projectivization.mk ℝ x.val.val _
        congr 1; ext i; fin_cases i <;> simp
      map_one_left := hHbar_one }⟩

/-- Homotopy equivalence `rp2OpenV ≃ₕ Circle` (straight-line deformation retraction of the open
Möbius strip onto its central circle `ℝP¹ ≃ₜ Circle`). -/
def rp2OpenVHomotopyEquivCircle :
    ContinuousMap.HomotopyEquiv (rp2OpenV : Set RealProjectivePlane) Circle :=
  { toFun := rp2OpenVToCircle
    invFun := circleToRP2OpenV
    left_inv := rp2OpenV_deformation_homotopic
    right_inv := by rw [rp2OpenVToCircle_comp_circleToRP2OpenV] }

/-- Continuous map `Circle → rp2OpenU ∩ rp2OpenV` sending `z ↦ [z.re, z.im, 1]`. -/
def circleToRP2Inter : C(Circle, (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane)) :=
  ⟨fun z ↦ ⟨Projectivization.mk ℝ !₂[(z : ℂ).re, (z : ℂ).im, 1] (by
      intro h0
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
      simp at h2), by
    have hnorm : ‖(!₂[(z : ℂ).re, (z : ℂ).im, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe z; rw [Complex.normSq_apply] at this; nlinarith
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      linarith
    constructor
    · change 0 < RealProjectivePlane.proj _ 2 2
      rw [RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix, hnorm]; norm_num
    · change 0 < RealProjectivePlane.proj _ 0 0 + RealProjectivePlane.proj _ 1 1
      simp only [RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix, hnorm]
      have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe z; rw [Complex.normSq_apply] at this; nlinarith
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith⟩, by
    refine Continuous.subtype_mk ?_ _
    refine Projectivization.continuous_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const⟩

/-- Auxiliary radial projection `rp2OpenU ∩ rp2OpenV → Circle`. -/
def rp2InterToCircle : C((rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane), Circle) :=
  let yOf (p : (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane)) : EuclideanSpace ℝ (Fin 2) :=
    rp2OpenUHomeomorph ⟨p.val, p.property.1⟩
  have hy_cont : Continuous yOf :=
    rp2OpenUHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk fun p ↦ p.property.1)
  have hy_ne : ∀ p : (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane), yOf p ≠ 0 := by
    intro p h0
    have hU := rp2OpenUHomeomorph.symm_apply_apply ⟨p.val, p.property.1⟩
    rw [show rp2OpenUHomeomorph ⟨p.val, p.property.1⟩ = 0 from h0] at hU
    have hpval : p.val = Projectivization.mk ℝ !₂[0, 0, 1] (by
        intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; simp at this) :=
      (congrArg Subtype.val hU).symm
    have hpV : 0 < RealProjectivePlane.proj p.val 0 0 + RealProjectivePlane.proj p.val 1 1 :=
      p.property.2
    simp only [hpval, RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix] at hpV
    simp at hpV
  ⟨fun p ↦ ⟨⟨yOf p 0 / ‖yOf p‖, yOf p 1 / ‖yOf p‖⟩, by
      change (⟨yOf p 0 / ‖yOf p‖, yOf p 1 / ‖yOf p‖⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      have hpos : 0 < ‖yOf p‖ := norm_pos_iff.mpr (hy_ne p)
      have hsq : ‖(⟨yOf p 0 / ‖yOf p‖, yOf p 1 / ‖yOf p‖⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (yOf p)
        rw [Fin.sum_univ_two] at h2
        simp only [Real.norm_eq_abs, sq_abs] at h2
        field_simp [hpos.ne']
        nlinarith
      nlinarith [norm_nonneg (⟨yOf p 0 / ‖yOf p‖, yOf p 1 / ‖yOf p‖⟩ : ℂ)]⟩, by
    refine Continuous.subtype_mk ?_ _
    have hre : Continuous (fun p ↦ yOf p 0 / ‖yOf p‖) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hy_cont).div hy_cont.norm
        fun p ↦ norm_ne_zero_iff.mpr (hy_ne p)
    have him : Continuous (fun p ↦ yOf p 1 / ‖yOf p‖) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hy_cont).div hy_cont.norm
        fun p ↦ norm_ne_zero_iff.mpr (hy_ne p)
    exact Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)⟩

/-- Right inverse of `rp2InterToCircle` and `circleToRP2Inter`. -/
lemma rp2InterToCircle_comp_circleToRP2Inter :
    rp2InterToCircle.comp circleToRP2Inter = ContinuousMap.id Circle := by
  let yOf (p : (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane)) : EuclideanSpace ℝ (Fin 2) :=
    rp2OpenUHomeomorph ⟨p.val, p.property.1⟩
  apply ContinuousMap.ext
  intro z
  have hyz : yOf (circleToRP2Inter z) = !₂[(z : ℂ).re, (z : ℂ).im] :=
    rp2OpenUHomeomorph.right_inv !₂[(z : ℂ).re, (z : ℂ).im]
  have hnorm : ‖yOf (circleToRP2Inter z)‖ = 1 := by
    rw [hyz]
    have hsq : ‖(!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have := Circle.normSq_coe z; rw [Complex.normSq_apply] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2))]
  apply Subtype.ext
  apply Complex.ext
  · change yOf (circleToRP2Inter z) 0 / ‖yOf (circleToRP2Inter z)‖ = (z : ℂ).re
    rw [hnorm, div_one, hyz]; rfl
  · change yOf (circleToRP2Inter z) 1 / ‖yOf (circleToRP2Inter z)‖ = (z : ℂ).im
    rw [hnorm, div_one, hyz]; rfl

/-- Radial deformation retraction showing `circleToRP2Inter ∘ rp2InterToCircle ≃ id`. -/
lemma rp2Inter_deformation_homotopic :
    ContinuousMap.Homotopic (circleToRP2Inter.comp rp2InterToCircle)
      (ContinuousMap.id (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane)) := by
  let yOf (p : (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane)) : EuclideanSpace ℝ (Fin 2) :=
    rp2OpenUHomeomorph ⟨p.val, p.property.1⟩
  have hy_cont : Continuous yOf :=
    rp2OpenUHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk fun p ↦ p.property.1)
  have hy_ne : ∀ p : (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane), yOf p ≠ 0 := by
    intro p h0
    have hU := rp2OpenUHomeomorph.symm_apply_apply ⟨p.val, p.property.1⟩
    rw [show rp2OpenUHomeomorph ⟨p.val, p.property.1⟩ = 0 from h0] at hU
    have hpval : p.val = Projectivization.mk ℝ !₂[0, 0, 1] (by
        intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; simp at this) :=
      (congrArg Subtype.val hU).symm
    have hpV : 0 < RealProjectivePlane.proj p.val 0 0 + RealProjectivePlane.proj p.val 1 1 :=
      p.property.2
    simp only [hpval, RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix] at hpV
    simp at hpV
  let scaleY (t : I) (p : (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane)) :
      EuclideanSpace ℝ (Fin 2) :=
    ((1 - (t : ℝ)) + (t : ℝ) / ‖yOf p‖) • yOf p
  have hscale_pos : ∀ (t : I) (p : (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane)),
      0 < (1 - (t : ℝ)) + (t : ℝ) / ‖yOf p‖ := by
    intro t p
    have hpos : 0 < ‖yOf p‖ := norm_pos_iff.mpr (hy_ne p)
    by_cases ht : (t : ℝ) = 0
    · simp [ht]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      linarith [div_pos htpos hpos, t.property.2]
  have hscale_mem : ∀ (t : I) (p : (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane)),
      (rp2OpenUHomeomorph.symm (scaleY t p)).val ∈ rp2OpenU ∩ rp2OpenV := by
    intro t p
    refine ⟨(rp2OpenUHomeomorph.symm (scaleY t p)).property, ?_⟩
    have hne : scaleY t p ≠ 0 := smul_ne_zero (hscale_pos t p).ne' (hy_ne p)
    change 0 <
      RealProjectivePlane.proj (Projectivization.mk ℝ !₂[scaleY t p 0, scaleY t p 1, 1] _) 0 0 +
      RealProjectivePlane.proj (Projectivization.mk ℝ !₂[scaleY t p 0, scaleY t p 1, 1] _) 1 1
    simp only [RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix]
    have hsq_pos : 0 < scaleY t p 0 ^ 2 + scaleY t p 1 ^ 2 := by
      have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (scaleY t p)
      rw [Fin.sum_univ_two] at h2
      simp only [Real.norm_eq_abs, sq_abs] at h2
      have := sq_pos_of_pos (norm_pos_iff.mpr hne)
      linarith
    have hden_pos : 0 < ‖(!₂[scaleY t p 0, scaleY t p 1, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
      have h0 : (!₂[scaleY t p 0, scaleY t p 1, 1] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; simp at this
      exact sq_pos_of_pos (norm_pos_iff.mpr h0)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← add_div]
    exact div_pos (by nlinarith) hden_pos
  have hscale_cont : Continuous (fun q : I × (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane) ↦
      scaleY q.1 q.2) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).div (hy_cont.norm.comp continuous_snd)
        fun q ↦ norm_ne_zero_iff.mpr (hy_ne q.2))).smul (hy_cont.comp continuous_snd)
  exact ⟨ContinuousMap.Homotopy.symm
    { toContinuousMap := ⟨fun q ↦ ⟨(rp2OpenUHomeomorph.symm (scaleY q.1 q.2)).val,
          hscale_mem q.1 q.2⟩,
        (continuous_subtype_val.comp (rp2OpenUHomeomorph.symm.continuous.comp
          hscale_cont)).subtype_mk _⟩
      map_zero_left := fun p ↦ by
        apply Subtype.ext
        dsimp only
        have h0 : scaleY 0 p = yOf p := by simp [scaleY]
        rw [h0]
        exact congrArg Subtype.val (rp2OpenUHomeomorph.left_inv ⟨p.val, p.property.1⟩)
      map_one_left := fun p ↦ by
        apply Subtype.ext
        dsimp only
        have h1 : scaleY 1 p = !₂[(rp2InterToCircle p : ℂ).re, (rp2InterToCircle p : ℂ).im] := by
          ext i
          fin_cases i
          · change ((1 - 1) + 1 / ‖yOf p‖) * yOf p 0 = yOf p 0 / ‖yOf p‖; ring
          · change ((1 - 1) + 1 / ‖yOf p‖) * yOf p 1 = yOf p 1 / ‖yOf p‖; ring
        rw [h1]; rfl }⟩

/-- Homotopy equivalence `(rp2OpenU ∩ rp2OpenV) ≃ₕ Circle` (radial projection of the punctured
affine chart `ℝ² \ {0}` onto `S¹`), with inverse `circleToRP2Inter`. -/
def rp2InterHomotopyEquivCircle :
    ContinuousMap.HomotopyEquiv (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane) Circle :=
  { toFun := rp2InterToCircle
    invFun := circleToRP2Inter
    left_inv := rp2Inter_deformation_homotopic
    right_inv := by rw [rp2InterToCircle_comp_circleToRP2Inter] }

/-- Under the homotopy equivalences `rp2OpenU ∩ rp2OpenV ≃ₕ Circle` and `rp2OpenV ≃ₕ Circle`, the
inclusion `rp2OpenU ∩ rp2OpenV ↪ rp2OpenV` equals the squaring map `circleSq`. -/
private lemma rp2_incl_comp_eq_circleSq :
    (rp2OpenVToCircle.comp (mvInclUVToV rp2OpenU rp2OpenV)).comp circleToRP2Inter = circleSq := by
  apply ContinuousMap.ext
  intro z
  have hnorm : ‖(!₂[(z : ℂ).re, (z : ℂ).im, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe z; rw [Complex.normSq_apply] at this; nlinarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    linarith
  have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z; rw [Complex.normSq_apply] at this; nlinarith
  have hproj00 : RealProjectivePlane.proj (circleToRP2Inter z).val 0 0 = (z : ℂ).re ^ 2 / 2 := by
    change RealProjectivePlane.proj (Projectivization.mk ℝ !₂[(z : ℂ).re, (z : ℂ).im, 1] _) 0 0 = _
    rw [RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix, hnorm]; simp [sq]
  have hproj11 : RealProjectivePlane.proj (circleToRP2Inter z).val 1 1 = (z : ℂ).im ^ 2 / 2 := by
    change RealProjectivePlane.proj (Projectivization.mk ℝ !₂[(z : ℂ).re, (z : ℂ).im, 1] _) 1 1 = _
    rw [RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix, hnorm]; simp [sq]
  have hproj01 : RealProjectivePlane.proj (circleToRP2Inter z).val 0 1 =
      (z : ℂ).re * (z : ℂ).im / 2 := by
    change RealProjectivePlane.proj (Projectivization.mk ℝ !₂[(z : ℂ).re, (z : ℂ).im, 1] _) 0 1 = _
    rw [RealProjectivePlane.proj_mk, RealProjectivePlane.projMatrix, hnorm]; simp
  apply Subtype.ext
  apply Complex.ext
  · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, rp2OpenVToCircle_re]
    change (RealProjectivePlane.proj (circleToRP2Inter z).val 0 0 -
        RealProjectivePlane.proj (circleToRP2Inter z).val 1 1) /
      (RealProjectivePlane.proj (circleToRP2Inter z).val 0 0 +
        RealProjectivePlane.proj (circleToRP2Inter z).val 1 1) = ((z ^ 2 : Circle) : ℂ).re
    rw [hproj00, hproj11]
    have hden : (z : ℂ).re ^ 2 / 2 + (z : ℂ).im ^ 2 / 2 = 1 / 2 := by linarith
    rw [hden, show ((z ^ 2 : Circle) : ℂ) = (z : ℂ) * (z : ℂ) by rw [sq]; rfl, Complex.mul_re]
    ring
  · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, rp2OpenVToCircle_im]
    change 2 * RealProjectivePlane.proj (circleToRP2Inter z).val 0 1 /
      (RealProjectivePlane.proj (circleToRP2Inter z).val 0 0 +
        RealProjectivePlane.proj (circleToRP2Inter z).val 1 1) = ((z ^ 2 : Circle) : ℂ).im
    rw [hproj00, hproj11, hproj01]
    have hden : (z : ℂ).re ^ 2 / 2 + (z : ℂ).im ^ 2 / 2 = 1 / 2 := by linarith
    rw [hden, show ((z ^ 2 : Circle) : ℂ) = (z : ℂ) * (z : ℂ) by rw [sq]; rfl, Complex.mul_im]
    ring

private lemma rp2InterToCircle_left_inv_homology (R : Type) [CommRing R] (n : ℕ)
    (c : SingularHomology R (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane) n) :
    singularHomologyMap R circleToRP2Inter n (singularHomologyMap R rp2InterToCircle n c) = c := by
  have hcomp := singularHomologyMap_comp R circleToRP2Inter rp2InterToCircle n
  have hhom : singularHomologyMap R (circleToRP2Inter.comp rp2InterToCircle) n =
      singularHomologyMap R (ContinuousMap.id _) n :=
    singularHomologyMap_congr_homotopic R rp2InterHomotopyEquivCircle.left_inv n
  have := congrArg (fun f ↦ f c) hcomp
  simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply, hhom,
    singularHomologyMap_id] using this.symm

private lemma rp2OpenVToCircle_injective_homology (R : Type) [CommRing R] (n : ℕ) :
    Function.Injective (singularHomologyMap R rp2OpenVToCircle n) := by
  intro a b hab
  have hhom : singularHomologyMap R (circleToRP2OpenV.comp rp2OpenVToCircle) n =
      singularHomologyMap R (ContinuousMap.id _) n :=
    singularHomologyMap_congr_homotopic R rp2OpenVHomotopyEquivCircle.left_inv n
  have h1 : ∀ x, singularHomologyMap R circleToRP2OpenV n
      (singularHomologyMap R rp2OpenVToCircle n x) = x := fun x ↦ by
    have := congrArg (fun f ↦ f x) (singularHomologyMap_comp R circleToRP2OpenV rp2OpenVToCircle n)
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply, hhom,
      singularHomologyMap_id] using this.symm
  rw [← h1 a, ← h1 b, hab]

private lemma module_finite_of_subsingleton (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [Subsingleton M] : Module.Finite R M :=
  ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩

/-- For any commutative ring `R` and any `n ≥ 3`, `H_n(ℝP²; R) = 0`. -/
theorem singularHomology_rp2_subsingleton_ge_three (R : Type) [CommRing R] {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (SingularHomology R RealProjectivePlane n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : ContractibleSpace (rp2OpenU : Set RealProjectivePlane) := rp2OpenU_contractible
  have hUsub : Subsingleton (SingularHomology R (rp2OpenU : Set RealProjectivePlane) (m + 1)) :=
    contractible_singularHomology_subsingleton R (by omega)
  have hVsub : Subsingleton (SingularHomology R (rp2OpenV : Set RealProjectivePlane) (m + 1)) := by
    have : Subsingleton (SingularHomology R Circle (m + 1)) :=
      (singularHomologyCircleEquiv R).2.2 (m + 1) (by omega)
    exact (homotopyEquivSingularHomologyEquiv R
      rp2OpenVHomotopyEquivCircle (m + 1)).toEquiv.subsingleton
  have hUVsub :
      Subsingleton (SingularHomology R (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane) m) := by
    have : Subsingleton (SingularHomology R Circle m) :=
      (singularHomologyCircleEquiv R).2.2 m (by omega)
    exact (homotopyEquivSingularHomologyEquiv R rp2InterHomotopyEquivCircle m).toEquiv.subsingleton
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ z : SingularHomology R RealProjectivePlane (m + 1), z = 0 by rw [h0 a, h0 b]
  intro z
  have hδ0 :
      mayerVietorisBoundary R isOpen_rp2OpenU isOpen_rp2OpenV rp2OpenU_union_rp2OpenV m z = 0 :=
    @Subsingleton.elim _ hUVsub _ _
  obtain ⟨⟨u, v⟩, huv⟩ :=
    (mayerVietoris_exact_right R isOpen_rp2OpenU isOpen_rp2OpenV rp2OpenU_union_rp2OpenV m z).mp hδ0
  have hu0 : u = 0 := @Subsingleton.elim _ hUsub _ _
  have hv0 : v = 0 := @Subsingleton.elim _ hVsub _ _
  rw [← huv, hu0, hv0]
  exact map_zero _

/-- `H_2(ℝP²; ℤ) = 0` (since `sq_* = 2 • id` is injective on `H_1(Circle; ℤ) ≃ₗ[ℤ] ℤ`). -/
theorem singularHomology_rp2_two_int_subsingleton :
    Subsingleton (SingularHomology ℤ RealProjectivePlane 2) := by
  have : ContractibleSpace (rp2OpenU : Set RealProjectivePlane) := rp2OpenU_contractible
  have hUsub : Subsingleton (SingularHomology ℤ (rp2OpenU : Set RealProjectivePlane) 2) :=
    contractible_singularHomology_subsingleton ℤ (by omega)
  have hVsub : Subsingleton (SingularHomology ℤ (rp2OpenV : Set RealProjectivePlane) 2) := by
    have : Subsingleton (SingularHomology ℤ Circle 2) :=
      (singularHomologyCircleEquiv ℤ).2.2 2 le_rfl
    exact (homotopyEquivSingularHomologyEquiv ℤ rp2OpenVHomotopyEquivCircle 2).toEquiv.subsingleton
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ z : SingularHomology ℤ RealProjectivePlane 2, z = 0 by rw [h0 a, h0 b]
  intro z
  set c := mayerVietorisBoundary ℤ isOpen_rp2OpenU isOpen_rp2OpenV rp2OpenU_union_rp2OpenV 1 z
  have hin0 : mayerVietorisIn ℤ rp2OpenU rp2OpenV 1 c = 0 :=
    (mayerVietoris_exact_left ℤ isOpen_rp2OpenU isOpen_rp2OpenV rp2OpenU_union_rp2OpenV 1 c).mpr
      ⟨z, rfl⟩
  have hsnd0 : singularHomologyMap ℤ (mvInclUVToV rp2OpenU rp2OpenV) 1 c = 0 := by
    have h := congrArg Prod.snd hin0
    change -singularHomologyMap ℤ (mvInclUVToV rp2OpenU rp2OpenV) 1 c = 0 at h
    exact neg_eq_zero.mp h
  set y := singularHomologyMap ℤ rp2InterToCircle 1 c
  have h2y : (2 : ℤ) • y = 0 := by
    rw [← singularHomologyMap_circleSq_int, ← rp2_incl_comp_eq_circleSq,
      singularHomologyMap_comp, singularHomologyMap_comp]
    simp only [ConcreteCategory.comp_apply]
    rw [rp2InterToCircle_left_inv_homology ℤ 1 c, hsnd0, map_zero]
  have hy0 : y = 0 := by
    let eC := (singularHomologyCircleEquiv ℤ).2.1
    apply eC.injective
    rw [map_zero]
    have hmul : (2 : ℤ) * eC y = 0 := by
      have := congrArg eC h2y; simpa [map_zsmul] using this
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hc0 : c = 0 := by
    rw [← rp2InterToCircle_left_inv_homology ℤ 1 c]
    change singularHomologyMap ℤ circleToRP2Inter 1 y = 0
    rw [hy0, map_zero]
  obtain ⟨⟨u, v⟩, huv⟩ :=
    (mayerVietoris_exact_right ℤ isOpen_rp2OpenU isOpen_rp2OpenV rp2OpenU_union_rp2OpenV 1 z).mp hc0
  rw [← huv, @Subsingleton.elim _ hUsub u 0, @Subsingleton.elim _ hVsub v 0]
  exact map_zero _

/-- `ℝP²` is rationally acyclic (`RationallyAcyclicSpace RealProjectivePlane`). -/
theorem realProjectivePlane_rationallyAcyclic : RationallyAcyclicSpace RealProjectivePlane := by
  have hpcRP2 : PathConnectedSpace RealProjectivePlane :=
    ⟨RealProjectivePlane.nonempty, RealProjectivePlane.pathPreconnectedSpace.joined⟩
  have hpcC : PathConnectedSpace Circle := by
    have : PathConnectedSpace (EuclSphere 1) := euclSphere_pathConnected 0
    exact pathConnectedSpace_of_homotopyEquiv circleHomeomorphEuclSphereOne.toHomotopyEquiv
  have hpcUV : PathConnectedSpace (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane) :=
    pathConnectedSpace_of_homotopyEquiv rp2InterHomotopyEquivCircle
  have : ContractibleSpace (rp2OpenU : Set RealProjectivePlane) := rp2OpenU_contractible
  refine ⟨hpcRP2, fun n hn ↦ ?_⟩
  match n, hn with
  | 0, hn => exact (Nat.not_succ_le_zero 0 hn).elim
  | 1, _ =>
    have hUsub : Subsingleton (SingularHomology ℚ (rp2OpenU : Set RealProjectivePlane) 1) :=
      contractible_singularHomology_subsingleton ℚ le_rfl
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ z : SingularHomology ℚ RealProjectivePlane 1, z = 0 by rw [h0 a, h0 b]
    intro z
    obtain ⟨⟨u, v⟩, huv⟩ := mayerVietorisOut_one_surjective_of_pathConnected_inter ℚ
      isOpen_rp2OpenU isOpen_rp2OpenV rp2OpenU_union_rp2OpenV z
    have hu0 : u = 0 := @Subsingleton.elim _ hUsub u 0
    rw [← huv, hu0]
    apply (mayerVietoris_exact_mid ℚ isOpen_rp2OpenU isOpen_rp2OpenV rp2OpenU_union_rp2OpenV 1
      (0, v)).mpr
    let w := (-(1 / 2 : ℚ)) • singularHomologyMap ℚ rp2OpenVToCircle 1 v
    refine ⟨singularHomologyMap ℚ circleToRP2Inter 1 w,
      Prod.ext (@Subsingleton.elim _ hUsub _ _) ?_⟩
    apply rp2OpenVToCircle_injective_homology ℚ 1
    change singularHomologyMap ℚ rp2OpenVToCircle 1
      (-singularHomologyMap ℚ (mvInclUVToV rp2OpenU rp2OpenV) 1
        (singularHomologyMap ℚ circleToRP2Inter 1 w)) =
      singularHomologyMap ℚ rp2OpenVToCircle 1 v
    rw [map_neg]
    have hcomp : singularHomologyMap ℚ rp2OpenVToCircle 1
        (singularHomologyMap ℚ (mvInclUVToV rp2OpenU rp2OpenV) 1
          (singularHomologyMap ℚ circleToRP2Inter 1 w)) =
        singularHomologyMap ℚ circleSq 1 w := by
      rw [← rp2_incl_comp_eq_circleSq, singularHomologyMap_comp, singularHomologyMap_comp]
      rfl
    rw [hcomp, singularHomologyMap_circleSq_rat]
    dsimp only [w]
    rw [smul_smul]
    norm_num
  | 2, _ =>
    have hUsub : Subsingleton (SingularHomology ℚ (rp2OpenU : Set RealProjectivePlane) 2) :=
      contractible_singularHomology_subsingleton ℚ (by omega)
    have hVsub : Subsingleton (SingularHomology ℚ (rp2OpenV : Set RealProjectivePlane) 2) := by
      have : Subsingleton (SingularHomology ℚ Circle 2) :=
        (singularHomologyCircleEquiv ℚ).2.2 2 le_rfl
      exact (homotopyEquivSingularHomologyEquiv ℚ
        rp2OpenVHomotopyEquivCircle 2).toEquiv.subsingleton
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ z : SingularHomology ℚ RealProjectivePlane 2, z = 0 by rw [h0 a, h0 b]
    intro z
    set c := mayerVietorisBoundary ℚ isOpen_rp2OpenU isOpen_rp2OpenV rp2OpenU_union_rp2OpenV 1 z
    have hin0 : mayerVietorisIn ℚ rp2OpenU rp2OpenV 1 c = 0 :=
      (mayerVietoris_exact_left ℚ isOpen_rp2OpenU isOpen_rp2OpenV rp2OpenU_union_rp2OpenV 1 c).mpr
        ⟨z, rfl⟩
    have hsnd0 : singularHomologyMap ℚ (mvInclUVToV rp2OpenU rp2OpenV) 1 c = 0 := by
      have h := congrArg Prod.snd hin0
      change -singularHomologyMap ℚ (mvInclUVToV rp2OpenU rp2OpenV) 1 c = 0 at h
      exact neg_eq_zero.mp h
    set y := singularHomologyMap ℚ rp2InterToCircle 1 c
    have h2y : (2 : ℚ) • y = 0 := by
      rw [← singularHomologyMap_circleSq_rat, ← rp2_incl_comp_eq_circleSq,
        singularHomologyMap_comp, singularHomologyMap_comp]
      simp only [ConcreteCategory.comp_apply]
      rw [rp2InterToCircle_left_inv_homology ℚ 1 c, hsnd0, map_zero]
    have hy0 : y = 0 := by
      have h1 : ((2 : ℚ)⁻¹ : ℚ) • ((2 : ℚ) • y) = 0 := by rw [h2y, smul_zero]
      rw [smul_smul] at h1
      simpa using h1
    have hc0 : c = 0 := by
      rw [← rp2InterToCircle_left_inv_homology ℚ 1 c]
      change singularHomologyMap ℚ circleToRP2Inter 1 y = 0
      rw [hy0, map_zero]
    obtain ⟨⟨u, v⟩, huv⟩ :=
      (mayerVietoris_exact_right ℚ isOpen_rp2OpenU isOpen_rp2OpenV
        rp2OpenU_union_rp2OpenV 1 z).mp hc0
    rw [← huv, @Subsingleton.elim _ hUsub u 0, @Subsingleton.elim _ hVsub v 0]
    exact map_zero _
  | k + 3, _ => exact singularHomology_rp2_subsingleton_ge_three ℚ (by omega)

/-- `ℝP²` has finitely generated integral homology (`FinitelyGeneratedHomologySpace`). -/
theorem realProjectivePlane_finitelyGeneratedHomology :
    FinitelyGeneratedHomologySpace RealProjectivePlane := by
  have hpcRP2 : PathConnectedSpace RealProjectivePlane :=
    ⟨RealProjectivePlane.nonempty, RealProjectivePlane.pathPreconnectedSpace.joined⟩
  have hpcC : PathConnectedSpace Circle := by
    have : PathConnectedSpace (EuclSphere 1) := euclSphere_pathConnected 0
    exact pathConnectedSpace_of_homotopyEquiv circleHomeomorphEuclSphereOne.toHomotopyEquiv
  have hpcUV : PathConnectedSpace (rp2OpenU ∩ rp2OpenV : Set RealProjectivePlane) :=
    pathConnectedSpace_of_homotopyEquiv rp2InterHomotopyEquivCircle
  have : ContractibleSpace (rp2OpenU : Set RealProjectivePlane) := rp2OpenU_contractible
  refine ⟨⟨2, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · match n, hn with
    | 2, _ => exact singularHomology_rp2_two_int_subsingleton
    | k + 3, _ => exact singularHomology_rp2_subsingleton_ge_three ℤ (by omega)
  · match n with
    | 0 =>
      exact Module.Finite.equiv
        (pathConnectedSingularHomologyZeroEquiv (X := RealProjectivePlane) ℤ).symm
    | 1 =>
      have hUsub : Subsingleton (SingularHomology ℤ (rp2OpenU : Set RealProjectivePlane) 1) :=
        contractible_singularHomology_subsingleton ℤ le_rfl
      have : Module.Finite ℤ (SingularHomology ℤ Circle 1) :=
        Module.Finite.equiv (singularHomologyCircleEquiv ℤ).2.1.symm
      have : Module.Finite ℤ (SingularHomology ℤ (rp2OpenV : Set RealProjectivePlane) 1) :=
        Module.Finite.equiv
          (homotopyEquivSingularHomologyEquiv ℤ rp2OpenVHomotopyEquivCircle 1).symm
      refine Module.Finite.of_surjective
        (f := (singularHomologyMap ℤ (mvInclVToX rp2OpenV) 1).hom) fun z ↦ ?_
      obtain ⟨⟨u, v⟩, huv⟩ := mayerVietorisOut_one_surjective_of_pathConnected_inter ℤ
        isOpen_rp2OpenU isOpen_rp2OpenV rp2OpenU_union_rp2OpenV z
      refine ⟨v, ?_⟩
      have hu0 : u = 0 := @Subsingleton.elim _ hUsub u 0
      rw [← huv, hu0, mayerVietorisOut_apply, map_zero, zero_add]
    | 2 =>
      exact @module_finite_of_subsingleton ℤ _ _ _ _ singularHomology_rp2_two_int_subsingleton
    | k + 3 =>
      exact @module_finite_of_subsingleton ℤ _ _ _ _
        (singularHomology_rp2_subsingleton_ge_three ℤ (by omega))

end RP2Homology

/-! #### Section 4C: Mayer–Vietoris homology of `ℝP³` -/

section RP3Homology

/-- Two-sheeted covering quotient `EuclSphere 3 → RealProjectiveThreeSpace` obtained by composing
the inverse of `threeSphereHomeomorphEuclSphere3` with `threeSphereToRP3`. -/
def qRP3 : EuclSphere 3 → RealProjectiveThreeSpace :=
  threeSphereToRP3 ∘ threeSphereHomeomorphEuclSphere3.symm

/-- `qRP3` is continuous. -/
lemma continuous_qRP3 : Continuous qRP3 :=
  continuous_quotient_mk'.comp threeSphereHomeomorphEuclSphere3.symm.continuous

/-- `qRP3` is surjective. -/
lemma surjective_qRP3 : Surjective qRP3 :=
  QuotientGroup.mk_surjective.comp threeSphereHomeomorphEuclSphere3.symm.surjective

/-- `qRP3` is an open map. -/
lemma isOpenMap_qRP3 : IsOpenMap qRP3 :=
  isCoveringMap_threeSphereToRP3.isOpenMap.comp threeSphereHomeomorphEuclSphere3.symm.isOpenMap

/-- `qRP3` is a quotient map. -/
lemma isQuotientMap_qRP3 : IsQuotientMap qRP3 :=
  isOpenMap_qRP3.isQuotientMap continuous_qRP3 surjective_qRP3

/-- Two points of `EuclSphere 3` have the same `qRP3`-image iff they are equal or antipodal. -/
lemma qRP3_eq_iff (x y : EuclSphere 3) :
    qRP3 x = qRP3 y ↔ x.val = y.val ∨ x.val = -y.val := by
  change threeSphereToRP3 (threeSphereHomeomorphEuclSphere3.symm x) =
      threeSphereToRP3 (threeSphereHomeomorphEuclSphere3.symm y) ↔ _
  rw [threeSphereToRP3_eq_iff]
  have hval : ∀ z : EuclSphere 3,
      (threeSphereHomeomorphEuclSphere3.symm z).val =
        Quaternion.linearIsometryEquivTuple.symm z.val := fun _ ↦ rfl
  constructor
  · rintro (h | h)
    · left
      exact congrArg Subtype.val (threeSphereHomeomorphEuclSphere3.symm.injective h)
    · right
      rw [hval, hval, ← map_neg] at h
      exact Quaternion.linearIsometryEquivTuple.symm.injective h
  · rintro (h | h)
    · left
      exact congrArg threeSphereHomeomorphEuclSphere3.symm (Subtype.ext h)
    · right
      rw [hval, hval, h, map_neg]

/-- Sign-invariant quadratic coordinates `x_i * x_j` on `ℝP³`. -/
noncomputable def rp3Proj (p : RealProjectiveThreeSpace) (i j : Fin 4) : ℝ :=
  (surjective_qRP3 p).choose.val i * (surjective_qRP3 p).choose.val j

/-- Evaluation of `rp3Proj` on `qRP3 x`. -/
lemma rp3Proj_qRP3 (x : EuclSphere 3) (i j : Fin 4) :
    rp3Proj (qRP3 x) i j = x.val i * x.val j := by
  dsimp only [rp3Proj]
  have h := (qRP3_eq_iff (surjective_qRP3 (qRP3 x)).choose x).mp
    (surjective_qRP3 (qRP3 x)).choose_spec
  rcases h with h | h
  · rw [h]
  · rw [h]; simp

/-- Each coordinate `rp3Proj · i j` is continuous on `ℝP³`. -/
lemma continuous_rp3Proj (i j : Fin 4) :
    Continuous (fun p : RealProjectiveThreeSpace ↦ rp3Proj p i j) := by
  rw [isQuotientMap_qRP3.continuous_iff]
  have hfun : (fun p ↦ rp3Proj p i j) ∘ qRP3 = fun x : EuclSphere 3 ↦ x.val i * x.val j := by
    funext x; exact rp3Proj_qRP3 x i j
  rw [hfun]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).comp continuous_subtype_val).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) j).comp continuous_subtype_val)

/-- Affine chart `U = {[x₀ : x₁ : x₂ : x₃] ∈ ℝP³ | x₃ ≠ 0} ≃ₜ ℝ³`. -/
def rp3OpenU : Set RealProjectiveThreeSpace :=
  { p | 0 < rp3Proj p 3 3 }

/-- Open neighbourhood `V = {[x₀ : x₁ : x₂ : x₃] ∈ ℝP³ | x₀² + x₁² + x₂² > 0}` of `ℝP² ⊂ ℝP³`. -/
def rp3OpenV : Set RealProjectiveThreeSpace :=
  { p | 0 < rp3Proj p 0 0 + rp3Proj p 1 1 + rp3Proj p 2 2 }

private lemma isOpen_rp3OpenU : IsOpen rp3OpenU :=
  isOpen_lt continuous_const (continuous_rp3Proj 3 3)

private lemma isOpen_rp3OpenV : IsOpen rp3OpenV :=
  isOpen_lt continuous_const
    (((continuous_rp3Proj 0 0).add (continuous_rp3Proj 1 1)).add (continuous_rp3Proj 2 2))

private lemma rp3OpenU_union_rp3OpenV : rp3OpenU ∪ rp3OpenV = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := surjective_qRP3 p
  have hnorm : ‖x.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.property]; norm_num
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  change 0 < rp3Proj (qRP3 x) 3 3 ∨
    0 < rp3Proj (qRP3 x) 0 0 + rp3Proj (qRP3 x) 1 1 + rp3Proj (qRP3 x) 2 2
  rw [rp3Proj_qRP3, rp3Proj_qRP3, rp3Proj_qRP3, rp3Proj_qRP3]
  by_cases h3 : x.val 3 = 0
  · right; rw [h3] at hnorm; nlinarith
  · left; exact mul_self_pos.mpr h3

/-- Auxiliary map `ℝ³ → S³` sending `y` to `(y₀, y₁, y₂, 1) / ‖(y₀, y₁, y₂, 1)‖`. -/
noncomputable def eucl3ToSphere3 (y : EuclideanSpace ℝ (Fin 3)) : EuclSphere 3 :=
  let v : EuclideanSpace ℝ (Fin 4) := !₂[y 0, y 1, y 2, 1]
  have hv : v ≠ 0 := fun h0 ↦ by
    have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 3) h0
    simp [v] at h3
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

/-- `eucl3ToSphere3` is continuous. -/
lemma continuous_eucl3ToSphere3 : Continuous eucl3ToSphere3 := by
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun y ↦ !₂[y 0, y 1, y 2, 1]
  have hv_cont : Continuous v := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
    · exact continuous_const
  have hv_ne : ∀ y, ‖v y‖ ≠ 0 := fun y ↦ norm_ne_zero_iff.mpr fun h0 ↦ by
    have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 3) h0
    simp [v] at h3
  exact ((hv_cont.norm.inv₀ hv_ne).smul hv_cont).subtype_mk _

/-- Explicit homeomorphism `rp3OpenU ≃ₜ EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def rp3OpenUHomeomorph :
    (rp3OpenU : Set RealProjectiveThreeSpace) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := WithLp.toLp 2 fun i : Fin 3 ↦ rp3Proj p.val i.castSucc 3 / rp3Proj p.val 3 3
  invFun y := ⟨qRP3 (eucl3ToSphere3 y), by
    change 0 < rp3Proj (qRP3 (eucl3ToSphere3 y)) 3 3
    rw [rp3Proj_qRP3]
    have hne : (eucl3ToSphere3 y).val 3 ≠ 0 := by
      dsimp only [eucl3ToSphere3]
      have hv : (!₂[y 0, y 1, y 2, 1] : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h0 ↦ by
        have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 3) h0; simp at h3
      simp [norm_ne_zero_iff.mpr hv]
    exact mul_self_pos.mpr hne⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := surjective_qRP3 p
    have hx3_ne : x.val 3 ≠ 0 := by
      intro h0
      have hp' : 0 < rp3Proj (qRP3 x) 3 3 := hp
      rw [rp3Proj_qRP3, h0, mul_zero] at hp'
      exact lt_irrefl 0 hp'
    change qRP3 (eucl3ToSphere3 _) = qRP3 x
    rw [qRP3_eq_iff]
    set y : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i : Fin 3 ↦ rp3Proj (qRP3 x) i.castSucc 3 / rp3Proj (qRP3 x) 3 3
    have hyi : ∀ i : Fin 3, y i = x.val i.castSucc / x.val 3 := fun i ↦ by
      change rp3Proj (qRP3 x) i.castSucc 3 / rp3Proj (qRP3 x) 3 3 = _
      rw [rp3Proj_qRP3, rp3Proj_qRP3]
      field_simp [hx3_ne]
    have hv_eq : (!₂[y 0, y 1, y 2, 1] : EuclideanSpace ℝ (Fin 4)) = (x.val 3)⁻¹ • x.val := by
      ext i
      fin_cases i
      · simp [hyi 0, div_eq_inv_mul]
      · simp [hyi 1, div_eq_inv_mul]
      · simp [hyi 2, div_eq_inv_mul]
      · simp [inv_mul_cancel₀ hx3_ne]
    have hnorm_v : ‖(!₂[y 0, y 1, y 2, 1] : EuclideanSpace ℝ (Fin 4))‖ = |x.val 3|⁻¹ := by
      rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_inv, mem_sphere_zero_iff_norm.mp x.property,
        mul_one]
    change ‖(!₂[y 0, y 1, y 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
        (!₂[y 0, y 1, y 2, 1] : EuclideanSpace ℝ (Fin 4)) = x.val ∨
      ‖(!₂[y 0, y 1, y 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
        (!₂[y 0, y 1, y 2, 1] : EuclideanSpace ℝ (Fin 4)) = -x.val
    rw [hnorm_v, inv_inv, hv_eq, smul_smul]
    rcases lt_or_gt_of_ne hx3_ne with hneg | hpos
    · right
      rw [abs_of_neg hneg, neg_mul, mul_inv_cancel₀ hx3_ne, neg_one_smul]
    · left
      rw [abs_of_pos hpos, mul_inv_cancel₀ hx3_ne, one_smul]
  right_inv y := by
    ext i
    change rp3Proj (qRP3 (eucl3ToSphere3 y)) i.castSucc 3 /
      rp3Proj (qRP3 (eucl3ToSphere3 y)) 3 3 = y i
    rw [rp3Proj_qRP3, rp3Proj_qRP3]
    dsimp only [eucl3ToSphere3]
    have hnorm_ne : ‖(!₂[y 0, y 1, y 2, 1] : EuclideanSpace ℝ (Fin 4))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 ↦ by
        have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 3) h0; simp at h3
    fin_cases i <;> (simp; field_simp [hnorm_ne])
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact ((continuous_rp3Proj i.castSucc 3).comp continuous_subtype_val).div
      ((continuous_rp3Proj 3 3).comp continuous_subtype_val) fun p ↦ ne_of_gt p.property
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_qRP3.comp continuous_eucl3ToSphere3) _

/-- Underlying point of `rp3OpenUHomeomorph.symm y`. -/
lemma rp3OpenUHomeomorph_symm_val (y : EuclideanSpace ℝ (Fin 3)) :
    (rp3OpenUHomeomorph.symm y).val = qRP3 (eucl3ToSphere3 y) := rfl

private lemma rp3OpenU_contractible : ContractibleSpace (rp3OpenU : Set RealProjectiveThreeSpace) :=
  rp3OpenUHomeomorph.toHomotopyEquiv.contractibleSpace

/-- Quotient map from `qRP3 ⁻¹' rp3OpenV ⊆ S³` onto `rp3OpenV`. -/
private lemma rp3OpenV_quotient_helpers :
    ∃ (qV : (qRP3 ⁻¹' rp3OpenV : Set (EuclSphere 3)) → (rp3OpenV : Set RealProjectiveThreeSpace)),
      (∀ x, (qV x).val = qRP3 x.val) ∧ Continuous qV ∧ Surjective qV ∧ IsOpenMap qV := by
  let S3V : Set (EuclSphere 3) := qRP3 ⁻¹' rp3OpenV
  have hS3V_open : IsOpen S3V := isOpen_rp3OpenV.preimage continuous_qRP3
  let qV : S3V → rp3OpenV := fun x ↦ ⟨qRP3 x.val, x.property⟩
  refine ⟨qV, fun _ ↦ rfl, (continuous_qRP3.comp continuous_subtype_val).subtype_mk _, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := surjective_qRP3 p
    exact ⟨⟨x, hp⟩, rfl⟩
  · intro W hWo
    obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.mp hWo
    have himg : Subtype.val '' (qV '' ((Subtype.val : S3V → EuclSphere 3) ⁻¹' W')) =
        qRP3 '' (W' ∩ S3V) := by
      ext p
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨_, ⟨⟨x, hxV⟩, hxW', rfl⟩, rfl⟩
        exact ⟨x, ⟨hxW', hxV⟩, rfl⟩
      · rintro ⟨x, ⟨hxW', hxV⟩, rfl⟩
        exact ⟨⟨qRP3 x, hxV⟩, ⟨⟨x, hxV⟩, hxW', rfl⟩, rfl⟩
    rw [isOpen_induced_iff]
    refine ⟨qRP3 '' (W' ∩ S3V), isOpenMap_qRP3 _ (hW'o.inter hS3V_open), ?_⟩
    ext p
    simp only [Set.mem_preimage, ← himg, Set.mem_image, Subtype.val_injective.eq_iff,
      exists_eq_right]
    rfl

/-- Nonvanishing of the first three coordinates of a point in `qRP3 ⁻¹' rp3OpenV`. -/
lemma rp3_vec3_ne_zero {x : EuclSphere 3} (hx : qRP3 x ∈ rp3OpenV) :
    (!₂[x.val 0, x.val 1, x.val 2] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h0
  have h00 : x.val 0 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
  have h01 : x.val 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
  have h02 : x.val 2 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
  have hp : 0 < rp3Proj (qRP3 x) 0 0 + rp3Proj (qRP3 x) 1 1 + rp3Proj (qRP3 x) 2 2 := hx
  rw [rp3Proj_qRP3, rp3Proj_qRP3, rp3Proj_qRP3, h00, h01, h02] at hp
  norm_num at hp

/-- Continuous projection `rp3OpenV → RealProjectivePlane` dropping the last homogeneous
coordinate. -/
noncomputable def rp3OpenVToRP2 :
    C((rp3OpenV : Set RealProjectiveThreeSpace), RealProjectivePlane) :=
  let S3V : Set (EuclSphere 3) := qRP3 ⁻¹' rp3OpenV
  have hqV_surj : ∀ p : (rp3OpenV : Set RealProjectiveThreeSpace), ∃ x : S3V, qRP3 x.val = p.val :=
    fun p ↦ by
      obtain ⟨x, hx⟩ := surjective_qRP3 p.val
      exact ⟨⟨x, by simp [S3V, hx]⟩, hx⟩
  let f (p : (rp3OpenV : Set RealProjectiveThreeSpace)) : RealProjectivePlane :=
    let x := (hqV_surj p).choose
    Projectivization.mk ℝ !₂[x.val.val 0, x.val.val 1, x.val.val 2]
      (rp3_vec3_ne_zero x.property)
  have hf_eq : ∀ x : S3V, f ⟨qRP3 x.val, x.property⟩ =
      Projectivization.mk ℝ !₂[x.val.val 0, x.val.val 1, x.val.val 2]
        (rp3_vec3_ne_zero x.property) := by
    intro x
    dsimp only [f]
    have hsp := (qRP3_eq_iff (hqV_surj ⟨qRP3 x.val, x.property⟩).choose.val x.val).mp
      (hqV_surj ⟨qRP3 x.val, x.property⟩).choose_spec
    rcases hsp with h | h
    · have : (hqV_surj ⟨qRP3 x.val, x.property⟩).choose = x := Subtype.ext (Subtype.ext h)
      rw [this]
    · rw [Projectivization.mk_eq_mk_iff']
      refine ⟨-1, ?_⟩
      have hi : ∀ i : Fin 4,
          (hqV_surj ⟨qRP3 x.val, x.property⟩).choose.val.val i = -x.val.val i :=
        fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v i) h
      ext i
      fin_cases i <;> simp [hi]
  have hf_cont : Continuous f := by
    obtain ⟨qV, hqV_val, hqV_cont, hqV_surj', hqV_open⟩ := rp3OpenV_quotient_helpers
    have hqV_quot : IsQuotientMap qV := hqV_open.isQuotientMap hqV_cont hqV_surj'
    rw [hqV_quot.continuous_iff]
    have hfun : f ∘ qV = fun x : S3V ↦
        Projectivization.mk ℝ !₂[x.val.val 0, x.val.val 1, x.val.val 2]
          (rp3_vec3_ne_zero x.property) := by
      funext x
      have hqx : qV x = ⟨qRP3 x.val, x.property⟩ := Subtype.ext (hqV_val x)
      rw [Function.comp_apply, hqx, hf_eq]
    rw [hfun]
    refine Projectivization.continuous_mk ?_ (fun x ↦ rp3_vec3_ne_zero x.property)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).comp
        (continuous_subtype_val.comp continuous_subtype_val)
  ⟨f, hf_cont⟩

private lemma rp3OpenVToRP2_apply_qRP3 (x : EuclSphere 3) (hx : qRP3 x ∈ rp3OpenV) :
    rp3OpenVToRP2 ⟨qRP3 x, hx⟩ =
      Projectivization.mk ℝ !₂[x.val 0, x.val 1, x.val 2] (rp3_vec3_ne_zero hx) := by
  dsimp only [rp3OpenVToRP2, ContinuousMap.coe_mk]
  generalize_proofs hsurj hne1
  have hsp := (qRP3_eq_iff hsurj.choose.val x).mp hsurj.choose_spec
  rcases hsp with h | h
  · have hi : ∀ i : Fin 4, hsurj.choose.val.val i = x.val i :=
      fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v i) h
    congr 1; ext i; fin_cases i <;> simp [hi]
  · rw [Projectivization.mk_eq_mk_iff']
    refine ⟨-1, ?_⟩
    have hi : ∀ i : Fin 4, hsurj.choose.val.val i = -x.val i :=
      fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v i) h
    ext i; fin_cases i <;> simp [hi]

/-- Equatorial inclusion `RealProjectivePlane → rp3OpenV` sending
`[x₀ : x₁ : x₂] ↦ [x₀ : x₁ : x₂ : 0]`. -/
noncomputable def rp2ToRP3OpenV :
    C(RealProjectivePlane, (rp3OpenV : Set RealProjectiveThreeSpace)) :=
  let lift (x : EuclSphere 2) : EuclSphere 3 :=
    ⟨!₂[x.val 0, x.val 1, x.val 2, 0], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(!₂[x.val 0, x.val 1, x.val 2, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
        have hx := mem_sphere_zero_iff_norm.mp x.property
        have hx2 : ‖x.val‖ ^ 2 = 1 := by rw [hx]; norm_num
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hx2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, norm_zero, zero_pow,
          Ne, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero]
        exact hx2
      nlinarith [norm_nonneg (!₂[x.val 0, x.val 1, x.val 2, 0] : EuclideanSpace ℝ (Fin 4))]⟩
  have hlift_mem : ∀ x : EuclSphere 2, qRP3 (lift x) ∈ rp3OpenV := fun x ↦ by
    change 0 < rp3Proj (qRP3 (lift x)) 0 0 + rp3Proj (qRP3 (lift x)) 1 1 +
      rp3Proj (qRP3 (lift x)) 2 2
    rw [rp3Proj_qRP3, rp3Proj_qRP3, rp3Proj_qRP3]
    have hx2 : ‖x.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.property]; norm_num
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hx2
    simp only [Real.norm_eq_abs, sq_abs] at hx2
    simp only [lift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith
  let g (p : RealProjectivePlane) : (rp3OpenV : Set RealProjectiveThreeSpace) :=
    ⟨qRP3 (lift (RealProjectivePlane.surjective_ofSphere p).choose), hlift_mem _⟩
  have hg_eq : ∀ x : EuclSphere 2, g (RealProjectivePlane.ofSphere x) =
      ⟨qRP3 (lift x), hlift_mem x⟩ := fun x ↦ by
    apply Subtype.ext
    change qRP3 (lift (RealProjectivePlane.surjective_ofSphere
      (RealProjectivePlane.ofSphere x)).choose) = qRP3 (lift x)
    rw [qRP3_eq_iff]
    have hsp := (RealProjectivePlane.ofSphere_eq_iff
      (RealProjectivePlane.surjective_ofSphere (RealProjectivePlane.ofSphere x)).choose x).mp
      (RealProjectivePlane.surjective_ofSphere (RealProjectivePlane.ofSphere x)).choose_spec
    rcases hsp with h | h
    · left; rw [h]
    · right
      have hi : ∀ i : Fin 3,
          (RealProjectivePlane.surjective_ofSphere (RealProjectivePlane.ofSphere x)).choose.val i =
            -x.val i := fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h
      ext i; fin_cases i <;> simp [lift, hi]
  have hg_cont : Continuous g := by
    have hquot : IsQuotientMap RealProjectivePlane.ofSphere :=
      isCoveringMap_ofSphere.isOpenMap.isQuotientMap RealProjectivePlane.continuous_ofSphere
        RealProjectivePlane.surjective_ofSphere
    rw [hquot.continuous_iff]
    have hfun : g ∘ RealProjectivePlane.ofSphere = fun x ↦ ⟨qRP3 (lift x), hlift_mem x⟩ := by
      funext x; exact hg_eq x
    rw [hfun]
    refine (continuous_qRP3.comp ?_).subtype_mk hlift_mem
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).subtype_mk _
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val
    · exact continuous_const
  ⟨g, hg_cont⟩

private lemma rp2ToRP3OpenV_apply_ofSphere (x : EuclSphere 2) :
    (rp2ToRP3OpenV (RealProjectivePlane.ofSphere x)).val =
      qRP3 ⟨!₂[x.val 0, x.val 1, x.val 2, 0], by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(!₂[x.val 0, x.val 1, x.val 2, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
          have hx2 : ‖x.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.property]; norm_num
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hx2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, norm_zero, zero_pow,
            Ne, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero]
          exact hx2
        nlinarith [norm_nonneg (!₂[x.val 0, x.val 1, x.val 2, 0] : EuclideanSpace ℝ (Fin 4))]⟩ := by
  dsimp only [rp2ToRP3OpenV, ContinuousMap.coe_mk]
  rw [qRP3_eq_iff]
  have hsp := (RealProjectivePlane.ofSphere_eq_iff
    (RealProjectivePlane.surjective_ofSphere (RealProjectivePlane.ofSphere x)).choose x).mp
    (RealProjectivePlane.surjective_ofSphere (RealProjectivePlane.ofSphere x)).choose_spec
  rcases hsp with h | h
  · left; rw [h]
  · right
    have hi : ∀ i : Fin 3,
        (RealProjectivePlane.surjective_ofSphere (RealProjectivePlane.ofSphere x)).choose.val i =
          -x.val i := fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h
    ext i; fin_cases i <;> simp [hi]

/-- Right inverse showing `rp3OpenVToRP2 ∘ rp2ToRP3OpenV = id`. -/
lemma rp3OpenVToRP2_comp_rp2ToRP3OpenV :
    rp3OpenVToRP2.comp rp2ToRP3OpenV = ContinuousMap.id RealProjectivePlane := by
  apply ContinuousMap.ext
  intro p
  obtain ⟨x, rfl⟩ := RealProjectivePlane.surjective_ofSphere p
  change rp3OpenVToRP2 (rp2ToRP3OpenV (RealProjectivePlane.ofSphere x)) =
    RealProjectivePlane.ofSphere x
  have hval := rp2ToRP3OpenV_apply_ofSphere x
  have hmem := (rp2ToRP3OpenV (RealProjectivePlane.ofSphere x)).property
  rw [show rp2ToRP3OpenV (RealProjectivePlane.ofSphere x) =
      ⟨qRP3 _, by rw [← hval]; exact hmem⟩ from Subtype.ext hval,
    rp3OpenVToRP2_apply_qRP3]
  change Projectivization.mk ℝ !₂[x.val 0, x.val 1, x.val 2] _ =
    Projectivization.mk ℝ x.val _
  congr 1; ext i; fin_cases i <;> simp

/-- Straight-line deformation retraction of `rp3OpenV` onto `ℝP² ⊂ ℝP³`. -/
lemma rp3OpenV_deformation_homotopic :
    ContinuousMap.Homotopic (rp2ToRP3OpenV.comp rp3OpenVToRP2)
      (ContinuousMap.id (rp3OpenV : Set RealProjectiveThreeSpace)) := by
  obtain ⟨qV, hqV_val, hqV_cont, hqV_surj, hqV_open⟩ := rp3OpenV_quotient_helpers
  let S3V : Set (EuclSphere 3) := qRP3 ⁻¹' rp3OpenV
  let pqV : I × S3V → I × rp3OpenV := Prod.map id qV
  have hpqV_quot : IsQuotientMap pqV :=
    (IsOpenMap.id.prodMap hqV_open).isQuotientMap (continuous_id.prodMap hqV_cont)
      (surjective_id.prodMap hqV_surj)
  let rawV (p : I × S3V) : EuclideanSpace ℝ (Fin 4) :=
    !₂[p.2.val.val 0, p.2.val.val 1, p.2.val.val 2, (1 - (p.1 : ℝ)) * p.2.val.val 3]
  have hrawV_ne : ∀ p : I × S3V, rawV p ≠ 0 := fun p h0 ↦ by
    apply rp3_vec3_ne_zero p.2.property
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v i.castSucc) h0
    fin_cases i <;> simpa [rawV] using hi
  have hrawV_cont : Continuous rawV := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  let unitV (p : I × S3V) : EuclSphere 3 :=
    ⟨‖rawV p‖⁻¹ • rawV p, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hrawV_ne p))]⟩
  have hunitV_cont : Continuous unitV :=
    ((hrawV_cont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (hrawV_ne p)).smul hrawV_cont).subtype_mk _
  let Hlift (p : I × S3V) : RealProjectiveThreeSpace := qRP3 (unitV p)
  have hHlift_mem : ∀ p : I × S3V, Hlift p ∈ rp3OpenV := fun p ↦ by
    change 0 < rp3Proj (qRP3 (unitV p)) 0 0 + rp3Proj (qRP3 (unitV p)) 1 1 +
      rp3Proj (qRP3 (unitV p)) 2 2
    rw [rp3Proj_qRP3, rp3Proj_qRP3, rp3Proj_qRP3]
    have hinv_pos : 0 < ‖rawV p‖⁻¹ ^ 2 :=
      sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hrawV_ne p)))
    have hpos3 : 0 < p.2.val.val 0 ^ 2 + p.2.val.val 1 ^ 2 + p.2.val.val 2 ^ 2 := by
      have hp' : 0 < rp3Proj (qRP3 p.2.val) 0 0 + rp3Proj (qRP3 p.2.val) 1 1 +
          rp3Proj (qRP3 p.2.val) 2 2 := p.2.property
      rw [rp3Proj_qRP3, rp3Proj_qRP3, rp3Proj_qRP3] at hp'
      nlinarith
    simp only [unitV, rawV, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hfact : ‖rawV p‖⁻¹ * p.2.val.val 0 * (‖rawV p‖⁻¹ * p.2.val.val 0) +
        ‖rawV p‖⁻¹ * p.2.val.val 1 * (‖rawV p‖⁻¹ * p.2.val.val 1) +
        ‖rawV p‖⁻¹ * p.2.val.val 2 * (‖rawV p‖⁻¹ * p.2.val.val 2) =
        ‖rawV p‖⁻¹ ^ 2 * (p.2.val.val 0 ^ 2 + p.2.val.val 1 ^ 2 + p.2.val.val 2 ^ 2) := by ring
    rw [hfact]
    exact mul_pos hinv_pos hpos3
  have hHlift_const : ∀ p₁ p₂ : I × S3V, pqV p₁ = pqV p₂ → Hlift p₁ = Hlift p₂ := by
    rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ hEq
    rcases Prod.mk.inj hEq with ⟨rfl, hqx⟩
    have hq12 : qRP3 x₁.val = qRP3 x₂.val := by
      have := congrArg Subtype.val hqx; rwa [hqV_val, hqV_val] at this
    rcases (qRP3_eq_iff x₁.val x₂.val).mp hq12 with h | h
    · have : x₁ = x₂ := Subtype.ext (Subtype.ext h)
      subst this; rfl
    · change qRP3 (unitV (t₁, x₁)) = qRP3 (unitV (t₁, x₂))
      rw [qRP3_eq_iff]
      right
      have hraw : rawV (t₁, x₁) = -rawV (t₁, x₂) := by
        have hi : ∀ i : Fin 4, x₁.val.val i = -x₂.val.val i :=
          fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v i) h
        ext i; fin_cases i <;> simp [rawV, hi]
      change ‖rawV (t₁, x₁)‖⁻¹ • rawV (t₁, x₁) = -(‖rawV (t₁, x₂)‖⁻¹ • rawV (t₁, x₂))
      rw [hraw, norm_neg, smul_neg]
  let Hbar (p : I × rp3OpenV) : rp3OpenV :=
    ⟨Hlift (p.1, (hqV_surj p.2).choose), hHlift_mem _⟩
  have hHbar_eq : ∀ (t : I) (x : S3V), Hbar (t, qV x) = ⟨Hlift (t, x), hHlift_mem (t, x)⟩ :=
    fun t x ↦ Subtype.ext (hHlift_const (t, (hqV_surj (qV x)).choose) (t, x)
      (Prod.ext rfl (hqV_surj (qV x)).choose_spec))
  have hHbar_cont : Continuous Hbar := by
    rw [hpqV_quot.continuous_iff]
    have hfun : Hbar ∘ pqV = fun p : I × S3V ↦ ⟨Hlift p, hHlift_mem p⟩ := by
      funext ⟨t, x⟩; exact hHbar_eq t x
    rw [hfun]
    exact (continuous_qRP3.comp hunitV_cont).subtype_mk hHlift_mem
  exact ⟨ContinuousMap.Homotopy.symm
    { toContinuousMap := ⟨Hbar, hHbar_cont⟩
      map_zero_left := fun p ↦ by
        obtain ⟨x, rfl⟩ := hqV_surj p
        rw [hHbar_eq]
        apply Subtype.ext
        rw [ContinuousMap.id_apply, hqV_val]
        change qRP3 (unitV (0, x)) = qRP3 x.val
        have hraw0 : rawV (0, x) = x.val.val := by
          ext i; fin_cases i <;> simp [rawV]
        have hunit0 : unitV (0, x) = x.val := by
          apply Subtype.ext
          change ‖rawV (0, x)‖⁻¹ • rawV (0, x) = x.val.val
          rw [hraw0, mem_sphere_zero_iff_norm.mp x.val.property, inv_one, one_smul]
        rw [hunit0]
      map_one_left := fun p ↦ by
        obtain ⟨x, rfl⟩ := hqV_surj p
        rw [hHbar_eq]
        apply Subtype.ext
        have hqx : qV x = ⟨qRP3 x.val, x.property⟩ := Subtype.ext (hqV_val x)
        rw [ContinuousMap.comp_apply, hqx, rp3OpenVToRP2_apply_qRP3]
        set v3 : EuclideanSpace ℝ (Fin 3) := !₂[x.val.val 0, x.val.val 1, x.val.val 2]
        have hv3_ne : v3 ≠ 0 := rp3_vec3_ne_zero x.property
        let u3 : EuclSphere 2 :=
          ⟨‖v3‖⁻¹ • v3, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv3_ne)]⟩
        have hmk : Projectivization.mk ℝ v3 hv3_ne = RealProjectivePlane.ofSphere u3 := by
          change Projectivization.mk ℝ v3 hv3_ne = Projectivization.mk ℝ (‖v3‖⁻¹ • v3) _
          rw [Projectivization.mk_eq_mk_iff']
          exact ⟨‖v3‖, by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv3_ne), one_smul]⟩
        rw [hmk, rp2ToRP3OpenV_apply_ofSphere u3]
        change qRP3 (unitV (1, x)) = qRP3 _
        congr 1
        apply Subtype.ext
        have hnorm_eq : ‖rawV (1, x)‖ = ‖v3‖ := by
          have hsq : ‖rawV (1, x)‖ ^ 2 = ‖v3‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_three]
            simp [rawV, v3]
          nlinarith [norm_nonneg (rawV (1, x)), norm_nonneg v3]
        ext i
        dsimp only [unitV, u3]
        rw [hnorm_eq]
        fin_cases i <;> simp [rawV, v3] }⟩

/-- Homotopy equivalence `rp3OpenV ≃ₕ RealProjectivePlane`. -/
noncomputable def rp3OpenVHomotopyEquivRP2 :
    ContinuousMap.HomotopyEquiv (rp3OpenV : Set RealProjectiveThreeSpace) RealProjectivePlane :=
  { toFun := rp3OpenVToRP2
    invFun := rp2ToRP3OpenV
    left_inv := rp3OpenV_deformation_homotopic
    right_inv := by rw [rp3OpenVToRP2_comp_rp2ToRP3OpenV] }

/-- Points in `rp3OpenU ∩ rp3OpenV` map to nonzero vectors under `rp3OpenUHomeomorph`. -/
lemma rp3Inter_yOf_ne_zero (p : (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace)) :
    rp3OpenUHomeomorph ⟨p.val, p.property.1⟩ ≠ 0 := by
  intro h0
  have hU := rp3OpenUHomeomorph.symm_apply_apply ⟨p.val, p.property.1⟩
  rw [h0] at hU
  have hpval : p.val = qRP3 (eucl3ToSphere3 0) := by
    rw [← rp3OpenUHomeomorph_symm_val 0]
    exact (congrArg Subtype.val hU).symm
  have hpV : 0 < rp3Proj p.val 0 0 + rp3Proj p.val 1 1 + rp3Proj p.val 2 2 := p.property.2
  rw [hpval, rp3Proj_qRP3, rp3Proj_qRP3, rp3Proj_qRP3] at hpV
  simp [eucl3ToSphere3] at hpV

/-- Homotopy equivalence `(rp3OpenU ∩ rp3OpenV) ≃ₕ EuclSphere 2` (radial projection of
`ℝ³ \ {0}` onto `S²`). -/
noncomputable def rp3InterHomotopyEquivSphere2 :
    ContinuousMap.HomotopyEquiv
      (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace) (EuclSphere 2) := by
  let yOf (p : (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace)) : EuclideanSpace ℝ (Fin 3) :=
    rp3OpenUHomeomorph ⟨p.val, p.property.1⟩
  have hy_cont : Continuous yOf :=
    rp3OpenUHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk fun p ↦ p.property.1)
  have hy_ne : ∀ p, yOf p ≠ 0 := rp3Inter_yOf_ne_zero
  let toFun : C((rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace), EuclSphere 2) :=
    ⟨fun p ↦ ⟨‖yOf p‖⁻¹ • yOf p, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hy_ne p))]⟩,
      by refine Continuous.subtype_mk
          ((hy_cont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (hy_ne p)).smul hy_cont) _⟩
  have hinv_mem : ∀ z : EuclSphere 2,
      (rp3OpenUHomeomorph.symm z.val).val ∈ rp3OpenU ∩ rp3OpenV := by
    intro z
    refine ⟨(rp3OpenUHomeomorph.symm z.val).property, ?_⟩
    rw [rp3OpenUHomeomorph_symm_val]
    change 0 < rp3Proj (qRP3 (eucl3ToSphere3 z.val)) 0 0 +
      rp3Proj (qRP3 (eucl3ToSphere3 z.val)) 1 1 +
      rp3Proj (qRP3 (eucl3ToSphere3 z.val)) 2 2
    rw [rp3Proj_qRP3, rp3Proj_qRP3, rp3Proj_qRP3]
    have hv_ne : (!₂[z.val 0, z.val 1, z.val 2, 1] : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h0 ↦ by
      have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 3) h0; simp at h3
    have hinv_pos : 0 < ‖(!₂[z.val 0, z.val 1, z.val 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ ^ 2 :=
      sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne))
    have hz2 : z.val 0 ^ 2 + z.val 1 ^ 2 + z.val 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp z.property
      have hsq : ‖z.val‖ ^ 2 = 1 := by rw [h]; norm_num
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simp only [eucl3ToSphere3, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hfact :
        ‖(!₂[z.val 0, z.val 1, z.val 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * z.val 0 *
          (‖(!₂[z.val 0, z.val 1, z.val 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * z.val 0) +
        ‖(!₂[z.val 0, z.val 1, z.val 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * z.val 1 *
          (‖(!₂[z.val 0, z.val 1, z.val 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * z.val 1) +
        ‖(!₂[z.val 0, z.val 1, z.val 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * z.val 2 *
          (‖(!₂[z.val 0, z.val 1, z.val 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * z.val 2) =
        ‖(!₂[z.val 0, z.val 1, z.val 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ ^ 2 *
          (z.val 0 ^ 2 + z.val 1 ^ 2 + z.val 2 ^ 2) := by ring
    rw [hfact, hz2, mul_one]
    exact hinv_pos
  let invFun : C(EuclSphere 2, (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace)) :=
    ⟨fun z ↦ ⟨(rp3OpenUHomeomorph.symm z.val).val, hinv_mem z⟩,
      (continuous_subtype_val.comp
        (rp3OpenUHomeomorph.symm.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let scaleY (t : I) (p : (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace)) :
      EuclideanSpace ℝ (Fin 3) :=
    ((1 - (t : ℝ)) + (t : ℝ) / ‖yOf p‖) • yOf p
  have hscale_pos : ∀ (t : I) p, 0 < (1 - (t : ℝ)) + (t : ℝ) / ‖yOf p‖ := fun t p ↦ by
    have hpos : 0 < ‖yOf p‖ := norm_pos_iff.mpr (hy_ne p)
    by_cases ht : (t : ℝ) = 0
    · simp [ht]
    · exact by linarith [div_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) hpos, t.property.2]
  have hscale_mem : ∀ (t : I) p,
      (rp3OpenUHomeomorph.symm (scaleY t p)).val ∈ rp3OpenU ∩ rp3OpenV := by
    intro t p
    refine ⟨(rp3OpenUHomeomorph.symm (scaleY t p)).property, ?_⟩
    rw [rp3OpenUHomeomorph_symm_val]
    have hne : scaleY t p ≠ 0 := smul_ne_zero (hscale_pos t p).ne' (hy_ne p)
    change 0 < rp3Proj (qRP3 (eucl3ToSphere3 (scaleY t p))) 0 0 +
      rp3Proj (qRP3 (eucl3ToSphere3 (scaleY t p))) 1 1 +
      rp3Proj (qRP3 (eucl3ToSphere3 (scaleY t p))) 2 2
    rw [rp3Proj_qRP3, rp3Proj_qRP3, rp3Proj_qRP3]
    set s := scaleY t p
    have hv_ne : (!₂[s 0, s 1, s 2, 1] : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h0 ↦ by
      have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 3) h0; simp at h3
    have hinv_pos : 0 < ‖(!₂[s 0, s 1, s 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ ^ 2 :=
      sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne))
    have hs2 : 0 < s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 := by
      have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 ↦ ℝ) s
      rw [Fin.sum_univ_three] at h2
      simp only [Real.norm_eq_abs, sq_abs] at h2
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]
    simp only [eucl3ToSphere3, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hfact :
        ‖(!₂[s 0, s 1, s 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * s 0 *
          (‖(!₂[s 0, s 1, s 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * s 0) +
        ‖(!₂[s 0, s 1, s 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * s 1 *
          (‖(!₂[s 0, s 1, s 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * s 1) +
        ‖(!₂[s 0, s 1, s 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * s 2 *
          (‖(!₂[s 0, s 1, s 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ * s 2) =
        ‖(!₂[s 0, s 1, s 2, 1] : EuclideanSpace ℝ (Fin 4))‖⁻¹ ^ 2 *
          (s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) := by ring
    rw [hfact]
    exact mul_pos hinv_pos hs2
  have hscale_cont : Continuous (fun q : I × (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace) ↦
      scaleY q.1 q.2) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).div (hy_cont.norm.comp continuous_snd)
        fun q ↦ norm_ne_zero_iff.mpr (hy_ne q.2))).smul (hy_cont.comp continuous_snd)
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := ⟨ContinuousMap.Homotopy.symm
        { toContinuousMap := ⟨fun q ↦ ⟨(rp3OpenUHomeomorph.symm (scaleY q.1 q.2)).val,
              hscale_mem q.1 q.2⟩,
            (continuous_subtype_val.comp (rp3OpenUHomeomorph.symm.continuous.comp
              hscale_cont)).subtype_mk _⟩
          map_zero_left := fun p ↦ by
            apply Subtype.ext; dsimp only
            have h0 : scaleY 0 p = yOf p := by simp [scaleY]
            rw [h0]
            exact congrArg Subtype.val (rp3OpenUHomeomorph.left_inv ⟨p.val, p.property.1⟩)
          map_one_left := fun p ↦ by
            apply Subtype.ext; dsimp only
            have h1 : scaleY 1 p = ‖yOf p‖⁻¹ • yOf p := by
              simp [scaleY, div_eq_inv_mul]
            rw [h1]; rfl }⟩
      right_inv := by
        have hright : toFun.comp invFun = ContinuousMap.id (EuclSphere 2) := by
          apply ContinuousMap.ext; intro z; apply Subtype.ext
          have hyz : yOf (invFun z) = z.val := rp3OpenUHomeomorph.right_inv z.val
          change ‖yOf (invFun z)‖⁻¹ • yOf (invFun z) = z.val
          rw [hyz, mem_sphere_zero_iff_norm.mp z.property, inv_one, one_smul]
        rw [hright] }

/-- For any commutative ring `R` and any `n ≥ 4`, `H_n(ℝP³; R) = 0`. -/
theorem singularHomology_rp3_subsingleton_ge_four (R : Type) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    Subsingleton (SingularHomology R RealProjectiveThreeSpace n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : ContractibleSpace (rp3OpenU : Set RealProjectiveThreeSpace) := rp3OpenU_contractible
  have hUsub :
      Subsingleton (SingularHomology R (rp3OpenU : Set RealProjectiveThreeSpace) (m + 1)) :=
    contractible_singularHomology_subsingleton R (by omega)
  have hVsub :
      Subsingleton (SingularHomology R (rp3OpenV : Set RealProjectiveThreeSpace) (m + 1)) := by
    have : Subsingleton (SingularHomology R RealProjectivePlane (m + 1)) :=
      singularHomology_rp2_subsingleton_ge_three R (by omega)
    exact (homotopyEquivSingularHomologyEquiv R
      rp3OpenVHomotopyEquivRP2 (m + 1)).toEquiv.subsingleton
  have hUVsub :
      Subsingleton (SingularHomology R (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace) m) := by
    have : Subsingleton (SingularHomology R (EuclSphere 2) m) :=
      (singularHomologySphereEquiv R).2.2.2 m (by omega)
    exact (homotopyEquivSingularHomologyEquiv R rp3InterHomotopyEquivSphere2 m).toEquiv.subsingleton
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ z : SingularHomology R RealProjectiveThreeSpace (m + 1), z = 0 by rw [h0 a, h0 b]
  intro z
  have hδ0 :
      mayerVietorisBoundary R isOpen_rp3OpenU isOpen_rp3OpenV rp3OpenU_union_rp3OpenV m z = 0 :=
    @Subsingleton.elim _ hUVsub _ _
  obtain ⟨⟨u, v⟩, huv⟩ :=
    (mayerVietoris_exact_right R isOpen_rp3OpenU isOpen_rp3OpenV rp3OpenU_union_rp3OpenV m z).mp hδ0
  rw [← huv, @Subsingleton.elim _ hUsub u 0, @Subsingleton.elim _ hVsub v 0]
  exact map_zero _

/-- Helper: when `H_2(ℝP²; R) = 0`, we have `H_2(ℝP³; R) = 0` and `H_3(ℝP³; R) ≃ₗ[R] R`. -/
private lemma singularHomology_rp3_two_three_of_rp2 (R : Type) [CommRing R]
    (hRP2_two : Subsingleton (SingularHomology R RealProjectivePlane 2)) :
    Subsingleton (SingularHomology R RealProjectiveThreeSpace 2) ∧
      Nonempty (SingularHomology R RealProjectiveThreeSpace 3 ≃ₗ[R] R) := by
  have : ContractibleSpace (rp3OpenU : Set RealProjectiveThreeSpace) := rp3OpenU_contractible
  have hU2 : Subsingleton (SingularHomology R (rp3OpenU : Set RealProjectiveThreeSpace) 2) :=
    contractible_singularHomology_subsingleton R (by omega)
  have hU3 : Subsingleton (SingularHomology R (rp3OpenU : Set RealProjectiveThreeSpace) 3) :=
    contractible_singularHomology_subsingleton R (by omega)
  have hV2 : Subsingleton (SingularHomology R (rp3OpenV : Set RealProjectiveThreeSpace) 2) :=
    (homotopyEquivSingularHomologyEquiv R rp3OpenVHomotopyEquivRP2 2).toEquiv.subsingleton
  have hV3 : Subsingleton (SingularHomology R (rp3OpenV : Set RealProjectiveThreeSpace) 3) := by
    have : Subsingleton (SingularHomology R RealProjectivePlane 3) :=
      singularHomology_rp2_subsingleton_ge_three R le_rfl
    exact (homotopyEquivSingularHomologyEquiv R rp3OpenVHomotopyEquivRP2 3).toEquiv.subsingleton
  have hUV1 :
      Subsingleton (SingularHomology R (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace) 1) := by
    have : Subsingleton (SingularHomology R (EuclSphere 2) 1) := (singularHomologySphereEquiv R).2.1
    exact (homotopyEquivSingularHomologyEquiv R rp3InterHomotopyEquivSphere2 1).toEquiv.subsingleton
  constructor
  · refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ z : SingularHomology R RealProjectiveThreeSpace 2, z = 0 by rw [h0 a, h0 b]
    intro z
    have hδ0 :
        mayerVietorisBoundary R isOpen_rp3OpenU isOpen_rp3OpenV rp3OpenU_union_rp3OpenV 1 z = 0 :=
      @Subsingleton.elim _ hUV1 _ _
    obtain ⟨⟨u, v⟩, huv⟩ :=
      (mayerVietoris_exact_right R isOpen_rp3OpenU isOpen_rp3OpenV
        rp3OpenU_union_rp3OpenV 1 z).mp hδ0
    rw [← huv, @Subsingleton.elim _ hU2 u 0, @Subsingleton.elim _ hV2 v 0]
    exact map_zero _
  · let δ := mayerVietorisBoundary R isOpen_rp3OpenU isOpen_rp3OpenV rp3OpenU_union_rp3OpenV 2
    have hδ_inj : Function.Injective δ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨⟨u, v⟩, huv⟩ :=
        (mayerVietoris_exact_right R isOpen_rp3OpenU isOpen_rp3OpenV
          rp3OpenU_union_rp3OpenV 2 z).mp hz
      rw [← huv, @Subsingleton.elim _ hU3 u 0, @Subsingleton.elim _ hV3 v 0]
      exact map_zero _
    have hδ_surj : Function.Surjective δ := fun c ↦ by
      have hin0 : mayerVietorisIn R rp3OpenU rp3OpenV 2 c = 0 :=
        Prod.ext (@Subsingleton.elim _ hU2 _ _) (@Subsingleton.elim _ hV2 _ _)
      exact (mayerVietoris_exact_left R isOpen_rp3OpenU isOpen_rp3OpenV
        rp3OpenU_union_rp3OpenV 2 c).mp hin0
    let eδ : SingularHomology R RealProjectiveThreeSpace 3 ≃ₗ[R]
        SingularHomology R (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace) 2 :=
      LinearEquiv.ofBijective δ ⟨hδ_inj, hδ_surj⟩
    exact ⟨eδ.trans ((homotopyEquivSingularHomologyEquiv R rp3InterHomotopyEquivSphere2 2).trans
      (singularHomologySphereEquiv R).2.2.1)⟩

/-- `H_1(ℝP³; ℚ) = 0`. -/
theorem singularHomology_rp3_one_rat_subsingleton :
    Subsingleton (SingularHomology ℚ RealProjectiveThreeSpace 1) := by
  have : ContractibleSpace (rp3OpenU : Set RealProjectiveThreeSpace) := rp3OpenU_contractible
  have hpcS2 : PathConnectedSpace (EuclSphere 2) := euclSphere_pathConnected 1
  have hpcUV : PathConnectedSpace (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace) :=
    pathConnectedSpace_of_homotopyEquiv rp3InterHomotopyEquivSphere2
  have hU1 : Subsingleton (SingularHomology ℚ (rp3OpenU : Set RealProjectiveThreeSpace) 1) :=
    contractible_singularHomology_subsingleton ℚ le_rfl
  have hV1 : Subsingleton (SingularHomology ℚ (rp3OpenV : Set RealProjectiveThreeSpace) 1) := by
    have : Subsingleton (SingularHomology ℚ RealProjectivePlane 1) :=
      realProjectivePlane_rationallyAcyclic.vanish 1 le_rfl
    exact (homotopyEquivSingularHomologyEquiv ℚ rp3OpenVHomotopyEquivRP2 1).toEquiv.subsingleton
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ z : SingularHomology ℚ RealProjectiveThreeSpace 1, z = 0 by rw [h0 a, h0 b]
  intro z
  obtain ⟨⟨u, v⟩, huv⟩ := mayerVietorisOut_one_surjective_of_pathConnected_inter ℚ
    isOpen_rp3OpenU isOpen_rp3OpenV rp3OpenU_union_rp3OpenV z
  rw [← huv, @Subsingleton.elim _ hU1 u 0, @Subsingleton.elim _ hV1 v 0]
  exact map_zero _

/-- `ℝP³` is not rationally acyclic (since `H_3(ℝP³; ℚ) ≃ₗ[ℚ] ℚ` is nontrivial). -/
theorem realProjectiveThreeSpace_not_rationallyAcyclic :
    ¬RationallyAcyclicSpace RealProjectiveThreeSpace := by
  intro h
  have hRP2_two : Subsingleton (SingularHomology ℚ RealProjectivePlane 2) :=
    realProjectivePlane_rationallyAcyclic.vanish 2 (by omega)
  obtain ⟨_, ⟨e3⟩⟩ := singularHomology_rp3_two_three_of_rp2 ℚ hRP2_two
  have hsub : Subsingleton (SingularHomology ℚ RealProjectiveThreeSpace 3) :=
    h.vanish 3 (by omega)
  have hQsub : Subsingleton ℚ := e3.symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- `ℝP³` has Euler characteristic zero (`χ(ℝP³) = 1 - 0 + 0 - 1 = 0`). -/
theorem realProjectiveThreeSpace_eulerCharacteristicZero :
    EulerCharacteristicZeroSpace RealProjectiveThreeSpace := by
  have : PathConnectedSpace (EuclSphere 3) := euclSphere_pathConnected 2
  have hpcS3 : PathConnectedSpace ThreeSphere :=
    pathConnectedSpace_of_homotopyEquiv threeSphereHomeomorphEuclSphere3.toHomotopyEquiv
  have hpcRP3 : PathConnectedSpace RealProjectiveThreeSpace :=
    isQuotientCoveringMap_threeSphereToRP3.toIsQuotientMap.surjective.pathConnectedSpace
      isQuotientCoveringMap_threeSphereToRP3.toIsQuotientMap.continuous
  have hRP2_two : Subsingleton (SingularHomology ℚ RealProjectivePlane 2) :=
    realProjectivePlane_rationallyAcyclic.vanish 2 (by omega)
  obtain ⟨h2, ⟨e3⟩⟩ := singularHomology_rp3_two_three_of_rp2 ℚ hRP2_two
  have h1 : Subsingleton (SingularHomology ℚ RealProjectiveThreeSpace 1) :=
    singularHomology_rp3_one_rat_subsingleton
  refine ⟨4, fun n hn ↦ singularHomology_rp3_subsingleton_ge_four ℚ hn, fun n ↦ ?_, ?_⟩
  · match n with
    | 0 => exact Module.Finite.equiv (pathConnectedSingularHomologyZeroEquiv ℚ).symm
    | 1 => exact @module_finite_of_subsingleton ℚ _ _ _ _ h1
    | 2 => exact @module_finite_of_subsingleton ℚ _ _ _ _ h2
    | 3 => exact Module.Finite.equiv e3.symm
    | k + 4 =>
      exact @module_finite_of_subsingleton ℚ _ _ _ _
        (singularHomology_rp3_subsingleton_ge_four ℚ (by omega))
  · have hfr0 : Module.finrank ℚ (SingularHomology ℚ RealProjectiveThreeSpace 0) = 1 := by
      rw [(pathConnectedSingularHomologyZeroEquiv (X := RealProjectiveThreeSpace) ℚ).finrank_eq,
        Module.finrank_self]
    have hfr1 : Module.finrank ℚ (SingularHomology ℚ RealProjectiveThreeSpace 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hfr2 : Module.finrank ℚ (SingularHomology ℚ RealProjectiveThreeSpace 2) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hfr3 : Module.finrank ℚ (SingularHomology ℚ RealProjectiveThreeSpace 3) = 1 := by
      rw [e3.finrank_eq, Module.finrank_self]
    simp [Finset.sum_range_succ, hfr0, hfr1, hfr2, hfr3]

/-- `ℝP³` has finitely generated integral homology (`FinitelyGeneratedHomologySpace`). -/
theorem realProjectiveThreeSpace_finitelyGeneratedHomology :
    FinitelyGeneratedHomologySpace RealProjectiveThreeSpace := by
  have : PathConnectedSpace (EuclSphere 3) := euclSphere_pathConnected 2
  have hpcS3 : PathConnectedSpace ThreeSphere :=
    pathConnectedSpace_of_homotopyEquiv threeSphereHomeomorphEuclSphere3.toHomotopyEquiv
  have hpcRP3 : PathConnectedSpace RealProjectiveThreeSpace :=
    isQuotientCoveringMap_threeSphereToRP3.toIsQuotientMap.surjective.pathConnectedSpace
      isQuotientCoveringMap_threeSphereToRP3.toIsQuotientMap.continuous
  have hpcS2 : PathConnectedSpace (EuclSphere 2) := euclSphere_pathConnected 1
  have hpcUV : PathConnectedSpace (rp3OpenU ∩ rp3OpenV : Set RealProjectiveThreeSpace) :=
    pathConnectedSpace_of_homotopyEquiv rp3InterHomotopyEquivSphere2
  have : ContractibleSpace (rp3OpenU : Set RealProjectiveThreeSpace) := rp3OpenU_contractible
  obtain ⟨h2, ⟨e3⟩⟩ :=
    singularHomology_rp3_two_three_of_rp2 ℤ singularHomology_rp2_two_int_subsingleton
  refine ⟨⟨4, fun n hn ↦ singularHomology_rp3_subsingleton_ge_four ℤ hn⟩, fun n ↦ ?_⟩
  match n with
  | 0 => exact Module.Finite.equiv (pathConnectedSingularHomologyZeroEquiv ℤ).symm
  | 1 =>
    have hU1 : Subsingleton (SingularHomology ℤ (rp3OpenU : Set RealProjectiveThreeSpace) 1) :=
      contractible_singularHomology_subsingleton ℤ le_rfl
    have : Module.Finite ℤ (SingularHomology ℤ RealProjectivePlane 1) :=
      realProjectivePlane_finitelyGeneratedHomology.fg 1
    have : Module.Finite ℤ (SingularHomology ℤ (rp3OpenV : Set RealProjectiveThreeSpace) 1) :=
      Module.Finite.equiv
        (homotopyEquivSingularHomologyEquiv ℤ rp3OpenVHomotopyEquivRP2 1).symm
    refine Module.Finite.of_surjective
      (f := (singularHomologyMap ℤ (mvInclVToX rp3OpenV) 1).hom) fun z ↦ ?_
    obtain ⟨⟨u, v⟩, huv⟩ := mayerVietorisOut_one_surjective_of_pathConnected_inter ℤ
      isOpen_rp3OpenU isOpen_rp3OpenV rp3OpenU_union_rp3OpenV z
    refine ⟨v, ?_⟩
    rw [← huv, @Subsingleton.elim _ hU1 u 0, mayerVietorisOut_apply, map_zero, zero_add]
  | 2 => exact @module_finite_of_subsingleton ℤ _ _ _ _ h2
  | 3 => exact Module.Finite.equiv e3.symm
  | k + 4 =>
    exact @module_finite_of_subsingleton ℤ _ _ _ _
      (singularHomology_rp3_subsingleton_ge_four ℤ (by omega))

end RP3Homology

/-! ### Part 5: Complete CW-complex and study-property profiles for all 12 landmark spaces -/

open CWComplexes

section LandmarkHelpers

/-- If `p : E → B` is a covering map and `B` is aspherical, then `E` is aspherical. -/
theorem aspherical_of_isCoveringMap_aspherical {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    (hp : IsCoveringMap p) [hB : AsphericalSpace B] : AsphericalSpace E :=
  ⟨fun e n hn ↦ by
    have := hB.out (p e) n hn
    exact (coveringHomotopyGroupEquiv hp e hn).subsingleton⟩

/-- A topological group admits a topological group structure. -/
theorem topologicalGroup_admitsTopologicalGroupStructure (G : Type u)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    AdmitsTopologicalGroupStructure G :=
  ⟨⟨inferInstance, inferInstance⟩⟩

/-- Every topological group is homogeneous (left translations act transitively). -/
theorem topologicalGroup_homogeneous (G : Type u)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    HomogeneousSpace G :=
  ⟨fun x y ↦ ⟨Homeomorph.mulLeft (y * x⁻¹), by simp⟩⟩

/-- Every homogeneous space has finitely many homeomorphism orbits (at most one). -/
theorem homogeneous_finitelyManyOrbits (X : Type u) [TopologicalSpace X]
    [hH : HomogeneousSpace X] : FinitelyManyOrbitsSpace X := by
  refine ⟨?_⟩
  have hsub : Subsingleton (Quotient (homeoOrbitSetoid X)) := ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound (hH.out x y)⟩
  exact Finite.of_subsingleton

/-- A nontrivial topological group is not rigid. -/
theorem topologicalGroup_not_rigid (G : Type u)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [Nontrivial G] :
    ¬RigidSpace G := by
  intro hR
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have heq := hR.out (Homeomorph.mulLeft g)
  have h1 := congrArg (fun f : G ≃ₜ G ↦ f 1) heq
  simp [hg] at h1

/-- A nontrivial topological group does not have the fixed point property. -/
theorem topologicalGroup_not_fixedPointProperty (G : Type u)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [Nontrivial G] :
    ¬FixedPointProperty G := by
  intro hF
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨x, hx⟩ := hF.out (fun y ↦ g * y) (continuous_const.mul continuous_id)
  exact hg (mul_right_cancel (hx.trans (one_mul x).symm))

/-- A nontrivial topological group does not have the homeomorphism fixed point property. -/
theorem topologicalGroup_not_homeomorphismFixedPointProperty (G : Type u)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [Nontrivial G] :
    ¬HomeomorphismFixedPointProperty G := by
  intro hH
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨x, hx⟩ := hH.out (Homeomorph.mulLeft g)
  exact hg (mul_right_cancel (hx.trans (one_mul x).symm))

/-- Helper: a space whose fundamental group at every basepoint is `ℤ/2ℤ` satisfies the six
fundamental-group and integral-`H₁` properties of `ℝP²` and `ℝP³`. -/
private lemma pi1_zmod2_properties {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (hpi1 : ∀ x : X, Nonempty (FundamentalGroup X x ≃* Multiplicative (ZMod 2))) :
    ¬SimplyConnectedSpace X ∧
    AbelianFundamentalGroupSpace X ∧
    FiniteFundamentalGroupSpace X ∧
    FinitelyGeneratedFundamentalGroupSpace X ∧
    ¬TorsionFreeFundamentalGroupSpace X ∧
    ¬TrivialFirstHomologySpace X ∧
    ¬TorsionFreeHomologySpace X ∧
    ¬AcyclicSpace X := by
  have h1ne0 : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
    intro h
    have := congrArg Multiplicative.toAdd h
    exact one_ne_zero this
  have hAb : AbelianFundamentalGroupSpace X := ⟨fun x ↦ by
    obtain ⟨e⟩ := hpi1 x
    intro a b
    apply e.injective
    rw [map_mul, map_mul, mul_comm]⟩
  have hFin : FiniteFundamentalGroupSpace X := ⟨fun x ↦ by
    obtain ⟨e⟩ := hpi1 x
    exact Finite.of_equiv (Multiplicative (ZMod 2)) e.symm.toEquiv⟩
  have hFG : FinitelyGeneratedFundamentalGroupSpace X :=
    finiteFundamentalGroup_finitelyGeneratedFundamentalGroup
  have hnotTFpi1 : ¬TorsionFreeFundamentalGroupSpace X := by
    intro hTF
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨e⟩ := hpi1 x₀
    let g : FundamentalGroup X x₀ := e.symm (Multiplicative.ofAdd (1 : ZMod 2))
    have hg_ne : g ≠ 1 := fun h0 ↦ h1ne0 (by
      have := congrArg e h0
      simp [g] at this)
    have hg_sq : g ^ 2 = 1 := by
      apply e.injective
      rw [map_pow, map_one]
      have heg : e g = Multiplicative.ofAdd (1 : ZMod 2) := e.apply_symm_apply _
      rw [heg]
      apply Multiplicative.toAdd.injective
      decide
    exact hg_ne (hTF.out x₀ g 2 (by norm_num) hg_sq)
  have hnotSC : ¬SimplyConnectedSpace X :=
    fun _ ↦ hnotTFpi1 simplyConnected_torsionFreeFundamentalGroup
  have hH1_equiv : ∀ x₀ : X,
      Nonempty (Multiplicative (ZMod 2) ≃* Multiplicative (SingularHomology ℤ X 1)) := fun x₀ ↦ by
    obtain ⟨e⟩ := hpi1 x₀
    exact ⟨e.symm.trans (CWComplexes.abelianFundamentalGroupMulEquivH1 (X := X) x₀)⟩
  have hnotH1 : ¬TrivialFirstHomologySpace X := by
    intro hT
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨e⟩ := hH1_equiv x₀
    have : Subsingleton (SingularHomology ℤ X 1) := hT.out
    have hsub : Subsingleton (Multiplicative (SingularHomology ℤ X 1)) :=
      Multiplicative.toAdd.subsingleton
    exact h1ne0 (e.injective (@Subsingleton.elim _ hsub _ _))
  have hnotTFH : ¬TorsionFreeHomologySpace X := by
    intro hTF
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨e⟩ := hH1_equiv x₀
    let y : SingularHomology ℤ X 1 :=
      Multiplicative.toAdd (e (Multiplicative.ofAdd (1 : ZMod 2)))
    have hy_ne : y ≠ 0 := fun h0 ↦ h1ne0 (by
      apply e.injective
      rw [e.map_one]
      exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm))
    have h2y : (2 : ℕ) • y = 0 := by
      have hsq : e (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
        rw [← map_pow]
        have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
          apply Multiplicative.toAdd.injective; decide
        rw [h1, map_one]
      have h := congrArg Multiplicative.toAdd hsq
      simpa [y] using h
    exact hy_ne (hTF.out 1 y 2 (by norm_num) h2y)
  have hnotAc : ¬AcyclicSpace X := fun _ ↦ hnotH1 acyclic_trivialFirstHomology
  exact ⟨hnotSC, hAb, hFin, hFG, hnotTFpi1, hnotH1, hnotTFH, hnotAc⟩

/-- Helper: a `ℤ`-module linearly equivalent to `ℤ` is torsion-free. -/
private lemma torsionFree_of_linearEquiv_int {M : Type*} [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] ℤ) : ∀ (x : M) (k : ℕ), k ≠ 0 → k • x = 0 → x = 0 := by
  intro x k hk hkx
  apply e.injective
  rw [map_zero]
  have hmul : (k : ℤ) * e x = 0 := by
    have := congrArg e hkx
    simpa [map_nsmul] using this
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hk)

/-- Helper: a `ℤ`-module linearly equivalent to `ℤ × ℤ` is torsion-free. -/
private lemma torsionFree_of_linearEquiv_int_prod {M : Type*} [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] ℤ × ℤ) : ∀ (x : M) (k : ℕ), k ≠ 0 → k • x = 0 → x = 0 := by
  intro x k hk hkx
  apply e.injective
  rw [map_zero]
  have hpair : k • e x = 0 := by
    have := congrArg e hkx
    simpa [map_nsmul] using this
  have h1 : (k : ℤ) * (e x).1 = 0 := by
    have := congrArg Prod.fst hpair; simpa [nsmul_eq_mul] using this
  have h2 : (k : ℤ) * (e x).2 = 0 := by
    have := congrArg Prod.snd hpair; simpa [nsmul_eq_mul] using this
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hk))
    ((mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr hk))

/-- Helper: any subsingleton additive commutative group is torsion-free. -/
private lemma torsionFree_of_subsingleton {M : Type*} [AddCommGroup M]
    (h : Subsingleton M) : ∀ (x : M) (k : ℕ), k ≠ 0 → k • x = 0 → x = 0 :=
  fun x _ _ _ ↦ @Subsingleton.elim _ h x 0

end LandmarkHelpers

/-! #### 1–6: `Unit`, `unitInterval`, `Set.Ico (0 : ℝ) 1`, `ℝ`, `ℝ × ℝ`, `ClosedHalfPlane` -/

section BasicCWLandmarks

/-- `Unit` (the one-point space) is a CW complex (a single 0-cell). -/
theorem unit_cwComplexSpace : CWComplexSpace Unit := by
  let f0 : PartialEquiv (Fin 0 → ℝ) Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ Fin.elim0
      source := Metric.ball 0 1
      target := Set.univ
      map_source' := fun _ _ ↦ trivial
      map_target' := fun _ _ ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖(Fin.elim0 : Fin 0 → ℝ)‖ = 0 := by simp [Pi.norm_def]
        linarith
      left_inv' := fun v _ ↦ by ext i; exact i.elim0
      right_inv' := fun _ _ ↦ rfl }
  refine ⟨inferInstance, ⟨Topology.CWComplex.mk
    (cell := fun n ↦ match n with | 0 => Unit | _ + 1 => Empty)
    (map := fun n ↦ match n with | 0 => fun _ ↦ f0 | _ + 1 => Empty.elim)
    (source_eq := fun n i ↦ match n, i with | 0, _ => rfl)
    (continuousOn := fun n i ↦ match n, i with | 0, _ => continuousOn_const)
    (continuousOn_symm := fun n i ↦ match n, i with | 0, _ => continuousOn_const)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
      match n, i, m, j with
      | 0, (), 0, () => exact (hne rfl).elim)
    (mapsTo' := fun n i ↦ match n, i with
      | 0, _ => ⟨fun _ ↦ ∅, fun v hv ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hv
          have : ‖v‖ = 0 := by simp [Pi.norm_def]
          linarith⟩)
    (closed' := fun A _ _ ↦ isClosed_discrete A)
    (union' := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨0, (), ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩)⟩⟩

/-- Auxiliary attaching map for the 1-cell of `unitInterval`: `v ↦ (v 0 + 1) / 2`. -/
def unitIntervalCell1 (v : Fin 1 → ℝ) : I :=
  ⟨max 0 (min 1 ((v 0 + 1) / 2)), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Evaluation of `unitIntervalCell1` on the closed unit ball. -/
lemma unitIntervalCell1_apply_of_mem {v : Fin 1 → ℝ} (hv : v ∈ Metric.closedBall 0 1) :
    (unitIntervalCell1 v : ℝ) = (v 0 + 1) / 2 := by
  have h1 : |v 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans (mem_closedBall_zero_iff.mp hv)
  rcases abs_le.mp h1 with ⟨hl, hr⟩
  dsimp only [unitIntervalCell1]
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The unit interval `I = [0, 1]` is a CW complex (two 0-cells `{0}, {1}` and one 1-cell
`(0, 1)`). -/
theorem unitInterval_cwComplexSpace : CWComplexSpace I := by
  let f0 : Bool → PartialEquiv (Fin 0 → ℝ) I := fun b ↦
    { toFun := fun _ ↦ if b then 1 else 0
      invFun := fun _ ↦ Fin.elim0
      source := Metric.ball 0 1
      target := {if b then (1 : I) else 0}
      map_source' := fun _ _ ↦ rfl
      map_target' := fun _ _ ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖(Fin.elim0 : Fin 0 → ℝ)‖ = 0 := by simp [Pi.norm_def]
        linarith
      left_inv' := fun v _ ↦ by ext i; exact i.elim0
      right_inv' := fun _ hx ↦ hx.symm }
  let f1 : PartialEquiv (Fin 1 → ℝ) I :=
    { toFun := unitIntervalCell1
      invFun := fun x _ ↦ 2 * (x : ℝ) - 1
      source := Metric.ball 0 1
      target := {x : I | 0 < (x : ℝ) ∧ (x : ℝ) < 1}
      map_source' := fun v hv ↦ by
        have h1 : |v 0| < 1 := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans_lt (mem_ball_zero_iff.mp hv)
        rcases abs_lt.mp h1 with ⟨hl, hr⟩
        change 0 < (unitIntervalCell1 v : ℝ) ∧ (unitIntervalCell1 v : ℝ) < 1
        rw [unitIntervalCell1_apply_of_mem (Metric.ball_subset_closedBall hv)]
        exact ⟨by linarith, by linarith⟩
      map_target' := fun x hx ↦ by
        rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
        intro i; fin_cases i
        rw [Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      left_inv' := fun v hv ↦ by
        ext i; fin_cases i
        change 2 * (unitIntervalCell1 v : ℝ) - 1 = v 0
        rw [unitIntervalCell1_apply_of_mem (Metric.ball_subset_closedBall hv)]; ring
      right_inv' := fun x hx ↦ by
        apply Subtype.ext
        have hv : (fun _ : Fin 1 ↦ 2 * (x : ℝ) - 1) ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := by
          rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
          intro i; fin_cases i
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [unitIntervalCell1_apply_of_mem hv]; ring }
  have hf1_cont : ContinuousOn f1 (Metric.closedBall 0 1) :=
    ((continuous_const.max (continuous_const.min
      (((continuous_apply 0).add continuous_const).div_const 2))).subtype_mk _).continuousOn
  have hf1_symm_cont : ContinuousOn f1.symm f1.target :=
    (continuous_pi fun _ ↦
      (continuous_const.mul continuous_subtype_val).sub continuous_const).continuousOn
  have hf1_closed : f1 '' Metric.closedBall 0 1 = Set.univ := by
    ext x; simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine ⟨fun _ ↦ 2 * (x : ℝ) - 1, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
    · apply Subtype.ext
      have hv : (fun _ : Fin 1 ↦ 2 * (x : ℝ) - 1) ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
      change (unitIntervalCell1 _ : ℝ) = x
      rw [unitIntervalCell1_apply_of_mem hv]; ring
  refine ⟨inferInstance, ⟨Topology.CWComplex.mk
    (cell := fun n ↦ match n with | 0 => Bool | 1 => Unit | _ + 2 => Empty)
    (map := fun n ↦ match n with | 0 => f0 | 1 => fun _ ↦ f1 | _ + 2 => Empty.elim)
    (source_eq := fun n i ↦ match n, i with | 0, _ => rfl | 1, _ => rfl)
    (continuousOn := fun n i ↦ match n, i with | 0, _ => continuousOn_const | 1, _ => hf1_cont)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => hf1_symm_cont)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
      dsimp only [Function.onFun]
      match n, i, m, j with
      | 0, b₁, 0, b₂ =>
        have hb : b₁ ≠ b₂ := fun h ↦ hne (by subst h; rfl)
        rw [Set.disjoint_left]
        rintro x ⟨_, _, rfl⟩ ⟨_, _, hx⟩
        cases b₁ <;> cases b₂
        · exact hb rfl
        · exact zero_ne_one hx.symm
        · exact zero_ne_one hx
        · exact hb rfl
      | 0, b, 1, () =>
        rw [Set.disjoint_left]
        rintro x ⟨_, _, rfl⟩ ⟨v, hv, hx⟩
        have hmem := f1.map_source hv
        rw [hx] at hmem
        cases b <;> dsimp [f0, f1] at hmem <;> simp at hmem
      | 1, (), 0, b =>
        rw [Set.disjoint_left]
        rintro x ⟨v, hv, rfl⟩ ⟨_, _, hx⟩
        have hmem := f1.map_source hv
        rw [← hx] at hmem
        cases b <;> dsimp [f0, f1] at hmem <;> simp at hmem
      | 1, (), 1, () => exact (hne rfl).elim)
    (mapsTo' := fun n i ↦ match n, i with
      | 0, _ => ⟨fun _ ↦ ∅, fun v hv ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hv
          have : ‖v‖ = 0 := by simp [Pi.norm_def]
          linarith⟩
      | 1, () =>
        ⟨fun m ↦ match m with | 0 => {false, true} | _ + 1 => ∅, fun v hv ↦ by
          have hv1 := mem_sphere_zero_iff_norm.mp hv
          have h1 : |v 0| = 1 := le_antisymm
            (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans_eq hv1)
            (by
              rw [← hv1]
              exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
                fin_cases i; simp [Real.norm_eq_abs])
          have hmem : v ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := Metric.sphere_subset_closedBall hv
          refine Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, ?_⟩
          rcases (abs_eq zero_le_one).mp h1 with hpos | hneg
          · refine Set.mem_iUnion₂.mpr
              ⟨true, by simp, ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
            apply Subtype.ext; change (1 : ℝ) = (unitIntervalCell1 v : ℝ)
            rw [unitIntervalCell1_apply_of_mem hmem, hpos]; norm_num
          · refine Set.mem_iUnion₂.mpr
              ⟨false, by simp, ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
            apply Subtype.ext; change (0 : ℝ) = (unitIntervalCell1 v : ℝ)
            rw [unitIntervalCell1_apply_of_mem hmem, hneg]; norm_num⟩)
    (closed' := fun A _ hA ↦ by
      have h1 : IsClosed (A ∩ f1 '' Metric.closedBall 0 1) := hA 1 ()
      simpa [hf1_closed] using h1)
    (union' := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨1, (), by rw [hf1_closed]; trivial⟩)⟩⟩

/-- The unit interval `I` admits an H-space structure (strong contraction to `0`). -/
theorem unitInterval_admitsHSpaceStructure : AdmitsHSpaceStructure I :=
  admitsHSpaceStructure_of_strongContractible (0 : I)
    { toContinuousMap := ⟨fun p : I × I ↦ p.1 * p.2, continuous_fst.mul continuous_snd⟩
      map_zero_left := fun _ ↦ zero_mul _
      map_one_left := fun _ ↦ one_mul _
      prop' := fun t x hx ↦ by
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact mul_zero t }

/-- The unit interval `I` has covering dimension at most `1`. -/
theorem unitInterval_coveringDimLe_one : CoveringDimLe I 1 :=
  PolishSpaces.unitInterval_dimAtMostOne.out

/-- The unit interval `I` has dimension at most `1` (`DimAtMostOneSpace I`). -/
theorem unitInterval_dimAtMostOne : DimAtMostOneSpace I :=
  PolishSpaces.unitInterval_dimAtMostOne

/-- The unit interval `I` has finitely many homeomorphism orbits. -/
theorem unitInterval_finitelyManyOrbits : FinitelyManyOrbitsSpace I :=
  HomeoGroups.unitInterval_finitelyManyOrbits

/-- The half-open interval `[0, 1)` admits an H-space structure (strong contraction to `0`). -/
theorem halfOpenInterval_admitsHSpaceStructure : AdmitsHSpaceStructure (Set.Ico (0 : ℝ) 1) := by
  let e : Set.Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
  refine admitsHSpaceStructure_of_strongContractible e
    { toContinuousMap := ⟨fun p : I × Set.Ico (0 : ℝ) 1 ↦
          ⟨(p.1 : ℝ) * p.2.val, mul_nonneg p.1.property.1 p.2.property.1,
            by nlinarith [p.1.property.1, p.1.property.2, p.2.property.1, p.2.property.2]⟩,
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
      map_zero_left := fun x ↦ Subtype.ext (zero_mul x.val)
      map_one_left := fun x ↦ Subtype.ext (one_mul x.val)
      prop' := fun t x hx ↦ by
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact Subtype.ext (mul_zero (t : ℝ)) }

/-- Helper: 1-cell attaching map on `ℝ` for the open integer interval `(n, n + 1)`. -/
def realCell1Map (n : ℤ) : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun v := (n : ℝ) + (v 0 + 1) / 2
  invFun x _ := 2 * (x - (n : ℝ)) - 1
  source := Metric.ball 0 1
  target := Set.Ioo (n : ℝ) ((n : ℝ) + 1)
  map_source' v hv := by
    have h1 : |v 0| < 1 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans_lt (mem_ball_zero_iff.mp hv)
    rcases abs_lt.mp h1 with ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  map_target' x hx := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i; fin_cases i
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  left_inv' v _ := by ext i; fin_cases i; dsimp; ring
  right_inv' x _ := by ring

private lemma realCell1Map_image_closedBall (n : ℤ) :
    realCell1Map n '' Metric.closedBall 0 1 = Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 : |v 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans (mem_closedBall_zero_iff.mp hv)
    rcases abs_le.mp h1 with ⟨hl, hr⟩
    exact ⟨by dsimp [realCell1Map]; linarith, by dsimp [realCell1Map]; linarith⟩
  · intro hx
    refine ⟨fun _ ↦ 2 * (x - (n : ℝ)) - 1, ?_, by dsimp [realCell1Map]; ring⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The real line `ℝ` is a CW complex (0-cells `ℤ` and 1-cells `[n, n + 1]` for `n : ℤ`). -/
theorem realLine_cwComplexSpace : CWComplexSpace ℝ := by
  let f0 : ℤ → PartialEquiv (Fin 0 → ℝ) ℝ := fun n ↦
    { toFun := fun _ ↦ (n : ℝ)
      invFun := fun _ ↦ Fin.elim0
      source := Metric.ball 0 1
      target := {(n : ℝ)}
      map_source' := fun _ _ ↦ rfl
      map_target' := fun _ _ ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖(Fin.elim0 : Fin 0 → ℝ)‖ = 0 := by simp [Pi.norm_def]
        linarith
      left_inv' := fun v _ ↦ by ext i; exact i.elim0
      right_inv' := fun _ hx ↦ hx.symm }
  refine ⟨inferInstance, ⟨Topology.CWComplex.mk
    (cell := fun n ↦ match n with | 0 => ℤ | 1 => ℤ | _ + 2 => Empty)
    (map := fun n ↦ match n with | 0 => f0 | 1 => realCell1Map | _ + 2 => Empty.elim)
    (source_eq := fun n i ↦ match n, i with | 0, _ => rfl | 1, _ => rfl)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_const.add
          (((continuous_apply 0).add continuous_const).div_const 2)).continuousOn)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦
          (continuous_const.mul (continuous_id.sub continuous_const)).sub
            continuous_const).continuousOn)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
      dsimp only [Function.onFun]
      match n, i, m, j with
      | 0, k₁, 0, k₂ =>
        have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
        rw [Set.disjoint_left]
        rintro x ⟨_, _, rfl⟩ ⟨_, _, hx⟩
        exact hk (Int.cast_injective hx.symm)
      | 0, k, 1, m =>
        rw [Set.disjoint_left]
        rintro x ⟨_, _, rfl⟩ ⟨v, hv, hx⟩
        have hmem := (realCell1Map m).map_source hv
        rw [hx] at hmem
        dsimp [f0, realCell1Map] at hmem
        have hk1 : (m : ℤ) < (k : ℤ) := by exact_mod_cast hmem.1
        have hk2 : (k : ℤ) < (m : ℤ) + 1 := by exact_mod_cast hmem.2
        exact not_le.mpr hk2 (Int.add_one_le_of_lt hk1)
      | 1, m, 0, k =>
        rw [Set.disjoint_left]
        rintro x ⟨v, hv, rfl⟩ ⟨_, _, hx⟩
        have hmem := (realCell1Map m).map_source hv
        rw [← hx] at hmem
        dsimp [f0, realCell1Map] at hmem
        have hk1 : (m : ℤ) < (k : ℤ) := by exact_mod_cast hmem.1
        have hk2 : (k : ℤ) < (m : ℤ) + 1 := by exact_mod_cast hmem.2
        exact not_le.mpr hk2 (Int.add_one_le_of_lt hk1)
      | 1, m₁, 1, m₂ =>
        have hm : (m₁ : ℤ) ≠ (m₂ : ℤ) := fun h ↦ hne (by subst h; rfl)
        rw [Set.disjoint_left]
        rintro x ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hx⟩
        have h1 := (realCell1Map m₁).map_source hv₁
        have h2 := (realCell1Map m₂).map_source hv₂
        rw [hx] at h2
        dsimp [realCell1Map] at h1 h2
        have h12 : (m₁ : ℤ) < (m₂ : ℤ) + 1 := by exact_mod_cast h1.1.trans h2.2
        have h21 : (m₂ : ℤ) < (m₁ : ℤ) + 1 := by exact_mod_cast h2.1.trans h1.2
        exact hm (le_antisymm (Int.le_of_lt_add_one h12) (Int.le_of_lt_add_one h21)))
    (mapsTo' := fun n i ↦ match n, i with
      | 0, _ => ⟨fun _ ↦ ∅, fun v hv ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hv
          have : ‖v‖ = 0 := by simp [Pi.norm_def]
          linarith⟩
      | 1, k =>
        ⟨fun m ↦ match m with | 0 => {k, k + 1} | _ + 1 => ∅, fun v hv ↦ by
          have hv1 := mem_sphere_zero_iff_norm.mp hv
          have h1 : |v 0| = 1 := le_antisymm
            (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans_eq hv1)
            (by
              rw [← hv1]
              exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
                fin_cases i; simp [Real.norm_eq_abs])
          refine Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, ?_⟩
          rcases (abs_eq zero_le_one).mp h1 with hpos | hneg
          · refine Set.mem_iUnion₂.mpr
              ⟨k + 1, by simp, ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
            dsimp [f0, realCell1Map]; push_cast; linarith
          · refine Set.mem_iUnion₂.mpr ⟨k, by simp, ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
            dsimp [f0, realCell1Map]; linarith⟩)
    (closed' := fun A _ hA ↦ by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      let k : ℤ := ⌊x⌋
      let U : Set ℝ := Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 2)
      have hxU : x ∈ U := ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
      have hcl : ∀ m : ℤ, IsClosed (A ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) := fun m ↦ by
        simpa [realCell1Map_image_closedBall] using hA 1 m
      let F : Set ℝ := (A ∩ Set.Icc ((k - 1 : ℤ) : ℝ) (((k - 1 : ℤ) : ℝ) + 1)) ∪
        (A ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) ∪
        (A ∩ Set.Icc ((k + 1 : ℤ) : ℝ) (((k + 1 : ℤ) : ℝ) + 1))
      have hF_closed : IsClosed F := ((hcl (k - 1)).union (hcl k)).union (hcl (k + 1))
      refine ⟨U ∩ Fᶜ, ?_, isOpen_Ioo.inter hF_closed.isOpen_compl, hxU, fun hxF ↦ ?_⟩
      · rintro y ⟨hyU, hyF⟩ hyA
        apply hyF
        rcases le_or_gt y (k : ℝ) with h1 | h1
        · left; left; exact ⟨hyA, by push_cast; linarith [hyU.1], by push_cast; linarith⟩
        · rcases le_or_gt y ((k : ℝ) + 1) with h2 | h2
          · left; right; exact ⟨hyA, le_of_lt h1, h2⟩
          · right; exact ⟨hyA, by push_cast; linarith, by push_cast; linarith [hyU.2]⟩
      · rcases hxF with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact hx h)
    (union' := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨1, ⌊x⌋, by
        rw [realCell1Map_image_closedBall]
        exact ⟨Int.floor_le x, le_of_lt (Int.lt_floor_add_one x)⟩⟩)⟩⟩

/-- Helper: 1-cell attaching map on `[0, ∞)` for the open interval `(n, n + 1)`. -/
def iciCell1Map (n : ℕ) : PartialEquiv (Fin 1 → ℝ) (Set.Ici (0 : ℝ)) where
  toFun v := ⟨max 0 ((n : ℝ) + (v 0 + 1) / 2), le_max_left 0 _⟩
  invFun x _ := 2 * (x.val - (n : ℝ)) - 1
  source := Metric.ball 0 1
  target := {x : Set.Ici (0 : ℝ) | (n : ℝ) < x.val ∧ x.val < (n : ℝ) + 1}
  map_source' v hv := by
    have h1 : |v 0| < 1 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans_lt (mem_ball_zero_iff.mp hv)
    rcases abs_lt.mp h1 with ⟨hl, hr⟩
    have hnn : 0 ≤ (n : ℝ) + (v 0 + 1) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    change (n : ℝ) < max 0 ((n : ℝ) + (v 0 + 1) / 2) ∧
      max 0 ((n : ℝ) + (v 0 + 1) / 2) < (n : ℝ) + 1
    rw [max_eq_right hnn]
    exact ⟨by linarith, by linarith⟩
  map_target' x hx := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i; fin_cases i
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  left_inv' v hv := by
    have h1 : |v 0| < 1 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans_lt (mem_ball_zero_iff.mp hv)
    rcases abs_lt.mp h1 with ⟨hl, _⟩
    have hnn : 0 ≤ (n : ℝ) + (v 0 + 1) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    ext i; fin_cases i
    change 2 * (max 0 ((n : ℝ) + (v 0 + 1) / 2) - (n : ℝ)) - 1 = v 0
    rw [max_eq_right hnn]; ring
  right_inv' x _ := by
    apply Subtype.ext
    change max 0 ((n : ℝ) + (2 * (x.val - (n : ℝ)) - 1 + 1) / 2) = x.val
    have : (n : ℝ) + (2 * (x.val - (n : ℝ)) - 1 + 1) / 2 = x.val := by ring
    rw [this, max_eq_right x.property]

private lemma iciCell1Map_image_closedBall (n : ℕ) :
    iciCell1Map n '' Metric.closedBall 0 1 =
      {x : Set.Ici (0 : ℝ) | (n : ℝ) ≤ x.val ∧ x.val ≤ (n : ℝ) + 1} := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 : |v 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans (mem_closedBall_zero_iff.mp hv)
    rcases abs_le.mp h1 with ⟨hl, hr⟩
    have hnn : 0 ≤ (n : ℝ) + (v 0 + 1) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    change (n : ℝ) ≤ max 0 ((n : ℝ) + (v 0 + 1) / 2) ∧
      max 0 ((n : ℝ) + (v 0 + 1) / 2) ≤ (n : ℝ) + 1
    rw [max_eq_right hnn]
    exact ⟨by linarith, by linarith⟩
  · intro hx
    refine ⟨fun _ ↦ 2 * (x.val - (n : ℝ)) - 1, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · apply Subtype.ext
      change max 0 ((n : ℝ) + (2 * (x.val - (n : ℝ)) - 1 + 1) / 2) = x.val
      have : (n : ℝ) + (2 * (x.val - (n : ℝ)) - 1 + 1) / 2 = x.val := by ring
      rw [this, max_eq_right x.property]

/-- The closed ray `[0, ∞)` is a CW complex (0-cells `ℕ` and 1-cells `[n, n + 1]` for `n : ℕ`). -/
theorem ici_cwComplexSpace : CWComplexSpace (Set.Ici (0 : ℝ)) := by
  let f0 : ℕ → PartialEquiv (Fin 0 → ℝ) (Set.Ici (0 : ℝ)) := fun n ↦
    { toFun := fun _ ↦ ⟨(n : ℝ), Nat.cast_nonneg n⟩
      invFun := fun _ ↦ Fin.elim0
      source := Metric.ball 0 1
      target := {⟨(n : ℝ), Nat.cast_nonneg n⟩}
      map_source' := fun _ _ ↦ rfl
      map_target' := fun _ _ ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖(Fin.elim0 : Fin 0 → ℝ)‖ = 0 := by simp [Pi.norm_def]
        linarith
      left_inv' := fun v _ ↦ by ext i; exact i.elim0
      right_inv' := fun _ hx ↦ hx.symm }
  refine ⟨inferInstance, ⟨Topology.CWComplex.mk
    (cell := fun n ↦ match n with | 0 => ℕ | 1 => ℕ | _ + 2 => Empty)
    (map := fun n ↦ match n with | 0 => f0 | 1 => iciCell1Map | _ + 2 => Empty.elim)
    (source_eq := fun n i ↦ match n, i with | 0, _ => rfl | 1, _ => rfl)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => ((continuous_const.max (continuous_const.add
          (((continuous_apply 0).add continuous_const).div_const 2))).subtype_mk _).continuousOn)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦
          (continuous_const.mul (continuous_subtype_val.sub continuous_const)).sub
            continuous_const).continuousOn)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
      dsimp only [Function.onFun]
      match n, i, m, j with
      | 0, k₁, 0, k₂ =>
        have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
        rw [Set.disjoint_left]
        rintro x ⟨_, _, rfl⟩ ⟨_, _, hx⟩
        exact hk (Nat.cast_injective (congrArg Subtype.val hx).symm)
      | 0, k, 1, m =>
        rw [Set.disjoint_left]
        rintro x ⟨_, _, rfl⟩ ⟨v, hv, hx⟩
        have hmem := (iciCell1Map m).map_source hv
        rw [hx] at hmem
        dsimp [f0, iciCell1Map] at hmem
        have hk1 : (m : ℕ) < (k : ℕ) := by exact_mod_cast hmem.1
        have hk2 : (k : ℕ) < (m : ℕ) + 1 := by exact_mod_cast hmem.2
        exact not_le.mpr hk2 (Nat.succ_le_of_lt hk1)
      | 1, m, 0, k =>
        rw [Set.disjoint_left]
        rintro x ⟨v, hv, rfl⟩ ⟨_, _, hx⟩
        have hmem := (iciCell1Map m).map_source hv
        rw [← hx] at hmem
        dsimp [f0, iciCell1Map] at hmem
        have hk1 : (m : ℕ) < (k : ℕ) := by exact_mod_cast hmem.1
        have hk2 : (k : ℕ) < (m : ℕ) + 1 := by exact_mod_cast hmem.2
        exact not_le.mpr hk2 (Nat.succ_le_of_lt hk1)
      | 1, m₁, 1, m₂ =>
        have hm : (m₁ : ℕ) ≠ (m₂ : ℕ) := fun h ↦ hne (by subst h; rfl)
        rw [Set.disjoint_left]
        rintro x ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hx⟩
        have h1 := (iciCell1Map m₁).map_source hv₁
        have h2 := (iciCell1Map m₂).map_source hv₂
        rw [hx] at h2
        dsimp [iciCell1Map] at h1 h2
        have h12 : (m₁ : ℕ) < (m₂ : ℕ) + 1 := by exact_mod_cast h1.1.trans h2.2
        have h21 : (m₂ : ℕ) < (m₁ : ℕ) + 1 := by exact_mod_cast h2.1.trans h1.2
        exact hm (le_antisymm (Nat.le_of_lt_succ h12) (Nat.le_of_lt_succ h21)))
    (mapsTo' := fun n i ↦ match n, i with
      | 0, _ => ⟨fun _ ↦ ∅, fun v hv ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hv
          have : ‖v‖ = 0 := by simp [Pi.norm_def]
          linarith⟩
      | 1, k =>
        ⟨fun m ↦ match m with | 0 => {k, k + 1} | _ + 1 => ∅, fun v hv ↦ by
          have hv1 := mem_sphere_zero_iff_norm.mp hv
          have h1 : |v 0| = 1 := le_antisymm
            (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans_eq hv1)
            (by
              rw [← hv1]
              exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
                fin_cases i; simp [Real.norm_eq_abs])
          have hnn : 0 ≤ (k : ℝ) + (v 0 + 1) / 2 := by
            rcases (abs_eq zero_le_one).mp h1 with hpos | hneg <;>
              linarith [Nat.cast_nonneg (α := ℝ) k]
          refine Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, ?_⟩
          rcases (abs_eq zero_le_one).mp h1 with hpos | hneg
          · refine Set.mem_iUnion₂.mpr
              ⟨k + 1, by simp, ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
            apply Subtype.ext; change ((k + 1 : ℕ) : ℝ) = max 0 ((k : ℝ) + (v 0 + 1) / 2)
            rw [max_eq_right hnn, hpos]; push_cast; ring
          · refine Set.mem_iUnion₂.mpr ⟨k, by simp, ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
            apply Subtype.ext; change (k : ℝ) = max 0 ((k : ℝ) + (v 0 + 1) / 2)
            rw [max_eq_right hnn, hneg]; ring⟩)
    (closed' := fun A _ hA ↦ by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      let k : ℕ := ⌊x.val⌋₊
      have hcl : ∀ m : ℕ,
          IsClosed (A ∩ {y : Set.Ici (0 : ℝ) | (m : ℝ) ≤ y.val ∧ y.val ≤ (m : ℝ) + 1}) :=
        fun m ↦ by simpa [iciCell1Map_image_closedBall] using hA 1 m
      let U : Set (Set.Ici (0 : ℝ)) := {y | y.val < (k : ℝ) + 2}
      have hU_open : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
      have hxU : x ∈ U := by
        change x.val < (k : ℝ) + 2
        linarith [Nat.lt_floor_add_one x.val]
      let F : Set (Set.Ici (0 : ℝ)) :=
        ⋃ m ∈ Finset.range (k + 2),
          A ∩ {y : Set.Ici (0 : ℝ) | (m : ℝ) ≤ y.val ∧ y.val ≤ (m : ℝ) + 1}
      have hF_closed : IsClosed F :=
        isClosed_biUnion_finset fun m _ ↦ hcl m
      refine ⟨U ∩ Fᶜ, ?_, hU_open.inter hF_closed.isOpen_compl, hxU, fun hxF ↦ ?_⟩
      · rintro y ⟨hyU, hyF⟩ hyA
        apply hyF
        refine Set.mem_iUnion₂.mpr ⟨⌊y.val⌋₊, ?_, hyA, Nat.floor_le y.property,
          le_of_lt (Nat.lt_floor_add_one y.val)⟩
        rw [Finset.mem_range]
        have : (⌊y.val⌋₊ : ℝ) < (k + 2 : ℕ) := by
          calc (⌊y.val⌋₊ : ℝ) ≤ y.val := Nat.floor_le y.property
            _ < (k : ℝ) + 2 := hyU
            _ = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        exact_mod_cast this
      · obtain ⟨_, _, h, _⟩ := Set.mem_iUnion₂.mp hxF
        exact hx h)
    (union' := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨1, ⌊x.val⌋₊, by
        rw [iciCell1Map_image_closedBall]
        exact ⟨Nat.floor_le x.property, le_of_lt (Nat.lt_floor_add_one x.val)⟩⟩)⟩⟩

/-- The half-open interval `[0, 1)` is a CW complex. -/
theorem halfOpenInterval_cwComplexSpace : CWComplexSpace (Set.Ico (0 : ℝ) 1) := by
  have : CWComplexSpace (Set.Ici (0 : ℝ)) := ici_cwComplexSpace
  exact cwComplexSpace_of_homeomorph HalfOpenInterval.homeomorphIci.symm

/-- The Euclidean plane `ℝ × ℝ` is a CW complex. -/
theorem plane_cwComplexSpace : CWComplexSpace (ℝ × ℝ) := by
  have : CWComplexSpace ℝ := realLine_cwComplexSpace
  exact prod_cwComplex_of_locallyCompact_left

/-- The closed half-plane `ℝ × [0, 1)` is a CW complex. -/
theorem closedHalfPlane_cwComplexSpace : CWComplexSpace (ℝ × Set.Ico (0 : ℝ) 1) := by
  have : CWComplexSpace ℝ := realLine_cwComplexSpace
  have : CWComplexSpace (Set.Ico (0 : ℝ) 1) := halfOpenInterval_cwComplexSpace
  exact prod_cwComplex_of_locallyCompact_left

/-- The closed half-plane `ℝ × [0, ∞)` is a CW complex. -/
theorem closedHalfPlaneIci_cwComplexSpace : CWComplexSpace (ℝ × Set.Ici (0 : ℝ)) := by
  have : CWComplexSpace ℝ := realLine_cwComplexSpace
  have : CWComplexSpace (Set.Ici (0 : ℝ)) := ici_cwComplexSpace
  exact prod_cwComplex_of_locallyCompact_left

/-- The closed upper half-plane `{(x, y) ∈ ℝ² | 0 ≤ y}` is a CW complex. -/
theorem closedUpperHalfPlane_cwComplexSpace : CWComplexSpace {p : ℝ × ℝ | 0 ≤ p.2} := by
  have : CWComplexSpace (ℝ × Set.Ico (0 : ℝ) 1) := closedHalfPlane_cwComplexSpace
  exact cwComplexSpace_of_homeomorph ClosedHalfPlane.homeomorphUpper

end BasicCWLandmarks

/-! #### 7: `Circle` (`S¹`) -/

section CircleLandmarks

/-- The circle `S¹` is a CW complex. -/
theorem circle_cwComplexSpace : CWComplexSpace Circle := by
  have : CWComplexSpace (EuclSphere 1) := euclSphere_cwComplexSpace 1 le_rfl
  exact cwComplexSpace_of_homeomorph circleHomeomorphEuclSphereOne.symm

/-- The circle `S¹` is aspherical (covered by the contractible real line `ℝ`). -/
theorem circle_aspherical : AsphericalSpace Circle := by
  have hcov : IsCoveringMap (AddCircle.homeomorphCircle' ∘ ((↑) : ℝ → AddCircle (2 * Real.pi))) :=
    Circle.isAddQuotientCoveringMap_homeomorphCircle_comp.isCoveringMap
  have hsurj : Surjective (AddCircle.homeomorphCircle' ∘ ((↑) : ℝ → AddCircle (2 * Real.pi))) :=
    AddCircle.homeomorphCircle'.surjective.comp QuotientAddGroup.mk_surjective
  have : AsphericalSpace ℝ := contractible_aspherical
  exact isCoveringMap_aspherical_of_aspherical hcov hsurj

/-- The circle `S¹` has abelian fundamental group (`π₁(S¹) ≅ ℤ`). -/
theorem circle_abelianFundamentalGroup : AbelianFundamentalGroupSpace Circle :=
  ⟨fun x ↦ by
    obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int x
    intro a b
    apply e.injective
    rw [map_mul, map_mul, mul_comm]⟩

/-- The circle `S¹` does not have finite fundamental group (`π₁(S¹) ≅ ℤ` is infinite). -/
theorem circle_not_finiteFundamentalGroup : ¬FiniteFundamentalGroupSpace Circle := by
  intro hF
  obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int (1 : Circle)
  have : Finite (FundamentalGroup Circle 1) := hF.out 1
  have : Finite (Multiplicative ℤ) := Finite.of_equiv _ e.toEquiv
  have : Finite ℤ := Finite.of_equiv _ Multiplicative.toAdd
  exact not_finite ℤ

/-- The circle `S¹` has finitely generated fundamental group (`π₁(S¹) ≅ ℤ`). -/
theorem circle_finitelyGeneratedFundamentalGroup :
    FinitelyGeneratedFundamentalGroupSpace Circle :=
  ⟨fun x ↦ by
    obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int x
    have hZ : Group.FG (Multiplicative ℤ) := by
      rw [Group.fg_iff]
      refine ⟨{Multiplicative.ofAdd (1 : ℤ)}, ?_, Set.finite_singleton _⟩
      rw [Subgroup.eq_top_iff']
      intro g
      have : g = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g) := by
        apply Multiplicative.toAdd.injective; simp
      rw [this]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) _
    exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

/-- The circle `S¹` has torsion-free fundamental group (`π₁(S¹) ≅ ℤ`). -/
theorem circle_torsionFreeFundamentalGroup : TorsionFreeFundamentalGroupSpace Circle :=
  ⟨fun x g n hn hgn ↦ by
    obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int x
    apply e.injective
    rw [map_one]
    apply Multiplicative.toAdd.injective
    have h := congrArg (fun u ↦ Multiplicative.toAdd (e u)) hgn
    simp only [map_pow, map_one, toAdd_pow, toAdd_one, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn)⟩

/-- The circle `S¹` is not simply connected. -/
theorem circle_not_simplyConnected : ¬SimplyConnectedSpace Circle := by
  intro hSC
  exact circle_not_finiteFundamentalGroup simplyConnected_finiteFundamentalGroup

/-- The circle `S¹` is not contractible. -/
theorem circle_not_contractible : ¬ContractibleSpace Circle :=
  fun _ ↦ circle_not_simplyConnected contractible_simplyConnected

/-- The circle `S¹` does not have trivial first homology (`H₁(S¹; ℤ) ≅ ℤ`). -/
theorem circle_not_trivialFirstHomology : ¬TrivialFirstHomologySpace Circle := by
  intro hT
  have : Subsingleton (SingularHomology ℤ Circle 1) := hT.out
  have hsub : Subsingleton ℤ := (singularHomologyCircleEquiv ℤ).2.1.symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-- The circle `S¹` is not acyclic. -/
theorem circle_not_acyclic : ¬AcyclicSpace Circle :=
  fun _ ↦ circle_not_trivialFirstHomology acyclic_trivialFirstHomology

/-- The circle `S¹` is not rationally acyclic (`H₁(S¹; ℚ) ≅ ℚ`). -/
theorem circle_not_rationallyAcyclic : ¬RationallyAcyclicSpace Circle := by
  intro hR
  have : Subsingleton (SingularHomology ℚ Circle 1) := hR.vanish 1 le_rfl
  have hsub : Subsingleton ℚ := (singularHomologyCircleEquiv ℚ).2.1.symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The circle `S¹` has torsion-free integral homology. -/
theorem circle_torsionFreeHomology : TorsionFreeHomologySpace Circle := by
  refine ⟨fun n ↦ ?_⟩
  match n with
  | 0 => exact torsionFree_of_linearEquiv_int (singularHomologyCircleEquiv ℤ).1
  | 1 => exact torsionFree_of_linearEquiv_int (singularHomologyCircleEquiv ℤ).2.1
  | k + 2 =>
    exact torsionFree_of_subsingleton ((singularHomologyCircleEquiv ℤ).2.2 (k + 2) (by omega))

/-- The circle `S¹` has finitely generated integral homology. -/
theorem circle_finitelyGeneratedHomology : FinitelyGeneratedHomologySpace Circle := by
  refine ⟨⟨2, fun n hn ↦ (singularHomologyCircleEquiv ℤ).2.2 n hn⟩, fun n ↦ ?_⟩
  match n with
  | 0 => exact Module.Finite.equiv (singularHomologyCircleEquiv ℤ).1.symm
  | 1 => exact Module.Finite.equiv (singularHomologyCircleEquiv ℤ).2.1.symm
  | k + 2 =>
    exact @module_finite_of_subsingleton ℤ _ _ _ _
      ((singularHomologyCircleEquiv ℤ).2.2 (k + 2) (by omega))

/-- The circle `S¹` has Euler characteristic zero (`χ(S¹) = 1 - 1 = 0`). -/
theorem circle_eulerCharacteristicZero : EulerCharacteristicZeroSpace Circle := by
  refine ⟨2, fun n hn ↦ (singularHomologyCircleEquiv ℚ).2.2 n hn, fun n ↦ ?_, ?_⟩
  · match n with
    | 0 => exact Module.Finite.equiv (singularHomologyCircleEquiv ℚ).1.symm
    | 1 => exact Module.Finite.equiv (singularHomologyCircleEquiv ℚ).2.1.symm
    | k + 2 =>
      exact @module_finite_of_subsingleton ℚ _ _ _ _
        ((singularHomologyCircleEquiv ℚ).2.2 (k + 2) (by omega))
  · have h0 : Module.finrank ℚ (SingularHomology ℚ Circle 0) = 1 := by
      rw [(singularHomologyCircleEquiv ℚ).1.finrank_eq, Module.finrank_self]
    have h1 : Module.finrank ℚ (SingularHomology ℚ Circle 1) = 1 := by
      rw [(singularHomologyCircleEquiv ℚ).2.1.finrank_eq, Module.finrank_self]
    simp [Finset.sum_range_succ, h0, h1]

/-- The circle `S¹` has covering dimension at most `1`. -/
theorem circle_coveringDimLe_one : CoveringDimLe Circle 1 :=
  PolishSpaces.circle_dimAtMostOne.out

/-- The circle `S¹` has dimension at most `1` (`DimAtMostOneSpace Circle`). -/
theorem circle_dimAtMostOne : DimAtMostOneSpace Circle :=
  PolishSpaces.circle_dimAtMostOne

end CircleLandmarks

/-! #### 8: `Circle × Circle` (`Torus`) -/

section TorusLandmarks

/-- The 2-torus `S¹ × S¹` is a CW complex. -/
theorem torus_cwComplexSpace : CWComplexSpace (Circle × Circle) := by
  have : CWComplexSpace Circle := circle_cwComplexSpace
  exact prod_cwComplex_of_locallyCompact_left

/-- The 2-torus `S¹ × S¹` does not have covering dimension at most `1` (it contains an embedded
closed square `[0, 1]²`). -/
theorem torus_not_coveringDimLe_one : ¬CoveringDimLe (Circle × Circle) 1 := by
  intro hdim
  let f : (Fin 2 → I) → Circle × Circle := fun p ↦ (Circle.exp (p 0 : ℝ), Circle.exp (p 1 : ℝ))
  have hf_cont : Continuous f :=
    (Circle.exp.continuous.comp (continuous_subtype_val.comp (continuous_apply (0 : Fin 2)))).prodMk
      (Circle.exp.continuous.comp (continuous_subtype_val.comp (continuous_apply (1 : Fin 2))))
  have hexp_inj : ∀ a b : I, Circle.exp (a : ℝ) = Circle.exp (b : ℝ) → a = b := by
    intro a b hab
    apply Subtype.ext
    have hpi : 2 * Real.pi > 1 := by linarith [Real.pi_gt_three]
    have hdiff := Circle.exp_eq_exp.mp hab
    obtain ⟨k, hk⟩ := hdiff
    have ha0 := a.property.1; have ha1 := a.property.2
    have hb0 := b.property.1; have hb1 := b.property.2
    have hk0 : k = 0 := by
      by_contra hne
      have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hpos : 0 < 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hmul : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos hpos]
        nlinarith
      have hba : |(a : ℝ) - (b : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show (a : ℝ) - (b : ℝ) = (k : ℝ) * (2 * Real.pi) by linarith] at hba
      linarith
    rw [hk0] at hk; exact by simpa using hk
  have hf_inj : Function.Injective f := fun p q hpq ↦ by
    rcases Prod.mk.inj hpq with ⟨h0, h1⟩
    funext i; fin_cases i
    · exact hexp_inj (p 0) (q 0) h0
    · exact hexp_inj (p 1) (q 1) h1
  have hf_emb : IsClosedEmbedding f := hf_cont.isClosedEmbedding hf_inj
  exact PolishSpaces.not_coveringDimLe_fin_unitInterval 1
    (PolishSpaces.coveringDimLe_of_isClosedEmbedding hf_emb hdim)

/-- The 2-torus `S¹ × S¹` does not have dimension at most `1` (`¬DimAtMostOneSpace`). -/
theorem torus_not_dimAtMostOne : ¬DimAtMostOneSpace (Circle × Circle) :=
  fun h ↦ torus_not_coveringDimLe_one h.out

/-- The 2-torus `S¹ × S¹` does not have trivial first homology (`H₁(T²; ℤ) ≅ ℤ²`). -/
theorem torus_not_trivialFirstHomology : ¬TrivialFirstHomologySpace (Circle × Circle) := by
  intro hT
  have : Subsingleton (SingularHomology ℤ (Circle × Circle) 1) := hT.out
  have hsub : Subsingleton (ℤ × ℤ) := (singularHomologyTorusEquiv ℤ).2.1.symm.toEquiv.subsingleton
  exact Prod.mk.inj (Subsingleton.elim ((0 : ℤ), (0 : ℤ)) (1, 0)) |>.1 |> zero_ne_one

/-- The 2-torus `S¹ × S¹` is not acyclic. -/
theorem torus_not_acyclic : ¬AcyclicSpace (Circle × Circle) :=
  fun _ ↦ torus_not_trivialFirstHomology acyclic_trivialFirstHomology

/-- The 2-torus `S¹ × S¹` is not rationally acyclic (`H₁(T²; ℚ) ≅ ℚ²`). -/
theorem torus_not_rationallyAcyclic : ¬RationallyAcyclicSpace (Circle × Circle) := by
  intro hR
  have : Subsingleton (SingularHomology ℚ (Circle × Circle) 1) := hR.vanish 1 le_rfl
  have hsub : Subsingleton (ℚ × ℚ) := (singularHomologyTorusEquiv ℚ).2.1.symm.toEquiv.subsingleton
  exact Prod.mk.inj (Subsingleton.elim ((0 : ℚ), (0 : ℚ)) (1, 0)) |>.1 |> zero_ne_one

/-- The 2-torus `S¹ × S¹` has torsion-free integral homology. -/
theorem torus_torsionFreeHomology : TorsionFreeHomologySpace (Circle × Circle) := by
  refine ⟨fun n ↦ ?_⟩
  match n with
  | 0 => exact torsionFree_of_linearEquiv_int (singularHomologyTorusEquiv ℤ).1
  | 1 => exact torsionFree_of_linearEquiv_int_prod (singularHomologyTorusEquiv ℤ).2.1
  | 2 => exact torsionFree_of_linearEquiv_int (singularHomologyTorusEquiv ℤ).2.2.1
  | k + 3 =>
    exact torsionFree_of_subsingleton ((singularHomologyTorusEquiv ℤ).2.2.2 (k + 3) (by omega))

/-- The 2-torus `S¹ × S¹` has finitely generated integral homology. -/
theorem torus_finitelyGeneratedHomology : FinitelyGeneratedHomologySpace (Circle × Circle) := by
  refine ⟨⟨3, fun n hn ↦ (singularHomologyTorusEquiv ℤ).2.2.2 n hn⟩, fun n ↦ ?_⟩
  match n with
  | 0 => exact Module.Finite.equiv (singularHomologyTorusEquiv ℤ).1.symm
  | 1 => exact Module.Finite.equiv (singularHomologyTorusEquiv ℤ).2.1.symm
  | 2 => exact Module.Finite.equiv (singularHomologyTorusEquiv ℤ).2.2.1.symm
  | k + 3 =>
    exact @module_finite_of_subsingleton ℤ _ _ _ _
      ((singularHomologyTorusEquiv ℤ).2.2.2 (k + 3) (by omega))

/-- The 2-torus `S¹ × S¹` has Euler characteristic zero (`χ(T²) = 1 - 2 + 1 = 0`). -/
theorem torus_eulerCharacteristicZero : EulerCharacteristicZeroSpace (Circle × Circle) := by
  refine ⟨3, fun n hn ↦ (singularHomologyTorusEquiv ℚ).2.2.2 n hn, fun n ↦ ?_, ?_⟩
  · match n with
    | 0 => exact Module.Finite.equiv (singularHomologyTorusEquiv ℚ).1.symm
    | 1 => exact Module.Finite.equiv (singularHomologyTorusEquiv ℚ).2.1.symm
    | 2 => exact Module.Finite.equiv (singularHomologyTorusEquiv ℚ).2.2.1.symm
    | k + 3 =>
      exact @module_finite_of_subsingleton ℚ _ _ _ _
        ((singularHomologyTorusEquiv ℚ).2.2.2 (k + 3) (by omega))
  · have h0 : Module.finrank ℚ (SingularHomology ℚ (Circle × Circle) 0) = 1 := by
      rw [(singularHomologyTorusEquiv ℚ).1.finrank_eq, Module.finrank_self]
    have h1 : Module.finrank ℚ (SingularHomology ℚ (Circle × Circle) 1) = 2 := by
      rw [(singularHomologyTorusEquiv ℚ).2.1.finrank_eq, Module.finrank_prod, Module.finrank_self]
    have h2 : Module.finrank ℚ (SingularHomology ℚ (Circle × Circle) 2) = 1 := by
      rw [(singularHomologyTorusEquiv ℚ).2.2.1.finrank_eq, Module.finrank_self]
    simp [Finset.sum_range_succ, h0, h1, h2]

end TorusLandmarks

/-! #### 9: `Sphere` (`S² = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`) -/

section SphereLandmarks

/-- The 2-sphere `S²` is a CW complex. -/
theorem sphere_cwComplexSpace : CWComplexSpace (EuclSphere 2) :=
  euclSphere_cwComplexSpace 2 (by omega)

/-- The 2-sphere `S²` is simply connected. -/
theorem sphere_simplyConnected : SimplyConnectedSpace (EuclSphere 2) :=
  euclSphere_simplyConnected 0

/-- The 2-sphere `S²` is not contractible. -/
theorem sphere_not_contractible : ¬ContractibleSpace (EuclSphere 2) :=
  PolishSpaces.sphere_not_contractible

/-- The 2-sphere `S²` is not aspherical. -/
theorem sphere_not_aspherical : ¬AsphericalSpace (EuclSphere 2) :=
  euclSphere_not_aspherical 2 le_rfl

/-- The 2-sphere `S²` is not rationally acyclic (`H₂(S²; ℚ) ≅ ℚ`). -/
theorem sphere_not_rationallyAcyclic : ¬RationallyAcyclicSpace (EuclSphere 2) := by
  intro hR
  have : Subsingleton (SingularHomology ℚ (EuclSphere 2) 2) := hR.vanish 2 (by omega)
  have hsub : Subsingleton ℚ := (singularHomologySphereEquiv ℚ).2.2.1.symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The 2-sphere `S²` is not acyclic. -/
theorem sphere_not_acyclic : ¬AcyclicSpace (EuclSphere 2) :=
  fun _ ↦ sphere_not_rationallyAcyclic acyclic_rationallyAcyclic

/-- The 2-sphere `S²` has trivial first homology (`H₁(S²; ℤ) = 0`). -/
theorem sphere_trivialFirstHomology : TrivialFirstHomologySpace (EuclSphere 2) :=
  ⟨(singularHomologySphereEquiv ℤ).2.1⟩

/-- The 2-sphere `S²` has torsion-free integral homology. -/
theorem sphere_torsionFreeHomology : TorsionFreeHomologySpace (EuclSphere 2) := by
  refine ⟨fun n ↦ ?_⟩
  match n with
  | 0 => exact torsionFree_of_linearEquiv_int (singularHomologySphereEquiv ℤ).1
  | 1 => exact torsionFree_of_subsingleton (singularHomologySphereEquiv ℤ).2.1
  | 2 => exact torsionFree_of_linearEquiv_int (singularHomologySphereEquiv ℤ).2.2.1
  | k + 3 =>
    exact torsionFree_of_subsingleton ((singularHomologySphereEquiv ℤ).2.2.2 (k + 3) (by omega))

/-- The 2-sphere `S²` has finitely generated integral homology. -/
theorem sphere_finitelyGeneratedHomology : FinitelyGeneratedHomologySpace (EuclSphere 2) := by
  refine ⟨⟨3, fun n hn ↦ (singularHomologySphereEquiv ℤ).2.2.2 n hn⟩, fun n ↦ ?_⟩
  match n with
  | 0 => exact Module.Finite.equiv (singularHomologySphereEquiv ℤ).1.symm
  | 1 => exact @module_finite_of_subsingleton ℤ _ _ _ _ (singularHomologySphereEquiv ℤ).2.1
  | 2 => exact Module.Finite.equiv (singularHomologySphereEquiv ℤ).2.2.1.symm
  | k + 3 =>
    exact @module_finite_of_subsingleton ℤ _ _ _ _
      ((singularHomologySphereEquiv ℤ).2.2.2 (k + 3) (by omega))

/-- The 2-sphere `S²` does not have Euler characteristic zero (`χ(S²) = 2 ≠ 0`). -/
theorem sphere_not_eulerCharacteristicZero : ¬EulerCharacteristicZeroSpace (EuclSphere 2) := by
  intro hE
  obtain ⟨N, hvan, _, hsum⟩ := hE
  have hN3 : 3 ≤ N := by
    by_contra hlt
    have hle : N ≤ 2 := by omega
    have : Subsingleton (SingularHomology ℚ (EuclSphere 2) 2) := hvan 2 hle
    have hsub : Subsingleton ℚ := (singularHomologySphereEquiv ℚ).2.2.1.symm.toEquiv.subsingleton
    exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)
  have h0 : Module.finrank ℚ (SingularHomology ℚ (EuclSphere 2) 0) = 1 := by
    rw [(singularHomologySphereEquiv ℚ).1.finrank_eq, Module.finrank_self]
  have h1 : Module.finrank ℚ (SingularHomology ℚ (EuclSphere 2) 1) = 0 := by
    have : Subsingleton (SingularHomology ℚ (EuclSphere 2) 1) := (singularHomologySphereEquiv ℚ).2.1
    exact Module.finrank_zero_of_subsingleton
  have h2 : Module.finrank ℚ (SingularHomology ℚ (EuclSphere 2) 2) = 1 := by
    rw [(singularHomologySphereEquiv ℚ).2.2.1.finrank_eq, Module.finrank_self]
  have hzero_ge3 : ∀ n, 3 ≤ n → Module.finrank ℚ (SingularHomology ℚ (EuclSphere 2) n) = 0 :=
    fun n hn ↦ by
      have : Subsingleton (SingularHomology ℚ (EuclSphere 2) n) :=
        (singularHomologySphereEquiv ℚ).2.2.2 n hn
      exact Module.finrank_zero_of_subsingleton
  have hsplit : ∑ n ∈ Finset.range N,
      (-1 : ℤ) ^ n * (Module.finrank ℚ (SingularHomology ℚ (EuclSphere 2) n) : ℤ) =
      ∑ n ∈ Finset.range 3,
      (-1 : ℤ) ^ n * (Module.finrank ℚ (SingularHomology ℚ (EuclSphere 2) n) : ℤ) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hN3)
    intro n _ hn3
    rw [Finset.mem_range, not_lt] at hn3
    simp [hzero_ge3 n hn3]
  rw [hsplit] at hsum
  simp [Finset.sum_range_succ, h0, h1, h2] at hsum

/-- The 2-sphere `S²` does not have covering dimension at most `1`. -/
theorem sphere_not_coveringDimLe_one : ¬CoveringDimLe (EuclSphere 2) 1 :=
  euclSphere_not_coveringDimLe_one 2 le_rfl

/-- The 2-sphere `S²` does not have dimension at most `1` (`¬DimAtMostOneSpace`). -/
theorem sphere_not_dimAtMostOne : ¬DimAtMostOneSpace (EuclSphere 2) :=
  fun h ↦ sphere_not_coveringDimLe_one h.out

/-- The 2-sphere `S²` does not have the fixed point property. -/
theorem sphere_not_fixedPointProperty : ¬FixedPointProperty (EuclSphere 2) :=
  PolishSpaces.sphere_not_fixedPointProperty

/-- The 2-sphere `S²` does not have the homeomorphism fixed point property. -/
theorem sphere_not_homeomorphismFixedPointProperty :
    ¬HomeomorphismFixedPointProperty (EuclSphere 2) :=
  HomeoGroups.sphere_not_hfpp

end SphereLandmarks

/-! #### 10: `ThreeSphere` (`S³`) — all 28 study properties -/

section ThreeSphereLandmarks

/-- The 3-sphere `S³` is a CW complex. -/
theorem threeSphere_cwComplexSpace : CWComplexSpace ThreeSphere := by
  have : CWComplexSpace (EuclSphere 3) := euclSphere_cwComplexSpace 3 (by omega)
  exact cwComplexSpace_of_homeomorph threeSphereHomeomorphEuclSphere3.symm

/-- The 3-sphere `S³` is compact. -/
theorem threeSphere_compactSpace : CompactSpace ThreeSphere := inferInstance

/-- The 3-sphere `S³` is locally compact. -/
theorem threeSphere_locallyCompactSpace : LocallyCompactSpace ThreeSphere := by
  have : CWComplexSpace ThreeSphere := threeSphere_cwComplexSpace
  exact cw_compact_locallyCompact

/-- The 3-sphere `S³` is separable. -/
theorem threeSphere_separableSpace : SeparableSpace ThreeSphere := by
  have : CWComplexSpace ThreeSphere := threeSphere_cwComplexSpace
  exact cw_compact_separable

/-- The 3-sphere `S³` is path-connected. -/
theorem threeSphere_pathConnectedSpace : PathConnectedSpace ThreeSphere := by
  have : PathConnectedSpace (EuclSphere 3) := euclSphere_pathConnected 2
  exact pathConnectedSpace_of_homotopyEquiv threeSphereHomeomorphEuclSphere3.toHomotopyEquiv

/-- The 3-sphere `S³` is connected. -/
theorem threeSphere_connectedSpace : ConnectedSpace ThreeSphere :=
  threeSphere_pathConnectedSpace.connectedSpace

/-- The 3-sphere `S³` is preconnected. -/
theorem threeSphere_preconnectedSpace : PreconnectedSpace ThreeSphere :=
  threeSphere_connectedSpace.toPreconnectedSpace

/-- The 3-sphere `S³` is nontrivial (`1 ≠ -1`). -/
theorem threeSphere_nontrivial : Nontrivial ThreeSphere :=
  ⟨⟨1, -1, fun h ↦ by
    have := congrArg (fun q : ThreeSphere ↦ q.val.re) h
    norm_num at this⟩⟩

/-- The 3-sphere `S³` is not a subsingleton. -/
theorem threeSphere_not_subsingleton : ¬Subsingleton ThreeSphere :=
  have := threeSphere_nontrivial; not_subsingleton ThreeSphere

/-- The 3-sphere `S³` admits a topological group structure (unit quaternions `SU(2)`). -/
theorem threeSphere_admitsTopologicalGroupStructure : AdmitsTopologicalGroupStructure ThreeSphere :=
  topologicalGroup_admitsTopologicalGroupStructure ThreeSphere

/-- The 3-sphere `S³` is homogeneous. -/
theorem threeSphere_homogeneous : HomogeneousSpace ThreeSphere :=
  topologicalGroup_homogeneous ThreeSphere

/-- The 3-sphere `S³` is finite-dimensional. -/
theorem threeSphere_finiteDimensional : FiniteDimensionalSpace ThreeSphere := by
  have : CWComplexSpace ThreeSphere := threeSphere_cwComplexSpace
  exact cw_compact_finiteDimensional

/-- The 3-sphere `S³` is strongly locally homogeneous. -/
theorem threeSphere_stronglyLocallyHomogeneous : StronglyLocallyHomogeneousSpace ThreeSphere := by
  have : CWComplexSpace ThreeSphere := threeSphere_cwComplexSpace
  have : FiniteDimensionalSpace ThreeSphere := threeSphere_finiteDimensional
  have : HomogeneousSpace ThreeSphere := threeSphere_homogeneous
  exact cw_finiteDimensional_homogeneous_stronglyLocallyHomogeneous

/-- The compact-open topology turns `Homeo(S³)` into a topological group. -/
theorem threeSphere_compactOpenHomeoGroup : CompactOpenHomeoGroup ThreeSphere := by
  have : CWComplexSpace ThreeSphere := threeSphere_cwComplexSpace
  have : LocallyCompactSpace ThreeSphere := threeSphere_locallyCompactSpace
  exact cw_locallyCompact_compactOpenHomeoGroup

/-- The 3-sphere `S³` has finitely many homeomorphism orbits. -/
theorem threeSphere_finitelyManyOrbits : FinitelyManyOrbitsSpace ThreeSphere := by
  have : HomogeneousSpace ThreeSphere := threeSphere_homogeneous
  exact homogeneous_finitelyManyOrbits ThreeSphere

/-- The 3-sphere `S³` is not rigid. -/
theorem threeSphere_not_rigid : ¬RigidSpace ThreeSphere := by
  have : Nontrivial ThreeSphere := threeSphere_nontrivial
  exact topologicalGroup_not_rigid ThreeSphere

/-- The 3-sphere `S³` does not have the fixed point property. -/
theorem threeSphere_not_fixedPointProperty : ¬FixedPointProperty ThreeSphere := by
  have : Nontrivial ThreeSphere := threeSphere_nontrivial
  exact topologicalGroup_not_fixedPointProperty ThreeSphere

/-- The 3-sphere `S³` does not have the homeomorphism fixed point property. -/
theorem threeSphere_not_homeomorphismFixedPointProperty :
    ¬HomeomorphismFixedPointProperty ThreeSphere := by
  have : Nontrivial ThreeSphere := threeSphere_nontrivial
  exact topologicalGroup_not_homeomorphismFixedPointProperty ThreeSphere

/-- The 3-sphere `S³` admits an H-space structure. -/
theorem threeSphere_admitsHSpaceStructure : AdmitsHSpaceStructure ThreeSphere := by
  have : AdmitsTopologicalGroupStructure ThreeSphere := threeSphere_admitsTopologicalGroupStructure
  exact admitsTopologicalGroupStructure_admitsHSpaceStructure

/-- The 3-sphere `S³` is simply connected. -/
theorem threeSphere_simplyConnected : SimplyConnectedSpace ThreeSphere := by
  have : SimplyConnectedSpace (EuclSphere 3) := euclSphere_simplyConnected 1
  exact (TopologyByExample.Homeomorph.simplyConnectedSpace_iff
    threeSphereHomeomorphEuclSphere3).mpr this

/-- The 3-sphere `S³` has abelian fundamental group. -/
theorem threeSphere_abelianFundamentalGroup : AbelianFundamentalGroupSpace ThreeSphere := by
  have : SimplyConnectedSpace ThreeSphere := threeSphere_simplyConnected
  exact simplyConnected_abelianFundamentalGroup

/-- The 3-sphere `S³` has finite fundamental group. -/
theorem threeSphere_finiteFundamentalGroup : FiniteFundamentalGroupSpace ThreeSphere := by
  have : SimplyConnectedSpace ThreeSphere := threeSphere_simplyConnected
  exact simplyConnected_finiteFundamentalGroup

/-- The 3-sphere `S³` has finitely generated fundamental group. -/
theorem threeSphere_finitelyGeneratedFundamentalGroup :
    FinitelyGeneratedFundamentalGroupSpace ThreeSphere := by
  have : SimplyConnectedSpace ThreeSphere := threeSphere_simplyConnected
  exact simplyConnected_finitelyGeneratedFundamentalGroup

/-- The 3-sphere `S³` has torsion-free fundamental group. -/
theorem threeSphere_torsionFreeFundamentalGroup : TorsionFreeFundamentalGroupSpace ThreeSphere := by
  have : SimplyConnectedSpace ThreeSphere := threeSphere_simplyConnected
  exact simplyConnected_torsionFreeFundamentalGroup

/-- The 3-sphere `S³` is not rationally acyclic (`H₃(S³; ℚ) ≅ ℚ`). -/
theorem threeSphere_not_rationallyAcyclic : ¬RationallyAcyclicSpace ThreeSphere := by
  intro hR
  have hE : RationallyAcyclicSpace (EuclSphere 3) :=
    rationallyAcyclicSpace_of_homeomorph threeSphereHomeomorphEuclSphere3
  have : Subsingleton (SingularHomology ℚ (EuclSphere 3) 3) := hE.vanish 3 (by omega)
  have hsub : Subsingleton ℚ := (singularHomologySphere3Equiv ℚ).2.2.2.1.symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The 3-sphere `S³` is not acyclic. -/
theorem threeSphere_not_acyclic : ¬AcyclicSpace ThreeSphere :=
  fun _ ↦ threeSphere_not_rationallyAcyclic acyclic_rationallyAcyclic

/-- The 3-sphere `S³` is not contractible. -/
theorem threeSphere_not_contractible : ¬ContractibleSpace ThreeSphere :=
  fun _ ↦ threeSphere_not_acyclic contractible_acyclic

/-- The 3-sphere `S³` is not aspherical. -/
theorem threeSphere_not_aspherical : ¬AsphericalSpace ThreeSphere :=
  fun _ ↦ euclSphere_not_aspherical 3 (by omega)
    (asphericalSpace_of_homeomorph threeSphereHomeomorphEuclSphere3)

/-- The 3-sphere `S³` has trivial first homology (`H₁(S³; ℤ) = 0`). -/
theorem threeSphere_trivialFirstHomology : TrivialFirstHomologySpace ThreeSphere := by
  have : TrivialFirstHomologySpace (EuclSphere 3) := ⟨(singularHomologySphere3Equiv ℤ).2.1⟩
  exact trivialFirstHomologySpace_of_homeomorph threeSphereHomeomorphEuclSphere3.symm

/-- The 3-sphere `S³` has torsion-free integral homology. -/
theorem threeSphere_torsionFreeHomology : TorsionFreeHomologySpace ThreeSphere := by
  have hE : TorsionFreeHomologySpace (EuclSphere 3) := by
    refine ⟨fun n ↦ ?_⟩
    match n with
    | 0 => exact torsionFree_of_linearEquiv_int (singularHomologySphere3Equiv ℤ).1
    | 1 => exact torsionFree_of_subsingleton (singularHomologySphere3Equiv ℤ).2.1
    | 2 => exact torsionFree_of_subsingleton (singularHomologySphere3Equiv ℤ).2.2.1
    | 3 => exact torsionFree_of_linearEquiv_int (singularHomologySphere3Equiv ℤ).2.2.2.1
    | k + 4 =>
      exact torsionFree_of_subsingleton
        ((singularHomologySphere3Equiv ℤ).2.2.2.2 (k + 4) (by omega))
  exact torsionFreeHomologySpace_of_homeomorph threeSphereHomeomorphEuclSphere3.symm

/-- The 3-sphere `S³` has finitely generated integral homology. -/
theorem threeSphere_finitelyGeneratedHomology : FinitelyGeneratedHomologySpace ThreeSphere := by
  have hE : FinitelyGeneratedHomologySpace (EuclSphere 3) := by
    refine ⟨⟨4, fun n hn ↦ (singularHomologySphere3Equiv ℤ).2.2.2.2 n hn⟩, fun n ↦ ?_⟩
    match n with
    | 0 => exact Module.Finite.equiv (singularHomologySphere3Equiv ℤ).1.symm
    | 1 => exact @module_finite_of_subsingleton ℤ _ _ _ _ (singularHomologySphere3Equiv ℤ).2.1
    | 2 => exact @module_finite_of_subsingleton ℤ _ _ _ _ (singularHomologySphere3Equiv ℤ).2.2.1
    | 3 => exact Module.Finite.equiv (singularHomologySphere3Equiv ℤ).2.2.2.1.symm
    | k + 4 =>
      exact @module_finite_of_subsingleton ℤ _ _ _ _
        ((singularHomologySphere3Equiv ℤ).2.2.2.2 (k + 4) (by omega))
  exact finitelyGeneratedHomologySpace_of_homeomorph threeSphereHomeomorphEuclSphere3.symm

/-- The 3-sphere `S³` has Euler characteristic zero (`χ(S³) = 1 - 1 = 0`). -/
theorem threeSphere_eulerCharacteristicZero : EulerCharacteristicZeroSpace ThreeSphere := by
  have hE : EulerCharacteristicZeroSpace (EuclSphere 3) := by
    refine ⟨4, fun n hn ↦ (singularHomologySphere3Equiv ℚ).2.2.2.2 n hn, fun n ↦ ?_, ?_⟩
    · match n with
      | 0 => exact Module.Finite.equiv (singularHomologySphere3Equiv ℚ).1.symm
      | 1 => exact @module_finite_of_subsingleton ℚ _ _ _ _ (singularHomologySphere3Equiv ℚ).2.1
      | 2 => exact @module_finite_of_subsingleton ℚ _ _ _ _ (singularHomologySphere3Equiv ℚ).2.2.1
      | 3 => exact Module.Finite.equiv (singularHomologySphere3Equiv ℚ).2.2.2.1.symm
      | k + 4 =>
        exact @module_finite_of_subsingleton ℚ _ _ _ _
          ((singularHomologySphere3Equiv ℚ).2.2.2.2 (k + 4) (by omega))
    · have h0 : Module.finrank ℚ (SingularHomology ℚ (EuclSphere 3) 0) = 1 := by
        rw [(singularHomologySphere3Equiv ℚ).1.finrank_eq, Module.finrank_self]
      have h1 : Module.finrank ℚ (SingularHomology ℚ (EuclSphere 3) 1) = 0 := by
        have : Subsingleton (SingularHomology ℚ (EuclSphere 3) 1) :=
          (singularHomologySphere3Equiv ℚ).2.1
        exact Module.finrank_zero_of_subsingleton
      have h2 : Module.finrank ℚ (SingularHomology ℚ (EuclSphere 3) 2) = 0 := by
        have : Subsingleton (SingularHomology ℚ (EuclSphere 3) 2) :=
          (singularHomologySphere3Equiv ℚ).2.2.1
        exact Module.finrank_zero_of_subsingleton
      have h3 : Module.finrank ℚ (SingularHomology ℚ (EuclSphere 3) 3) = 1 := by
        rw [(singularHomologySphere3Equiv ℚ).2.2.2.1.finrank_eq, Module.finrank_self]
      simp [Finset.sum_range_succ, h0, h1, h2, h3]
  exact eulerCharacteristicZeroSpace_of_homeomorph threeSphereHomeomorphEuclSphere3.symm

/-- The 3-sphere `S³` does not have covering dimension at most `1`. -/
theorem threeSphere_not_coveringDimLe_one : ¬CoveringDimLe ThreeSphere 1 := by
  intro h
  exact euclSphere_not_coveringDimLe_one 3 (by omega)
    (PolishSpaces.coveringDimLe_of_isClosedEmbedding
      threeSphereHomeomorphEuclSphere3.symm.isClosedEmbedding h)

/-- The 3-sphere `S³` does not have dimension at most `1` (`¬DimAtMostOneSpace`). -/
theorem threeSphere_not_dimAtMostOne : ¬DimAtMostOneSpace ThreeSphere :=
  fun h ↦ threeSphere_not_coveringDimLe_one h.out

end ThreeSphereLandmarks

/-! #### 11: `RealProjectiveThreeSpace` (`ℝP³`) — all 28 study properties -/

section RealProjectiveThreeSpaceLandmarks

/-- `ℝP³` is a CW complex (one cell in each dimension `0, 1, 2, 3`). -/
theorem realProjectiveThreeSpace_cwComplexSpace : CWComplexSpace RealProjectiveThreeSpace :=
  cwComplexSpace_of_antipodalQuotient (n := 3) qRP3 continuous_qRP3 surjective_qRP3
    (fun x y ↦ by rw [qRP3_eq_iff, Subtype.ext_iff])

/-- `ℝP³` is compact. -/
theorem realProjectiveThreeSpace_compactSpace : CompactSpace RealProjectiveThreeSpace :=
  inferInstance

/-- `ℝP³` is locally compact. -/
theorem realProjectiveThreeSpace_locallyCompactSpace :
    LocallyCompactSpace RealProjectiveThreeSpace := by
  have : CWComplexSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_cwComplexSpace
  exact cw_compact_locallyCompact

/-- `ℝP³` is separable. -/
theorem realProjectiveThreeSpace_separableSpace : SeparableSpace RealProjectiveThreeSpace := by
  have : CWComplexSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_cwComplexSpace
  exact cw_compact_separable

/-- `ℝP³` is path-connected. -/
theorem realProjectiveThreeSpace_pathConnectedSpace :
    PathConnectedSpace RealProjectiveThreeSpace := by
  have : PathConnectedSpace ThreeSphere := threeSphere_pathConnectedSpace
  exact QuotientGroup.mk_surjective.pathConnectedSpace continuous_quotient_mk'

/-- `ℝP³` is connected. -/
theorem realProjectiveThreeSpace_connectedSpace : ConnectedSpace RealProjectiveThreeSpace :=
  realProjectiveThreeSpace_pathConnectedSpace.connectedSpace

/-- `ℝP³` is preconnected. -/
theorem realProjectiveThreeSpace_preconnectedSpace : PreconnectedSpace RealProjectiveThreeSpace :=
  realProjectiveThreeSpace_connectedSpace.toPreconnectedSpace

/-- `ℝP³` is nontrivial (the quaternion `i` is neither `1` nor `-1`). -/
theorem realProjectiveThreeSpace_nontrivial : Nontrivial RealProjectiveThreeSpace := by
  let qi : ThreeSphere := ⟨⟨0, 1, 0, 0⟩, by
    rw [mem_sphere_zero_iff_norm,
      ← LinearIsometryEquiv.norm_map Quaternion.linearIsometryEquivTuple]
    have hval :
        Quaternion.linearIsometryEquivTuple (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = !₂[0, 1, 0, 0] :=
      rfl
    have hsq : ‖Quaternion.linearIsometryEquivTuple (⟨0, 1, 0, 0⟩ : Quaternion ℝ)‖ ^ 2 = 1 := by
      rw [hval, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      simp
    nlinarith [norm_nonneg (Quaternion.linearIsometryEquivTuple (⟨0, 1, 0, 0⟩ : Quaternion ℝ))]⟩
  refine ⟨⟨threeSphereToRP3 1, threeSphereToRP3 qi, fun h ↦ ?_⟩⟩
  rcases (threeSphereToRP3_eq_iff 1 qi).mp h with h1 | h2
  · have := congrArg (fun q : ThreeSphere ↦ q.val.re) h1; norm_num [qi] at this
  · have := congrArg (fun q : Quaternion ℝ ↦ q.re) h2; norm_num [qi] at this

/-- `ℝP³` is not a subsingleton. -/
theorem realProjectiveThreeSpace_not_subsingleton : ¬Subsingleton RealProjectiveThreeSpace :=
  have := realProjectiveThreeSpace_nontrivial; not_subsingleton RealProjectiveThreeSpace

/-- `ℝP³` admits a topological group structure (`SO(3) ≅ S³ / {±1}`). -/
theorem realProjectiveThreeSpace_admitsTopologicalGroupStructure :
    AdmitsTopologicalGroupStructure RealProjectiveThreeSpace :=
  topologicalGroup_admitsTopologicalGroupStructure RealProjectiveThreeSpace

/-- `ℝP³` is homogeneous. -/
theorem realProjectiveThreeSpace_homogeneous : HomogeneousSpace RealProjectiveThreeSpace :=
  topologicalGroup_homogeneous RealProjectiveThreeSpace

/-- `ℝP³` is finite-dimensional. -/
theorem realProjectiveThreeSpace_finiteDimensional :
    FiniteDimensionalSpace RealProjectiveThreeSpace := by
  have : CWComplexSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_cwComplexSpace
  exact cw_compact_finiteDimensional

/-- `ℝP³` is strongly locally homogeneous. -/
theorem realProjectiveThreeSpace_stronglyLocallyHomogeneous :
    StronglyLocallyHomogeneousSpace RealProjectiveThreeSpace := by
  have : CWComplexSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_cwComplexSpace
  have : FiniteDimensionalSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_finiteDimensional
  have : HomogeneousSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_homogeneous
  exact cw_finiteDimensional_homogeneous_stronglyLocallyHomogeneous

/-- The compact-open topology turns `Homeo(ℝP³)` into a topological group. -/
theorem realProjectiveThreeSpace_compactOpenHomeoGroup :
    CompactOpenHomeoGroup RealProjectiveThreeSpace := by
  have : CWComplexSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_cwComplexSpace
  have : LocallyCompactSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_locallyCompactSpace
  exact cw_locallyCompact_compactOpenHomeoGroup

/-- `ℝP³` has finitely many homeomorphism orbits. -/
theorem realProjectiveThreeSpace_finitelyManyOrbits :
    FinitelyManyOrbitsSpace RealProjectiveThreeSpace := by
  have : HomogeneousSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_homogeneous
  exact homogeneous_finitelyManyOrbits RealProjectiveThreeSpace

/-- `ℝP³` is not rigid. -/
theorem realProjectiveThreeSpace_not_rigid : ¬RigidSpace RealProjectiveThreeSpace := by
  have : Nontrivial RealProjectiveThreeSpace := realProjectiveThreeSpace_nontrivial
  exact topologicalGroup_not_rigid RealProjectiveThreeSpace

/-- `ℝP³` does not have the fixed point property. -/
theorem realProjectiveThreeSpace_not_fixedPointProperty :
    ¬FixedPointProperty RealProjectiveThreeSpace := by
  have : Nontrivial RealProjectiveThreeSpace := realProjectiveThreeSpace_nontrivial
  exact topologicalGroup_not_fixedPointProperty RealProjectiveThreeSpace

/-- `ℝP³` does not have the homeomorphism fixed point property. -/
theorem realProjectiveThreeSpace_not_homeomorphismFixedPointProperty :
    ¬HomeomorphismFixedPointProperty RealProjectiveThreeSpace := by
  have : Nontrivial RealProjectiveThreeSpace := realProjectiveThreeSpace_nontrivial
  exact topologicalGroup_not_homeomorphismFixedPointProperty RealProjectiveThreeSpace

/-- `ℝP³` admits an H-space structure. -/
theorem realProjectiveThreeSpace_admitsHSpaceStructure :
    AdmitsHSpaceStructure RealProjectiveThreeSpace := by
  have : AdmitsTopologicalGroupStructure RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_admitsTopologicalGroupStructure
  exact admitsTopologicalGroupStructure_admitsHSpaceStructure

/-- The fundamental group of `ℝP³` at every basepoint is isomorphic to `ℤ/2ℤ`. -/
theorem realProjectiveThreeSpace_fundamentalGroupMulEquiv (x : RealProjectiveThreeSpace) :
    Nonempty (FundamentalGroup RealProjectiveThreeSpace x ≃* Multiplicative (ZMod 2)) := by
  have : SimplyConnectedSpace ThreeSphere := threeSphere_simplyConnected
  obtain ⟨e, he⟩ := QuotientGroup.mk_surjective x
  let eOp : (antipodalSubgroup.op)ᵐᵒᵖ ≃* antipodalSubgroup :=
    { toFun := fun g ↦ ⟨(MulOpposite.unop g).val.unop, (MulOpposite.unop g).property⟩
      invFun := fun g ↦ MulOpposite.op ⟨MulOpposite.op g.val, g.property⟩
      left_inv := fun g ↦ by cases g; rfl
      right_inv := fun g ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨(isQuotientCoveringMap_threeSphereToRP3.fundamentalGroupEquiv
    (x := x) ⟨e, he⟩).trans (eOp.trans antipodalSubgroupMulEquiv)⟩

private lemma realProjectiveThreeSpace_pi1_bundle :
    ¬SimplyConnectedSpace RealProjectiveThreeSpace ∧
    AbelianFundamentalGroupSpace RealProjectiveThreeSpace ∧
    FiniteFundamentalGroupSpace RealProjectiveThreeSpace ∧
    FinitelyGeneratedFundamentalGroupSpace RealProjectiveThreeSpace ∧
    ¬TorsionFreeFundamentalGroupSpace RealProjectiveThreeSpace ∧
    ¬TrivialFirstHomologySpace RealProjectiveThreeSpace ∧
    ¬TorsionFreeHomologySpace RealProjectiveThreeSpace ∧
    ¬AcyclicSpace RealProjectiveThreeSpace :=
  have : PathConnectedSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_pathConnectedSpace
  pi1_zmod2_properties realProjectiveThreeSpace_fundamentalGroupMulEquiv

/-- `ℝP³` is not simply connected. -/
theorem realProjectiveThreeSpace_not_simplyConnected :
    ¬SimplyConnectedSpace RealProjectiveThreeSpace :=
  realProjectiveThreeSpace_pi1_bundle.1

/-- `ℝP³` has abelian fundamental group (`π₁(ℝP³) ≅ ℤ/2ℤ`). -/
theorem realProjectiveThreeSpace_abelianFundamentalGroup :
    AbelianFundamentalGroupSpace RealProjectiveThreeSpace :=
  realProjectiveThreeSpace_pi1_bundle.2.1

/-- `ℝP³` has finite fundamental group (`π₁(ℝP³) ≅ ℤ/2ℤ`). -/
theorem realProjectiveThreeSpace_finiteFundamentalGroup :
    FiniteFundamentalGroupSpace RealProjectiveThreeSpace :=
  realProjectiveThreeSpace_pi1_bundle.2.2.1

/-- `ℝP³` has finitely generated fundamental group (`π₁(ℝP³) ≅ ℤ/2ℤ`). -/
theorem realProjectiveThreeSpace_finitelyGeneratedFundamentalGroup :
    FinitelyGeneratedFundamentalGroupSpace RealProjectiveThreeSpace :=
  realProjectiveThreeSpace_pi1_bundle.2.2.2.1

/-- `ℝP³` does not have torsion-free fundamental group (`π₁(ℝP³) ≅ ℤ/2ℤ`). -/
theorem realProjectiveThreeSpace_not_torsionFreeFundamentalGroup :
    ¬TorsionFreeFundamentalGroupSpace RealProjectiveThreeSpace :=
  realProjectiveThreeSpace_pi1_bundle.2.2.2.2.1

/-- `ℝP³` does not have trivial first homology (`H₁(ℝP³; ℤ) ≅ ℤ/2ℤ`). -/
theorem realProjectiveThreeSpace_not_trivialFirstHomology :
    ¬TrivialFirstHomologySpace RealProjectiveThreeSpace :=
  realProjectiveThreeSpace_pi1_bundle.2.2.2.2.2.1

/-- `ℝP³` does not have torsion-free integral homology (`H₁(ℝP³; ℤ) ≅ ℤ/2ℤ`). -/
theorem realProjectiveThreeSpace_not_torsionFreeHomology :
    ¬TorsionFreeHomologySpace RealProjectiveThreeSpace :=
  realProjectiveThreeSpace_pi1_bundle.2.2.2.2.2.2.1

/-- `ℝP³` is not acyclic. -/
theorem realProjectiveThreeSpace_not_acyclic : ¬AcyclicSpace RealProjectiveThreeSpace :=
  realProjectiveThreeSpace_pi1_bundle.2.2.2.2.2.2.2

/-- `ℝP³` is not contractible. -/
theorem realProjectiveThreeSpace_not_contractible : ¬ContractibleSpace RealProjectiveThreeSpace :=
  fun _ ↦ realProjectiveThreeSpace_not_simplyConnected contractible_simplyConnected

/-- `ℝP³` is not aspherical (covered by `S³`, which is not aspherical). -/
theorem realProjectiveThreeSpace_not_aspherical : ¬AsphericalSpace RealProjectiveThreeSpace :=
  fun _ ↦ threeSphere_not_aspherical
    (aspherical_of_isCoveringMap_aspherical isCoveringMap_threeSphereToRP3)

/-- `ℝP³` does not have covering dimension at most `1`. -/
theorem realProjectiveThreeSpace_not_coveringDimLe_one :
    ¬CoveringDimLe RealProjectiveThreeSpace 1 :=
  not_coveringDimLe_one_of_antipodalQuotient (n := 3) (by omega) qRP3 continuous_qRP3
    surjective_qRP3 (fun x y ↦ by rw [qRP3_eq_iff, Subtype.ext_iff])

/-- `ℝP³` does not have dimension at most `1` (`¬DimAtMostOneSpace`). -/
theorem realProjectiveThreeSpace_not_dimAtMostOne :
    ¬DimAtMostOneSpace RealProjectiveThreeSpace :=
  fun h ↦ realProjectiveThreeSpace_not_coveringDimLe_one h.out

end RealProjectiveThreeSpaceLandmarks

/-! #### 12: `RealProjectivePlane` (`ℝP²`) -/

section RealProjectivePlaneLandmarks

/-- `ℝP²` is a CW complex (one 0-cell, one 1-cell, one 2-cell). -/
theorem realProjectivePlane_cwComplexSpace : CWComplexSpace RealProjectivePlane :=
  have : T2Space RealProjectivePlane := RealProjectivePlane.t2Space
  cwComplexSpace_of_antipodalQuotient (n := 2) RealProjectivePlane.ofSphere
    RealProjectivePlane.continuous_ofSphere RealProjectivePlane.surjective_ofSphere
    RealProjectivePlane.ofSphere_eq_iff

/-- The fundamental group of `ℝP²` at every basepoint is isomorphic to `ℤ/2ℤ`. -/
theorem realProjectivePlane_fundamentalGroupMulEquiv (x : RealProjectivePlane) :
    Nonempty (FundamentalGroup RealProjectivePlane x ≃* Multiplicative (ZMod 2)) := by
  let : MulAction (Multiplicative (ZMod 2)) (EuclSphere 2) := antipodalAction 2
  have : SimplyConnectedSpace (EuclSphere 2) := sphere_simplyConnected
  obtain ⟨e, he⟩ := RealProjectivePlane.surjective_ofSphere x
  exact ⟨(@IsQuotientCoveringMap.fundamentalGroupEquiv (EuclSphere 2) RealProjectivePlane _ _
    RealProjectivePlane.ofSphere (Multiplicative (ZMod 2)) _ (antipodalAction 2)
    isQuotientCoveringMap_ofSphere x ⟨e, he⟩ this).trans MulOpposite.opMulEquiv.symm⟩

private lemma realProjectivePlane_pi1_bundle :
    ¬SimplyConnectedSpace RealProjectivePlane ∧
    AbelianFundamentalGroupSpace RealProjectivePlane ∧
    FiniteFundamentalGroupSpace RealProjectivePlane ∧
    FinitelyGeneratedFundamentalGroupSpace RealProjectivePlane ∧
    ¬TorsionFreeFundamentalGroupSpace RealProjectivePlane ∧
    ¬TrivialFirstHomologySpace RealProjectivePlane ∧
    ¬TorsionFreeHomologySpace RealProjectivePlane ∧
    ¬AcyclicSpace RealProjectivePlane :=
  have : PathConnectedSpace RealProjectivePlane :=
    ⟨RealProjectivePlane.nonempty, RealProjectivePlane.pathPreconnectedSpace.joined⟩
  pi1_zmod2_properties realProjectivePlane_fundamentalGroupMulEquiv

/-- `ℝP²` is not simply connected. -/
theorem realProjectivePlane_not_simplyConnected : ¬SimplyConnectedSpace RealProjectivePlane :=
  realProjectivePlane_pi1_bundle.1

/-- `ℝP²` has abelian fundamental group (`π₁(ℝP²) ≅ ℤ/2ℤ`). -/
theorem realProjectivePlane_abelianFundamentalGroup :
    AbelianFundamentalGroupSpace RealProjectivePlane :=
  realProjectivePlane_pi1_bundle.2.1

/-- `ℝP²` has finite fundamental group (`π₁(ℝP²) ≅ ℤ/2ℤ`). -/
theorem realProjectivePlane_finiteFundamentalGroup :
    FiniteFundamentalGroupSpace RealProjectivePlane :=
  realProjectivePlane_pi1_bundle.2.2.1

/-- `ℝP²` has finitely generated fundamental group (`π₁(ℝP²) ≅ ℤ/2ℤ`). -/
theorem realProjectivePlane_finitelyGeneratedFundamentalGroup :
    FinitelyGeneratedFundamentalGroupSpace RealProjectivePlane :=
  realProjectivePlane_pi1_bundle.2.2.2.1

/-- `ℝP²` does not have torsion-free fundamental group (`π₁(ℝP²) ≅ ℤ/2ℤ`). -/
theorem realProjectivePlane_not_torsionFreeFundamentalGroup :
    ¬TorsionFreeFundamentalGroupSpace RealProjectivePlane :=
  realProjectivePlane_pi1_bundle.2.2.2.2.1

/-- `ℝP²` does not have trivial first homology (`H₁(ℝP²; ℤ) ≅ ℤ/2ℤ`). -/
theorem realProjectivePlane_not_trivialFirstHomology :
    ¬TrivialFirstHomologySpace RealProjectivePlane :=
  realProjectivePlane_pi1_bundle.2.2.2.2.2.1

/-- `ℝP²` does not have torsion-free integral homology (`H₁(ℝP²; ℤ) ≅ ℤ/2ℤ`). -/
theorem realProjectivePlane_not_torsionFreeHomology :
    ¬TorsionFreeHomologySpace RealProjectivePlane :=
  realProjectivePlane_pi1_bundle.2.2.2.2.2.2.1

/-- `ℝP²` is not acyclic. -/
theorem realProjectivePlane_not_acyclic : ¬AcyclicSpace RealProjectivePlane :=
  realProjectivePlane_pi1_bundle.2.2.2.2.2.2.2

/-- `ℝP²` is not aspherical (covered by `S²`, which is not aspherical). -/
theorem realProjectivePlane_not_aspherical : ¬AsphericalSpace RealProjectivePlane :=
  fun _ ↦ sphere_not_aspherical
    (aspherical_of_isCoveringMap_aspherical isCoveringMap_ofSphere)

/-- `ℝP²` does not have Euler characteristic zero (`χ(ℝP²) = 1 ≠ 0`, since `ℝP²` is rationally
acyclic). -/
theorem realProjectivePlane_not_eulerCharacteristicZero :
    ¬EulerCharacteristicZeroSpace RealProjectivePlane := by
  have : RationallyAcyclicSpace RealProjectivePlane := realProjectivePlane_rationallyAcyclic
  exact rationallyAcyclic_not_eulerCharacteristicZero

/-- `ℝP²` does not have covering dimension at most `1`. -/
theorem realProjectivePlane_not_coveringDimLe_one : ¬CoveringDimLe RealProjectivePlane 1 :=
  have : T2Space RealProjectivePlane := RealProjectivePlane.t2Space
  not_coveringDimLe_one_of_antipodalQuotient (n := 2) le_rfl RealProjectivePlane.ofSphere
    RealProjectivePlane.continuous_ofSphere RealProjectivePlane.surjective_ofSphere
    RealProjectivePlane.ofSphere_eq_iff

/-- `ℝP²` does not have dimension at most `1` (`¬DimAtMostOneSpace`). -/
theorem realProjectivePlane_not_dimAtMostOne : ¬DimAtMostOneSpace RealProjectivePlane :=
  fun h ↦ realProjectivePlane_not_coveringDimLe_one h.out

/-- `ℝP²` is homogeneous. -/
theorem realProjectivePlane_homogeneous : HomogeneousSpace RealProjectivePlane :=
  PolishSpaces.realProjectivePlane_homogeneous

/-- `ℝP²` is strongly locally homogeneous. -/
theorem realProjectivePlane_stronglyLocallyHomogeneous :
    StronglyLocallyHomogeneousSpace RealProjectivePlane := by
  have : CWComplexSpace RealProjectivePlane := realProjectivePlane_cwComplexSpace
  have : FiniteDimensionalSpace RealProjectivePlane :=
    PolishSpaces.realProjectivePlane_finiteDimensional
  have : HomogeneousSpace RealProjectivePlane := realProjectivePlane_homogeneous
  exact cw_finiteDimensional_homogeneous_stronglyLocallyHomogeneous

end RealProjectivePlaneLandmarks


end TopologyByExample.CWManifolds
