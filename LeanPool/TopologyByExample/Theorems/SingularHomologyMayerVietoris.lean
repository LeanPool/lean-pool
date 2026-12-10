/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import LeanPool.TopologyByExample.Theorems.CWComplexProperties

/-!
# Hurewicz theorem in degree 1 and the Mayer–Vietoris sequence for singular homology

This file establishes two foundational theorems for `TopologyByExample.SingularHomology`:

1. **Hurewicz theorem in degree 1**: for a path-connected space `X` with basepoint `x₀`, the
   Hurewicz map induces a group isomorphism
   `Abelianization (FundamentalGroup X x₀) ≃* Multiplicative (SingularHomology ℤ X 1)`
   (`TopologyByExample.hurewiczH1`), yielding the study implications
   `TopologyByExample.simplyConnected_trivialFirstHomology` and
   `TopologyByExample.pathConnected_abelianFundamentalGroup_trivialFirstHomology_simplyConnected`.
2. **Mayer–Vietoris long exact sequence**: via barycentric subdivision, chain homotopy, and the
   Lebesgue number lemma, the inclusion of `{U, V}`-small singular chains into all singular chains
   is a quasi-isomorphism for any open cover `U ∪ V = Set.univ`, yielding the Mayer–Vietoris
   long exact sequence (`TopologyByExample.mayerVietorisBoundary`, `mayerVietoris_exact_left`,
   `mayerVietoris_exact_mid`, `mayerVietoris_exact_right`) and explicit homology computations for
   the circle, `n`-spheres, and the 2-torus (`TopologyByExample.singularHomologyCircleEquiv`,
   `TopologyByExample.singularHomologySphereEquiv`,
   `TopologyByExample.singularHomologySphere3Equiv`,
   `TopologyByExample.singularHomologyCircleProdSuccEquiv`,
   `TopologyByExample.singularHomologyTorusEquiv`).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open Convexity
open scoped Simplicial

namespace TopologyByExample

universe u v

/-! ### Basic singular homology helpers and homotopy invariance -/

section BasicHelpers

/-- The singular chain complex of `X` with coefficients in `R : Type`, living in
`ChainComplex (ModuleCat.{u} R) ℕ`. -/
abbrev singularChainComplex (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)

/-- The morphism on singular homology induced by a continuous map `f : C(X, Y)`. -/
def singularHomologyMap (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    SingularHomology R X n ⟶ SingularHomology R Y n :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)

/-- Functoriality on identity: the identity map induces the identity on singular homology. -/
@[simp]
theorem singularHomologyMap_id (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X] (n : ℕ) :
    singularHomologyMap R (ContinuousMap.id X) n = 𝟙 (SingularHomology R X n) :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map_id (TopCat.of X)

/-- Functoriality on composition of continuous maps. -/
theorem singularHomologyMap_comp (R : Type) [CommRing R] {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    singularHomologyMap R (g.comp f) n =
      singularHomologyMap R f n ≫ singularHomologyMap R g n :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

/-- Homotopic continuous maps induce equal morphisms on `SingularHomology`. -/
theorem singularHomologyMap_congr_homotopic (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) (n : ℕ) :
    singularHomologyMap R f n = singularHomologyMap R g n := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of R (ULift.{u} R)) n

/-- A homotopy equivalence induces a linear equivalence on singular homology in every degree. -/
def homotopyEquivSingularHomologyEquiv (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    SingularHomology R X n ≃ₗ[R] SingularHomology R Y n := by
  let iso : SingularHomology R X n ≅ SingularHomology R Y n :=
    { hom := singularHomologyMap R e.toFun n
      inv := singularHomologyMap R e.invFun n
      hom_inv_id := by
        rw [← singularHomologyMap_comp,
          singularHomologyMap_congr_homotopic R e.left_inv n, singularHomologyMap_id]
      inv_hom_id := by
        rw [← singularHomologyMap_comp,
          singularHomologyMap_congr_homotopic R e.right_inv n, singularHomologyMap_id] }
  exact iso.toLinearEquiv

/-- A totally disconnected space has trivial singular homology in every positive degree. -/
theorem totallyDisconnected_singularHomology_subsingleton (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [TotallyDisconnectedSpace X] {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (SingularHomology R X n) := by
  have h0 : IsZero (SingularHomology R X n) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} R) n
      (ModuleCat.of R (ULift.{u} R)) (TopCat.of X) (by omega)
  exact ⟨fun a b ↦ by
    have ha : a = 0 := by
      have hid := h0.eq_of_src (𝟙 (SingularHomology R X n)) 0
      simpa using congrArg (fun f : SingularHomology R X n ⟶ _ ↦ f a) hid
    have hb : b = 0 := by
      have hid := h0.eq_of_src (𝟙 (SingularHomology R X n)) 0
      simpa using congrArg (fun f : SingularHomology R X n ⟶ _ ↦ f b) hid
    rw [ha, hb]⟩

/-- A contractible space has trivial singular homology in every positive degree. -/
theorem contractible_singularHomology_subsingleton (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [ContractibleSpace X] {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (SingularHomology R X n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X (PUnit.{u + 1})
  have : Subsingleton (SingularHomology R (PUnit.{u + 1}) n) :=
    totallyDisconnected_singularHomology_subsingleton R hn
  exact (homotopyEquivSingularHomologyEquiv R e n).toEquiv.subsingleton

/-- An empty space has trivial singular homology in every degree. -/
theorem isEmpty_singularHomology_subsingleton (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [IsEmpty X] (n : ℕ) :
    Subsingleton (SingularHomology R X n) := by
  have hdim : (TopCat.toSSet.obj (TopCat.of X)).HasDimensionLT 0 := by
    rw [← SSet.notNonempty_iff_hasDimensionLT_zero]
    rintro ⟨x⟩
    exact IsEmpty.false ((TopCat.toSSetObjEquiv (TopCat.of X) _ x) (StdSimplex.single 0))
  have h0 : IsZero (singularChainComplex R X) := SSet.isZero_chainComplex _ _
  have hH : IsZero (SingularHomology R X n) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ n).map_isZero h0
  exact ⟨fun a b ↦ by
    have hid := hH.eq_of_src (𝟙 (SingularHomology R X n)) 0
    have ha : a = 0 := by simpa using congrArg (fun f : SingularHomology R X n ⟶ _ ↦ f a) hid
    have hb : b = 0 := by simpa using congrArg (fun f : SingularHomology R X n ⟶ _ ↦ f b) hid
    rw [ha, hb]⟩

/-- The canonical augmentation map `H_0(X; R) →ₗ[R] R`. -/
def singularHomologyZeroAug (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    SingularHomology R X 0 →ₗ[R] R :=
  ULift.moduleEquiv.toLinearMap.comp
    (TopCat.singularHomology₀ε (TopCat.of X) (ModuleCat.of R (ULift.{u} R))).hom

/-- The zeroth singular homology of a path-connected space is linearly equivalent to `R`. -/
def pathConnectedSingularHomologyZeroEquiv (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] :
    SingularHomology R X 0 ≃ₗ[R] R :=
  (asIso (TopCat.singularHomology₀ε (TopCat.of X)
    (ModuleCat.of R (ULift.{u} R)))).toLinearEquiv.trans ULift.moduleEquiv

/-- `pathConnectedSingularHomologyZeroEquiv` agrees with `singularHomologyZeroAug`. -/
@[simp]
theorem pathConnectedSingularHomologyZeroEquiv_apply (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x : SingularHomology R X 0) :
    pathConnectedSingularHomologyZeroEquiv R x = singularHomologyZeroAug R X x :=
  rfl

end BasicHelpers

/-! ### Concrete `Finsupp` singular chain complex -/

section ConcreteChainComplex

/-- The `i`-th face map `Δ^n → Δ^(n+1)` on standard topological simplices. -/
def stdFaceMap {n : ℕ} (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ i.succAbove⟩

/-- The concrete module of singular `n`-chains on `X` with coefficients in `R`, represented as
finitely supported functions from continuous `n`-simplices to `R`. -/
abbrev ConcreteChain (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  C(StdSimplex ℝ (Fin (n + 1)), X) →₀ R

/-- The boundary linear map `C_{n+1}(X; R) →ₗ[R] C_n(X; R)` on concrete singular chains. -/
def concreteBoundary (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X (n + 1) →ₗ[R] ConcreteChain R X n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (s.comp (stdFaceMap i)) (1 : R))

/-- Action of `concreteBoundary` on a single generator `Finsupp.single s r`. -/
@[simp]
theorem concreteBoundary_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) (s : C(StdSimplex ℝ (Fin (n + 2)), X)) (r : R) :
    concreteBoundary R X n (Finsupp.single s r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (s.comp (stdFaceMap i)) r := by
  simp only [concreteBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Pushforward of concrete singular chains along a continuous map `f : C(X, Y)`. -/
def concreteMapChain (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R Y n :=
  Finsupp.lmapDomain R R (fun s : C(StdSimplex ℝ (Fin (n + 1)), X) ↦ f.comp s)

/-- Action of `concreteMapChain` on a single generator `Finsupp.single s r`. -/
@[simp]
theorem concreteMapChain_single (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (s : C(StdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    concreteMapChain R f n (Finsupp.single s r) = Finsupp.single (f.comp s) r :=
  Finsupp.mapDomain_single

/-- Pushforward of concrete singular chains along the identity map is the identity. -/
theorem concreteMapChain_id (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X] (n : ℕ) :
    concreteMapChain R (ContinuousMap.id X) n = LinearMap.id := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp

/-- Functoriality of `concreteMapChain` on composition of continuous maps. -/
theorem concreteMapChain_comp (R : Type) [CommRing R] {X : Type u} {Y : Type v} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    concreteMapChain R (g.comp f) n =
      (concreteMapChain R g n).comp (concreteMapChain R f n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp [ContinuousMap.comp_assoc]

/-- `concreteMapChain` commutes with the concrete singular boundary operator. -/
theorem concreteBoundary_comp_mapChain (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (concreteBoundary R Y n).comp (concreteMapChain R f (n + 1)) =
      (concreteMapChain R f n).comp (concreteBoundary R X n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, concreteMapChain_single,
    concreteBoundary_single, map_sum, map_smul, ContinuousMap.comp_assoc]

/-- The simplicial identity `∂_n ∘ ∂_{n+1} = 0` on concrete singular chains. -/
theorem concreteBoundary_comp_concreteBoundary (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (concreteBoundary R X n).comp (concreteBoundary R X (n + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    concreteBoundary_single, map_sum, map_smul]
  have hpair : ∀ (i : Fin (n + 3)) (j : Fin (n + 2)),
      (s.comp (stdFaceMap i)).comp (stdFaceMap j) =
        s.comp ⟨StdSimplex.map (i.succAbove ∘ j.succAbove), by fun_prop⟩ := by
    intro i j
    ext t
    simp [stdFaceMap, StdSimplex.map_comp]
  have hsum :
      ∑ i : Fin (n + 3), (-1 : R) ^ i.val •
        ∑ j : Fin (n + 2), (-1 : R) ^ j.val •
          Finsupp.single ((s.comp (stdFaceMap i)).comp (stdFaceMap j)) r =
      ∑ p : Fin (n + 3) × Fin (n + 2),
        ((-1 : R) ^ (p.1.val + p.2.val)) •
          Finsupp.single ((s.comp (stdFaceMap p.1)).comp (stdFaceMap p.2)) r := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, pow_add]
  rw [hsum]
  let S₁ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter fun p ↦ p.2.val < p.1.val
  let S₂ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter fun p ↦ p.1.val ≤ p.2.val
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    omega
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext p
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have hbij :
      ∑ p ∈ S₁, ((-1 : R) ^ (p.1.val + p.2.val)) •
        Finsupp.single ((s.comp (stdFaceMap p.1)).comp (stdFaceMap p.2)) r =
      - ∑ q ∈ S₂, ((-1 : R) ^ (q.1.val + q.2.val)) •
        Finsupp.single ((s.comp (stdFaceMap q.1)).comp (stdFaceMap q.2)) r := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp ↦ (p.2.castSucc, p.1.pred (by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        intro h0
        rw [h0] at hp
        simp at hp)))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h2, h1⟩
      have h2' : p₁.2 = p₂.2 := Fin.castSucc_injective _ h2
      have h1' : p₁.1 = p₂.1 := by
        apply Fin.ext
        have := congrArg Fin.val h1
        simp only [Fin.val_pred] at this
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        omega
      exact Prod.ext h1' h2'
    · intro q hq
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2.succ, q.1.castPred (by
        intro hlast
        have : q.1.val = n + 2 := by rw [hlast]; rfl
        have := q.2.isLt
        omega)), ?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Fin.coe_castPred]
        omega
      · ext
        · simp
        · simp
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hsign : (-1 : R) ^ (p.1.val + p.2.val) =
          - ((-1 : R) ^ (p.2.val + (p.1.val - 1))) := by
        have heq : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
        rw [heq, pow_succ, mul_neg_one]
      have hface : (s.comp (stdFaceMap p.1)).comp (stdFaceMap p.2) =
          (s.comp (stdFaceMap p.2.castSucc)).comp
            (stdFaceMap (p.1.pred (by intro h0; rw [h0] at hp; simp at hp))) := by
        rw [hpair, hpair]
        congr 1
        apply ContinuousMap.ext
        intro t
        dsimp
        congr 1
        funext k
        simp only [Function.comp_apply]
        by_cases h1 : k.val < p.2.val
        · have hk1 : k.castSucc < p.2 := by simpa [Fin.lt_def] using h1
          have hk2 : k.castSucc < p.1.pred (by intro h0; rw [h0] at hp; simp at hp) := by
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred]; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hk1, Fin.succAbove_of_castSucc_lt _ _ hk2,
            Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
            Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
        · by_cases h2 : k.val < p.1.val - 1
          · have hk1 : p.2 ≤ k.castSucc := by simp [Fin.le_def]; omega
            have hk2 : k.castSucc < p.1.pred (by intro h0; rw [h0] at hp; simp at hp) := by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred]; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hk1, Fin.succAbove_of_castSucc_lt _ _ hk2,
              Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
              Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
            ext; simp
          · have hk1 : p.2 ≤ k.castSucc := by simp [Fin.le_def]; omega
            have hk2 : p.1.pred (by intro h0; rw [h0] at hp; simp at hp) ≤ k.castSucc := by
              simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred]; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hk1, Fin.succAbove_of_le_castSucc _ _ hk2,
              Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega),
              Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
      rw [hface, Fin.val_castSucc, Fin.val_pred, hsign, neg_smul]
  rw [hbij, neg_add_cancel]

/-- The concrete `Finsupp`-based singular chain complex of `X` with coefficients in `R`. -/
abbrev concreteSingularChainComplex (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (ConcreteChain R X n)
  d i j :=
    if h : j + 1 = i then
      eqToHom (by rw [h]) ≫ ModuleCat.ofHom (concreteBoundary R X j)
    else 0
  shape i j hij := by
    have hne : ¬ (j + 1 = i) := fun h ↦ hij h
    simp [hne]
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    subst hij
    subst hjk
    simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
    apply ModuleCat.hom_ext
    exact concreteBoundary_comp_concreteBoundary R X k

/-- The differential `d (n + 1) n` of `concreteSingularChainComplex` is `concreteBoundary`. -/
theorem concreteSingularChainComplex_d_succ (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (j : ℕ) :
    (concreteSingularChainComplex R X).d (j + 1) j =
      ModuleCat.ofHom (concreteBoundary R X j) := by
  simp [concreteSingularChainComplex]

/-- The morphism of concrete singular chain complexes induced by a continuous map `f : C(X, Y)`. -/
@[simps f]
def concreteSingularChainMap (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    concreteSingularChainComplex R X ⟶ concreteSingularChainComplex R Y where
  f n := ModuleCat.ofHom (concreteMapChain R f n)
  comm' i j hij := by
    change j + 1 = i at hij
    subst hij
    rw [concreteSingularChainComplex_d_succ, concreteSingularChainComplex_d_succ]
    apply ModuleCat.hom_ext
    exact concreteBoundary_comp_mapChain R f j

/-- Cofan exhibiting `J →₀ R` as the coproduct of copies of `ULift R` indexed by `J`. -/
abbrev finsuppCofan (R : Type) [CommRing R] (J : Type u) :
    Cofan (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) :=
  Cofan.mk (ModuleCat.of R (J →₀ R)) fun i ↦
    ModuleCat.ofHom ((Finsupp.lsingle i).comp ULift.moduleEquiv.toLinearMap)

/-- The cofan `finsuppCofan R J` is a colimit cofan. -/
def isColimitFinsuppCofan (R : Type) [CommRing R] (J : Type u) :
    IsColimit (finsuppCofan R J) :=
  Cofan.IsColimit.mk (finsuppCofan R J)
    (fun s ↦ ModuleCat.ofHom (Finsupp.lsum R fun i ↦
      (s.inj i).hom.comp ULift.moduleEquiv.symm.toLinearMap))
    (fun s i ↦ by
      apply ModuleCat.hom_ext
      ext ⟨r⟩
      change (Finsupp.lsum R fun j ↦
          (s.inj j).hom.comp ULift.moduleEquiv.symm.toLinearMap) (Finsupp.single i r) =
        (s.inj i).hom (ULift.up r)
      rw [Finsupp.lsum_single]
      rfl)
    (fun s m hm ↦ by
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext fun r ↦ ?_
      have hi := congrArg
        (fun φ : ModuleCat.of R (ULift.{u} R) ⟶ s.pt ↦ φ.hom (ULift.up r)) (hm i)
      rw [ModuleCat.hom_comp] at hi
      change m.hom (Finsupp.single i r) =
        (Finsupp.lsum R fun j ↦
          (s.inj j).hom.comp ULift.moduleEquiv.symm.toLinearMap) (Finsupp.single i r)
      rw [Finsupp.lsum_single]
      exact hi)

/-- Degreewise isomorphism between the Mathlib coproduct of `ULift R` indexed by `J` and
`J →₀ R` in `ModuleCat.{u} R`. -/
def sigmaULiftIsoFinsupp (R : Type) [CommRing R] (J : Type u) :
    (∐ fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) ≅ ModuleCat.of R (J →₀ R) :=
  IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct _) (isColimitFinsuppCofan R J)

/-- Evaluation of `sigmaULiftIsoFinsupp.hom` on a coproduct summand generator. -/
@[simp]
theorem sigmaULiftIsoFinsupp_hom_apply (R : Type) [CommRing R] (J : Type u) (i : J) (r : R) :
    (sigmaULiftIsoFinsupp R J).hom
      (Sigma.ι (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) i (ULift.up r)) =
      Finsupp.single i r := by
  have h := congrArg (fun φ : ModuleCat.of R (ULift.{u} R) ⟶ ModuleCat.of R (J →₀ R) ↦
    φ (ULift.up r))
    (IsColimit.comp_coconePointUniqueUpToIso_hom
      (coproductIsCoproduct (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)))
      (isColimitFinsuppCofan R J) ⟨i⟩)
  simpa [sigmaULiftIsoFinsupp] using h

/-- Evaluation of `sigmaULiftIsoFinsupp.inv` on a `Finsupp.single` generator. -/
@[simp]
theorem sigmaULiftIsoFinsupp_inv_single (R : Type) [CommRing R] (J : Type u) (i : J) (r : R) :
    (sigmaULiftIsoFinsupp R J).inv (Finsupp.single i r) =
      Sigma.ι (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) i (ULift.up r) := by
  have h := congrArg (sigmaULiftIsoFinsupp R J).inv (sigmaULiftIsoFinsupp_hom_apply R J i r)
  simpa using h.symm

/-- Canonical isomorphism between Mathlib's `singularChainComplex R X` and
`concreteSingularChainComplex R X`. -/
def singularChainComplexIsoConcrete (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    singularChainComplex R X ≅ concreteSingularChainComplex R X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      (sigmaULiftIsoFinsupp R ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)) ≪≫
        LinearEquiv.toModuleIso
          (Finsupp.domLCongr (R := R) (M := R) (TopCat.toSSetObjEquiv (TopCat.of X) _)))
    (fun i j hij ↦ by
      change j + 1 = i at hij
      subst hij
      apply SSet.chainComplex_hom_ext
      intro x
      change (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
          ((sigmaULiftIsoFinsupp R _ ≪≫
            LinearEquiv.toModuleIso (Finsupp.domLCongr (R := R) (M := R)
              (TopCat.toSSetObjEquiv (TopCat.of X) _))).hom ≫
            (concreteSingularChainComplex R X).d (j + 1) j) =
        ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
          ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R (ULift.{u} R))).d
            (j + 1) j) ≫
          (sigmaULiftIsoFinsupp R _ ≪≫
            LinearEquiv.toModuleIso (Finsupp.domLCongr (R := R) (M := R)
              (TopCat.toSSetObjEquiv (TopCat.of X) _))).hom
      rw [SSet.ιChainComplex_d, Preadditive.sum_comp, concreteSingularChainComplex_d_succ]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ⟨r⟩ ↦ ?_
      simp only [ModuleCat.hom_comp, ModuleCat.hom_sum, Preadditive.zsmul_comp, ModuleCat.hom_zsmul,
        Iso.trans_hom, LinearEquiv.toModuleIso_hom, SSet.ιChainComplex, ModuleCat.hom_ofHom,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      have h1 : ∀ (k : ℕ) (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌),
          (sigmaULiftIsoFinsupp R _).hom.hom
            ((Sigma.ι (fun _ ↦ ModuleCat.of R (ULift.{u} R)) y).hom (ULift.up r)) =
            Finsupp.single y r :=
        fun _ y ↦ sigmaULiftIsoFinsupp_hom_apply R _ y r
      rw [h1 (j + 1) x, Finsupp.domLCongr_single, concreteBoundary_single]
      refine Finset.sum_congr (M := ConcreteChain R X j) rfl fun k _ ↦ ?_
      rw [h1 j ((TopCat.toSSet.obj (TopCat.of X)).δ k x), Finsupp.domLCongr_single]
      have hδ : TopCat.toSSetObjEquiv (TopCat.of X) _
          ((TopCat.toSSet.obj (TopCat.of X)).δ k x) =
          (TopCat.toSSetObjEquiv (TopCat.of X) _ x).comp (stdFaceMap k) := by
        ext t
        exact TopCat.toSSetObjEquiv_δ_apply x k t
      rw [hδ, ← Int.cast_smul_eq_zsmul R]
      simp)

/-- Action of `singularChainComplexIsoConcrete` on a single simplex generator. -/
theorem singularChainComplexIsoConcrete_hom_f_ι_apply (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (n : ℕ)
    (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (r : R) :
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
      (singularChainComplexIsoConcrete R X).hom.f n).hom (ULift.up r) =
      Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) _ x) r := by
  have h1 : (sigmaULiftIsoFinsupp R _).hom.hom
      ((Sigma.ι (fun _ ↦ ModuleCat.of R (ULift.{u} R)) x).hom (ULift.up r)) =
      Finsupp.single x r :=
    sigmaULiftIsoFinsupp_hom_apply R _ x r
  change (Finsupp.domLCongr (R := R) (M := R) (TopCat.toSSetObjEquiv (TopCat.of X) _))
      ((sigmaULiftIsoFinsupp R _).hom.hom
        ((Sigma.ι (fun _ ↦ ModuleCat.of R (ULift.{u} R)) x).hom (ULift.up r))) = _
  rw [h1, Finsupp.domLCongr_single]

/-- Naturality of `singularChainComplexIsoConcrete` with respect to continuous maps. -/
theorem singularChainComplexIsoConcrete_naturality (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f) ≫
      (singularChainComplexIsoConcrete R Y).hom =
    (singularChainComplexIsoConcrete R X).hom ≫ concreteSingularChainMap R f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply SSet.chainComplex_hom_ext
  intro x
  change ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of R (ULift.{u} R))).f n) ≫
      ((singularChainComplexIsoConcrete R Y).hom).f n =
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
      ((singularChainComplexIsoConcrete R X).hom).f n) ≫ (concreteSingularChainMap R f).f n
  rw [SSet.ι_chainComplexMap_f]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun ⟨r⟩ ↦ ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, singularChainComplexIsoConcrete_hom_f_ι_apply,
    singularChainComplexIsoConcrete_hom_f_ι_apply]
  simp only [concreteSingularChainMap_f, ModuleCat.hom_ofHom, concreteMapChain_single]
  rfl

/-- Linear equivalence between `SingularHomology R X n` and the `n`-th homology of
`concreteSingularChainComplex R X`. -/
def singularHomologyIsoConcrete (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) :
    SingularHomology R X n ≅ (concreteSingularChainComplex R X).homology n :=
  HomologicalComplex.homologyMapIso (singularChainComplexIsoConcrete R X) n

end ConcreteChainComplex

/-! ### Hurewicz theorem in degree 1 -/

section HurewiczDegreeOne

/-- Every standard topological `n`-simplex is contractible (via linear contraction to vertex
`0`). -/
instance stdSimplex_contractibleSpace (n : ℕ) :
    ContractibleSpace (StdSimplex ℝ (Fin (n + 1))) := by
  refine ⟨⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ (StdSimplex.single 0)
    left_inv := ⟨{
      toFun := fun p ↦
        Convexity.convexCombPair (R := ℝ) p.1 (unitInterval.symm p.1)
          (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 (.single 0)
      continuous_toFun := by
        rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
        refine continuous_pi fun i ↦ ?_
        have hfun : ∀ p : unitInterval × StdSimplex ℝ (Fin (n + 1)),
            (Convexity.convexCombPair (R := ℝ) p.1 (unitInterval.symm p.1)
              (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 (.single 0)).weights i =
            (p.1 : ℝ) * p.2.weights i +
              (1 - (p.1 : ℝ)) * (StdSimplex.single (R := ℝ) (0 : Fin (n + 1))).weights i := by
          intro p
          simp [StdSimplex.weights_convexCombPair, unitInterval.coe_symm_eq, Finsupp.single_apply]
          split_ifs <;> ring
        simp only [Function.comp_def, hfun]
        have hwi : Continuous (fun s : StdSimplex ℝ (Fin (n + 1)) ↦ s.weights i) :=
          (continuous_apply i).comp
            (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous
        fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

/-- Concrete integral `1`-cycles on `X`. -/
abbrev concreteZ1 (X : Type u) [TopologicalSpace X] : Submodule ℤ (ConcreteChain ℤ X 1) :=
  LinearMap.ker (concreteBoundary ℤ X 0)

/-- The boundary map `C_2(X; ℤ) →ₗ[ℤ] Z_1(X; ℤ)`. -/
def concreteD2ToZ1 (X : Type u) [TopologicalSpace X] :
    ConcreteChain ℤ X 2 →ₗ[ℤ] concreteZ1 X :=
  (concreteBoundary ℤ X 1).codRestrict (concreteZ1 X) fun c ↦ by
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (concreteBoundary_comp_concreteBoundary ℤ X 0) c

/-- Concrete integral `1`-boundaries inside `Z_1(X; ℤ)`. -/
abbrev concreteB1 (X : Type u) [TopologicalSpace X] : Submodule ℤ (concreteZ1 X) :=
  LinearMap.range (concreteD2ToZ1 X)

/-- Concrete first integral singular homology `Z_1(X; ℤ) / B_1(X; ℤ)`. -/
abbrev ConcreteH1 (X : Type u) [TopologicalSpace X] : Type u :=
  concreteZ1 X ⧸ concreteB1 X

/-- Linear equivalence between `SingularHomology ℤ X 1` and `ConcreteH1 X`. -/
def singularHomologyOneEquivConcreteH1 (X : Type u) [TopologicalSpace X] :
    SingularHomology ℤ X 1 ≃ₗ[ℤ] ConcreteH1 X := by
  let K := concreteSingularChainComplex ℤ X
  let e1 : SingularHomology ℤ X 1 ≅ K.homology 1 := singularHomologyIsoConcrete ℤ X 1
  let e2 : K.homology 1 ≅ (K.sc' 2 1 0).homology :=
    ShortComplex.homologyMapIso (K.isoSc' 2 1 0 (by simp) (by simp))
  let e3 : (K.sc' 2 1 0).homology ≅ (K.sc' 2 1 0).moduleCatLeftHomologyData.H :=
    (K.sc' 2 1 0).moduleCatHomologyIso
  have hker : LinearMap.ker ((K.sc' 2 1 0).g.hom) = concreteZ1 X := by
    change LinearMap.ker ((K.d 1 0).hom) = concreteZ1 X
    rw [concreteSingularChainComplex_d_succ]
    rfl
  let eK : LinearMap.ker ((K.sc' 2 1 0).g.hom) ≃ₗ[ℤ] concreteZ1 X :=
    LinearEquiv.ofEq _ _ hker
  have hrange : (LinearMap.range (K.sc' 2 1 0).moduleCatToCycles).map eK.toLinearMap =
      concreteB1 X := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, hcz⟩
      refine ⟨c, ?_⟩
      apply Subtype.ext
      have hd : (K.sc' 2 1 0).f.hom c = concreteBoundary ℤ X 1 c := by
        change (K.d 2 1).hom c = concreteBoundary ℤ X 1 c
        rw [concreteSingularChainComplex_d_succ]
        rfl
      have hval : ((K.sc' 2 1 0).f.hom c) = z := congrArg Subtype.val hcz
      exact hd.symm.trans hval
    · rintro ⟨c, hc⟩
      have hd : (K.sc' 2 1 0).f.hom c = concreteBoundary ℤ X 1 c := by
        change (K.d 2 1).hom c = concreteBoundary ℤ X 1 c
        rw [concreteSingularChainComplex_d_succ]
        rfl
      refine ⟨(K.sc' 2 1 0).moduleCatToCycles c, ⟨c, rfl⟩, ?_⟩
      apply Subtype.ext
      exact hd.trans (congrArg Subtype.val hc)
  let eQ : (K.sc' 2 1 0).moduleCatLeftHomologyData.H ≃ₗ[ℤ] ConcreteH1 X :=
    Submodule.quotEquivOfEq _ _ (by rfl) |>.trans (Submodule.Quotient.equiv _ _ eK hrange)
  exact (e1 ≪≫ e2 ≪≫ e3).toLinearEquiv.trans eQ

/-- Convert a path `γ : Path x y` into a singular `1`-simplex `Δ¹ → X`. -/
def pathToSimplex {X : Type u} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    C(StdSimplex ℝ (Fin 2), X) :=
  γ.toContinuousMap.comp StdSimplex.homeomorphI.asContinuousMap

/-- Convert a singular `1`-simplex `s : C(Δ¹, X)` into a path from `s (.single 0)` to
`s (.single 1)`. -/
def simplexToPath {X : Type u} [TopologicalSpace X] (s : C(StdSimplex ℝ (Fin 2), X)) :
    Path (s (.single 0)) (s (.single 1)) where
  toContinuousMap := s.comp StdSimplex.homeomorphI.symm.asContinuousMap
  source' := by simp
  target' := by simp

/-- Converting a `1`-simplex to a path and back recovers the original `1`-simplex. -/
@[simp]
theorem pathToSimplex_simplexToPath {X : Type u} [TopologicalSpace X]
    (s : C(StdSimplex ℝ (Fin 2), X)) :
    pathToSimplex (simplexToPath s) = s := by
  ext t
  simp [pathToSimplex, simplexToPath]

/-- The singular `1`-chain associated to a path `γ : Path x y`. -/
def pathChain {X : Type u} [TopologicalSpace X] {x y : X} (γ : Path x y) : ConcreteChain ℤ X 1 :=
  Finsupp.single (pathToSimplex γ) (1 : ℤ)

/-- The constant singular `n`-simplex at a point `x : X`. -/
def constSimplex {X : Type u} [TopologicalSpace X] (n : ℕ) (x : X) :
    C(StdSimplex ℝ (Fin (n + 1)), X) :=
  ContinuousMap.const _ x

/-- The boundary of a `1`-simplex `s` is the difference of its endpoint `0`-simplices. -/
theorem concreteBoundary_zero_single {X : Type u} [TopologicalSpace X]
    (s : C(StdSimplex ℝ (Fin 2), X)) (r : ℤ) :
    concreteBoundary ℤ X 0 (Finsupp.single s r) =
      Finsupp.single (constSimplex 0 (s (.single 1))) r -
        Finsupp.single (constSimplex 0 (s (.single 0))) r := by
  rw [concreteBoundary_single, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, ← sub_eq_add_neg]
  have h0 : s.comp (stdFaceMap (0 : Fin 2)) = constSimplex 0 (s (.single 1)) := by
    ext t
    have ht : t = .single 0 := Subsingleton.elim t (.single 0)
    subst ht
    simp [stdFaceMap, constSimplex, StdSimplex.map_single]
  have h1 : s.comp (stdFaceMap (1 : Fin 2)) = constSimplex 0 (s (.single 0)) := by
    ext t
    have ht : t = .single 0 := Subsingleton.elim t (.single 0)
    subst ht
    simp [stdFaceMap, constSimplex, StdSimplex.map_single]
  rw [h0, h1]

/-- The boundary of `pathChain γ` is `constSimplex 0 y - constSimplex 0 x`. -/
theorem concreteBoundary_zero_pathChain {X : Type u} [TopologicalSpace X] {x y : X}
    (γ : Path x y) :
    concreteBoundary ℤ X 0 (pathChain γ) =
      Finsupp.single (constSimplex 0 y) 1 - Finsupp.single (constSimplex 0 x) 1 := by
  rw [pathChain, concreteBoundary_zero_single]
  have h1 : pathToSimplex γ (.single 1) = y := by simp [pathToSimplex]
  have h0 : pathToSimplex γ (.single 0) = x := by simp [pathToSimplex]
  rw [h1, h0]

/-- Every loop `γ : Path x x` gives a `1`-cycle `pathChain γ ∈ concreteZ1 X`. -/
theorem pathChain_mem_concreteZ1 {X : Type u} [TopologicalSpace X] {x : X} (γ : Path x x) :
    pathChain γ ∈ concreteZ1 X := by
  rw [LinearMap.mem_ker, concreteBoundary_zero_pathChain, sub_self]

/-- A constant `1`-simplex is a `1`-boundary (the boundary of the constant `2`-simplex). -/
theorem constSimplex_one_mem_range_d2 {X : Type u} [TopologicalSpace X] (x : X) :
    Finsupp.single (constSimplex 1 x) (1 : ℤ) ∈ LinearMap.range (concreteBoundary ℤ X 1) := by
  refine ⟨Finsupp.single (constSimplex 2 x) 1, ?_⟩
  rw [concreteBoundary_single, Fin.sum_univ_three]
  have hc : ∀ i : Fin 3, (constSimplex 2 x).comp (stdFaceMap i) = constSimplex 1 x :=
    fun _ ↦ rfl
  simp [hc]

private theorem weights_stdFaceMap_apply {n : ℕ} (k : Fin (n + 2))
    (t : StdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 2)) :
    (stdFaceMap k t).weights j =
      ∑ i : Fin (n + 1), if k.succAbove i = j then t.weights i else 0 := by
  change (StdSimplex.map k.succAbove t).weights j = _
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.single_apply]

private theorem weights_stdFaceMap_zero (t : StdSimplex ℝ (Fin 2)) :
    (stdFaceMap (0 : Fin 3) t).weights 0 = 0 ∧
    (stdFaceMap (0 : Fin 3) t).weights 1 = t.weights 0 ∧
    (stdFaceMap (0 : Fin 3) t).weights 2 = t.weights 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [weights_stdFaceMap_apply, Fin.sum_univ_two] <;>
    simp [Fin.succAbove]

private theorem weights_stdFaceMap_one (t : StdSimplex ℝ (Fin 2)) :
    (stdFaceMap (1 : Fin 3) t).weights 0 = t.weights 0 ∧
    (stdFaceMap (1 : Fin 3) t).weights 1 = 0 ∧
    (stdFaceMap (1 : Fin 3) t).weights 2 = t.weights 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [weights_stdFaceMap_apply, Fin.sum_univ_two] <;>
    simp [Fin.succAbove]

private theorem weights_stdFaceMap_two (t : StdSimplex ℝ (Fin 2)) :
    (stdFaceMap (2 : Fin 3) t).weights 0 = t.weights 0 ∧
    (stdFaceMap (2 : Fin 3) t).weights 1 = t.weights 1 ∧
    (stdFaceMap (2 : Fin 3) t).weights 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [weights_stdFaceMap_apply, Fin.sum_univ_two] <;>
    simp [Fin.succAbove]

private theorem continuous_stdSimplex_weights_apply {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun u : StdSimplex ℝ (Fin (n + 1)) ↦ u.weights i) :=
  (continuous_apply i).comp
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous

/-- Homotopic paths rel endpoints represent homologous singular `1`-chains. -/
theorem pathChain_sub_mem_range_d2_of_homotopic {X : Type u} [TopologicalSpace X] {x y : X}
    {γ₁ γ₂ : Path x y} (h : γ₁.Homotopic γ₂) :
    pathChain γ₁ - pathChain γ₂ ∈ LinearMap.range (concreteBoundary ℤ X 1) := by
  obtain ⟨H⟩ := h
  have hsum3 : ∀ u : StdSimplex ℝ (Fin 3), u.weights 0 + u.weights 1 + u.weights 2 = 1 := by
    intro u
    have := u.total_of_fintype
    rw [Fin.sum_univ_three] at this
    exact this
  let τ₁ : C(StdSimplex ℝ (Fin 3), unitInterval × unitInterval) :=
    ⟨fun u ↦
      (⟨u.weights 2, u.weights_nonneg 2, u.weights_apply_le_one 2⟩,
       ⟨u.weights 1 + u.weights 2,
         add_nonneg (u.weights_nonneg 1) (u.weights_nonneg 2),
         by linarith [hsum3 u, u.weights_nonneg 0]⟩),
      Continuous.prodMk
        (Continuous.subtype_mk (continuous_stdSimplex_weights_apply 2) _)
        (Continuous.subtype_mk
          ((continuous_stdSimplex_weights_apply 1).add (continuous_stdSimplex_weights_apply 2))
          _)⟩
  let τ₂ : C(StdSimplex ℝ (Fin 3), unitInterval × unitInterval) :=
    ⟨fun u ↦
      (⟨u.weights 1 + u.weights 2,
         add_nonneg (u.weights_nonneg 1) (u.weights_nonneg 2),
         by linarith [hsum3 u, u.weights_nonneg 0]⟩,
       ⟨u.weights 2, u.weights_nonneg 2, u.weights_apply_le_one 2⟩),
      Continuous.prodMk
        (Continuous.subtype_mk
          ((continuous_stdSimplex_weights_apply 1).add (continuous_stdSimplex_weights_apply 2))
          _)
        (Continuous.subtype_mk (continuous_stdSimplex_weights_apply 2) _)⟩
  let s₁ : C(StdSimplex ℝ (Fin 3), X) := H.toContinuousMap.comp τ₁
  let s₂ : C(StdSimplex ℝ (Fin 3), X) := H.toContinuousMap.comp τ₂
  have h10 : s₁.comp (stdFaceMap 0) = constSimplex 1 y := by
    ext t
    have h0 := weights_stdFaceMap_zero t
    have htot := t.total_fin_two
    have ht1 : (τ₁ (stdFaceMap 0 t)).2 = 1 := by
      ext
      change (stdFaceMap 0 t).weights 1 + (stdFaceMap 0 t).weights 2 = 1
      linarith [h0.2.1, h0.2.2, htot]
    have hp : τ₁ (stdFaceMap 0 t) = ((τ₁ (stdFaceMap 0 t)).1, 1) := Prod.ext rfl ht1
    change H (τ₁ (stdFaceMap 0 t)) = y
    rw [hp]
    exact (H.prop' (τ₁ (stdFaceMap 0 t)).1 1 (by simp)).trans γ₁.target
  have h12 : s₁.comp (stdFaceMap 2) = pathToSimplex γ₁ := by
    ext t
    have h2 := weights_stdFaceMap_two t
    have ht0 : (τ₁ (stdFaceMap 2 t)).1 = 0 := by
      ext
      change (stdFaceMap 2 t).weights 2 = 0
      exact h2.2.2
    have ht1 : (τ₁ (stdFaceMap 2 t)).2 = StdSimplex.homeomorphI t := by
      ext
      rw [StdSimplex.homeomorphI_apply_coe]
      change (stdFaceMap 2 t).weights 1 + (stdFaceMap 2 t).weights 2 = t.weights 1
      linarith [h2.2.1, h2.2.2]
    have hp : τ₁ (stdFaceMap 2 t) = (0, StdSimplex.homeomorphI t) := Prod.ext ht0 ht1
    change H (τ₁ (stdFaceMap 2 t)) = γ₁ (StdSimplex.homeomorphI t)
    rw [hp]
    exact H.apply_zero _
  have h20 : s₂.comp (stdFaceMap 0) = pathToSimplex γ₂ := by
    ext t
    have h0 := weights_stdFaceMap_zero t
    have htot := t.total_fin_two
    have ht0 : (τ₂ (stdFaceMap 0 t)).1 = 1 := by
      ext
      change (stdFaceMap 0 t).weights 1 + (stdFaceMap 0 t).weights 2 = 1
      linarith [h0.2.1, h0.2.2, htot]
    have ht1 : (τ₂ (stdFaceMap 0 t)).2 = StdSimplex.homeomorphI t := by
      ext
      rw [StdSimplex.homeomorphI_apply_coe]
      change (stdFaceMap 0 t).weights 2 = t.weights 1
      exact h0.2.2
    have hp : τ₂ (stdFaceMap 0 t) = (1, StdSimplex.homeomorphI t) := Prod.ext ht0 ht1
    change H (τ₂ (stdFaceMap 0 t)) = γ₂ (StdSimplex.homeomorphI t)
    rw [hp]
    exact H.apply_one _
  have h22 : s₂.comp (stdFaceMap 2) = constSimplex 1 x := by
    ext t
    have h2 := weights_stdFaceMap_two t
    have ht1 : (τ₂ (stdFaceMap 2 t)).2 = 0 := by
      ext
      change (stdFaceMap 2 t).weights 2 = 0
      exact h2.2.2
    have hp : τ₂ (stdFaceMap 2 t) = ((τ₂ (stdFaceMap 2 t)).1, 0) := Prod.ext rfl ht1
    change H (τ₂ (stdFaceMap 2 t)) = x
    rw [hp]
    exact (H.prop' (τ₂ (stdFaceMap 2 t)).1 0 (by simp)).trans γ₁.source
  have hdiag : s₁.comp (stdFaceMap 1) = s₂.comp (stdFaceMap 1) := by
    ext t
    have h1 := weights_stdFaceMap_one t
    change H (τ₁ (stdFaceMap 1 t)) = H (τ₂ (stdFaceMap 1 t))
    congr 1
    apply Prod.ext <;> apply Subtype.ext
    · change (stdFaceMap 1 t).weights 2 = (stdFaceMap 1 t).weights 1 + (stdFaceMap 1 t).weights 2
      linarith [h1.2.1]
    · change (stdFaceMap 1 t).weights 1 + (stdFaceMap 1 t).weights 2 = (stdFaceMap 1 t).weights 2
      linarith [h1.2.1]
  refine ⟨Finsupp.single s₁ 1 - Finsupp.single s₂ 1 -
      Finsupp.single (constSimplex 2 y) 1 + Finsupp.single (constSimplex 2 x) 1, ?_⟩
  simp only [map_add, map_sub, concreteBoundary_single]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  have hc : ∀ (z : X) (i : Fin 3), (constSimplex 2 z).comp (stdFaceMap i) = constSimplex 1 z :=
    fun _ _ ↦ rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul, neg_smul, hc, h10, h12, h20, h22, hdiag,
    pathChain]
  abel

/-- Path concatenation corresponds to addition of singular `1`-chains modulo `1`-boundaries. -/
theorem pathChain_add_sub_trans_mem_range_d2 {X : Type u} [TopologicalSpace X] {x y z : X}
    (γ₁ : Path x y) (γ₂ : Path y z) :
    pathChain γ₁ + pathChain γ₂ - pathChain (γ₁.trans γ₂) ∈
      LinearMap.range (concreteBoundary ℤ X 1) := by
  have hsum3 : ∀ u : StdSimplex ℝ (Fin 3), u.weights 0 + u.weights 1 + u.weights 2 = 1 := by
    intro u
    have := u.total_of_fintype
    rw [Fin.sum_univ_three] at this
    exact this
  let τ : C(StdSimplex ℝ (Fin 3), unitInterval) :=
    ⟨fun u ↦ ⟨u.weights 1 / 2 + u.weights 2,
        add_nonneg (div_nonneg (u.weights_nonneg 1) (by norm_num)) (u.weights_nonneg 2),
        by linarith [hsum3 u, u.weights_nonneg 0, u.weights_nonneg 1]⟩,
      Continuous.subtype_mk
        (((continuous_stdSimplex_weights_apply 1).div_const 2).add
          (continuous_stdSimplex_weights_apply 2)) _⟩
  let s : C(StdSimplex ℝ (Fin 3), X) := (γ₁.trans γ₂).toContinuousMap.comp τ
  have hs0 : s.comp (stdFaceMap 0) = pathToSimplex γ₂ := by
    ext t
    have h0 := weights_stdFaceMap_zero t
    have htot := t.total_fin_two
    have hval : (τ (stdFaceMap 0 t) : ℝ) = (1 + t.weights 1) / 2 := by
      change (stdFaceMap 0 t).weights 1 / 2 + (stdFaceMap 0 t).weights 2 = (1 + t.weights 1) / 2
      linarith [h0.2.1, h0.2.2, htot]
    change (γ₁.trans γ₂) (τ (stdFaceMap 0 t)) = γ₂ (StdSimplex.homeomorphI t)
    rw [Path.trans_apply]
    split_ifs with hle
    · have ht0 : t.weights 1 = 0 := by
        have := t.weights_nonneg 1
        linarith
      have harg1 : (⟨2 * (τ (stdFaceMap 0 t) : ℝ), by
          constructor <;>
            linarith [unitInterval.nonneg (τ (stdFaceMap 0 t))]⟩ : unitInterval) = 1 := by
        apply Subtype.ext
        change 2 * (τ (stdFaceMap 0 t) : ℝ) = 1
        linarith
      have harg2 : StdSimplex.homeomorphI t = 0 := by
        apply Subtype.ext
        rw [StdSimplex.homeomorphI_apply_coe]
        exact ht0
      rw [harg1, harg2, γ₁.target, γ₂.source]
    · congr 1
      apply Subtype.ext
      rw [StdSimplex.homeomorphI_apply_coe]
      change 2 * (τ (stdFaceMap 0 t) : ℝ) - 1 = t.weights 1
      linarith
  have hs1 : s.comp (stdFaceMap 1) = pathToSimplex (γ₁.trans γ₂) := by
    ext t
    have h1 := weights_stdFaceMap_one t
    change (γ₁.trans γ₂) (τ (stdFaceMap 1 t)) =
      (γ₁.trans γ₂) (StdSimplex.homeomorphI t)
    congr 1
    apply Subtype.ext
    rw [StdSimplex.homeomorphI_apply_coe]
    change (stdFaceMap 1 t).weights 1 / 2 + (stdFaceMap 1 t).weights 2 = t.weights 1
    linarith [h1.2.1, h1.2.2]
  have hs2 : s.comp (stdFaceMap 2) = pathToSimplex γ₁ := by
    ext t
    have h2 := weights_stdFaceMap_two t
    have hval : (τ (stdFaceMap 2 t) : ℝ) = t.weights 1 / 2 := by
      change (stdFaceMap 2 t).weights 1 / 2 + (stdFaceMap 2 t).weights 2 = t.weights 1 / 2
      linarith [h2.2.1, h2.2.2]
    change (γ₁.trans γ₂) (τ (stdFaceMap 2 t)) = γ₁ (StdSimplex.homeomorphI t)
    rw [Path.trans_apply]
    split_ifs with hle
    · congr 1
      apply Subtype.ext
      rw [StdSimplex.homeomorphI_apply_coe]
      change 2 * (τ (stdFaceMap 2 t) : ℝ) = t.weights 1
      linarith
    · exfalso
      exact hle (by linarith [t.weights_apply_le_one 1])
  refine ⟨Finsupp.single s 1, ?_⟩
  rw [concreteBoundary_single, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, one_smul, neg_smul, hs0, hs1, hs2, pathChain]
  abel

/-- Helper: two concrete `1`-cycles represent the same class in `ConcreteH1 X` iff their difference
lies in the range of `concreteBoundary ℤ X 1`. -/
theorem concreteH1_mk_eq_iff {X : Type u} [TopologicalSpace X]
    (a b : concreteZ1 X) :
    (Submodule.Quotient.mk a : ConcreteH1 X) = Submodule.Quotient.mk b ↔
      a.val - b.val ∈ LinearMap.range (concreteBoundary ℤ X 1) := by
  rw [Submodule.Quotient.eq]
  simp only [concreteB1, concreteD2ToZ1, LinearMap.mem_range, LinearMap.codRestrict_apply,
    Subtype.ext_iff, AddSubgroupClass.coe_sub]

/-- The Hurewicz homomorphism `π₁(X, x₀) →* Multiplicative (ConcreteH1 X)`. -/
def hurewiczConcreteHom {X : Type u} [TopologicalSpace X] (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative (ConcreteH1 X) where
  toFun g := Multiplicative.ofAdd <|
    Quotient.liftOn g.toPath
      (fun γ ↦
        (Submodule.Quotient.mk ⟨pathChain γ, pathChain_mem_concreteZ1 γ⟩ : ConcreteH1 X))
      (fun _ _ h ↦ (concreteH1_mk_eq_iff _ _).2 (pathChain_sub_mem_range_d2_of_homotopic h))
  map_one' := by
    change Multiplicative.ofAdd
        (Submodule.Quotient.mk ⟨pathChain (Path.refl x₀), pathChain_mem_concreteZ1 _⟩ :
          ConcreteH1 X) =
      Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    rw [show (0 : ConcreteH1 X) = Submodule.Quotient.mk 0 from rfl, concreteH1_mk_eq_iff]
    have hrefl : pathToSimplex (Path.refl x₀) = constSimplex 1 x₀ := by ext; rfl
    simpa [pathChain, hrefl] using constSimplex_one_mem_range_d2 x₀
  map_mul' g₁ g₂ := by
    rcases g₁ with ⟨p₁⟩
    rcases g₂ with ⟨p₂⟩
    refine Quotient.inductionOn₂ p₁ p₂ fun γ₁ γ₂ ↦ ?_
    change Multiplicative.ofAdd
        (Submodule.Quotient.mk ⟨pathChain (γ₂.trans γ₁), pathChain_mem_concreteZ1 _⟩ :
          ConcreteH1 X) =
      Multiplicative.ofAdd
        ((Submodule.Quotient.mk ⟨pathChain γ₁, pathChain_mem_concreteZ1 _⟩ : ConcreteH1 X) +
          (Submodule.Quotient.mk ⟨pathChain γ₂, pathChain_mem_concreteZ1 _⟩ : ConcreteH1 X))
    apply congrArg Multiplicative.ofAdd
    rw [← Submodule.Quotient.mk_add, eq_comm, concreteH1_mk_eq_iff]
    simpa [add_comm] using pathChain_add_sub_trans_mem_range_d2 γ₂ γ₁

/-- The Hurewicz homomorphism `π₁(X, x₀) →* Multiplicative (SingularHomology ℤ X 1)`. -/
def hurewiczHom {X : Type u} [TopologicalSpace X] (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative (SingularHomology ℤ X 1) :=
  ((singularHomologyOneEquivConcreteH1 X).symm.toAddEquiv.toMultiplicative.toMonoidHom).comp
    (hurewiczConcreteHom x₀)

/-- Helper for the degree-1 Hurewicz theorem: the loop-assignment map on `1`-chains vanishes on
all `2`-boundaries. -/
theorem hurewicz_psi_vanishes_on_d2 {X : Type u} [TopologicalSpace X]
    {x₀ : X} (lam : ∀ x : X, Path x₀ x)
    (loopOfSimplex : C(StdSimplex ℝ (Fin 2), X) → Path x₀ x₀)
    (hloop_def : ∀ s, loopOfSimplex s =
      ((lam (s (.single 0))).trans (simplexToPath s)).trans (lam (s (.single 1))).symm)
    (c : ConcreteChain ℤ X 2) :
    (Finsupp.lsum ℤ fun s ↦
      LinearMap.smulRight (LinearMap.id (R := ℤ) (M := ℤ))
        (Additive.ofMul
          (Group.Abelianization.of (FundamentalGroup.fromPath ⟦loopOfSimplex s⟧))))
      (concreteBoundary ℤ X 1 c) = 0 := by
  let Ψ : ConcreteChain ℤ X 1 →ₗ[ℤ]
      Additive (Group.Abelianization (FundamentalGroup X x₀)) :=
    Finsupp.lsum ℤ fun s ↦
      LinearMap.smulRight (LinearMap.id (R := ℤ) (M := ℤ))
        (Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath ⟦loopOfSimplex s⟧)))
  change Ψ (concreteBoundary ℤ X 1 c) = 0
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb ↦ by simp [ha, hb]) fun τ r ↦ ?_
  rw [concreteBoundary_single, map_sum]
  have hterm : ∀ i : Fin 3,
      Ψ ((-1 : ℤ) ^ i.val • Finsupp.single (τ.comp (stdFaceMap i)) r) =
        ((-1 : ℤ) ^ i.val * r) •
          Additive.ofMul (Group.Abelianization.of
            (FundamentalGroup.fromPath ⟦loopOfSimplex (τ.comp (stdFaceMap i))⟧)) := by
    intro i
    simp [Ψ, Finsupp.lsum_single, mul_smul]
  simp only [hterm]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
    show (-1 : ℤ) ^ 2 = 1 by norm_num]
  let e₀₁ : Path (StdSimplex.single (R := ℝ) (0 : Fin 3)) (.single 1) :=
    simplexToPath (stdFaceMap (2 : Fin 3)) |>.cast
      (by simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove])
      (by simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove])
  let e₁₂ : Path (StdSimplex.single (R := ℝ) (1 : Fin 3)) (.single 2) :=
    simplexToPath (stdFaceMap (0 : Fin 3)) |>.cast
      (by simp [stdFaceMap, StdSimplex.map_single])
      (by simp [stdFaceMap, StdSimplex.map_single])
  let e₀₂ : Path (StdSimplex.single (R := ℝ) (0 : Fin 3)) (.single 2) :=
    simplexToPath (stdFaceMap (1 : Fin 3)) |>.cast
      (by simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove])
      (by simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove])
  have htri_std : (e₀₁.trans e₁₂).Homotopic e₀₂ :=
    SimplyConnectedSpace.paths_homotopic _ _
  have htri : ((e₀₁.map τ.continuous).trans (e₁₂.map τ.continuous)).Homotopic
      (e₀₂.map τ.continuous) := by
    simpa [Path.map_trans] using htri_std.map τ
  have h01_eq : simplexToPath (τ.comp (stdFaceMap (2 : Fin 3))) =
      (e₀₁.map τ.continuous).cast
        (by simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove])
        (by simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove]) := by
    ext t; rfl
  have h12_eq : simplexToPath (τ.comp (stdFaceMap (0 : Fin 3))) =
      (e₁₂.map τ.continuous).cast
        (by simp [stdFaceMap, StdSimplex.map_single])
        (by simp [stdFaceMap, StdSimplex.map_single]) := by
    ext t; rfl
  have h02_eq : simplexToPath (τ.comp (stdFaceMap (1 : Fin 3))) =
      (e₀₂.map τ.continuous).cast
        (by simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove])
        (by simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove]) := by
    ext t; rfl
  have hloop_mul :
      Group.Abelianization.of
          (FundamentalGroup.fromPath ⟦loopOfSimplex (τ.comp (stdFaceMap 0))⟧) *
        Group.Abelianization.of
          (FundamentalGroup.fromPath ⟦loopOfSimplex (τ.comp (stdFaceMap 2))⟧) =
      Group.Abelianization.of
        (FundamentalGroup.fromPath ⟦loopOfSimplex (τ.comp (stdFaceMap 1))⟧) := by
    rw [← map_mul]
    apply congrArg Group.Abelianization.of
    apply congrArg FundamentalGroup.fromPath
    change Path.Homotopic.Quotient.trans
        ⟦loopOfSimplex (τ.comp (stdFaceMap 2))⟧
          ⟦loopOfSimplex (τ.comp (stdFaceMap 0))⟧ =
      ⟦loopOfSimplex (τ.comp (stdFaceMap 1))⟧
    apply Quotient.sound
    have hcast_lam : ∀ {a b : X} (hab : b = a),
        (lam a).cast rfl hab = lam b := fun {a b} hab ↦ by subst hab; rfl
    have hcast_symm : ∀ {a b : X} (hab : b = a),
        (lam a).symm.cast hab rfl = (lam b).symm := fun {a b} hab ↦ by subst hab; rfl
    let p₂ := loopOfSimplex (τ.comp (stdFaceMap 2))
    let p₀ := loopOfSimplex (τ.comp (stdFaceMap 0))
    let p₁ := loopOfSimplex (τ.comp (stdFaceMap 1))
    have hv0_2 : (τ.comp (stdFaceMap 2)) (.single 0) = τ (.single 0) := by
      simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove]
    have hv1_2 : (τ.comp (stdFaceMap 2)) (.single 1) = τ (.single 1) := by
      simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove]
    have hv0_0 : (τ.comp (stdFaceMap 0)) (.single 0) = τ (.single 1) := by
      simp [stdFaceMap, StdSimplex.map_single]
    have hv1_0 : (τ.comp (stdFaceMap 0)) (.single 1) = τ (.single 2) := by
      simp [stdFaceMap, StdSimplex.map_single]
    have hv0_1 : (τ.comp (stdFaceMap 1)) (.single 0) = τ (.single 0) := by
      simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove]
    have hv1_1 : (τ.comp (stdFaceMap 1)) (.single 1) = τ (.single 2) := by
      simp [stdFaceMap, StdSimplex.map_single, Fin.succAbove]
    have hp2 : p₂ = ((lam (τ (.single 0))).trans (e₀₁.map τ.continuous)).trans
        (lam (τ (.single 1))).symm := by
      ext t
      dsimp only [p₂]; rw [hloop_def]
      have h1 : lam ((τ.comp (stdFaceMap 2)) (.single 0)) =
          (lam (τ (.single 0))).cast rfl hv0_2 := (hcast_lam hv0_2).symm
      have h2 : (lam ((τ.comp (stdFaceMap 2)) (.single 1))).symm =
          (lam (τ (.single 1))).symm.cast hv1_2 rfl := (hcast_symm hv1_2).symm
      rw [h1, h2, h01_eq]; rfl
    have hp0 : p₀ = ((lam (τ (.single 1))).trans (e₁₂.map τ.continuous)).trans
        (lam (τ (.single 2))).symm := by
      ext t
      dsimp only [p₀]; rw [hloop_def]
      have h1 : lam ((τ.comp (stdFaceMap 0)) (.single 0)) =
          (lam (τ (.single 1))).cast rfl hv0_0 := (hcast_lam hv0_0).symm
      have h2 : (lam ((τ.comp (stdFaceMap 0)) (.single 1))).symm =
          (lam (τ (.single 2))).symm.cast hv1_0 rfl := (hcast_symm hv1_0).symm
      rw [h1, h2, h12_eq]; rfl
    have hp1 : p₁ = ((lam (τ (.single 0))).trans (e₀₂.map τ.continuous)).trans
        (lam (τ (.single 2))).symm := by
      ext t
      dsimp only [p₁]; rw [hloop_def]
      have h1 : lam ((τ.comp (stdFaceMap 1)) (.single 0)) =
          (lam (τ (.single 0))).cast rfl hv0_1 := (hcast_lam hv0_1).symm
      have h2 : (lam ((τ.comp (stdFaceMap 1)) (.single 1))).symm =
          (lam (τ (.single 2))).symm.cast hv1_1 rfl := (hcast_symm hv1_1).symm
      rw [h1, h2, h02_eq]; rfl
    change (p₂.trans p₀).Homotopic p₁
    rw [hp2, hp0, hp1]
    let ql0 : Path.Homotopic.Quotient x₀ (τ (.single 0)) := ⟦lam (τ (.single 0))⟧
    let ql1 : Path.Homotopic.Quotient x₀ (τ (.single 1)) := ⟦lam (τ (.single 1))⟧
    let ql2 : Path.Homotopic.Quotient x₀ (τ (.single 2)) := ⟦lam (τ (.single 2))⟧
    let qe01 : Path.Homotopic.Quotient (τ (.single 0)) (τ (.single 1)) :=
      ⟦e₀₁.map τ.continuous⟧
    let qe12 : Path.Homotopic.Quotient (τ (.single 1)) (τ (.single 2)) :=
      ⟦e₁₂.map τ.continuous⟧
    let qe02 : Path.Homotopic.Quotient (τ (.single 0)) (τ (.single 2)) :=
      ⟦e₀₂.map τ.continuous⟧
    have hq : ((ql0.trans qe01).trans ql1.symm).trans ((ql1.trans qe12).trans ql2.symm) =
        (ql0.trans qe02).trans ql2.symm := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc ql1.symm ql1,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc qe01 qe12,
        show qe01.trans qe12 = qe02 from Quotient.sound htri]
    exact Quotient.exact hq
  have hadd :
      Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
        ⟦loopOfSimplex (τ.comp (stdFaceMap 0))⟧)) +
      Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
        ⟦loopOfSimplex (τ.comp (stdFaceMap 2))⟧)) =
      Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
        ⟦loopOfSimplex (τ.comp (stdFaceMap 1))⟧)) := by
    simpa using congrArg Additive.ofMul hloop_mul
  calc r • Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
          ⟦loopOfSimplex (τ.comp (stdFaceMap 0))⟧)) +
        (-r) • Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
          ⟦loopOfSimplex (τ.comp (stdFaceMap 1))⟧)) +
        r • Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
          ⟦loopOfSimplex (τ.comp (stdFaceMap 2))⟧))
      = r • (Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
          ⟦loopOfSimplex (τ.comp (stdFaceMap 0))⟧)) +
          Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
            ⟦loopOfSimplex (τ.comp (stdFaceMap 2))⟧))) +
        (-r) • Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
          ⟦loopOfSimplex (τ.comp (stdFaceMap 1))⟧)) := by
        rw [smul_add]; abel
    _ = r • Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
          ⟦loopOfSimplex (τ.comp (stdFaceMap 1))⟧)) +
        (-r) • Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath
          ⟦loopOfSimplex (τ.comp (stdFaceMap 1))⟧)) := by
        rw [hadd]
    _ = 0 := by rw [neg_smul, add_neg_cancel]

/-- Helper for the degree-1 Hurewicz theorem: every `1`-chain differs from its loop-closed
image by a `2`-boundary plus the cone over its `0`-boundary. -/
theorem hurewicz_loop_chain_homologous {X : Type u} [TopologicalSpace X]
    {x₀ : X} (lam : ∀ x : X, Path x₀ x)
    (loopOfSimplex : C(StdSimplex ℝ (Fin 2), X) → Path x₀ x₀)
    (hloop_def : ∀ s, loopOfSimplex s =
      ((lam (s (.single 0))).trans (simplexToPath s)).trans (lam (s (.single 1))).symm)
    (c : ConcreteChain ℤ X 1) :
    (Finsupp.lsum ℤ fun s ↦
      LinearMap.smulRight (LinearMap.id (R := ℤ) (M := ℤ))
        (pathChain (loopOfSimplex s))) c - c +
      (Finsupp.lsum ℤ fun s ↦
        LinearMap.smulRight (LinearMap.id (R := ℤ) (M := ℤ)) (pathChain (lam (s (.single 0)))))
        (concreteBoundary ℤ X 0 c) ∈ LinearMap.range (concreteBoundary ℤ X 1) := by
  let L : ConcreteChain ℤ X 1 →ₗ[ℤ] ConcreteChain ℤ X 1 :=
    Finsupp.lsum ℤ fun s ↦
      LinearMap.smulRight (LinearMap.id (R := ℤ) (M := ℤ)) (pathChain (loopOfSimplex s))
  let Λ : ConcreteChain ℤ X 0 →ₗ[ℤ] ConcreteChain ℤ X 1 :=
    Finsupp.lsum ℤ fun s ↦
      LinearMap.smulRight (LinearMap.id (R := ℤ) (M := ℤ)) (pathChain (lam (s (.single 0))))
  change L c - c + Λ (concreteBoundary ℤ X 0 c) ∈ LinearMap.range (concreteBoundary ℤ X 1)
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb ↦ by
    have heq : L (a + b) - (a + b) + Λ (concreteBoundary ℤ X 0 (a + b)) =
        (L a - a + Λ (concreteBoundary ℤ X 0 a)) +
          (L b - b + Λ (concreteBoundary ℤ X 0 b)) := by
      simp only [map_add]; abel
    rw [heq]
    exact Submodule.add_mem _ ha hb) fun s r ↦ ?_
  have hsmul : L (Finsupp.single s r) - Finsupp.single s r +
        Λ (concreteBoundary ℤ X 0 (Finsupp.single s r)) =
      r • (pathChain (loopOfSimplex s) - Finsupp.single s 1 +
        (pathChain (lam (s (.single 1))) - pathChain (lam (s (.single 0))))) := by
    rw [concreteBoundary_zero_single, map_sub]
    simp only [L, Λ, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
      constSimplex, ContinuousMap.const_apply]
    rw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, smul_add, smul_sub, smul_sub]
  rw [hsmul]
  refine Submodule.smul_mem _ r ?_
  let a := s (.single 0)
  let b := s (.single 1)
  have h1 := pathChain_add_sub_trans_mem_range_d2 (lam a) (simplexToPath s)
  have h2 := pathChain_add_sub_trans_mem_range_d2 ((lam a).trans (simplexToPath s)) (lam b).symm
  have h3 := pathChain_add_sub_trans_mem_range_d2 (lam b) (lam b).symm
  have h4 : pathChain ((lam b).trans (lam b).symm) - pathChain (Path.refl x₀) ∈
      LinearMap.range (concreteBoundary ℤ X 1) :=
    pathChain_sub_mem_range_d2_of_homotopic (Path.Homotopic.trans_symm (lam b))
  have h5 : pathChain (Path.refl x₀) ∈ LinearMap.range (concreteBoundary ℤ X 1) := by
    have hrefl : pathToSimplex (Path.refl x₀) = constSimplex 1 x₀ := by ext; rfl
    simpa [pathChain, hrefl] using constSimplex_one_mem_range_d2 x₀
  have hcomb := Submodule.add_mem _ (Submodule.add_mem _ h3 h4) h5
  have hsymm : pathChain (lam b) + pathChain (lam b).symm ∈
      LinearMap.range (concreteBoundary ℤ X 1) := by
    convert hcomb using 1; abel
  have htot := Submodule.sub_mem _ (Submodule.add_mem _ hsymm
    (Submodule.neg_mem _ (Submodule.add_mem _ h1 h2))) (Submodule.zero_mem _)
  convert htot using 1
  have hs_eq : pathChain (simplexToPath s) = Finsupp.single s 1 := by simp [pathChain]
  rw [← hs_eq, hloop_def s]
  dsimp only [a, b]
  abel

/-- The Hurewicz theorem in degree 1: for a path-connected space `X` with basepoint `x₀`, the
Hurewicz homomorphism induces a group isomorphism
`Group.Abelianization (FundamentalGroup X x₀) ≃* Multiplicative (SingularHomology ℤ X 1)`. -/
def hurewiczH1 {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) :
    Group.Abelianization (FundamentalGroup X x₀) ≃*
      Multiplicative (SingularHomology ℤ X 1) := by
  classical
  let lam : ∀ x : X, Path x₀ x := fun x ↦
    if h : x = x₀ then h ▸ Path.refl x₀ else PathConnectedSpace.somePath x₀ x
  have hlam₀ : lam x₀ = Path.refl x₀ := by simp [lam]
  let loopOfSimplex (s : C(StdSimplex ℝ (Fin 2), X)) : Path x₀ x₀ :=
    ((lam (s (.single 0))).trans (simplexToPath s)).trans (lam (s (.single 1))).symm
  let Ψ : ConcreteChain ℤ X 1 →ₗ[ℤ]
      Additive (Group.Abelianization (FundamentalGroup X x₀)) :=
    Finsupp.lsum ℤ fun s ↦
      LinearMap.smulRight (LinearMap.id (R := ℤ) (M := ℤ))
        (Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath ⟦loopOfSimplex s⟧)))
  have hΨ_d2 : ∀ c : ConcreteChain ℤ X 2, Ψ (concreteBoundary ℤ X 1 c) = 0 :=
    fun c ↦ hurewicz_psi_vanishes_on_d2 lam loopOfSimplex (fun _ ↦ rfl) c
  let ψ : ConcreteH1 X →ₗ[ℤ] Additive (Group.Abelianization (FundamentalGroup X x₀)) :=
    Submodule.liftQ (concreteB1 X) (Ψ.comp (concreteZ1 X).subtype) fun ⟨z, hz⟩ hB ↦ by
      rcases hB with ⟨c, hc⟩
      have hzc : concreteBoundary ℤ X 1 c = z := congrArg Subtype.val hc
      change Ψ z = 0
      rw [← hzc]
      exact hΨ_d2 c
  let φ : Group.Abelianization (FundamentalGroup X x₀) →* Multiplicative (ConcreteH1 X) :=
    Group.Abelianization.lift (hurewiczConcreteHom x₀)
  have hleft : ∀ g : Group.Abelianization (FundamentalGroup X x₀),
      Additive.toMul (ψ (Multiplicative.toAdd (φ g))) = g := by
    intro g
    refine QuotientGroup.induction_on g fun h ↦ ?_
    rcases h with ⟨p⟩
    refine Quotient.inductionOn p fun γ ↦ ?_
    have hφ : Multiplicative.toAdd
        (φ (Group.Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))) =
        Submodule.Quotient.mk ⟨pathChain γ, pathChain_mem_concreteZ1 γ⟩ := rfl
    change Additive.toMul (ψ (Multiplicative.toAdd
        (φ (Group.Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))))) =
      Group.Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)
    rw [hφ]
    change Additive.toMul (Ψ (pathChain γ)) =
      Group.Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)
    simp only [Ψ, pathChain, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
      one_smul, toMul_ofMul]
    apply congrArg Group.Abelianization.of
    apply congrArg FundamentalGroup.fromPath
    apply Quotient.sound
    have h0 : pathToSimplex γ (.single 0) = x₀ := by simp [pathToSimplex]
    have h1 : pathToSimplex γ (.single 1) = x₀ := by simp [pathToSimplex]
    have hloop : loopOfSimplex (pathToSimplex γ) =
        ((Path.refl x₀).trans γ).trans (Path.refl x₀).symm := by
      have hcast_lam : ∀ {a : X} (ha : a = x₀), lam a = (Path.refl x₀).cast rfl ha :=
        fun {a} ha ↦ by subst ha; exact hlam₀
      have hcast_symm : ∀ {a : X} (ha : a = x₀),
          (lam a).symm = (Path.refl x₀).symm.cast ha rfl :=
        fun {a} ha ↦ by subst ha; rw [hlam₀]; rfl
      ext t
      dsimp only [loopOfSimplex]
      have hstp : simplexToPath (pathToSimplex γ) = γ.cast h0 h1 := by
        ext u
        change γ (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm u)) = γ u
        simp
      rw [hcast_lam h0, hcast_symm h1, hstp]
      rfl
    rw [hloop]
    have hq : (⟦((Path.refl x₀).trans γ).trans (Path.refl x₀).symm⟧ :
        Path.Homotopic.Quotient x₀ x₀) = ⟦γ⟧ := by
      change Path.Homotopic.Quotient.trans
          (Path.Homotopic.Quotient.trans
            (⟦Path.refl x₀⟧ : Path.Homotopic.Quotient x₀ x₀) ⟦γ⟧)
          (⟦(Path.refl x₀).symm⟧ : Path.Homotopic.Quotient x₀ x₀) = ⟦γ⟧
      simp [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
    exact Quotient.exact hq
  let Φ : Additive (Group.Abelianization (FundamentalGroup X x₀)) →ₗ[ℤ] ConcreteH1 X :=
    { toFun := fun a ↦ Multiplicative.toAdd (φ (Additive.toMul a))
      map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by
        change Multiplicative.toAdd (φ (Additive.toMul (r • a))) =
          r • Multiplicative.toAdd (φ (Additive.toMul a))
        have h1 : Additive.toMul (r • a) = (Additive.toMul a) ^ r := by rfl
        rw [h1, map_zpow]
        rfl }
  let L : ConcreteChain ℤ X 1 →ₗ[ℤ] ConcreteChain ℤ X 1 :=
    Finsupp.lsum ℤ fun s ↦
      LinearMap.smulRight (LinearMap.id (R := ℤ) (M := ℤ)) (pathChain (loopOfSimplex s))
  have hL_Z1 : ∀ c : ConcreteChain ℤ X 1, L c ∈ concreteZ1 X := by
    intro c
    refine Finsupp.induction_linear c (Submodule.zero_mem _) (fun a b ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb) fun s r ↦ ?_
    simp only [L, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]
    exact Submodule.smul_mem _ r (pathChain_mem_concreteZ1 (loopOfSimplex s))
  have hL_eq_ΦΨ : ∀ c : ConcreteChain ℤ X 1,
      (Submodule.Quotient.mk ⟨L c, hL_Z1 c⟩ : ConcreteH1 X) = Φ (Ψ c) := by
    intro c
    refine Finsupp.induction_linear c (by simp only [map_zero]; rfl) (fun a b ha hb ↦ by
      simp only [map_add]
      rw [← ha, ← hb, ← Submodule.Quotient.mk_add]
      congr 1) fun s r ↦ ?_
    have hlhs : (Submodule.Quotient.mk ⟨L (Finsupp.single s r), hL_Z1 _⟩ : ConcreteH1 X) =
        r • (Submodule.Quotient.mk ⟨pathChain (loopOfSimplex s),
          pathChain_mem_concreteZ1 _⟩ : ConcreteH1 X) := by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      ext
      simp [L, Finsupp.lsum_single]
    rw [hlhs]
    simp only [Ψ, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, map_smul]
    congr 1
  have hright : ∀ y : ConcreteH1 X, Multiplicative.toAdd (φ (Additive.toMul (ψ y))) = y := by
    intro y
    refine Submodule.Quotient.induction_on _ y fun ⟨z, hz⟩ ↦ ?_
    change Φ (Ψ z) = Submodule.Quotient.mk ⟨z, hz⟩
    rw [← hL_eq_ΦΨ z, concreteH1_mk_eq_iff]
    have h := hurewicz_loop_chain_homologous lam loopOfSimplex (fun _ ↦ rfl) z
    rw [LinearMap.mem_ker.1 hz, map_zero, add_zero] at h
    exact h
  let eConcrete :
      Group.Abelianization (FundamentalGroup X x₀) ≃* Multiplicative (ConcreteH1 X) :=
    { toFun := φ
      invFun := fun y ↦ Additive.toMul (ψ (Multiplicative.toAdd y))
      left_inv := hleft
      right_inv := fun y ↦ by
        change Multiplicative.ofAdd
            (Multiplicative.toAdd (φ (Additive.toMul (ψ (Multiplicative.toAdd y))))) = y
        rw [hright]
        rfl
      map_mul' := map_mul φ }
  exact eConcrete.trans (singularHomologyOneEquivConcreteH1 X).symm.toAddEquiv.toMultiplicative

/-- Every simply connected space has trivial first integral singular homology. -/
theorem simplyConnected_trivialFirstHomology {X : Type u} [TopologicalSpace X]
    [SimplyConnectedSpace X] : TrivialFirstHomologySpace X := by
  obtain ⟨x₀⟩ := (inferInstance : PathConnectedSpace X).nonempty
  have : Subsingleton (Group.Abelianization (FundamentalGroup X x₀)) :=
    (Group.Abelianization.surjective_of (FundamentalGroup X x₀)).subsingleton
  have : Subsingleton (Multiplicative (SingularHomology ℤ X 1)) :=
    (hurewiczH1 x₀).symm.toEquiv.subsingleton
  exact ⟨Equiv.subsingleton (α := SingularHomology ℤ X 1)
    (β := Multiplicative (SingularHomology ℤ X 1)) Multiplicative.ofAdd⟩

/-- A path-connected space with abelian fundamental group and trivial first integral singular
homology is simply connected. -/
theorem pathConnected_abelianFundamentalGroup_trivialFirstHomology_simplyConnected
    {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    [hAb : AbelianFundamentalGroupSpace X] [hH1 : TrivialFirstHomologySpace X] :
    SimplyConnectedSpace X := by
  obtain ⟨x₀⟩ := (inferInstance : PathConnectedSpace X).nonempty
  let : CommGroup (FundamentalGroup X x₀) :=
    { mul_comm := hAb.out x₀ }
  have : Subsingleton (SingularHomology ℤ X 1) := hH1.out
  have : Subsingleton (Multiplicative (SingularHomology ℤ X 1)) :=
    Equiv.subsingleton Multiplicative.toAdd
  have hAbSub : Subsingleton (Group.Abelianization (FundamentalGroup X x₀)) :=
    (hurewiczH1 x₀).toEquiv.subsingleton
  have hpi1 : Subsingleton (FundamentalGroup X x₀) := by
    let liftId : Group.Abelianization (FundamentalGroup X x₀) →* FundamentalGroup X x₀ :=
      Group.Abelianization.lift (MonoidHom.id _)
    refine ⟨fun a b ↦ ?_⟩
    have ha : liftId (Group.Abelianization.of a) = a :=
      Group.Abelianization.lift_apply_of (MonoidHom.id _) a
    have hb : liftId (Group.Abelianization.of b) = b :=
      Group.Abelianization.lift_apply_of (MonoidHom.id _) b
    rw [← ha, ← hb, hAbSub.elim (Group.Abelianization.of a) (Group.Abelianization.of b)]
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, fun x y ↦ ⟨fun p₁ p₂ ↦ ?_⟩⟩
  refine Quotient.inductionOn₂ p₁ p₂ fun γ₁ γ₂ ↦ ?_
  let lam_x : Path x₀ x := PathConnectedSpace.somePath x₀ x
  let loop : Path x₀ x₀ := (lam_x.trans (γ₁.trans γ₂.symm)).trans lam_x.symm
  have hloop1 : FundamentalGroup.fromPath ⟦loop⟧ = 1 := hpi1.elim _ _
  have hq1 : (⟦loop⟧ : Path.Homotopic.Quotient x₀ x₀) = ⟦Path.refl x₀⟧ :=
    congrArg FundamentalGroup.toPath hloop1
  let qlam : Path.Homotopic.Quotient x₀ x := ⟦lam_x⟧
  let qγ₁ : Path.Homotopic.Quotient x y := ⟦γ₁⟧
  let qγ₂ : Path.Homotopic.Quotient x y := ⟦γ₂⟧
  let qrefl₀ : Path.Homotopic.Quotient x₀ x₀ := ⟦Path.refl x₀⟧
  let qreflₓ : Path.Homotopic.Quotient x x := ⟦Path.refl x⟧
  have h1 : (qlam.trans (qγ₁.trans qγ₂.symm)).trans qlam.symm = qrefl₀ := hq1
  have h2 : qlam.trans (qγ₁.trans qγ₂.symm) = qlam := by
    calc qlam.trans (qγ₁.trans qγ₂.symm)
        = ((qlam.trans (qγ₁.trans qγ₂.symm)).trans qlam.symm).trans qlam := by
          simp [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans]
      _ = qrefl₀.trans qlam := by rw [h1]
      _ = qlam := Path.Homotopic.Quotient.refl_trans qlam
  have h3 : qγ₁.trans qγ₂.symm = qreflₓ := by
    calc qγ₁.trans qγ₂.symm
        = qlam.symm.trans (qlam.trans (qγ₁.trans qγ₂.symm)) := by
          simp [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans]
      _ = qlam.symm.trans qlam := by rw [h2]
      _ = qreflₓ := Path.Homotopic.Quotient.symm_trans qlam
  calc qγ₁
      = (qγ₁.trans qγ₂.symm).trans qγ₂ := by
        simp [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans]
    _ = qreflₓ.trans qγ₂ := by rw [h3]
    _ = qγ₂ := Path.Homotopic.Quotient.refl_trans qγ₂

end HurewiczDegreeOne

/-! ### Barycentric subdivision and the small-chains theorem -/

section BarycentricSubdivision

/-- The underlying function of an affine `n`-simplex in `Δ^m` determined by vertices `w`. -/
def affineSimplexFun {m n : ℕ} (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1)))
    (t : StdSimplex ℝ (Fin (n + 1))) : StdSimplex ℝ (Fin (m + 1)) where
  weights := ∑ i : Fin (n + 1), t.weights i • (w i).weights
  nonneg := Finset.sum_nonneg fun i _ ↦ smul_nonneg (t.weights_nonneg i) (w i).nonneg
  total := by
    rw [← Finsupp.sum_finsetSum_index (by simp) (by simp)]
    have hterm : ∀ i : Fin (n + 1),
        (t.weights i • (w i).weights).sum (fun _ r ↦ r) = t.weights i := fun i ↦ by
      rw [Finsupp.sum_smul_index' (by simp)]
      simp only [smul_eq_mul]
      rw [← Finsupp.mul_sum, (w i).total, mul_one]
    simp [hterm]

/-- The affine `n`-simplex `Δ^n → Δ^m` sending vertex `i` to `w i`. -/
def affineSimplex {m n : ℕ} (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (m + 1))) where
  toFun := affineSimplexFun w
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).continuous_iff]
    refine continuous_pi fun j ↦ ?_
    have hfun : ∀ t : StdSimplex ℝ (Fin (n + 1)),
        (affineSimplexFun w t).weights j = ∑ i : Fin (n + 1), t.weights i * (w i).weights j := by
      intro t
      simp [affineSimplexFun]
    simp only [Function.comp_def, hfun]
    have hterm : ∀ i : Fin (n + 1),
        Continuous (fun t : StdSimplex ℝ (Fin (n + 1)) ↦ t.weights i * (w i).weights j) :=
      fun i ↦ (continuous_stdSimplex_weights_apply i).mul continuous_const
    fun_prop

/-- Coordinate weights of an affine simplex `affineSimplex w t`. -/
@[simp]
theorem affineSimplex_weights_apply {m n : ℕ} (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1)))
    (t : StdSimplex ℝ (Fin (n + 1))) (j : Fin (m + 1)) :
    (affineSimplex w t).weights j = ∑ i : Fin (n + 1), t.weights i * (w i).weights j := by
  simp [affineSimplex, affineSimplexFun]

/-- Evaluating `affineSimplex w` at the `i`-th vertex gives `w i`. -/
@[simp]
theorem affineSimplex_single {m n : ℕ} (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 1)) :
    affineSimplex w (.single k) = w k := by
  ext j
  rw [affineSimplex_weights_apply]
  simp [StdSimplex.single, Finsupp.single_apply]

/-- The affine simplex spanned by the standard vertices of `Δ^n` is the identity map. -/
@[simp]
theorem affineSimplex_stdVertex (n : ℕ) :
    affineSimplex (StdSimplex.single : Fin (n + 1) → StdSimplex ℝ (Fin (n + 1))) =
      ContinuousMap.id _ := by
  ext t j
  rw [affineSimplex_weights_apply]
  simp [StdSimplex.single, Finsupp.single_apply]

/-- Precomposing an affine simplex with `stdFaceMap i` restricts its vertices via `i.succAbove`. -/
theorem affineSimplex_comp_stdFaceMap {m n : ℕ} (w : Fin (n + 2) → StdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 2)) :
    (affineSimplex w).comp (stdFaceMap k) = affineSimplex (w ∘ k.succAbove) := by
  ext t j
  simp only [ContinuousMap.comp_apply, affineSimplex_weights_apply, Function.comp_apply]
  simp_rw [weights_stdFaceMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ite_mul]

/-- Composition of two affine simplices is the affine simplex on the image vertices. -/
theorem affineSimplex_comp_affineSimplex {m n p : ℕ}
    (u : Fin (m + 1) → StdSimplex ℝ (Fin (p + 1)))
    (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) :
    (affineSimplex u).comp (affineSimplex w) = affineSimplex (fun i ↦ affineSimplex u (w i)) := by
  ext t j
  simp only [ContinuousMap.comp_apply, affineSimplex_weights_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The barycenter of an affine `n`-simplex with vertices `w : Fin (n + 1) → Δ^m`. -/
def barycenterOf {m n : ℕ} (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) :
    StdSimplex ℝ (Fin (m + 1)) :=
  affineSimplex w StdSimplex.barycenter

/-- Coordinate weights of the barycenter `barycenterOf w`. -/
theorem barycenterOf_weights_apply {m n : ℕ} (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1)))
    (j : Fin (m + 1)) :
    (barycenterOf w).weights j = ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), (w i).weights j := by
  rw [barycenterOf, affineSimplex_weights_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [StdSimplex.weights_barycenter_apply]
  simp

/-- Affine maps commute with taking barycenters. -/
theorem affineSimplex_barycenterOf {m n p : ℕ}
    (u : Fin (m + 1) → StdSimplex ℝ (Fin (p + 1)))
    (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) :
    affineSimplex u (barycenterOf w) = barycenterOf (fun i ↦ affineSimplex u (w i)) := by
  have h := ContinuousMap.congr_fun (affineSimplex_comp_affineSimplex u w) StdSimplex.barycenter
  exact h

/-- Formal affine `n`-chains inside `Δ^m` with coefficients in `R`. -/
abbrev AffineChain (R : Type) [CommRing R] (m n : ℕ) : Type :=
  (Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) →₀ R

/-- Boundary map on formal affine chains in `Δ^m`. -/
def affineBoundary (R : Type) [CommRing R] (m n : ℕ) :
    AffineChain R m (n + 1) →ₗ[R] AffineChain R m n :=
  Finsupp.lsum R fun w ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (w ∘ i.succAbove) (1 : R))

/-- Action of `affineBoundary` on a single formal affine simplex. -/
@[simp]
theorem affineBoundary_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → StdSimplex ℝ (Fin (m + 1))) (r : R) :
    affineBoundary R m n (Finsupp.single w r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (w ∘ i.succAbove) r := by
  simp only [affineBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Simplicial identity `∂_L ∘ ∂_L = 0` on formal affine chains. -/
theorem affineBoundary_comp_affineBoundary (R : Type) [CommRing R] (m n : ℕ) :
    (affineBoundary R m n).comp (affineBoundary R m (n + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    affineBoundary_single, map_sum, map_smul]
  have hsum :
      ∑ i : Fin (n + 3), (-1 : R) ^ i.val •
        ∑ j : Fin (n + 2), (-1 : R) ^ j.val •
          Finsupp.single ((w ∘ i.succAbove) ∘ j.succAbove) r =
      ∑ p : Fin (n + 3) × Fin (n + 2),
        ((-1 : R) ^ (p.1.val + p.2.val)) •
          Finsupp.single ((w ∘ p.1.succAbove) ∘ p.2.succAbove) r := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, pow_add]
  rw [hsum]
  let S₁ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter fun p ↦ p.2.val < p.1.val
  let S₂ : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter fun p ↦ p.1.val ≤ p.2.val
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    omega
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext p
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have hbij :
      ∑ p ∈ S₁, ((-1 : R) ^ (p.1.val + p.2.val)) •
        Finsupp.single ((w ∘ p.1.succAbove) ∘ p.2.succAbove) r =
      - ∑ q ∈ S₂, ((-1 : R) ^ (q.1.val + q.2.val)) •
        Finsupp.single ((w ∘ q.1.succAbove) ∘ q.2.succAbove) r := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp ↦ (p.2.castSucc, p.1.pred (by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        intro h0; rw [h0] at hp; simp at hp)))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h2, h1⟩
      have h2' : p₁.2 = p₂.2 := Fin.castSucc_injective _ h2
      have h1' : p₁.1 = p₂.1 := by
        apply Fin.ext
        have := congrArg Fin.val h1
        simp only [Fin.val_pred] at this
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        omega
      exact Prod.ext h1' h2'
    · intro q hq
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2.succ, q.1.castPred (by
        intro hlast
        have : q.1.val = n + 2 := by rw [hlast]; rfl
        have := q.2.isLt
        omega)), ?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Fin.coe_castPred]
        omega
      · ext <;> simp
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hsign : (-1 : R) ^ (p.1.val + p.2.val) =
          - ((-1 : R) ^ (p.2.val + (p.1.val - 1))) := by
        have heq : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
        rw [heq, pow_succ, mul_neg_one]
      have hface : (w ∘ p.1.succAbove) ∘ p.2.succAbove =
          (w ∘ p.2.castSucc.succAbove) ∘
            (p.1.pred (by intro h0; rw [h0] at hp; simp at hp)).succAbove := by
        funext k
        simp only [Function.comp_apply]
        congr 1
        by_cases h1 : k.val < p.2.val
        · have hk1 : k.castSucc < p.2 := by simpa [Fin.lt_def] using h1
          have hk2 : k.castSucc < p.1.pred (by intro h0; rw [h0] at hp; simp at hp) := by
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred]; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hk1, Fin.succAbove_of_castSucc_lt _ _ hk2,
            Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
            Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
        · by_cases h2 : k.val < p.1.val - 1
          · have hk1 : p.2 ≤ k.castSucc := by simp [Fin.le_def]; omega
            have hk2 : k.castSucc < p.1.pred (by intro h0; rw [h0] at hp; simp at hp) := by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred]; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hk1, Fin.succAbove_of_castSucc_lt _ _ hk2,
              Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
              Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
            ext; simp
          · have hk1 : p.2 ≤ k.castSucc := by simp [Fin.le_def]; omega
            have hk2 : p.1.pred (by intro h0; rw [h0] at hp; simp at hp) ≤ k.castSucc := by
              simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred]; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hk1, Fin.succAbove_of_le_castSucc _ _ hk2,
              Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega),
              Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
      rw [hface, Fin.val_castSucc, Fin.val_pred, hsign, neg_smul]
  rw [hbij, neg_add_cancel]

/-- Realize formal affine chains in `Δ^m` as concrete singular chains in `Δ^m`. -/
def evalAffine (R : Type) [CommRing R] (m n : ℕ) :
    AffineChain R m n →ₗ[R] ConcreteChain R (StdSimplex ℝ (Fin (m + 1))) n :=
  Finsupp.lmapDomain R R (affineSimplex (m := m) (n := n))

/-- Action of `evalAffine` on a single formal affine simplex. -/
@[simp]
theorem evalAffine_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) (r : R) :
    evalAffine R m n (Finsupp.single w r) = Finsupp.single (affineSimplex w) r :=
  Finsupp.mapDomain_single

/-- `evalAffine` is a chain map from formal affine chains to concrete singular chains. -/
theorem concreteBoundary_comp_evalAffine (R : Type) [CommRing R] (m n : ℕ) :
    (concreteBoundary R (StdSimplex ℝ (Fin (m + 1))) n).comp (evalAffine R m (n + 1)) =
      (evalAffine R m n).comp (affineBoundary R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, evalAffine_single,
    concreteBoundary_single, affineBoundary_single, map_sum, map_smul,
    affineSimplex_comp_stdFaceMap]

/-- Pushforward of formal affine chains along an affine map `affineSimplex u : Δ^m → Δ^p`. -/
def pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → StdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    AffineChain R m n →ₗ[R] AffineChain R p n :=
  Finsupp.lmapDomain R R (fun w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1)) ↦
    fun i ↦ affineSimplex u (w i))

/-- Action of `pushAff` on a single formal affine simplex. -/
@[simp]
theorem pushAff_single (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → StdSimplex ℝ (Fin (p + 1))) (n : ℕ)
    (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) (r : R) :
    pushAff R u n (Finsupp.single w r) =
      Finsupp.single (fun i ↦ affineSimplex u (w i)) r :=
  Finsupp.mapDomain_single

/-- `evalAffine` intertwines `pushAff u` with `concreteMapChain (affineSimplex u)`. -/
theorem evalAffine_comp_pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → StdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (evalAffine R p n).comp (pushAff R u n) =
      (concreteMapChain R (affineSimplex u) n).comp (evalAffine R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushAff_single, evalAffine_single,
    concreteMapChain_single, affineSimplex_comp_affineSimplex]

/-- `pushAff` commutes with `affineBoundary`. -/
theorem affineBoundary_comp_pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → StdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (affineBoundary R p n).comp (pushAff R u (n + 1)) =
      (pushAff R u n).comp (affineBoundary R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushAff_single, affineBoundary_single,
    map_sum, map_smul]
  rfl

/-- Cone operator on formal affine chains in `Δ^m`, prepending vertex `b : Δ^m`. -/
def coneAff (R : Type) [CommRing R] (m : ℕ) (b : StdSimplex ℝ (Fin (m + 1))) (n : ℕ) :
    AffineChain R m n →ₗ[R] AffineChain R m (n + 1) :=
  Finsupp.lmapDomain R R (fun w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1)) ↦ Fin.cons b w)

/-- Action of `coneAff` on a single formal affine simplex. -/
@[simp]
theorem coneAff_single (R : Type) [CommRing R] (m : ℕ)
    (b : StdSimplex ℝ (Fin (m + 1))) (n : ℕ)
    (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) (r : R) :
    coneAff R m b n (Finsupp.single w r) = Finsupp.single (Fin.cons b w) r :=
  Finsupp.mapDomain_single

/-- `pushAff` commutes with the affine cone operator `coneAff`. -/
theorem pushAff_comp_coneAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → StdSimplex ℝ (Fin (p + 1)))
    (b : StdSimplex ℝ (Fin (m + 1))) (n : ℕ) :
    (pushAff R u (n + 1)).comp (coneAff R m b n) =
      (coneAff R p (affineSimplex u b) n).comp (pushAff R u n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, coneAff_single, pushAff_single]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

/-- Augmentation on formal affine `0`-chains. -/
def affineAug (R : Type) [CommRing R] (m : ℕ) : AffineChain R m 0 →ₗ[R] R :=
  Finsupp.lsum R fun _ ↦ LinearMap.id

/-- Action of `affineAug` on a single `0`-simplex. -/
@[simp]
theorem affineAug_single (R : Type) [CommRing R] (m : ℕ)
    (w : Fin 1 → StdSimplex ℝ (Fin (m + 1))) (r : R) :
    affineAug R m (Finsupp.single w r) = r := by
  simp [affineAug]

/-- The augmentation `affineAug` vanishes on `1`-boundaries. -/
theorem affineAug_comp_affineBoundary (R : Type) [CommRing R] (m : ℕ) :
    (affineAug R m).comp (affineBoundary R m 0) = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp [affineBoundary_single, Fin.sum_univ_two]

/-- Boundary of a cone over an affine `0`-chain. -/
theorem affineBoundary_zero_coneAff (R : Type) [CommRing R] (m : ℕ)
    (b : StdSimplex ℝ (Fin (m + 1))) (c : AffineChain R m 0) :
    affineBoundary R m 0 (coneAff R m b 0 c) =
      c - affineAug R m c • Finsupp.single (fun _ : Fin 1 ↦ b) (1 : R) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy ↦ by
    simp only [map_add, hx, hy, add_smul]
    abel) fun w r ↦ ?_
  rw [coneAff_single, affineBoundary_single, Fin.sum_univ_two, affineAug_single]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  have h0 : Fin.cons b w ∘ (0 : Fin 2).succAbove = w := by
    funext i; fin_cases i; rfl
  have h1 : Fin.cons b w ∘ (1 : Fin 2).succAbove = fun _ ↦ b := by
    funext i; fin_cases i; rfl
  rw [h0, h1]

/-- Boundary of a cone over an affine `(n + 1)`-chain. -/
theorem affineBoundary_succ_coneAff (R : Type) [CommRing R] (m : ℕ)
    (b : StdSimplex ℝ (Fin (m + 1))) (n : ℕ) (c : AffineChain R m (n + 1)) :
    affineBoundary R m (n + 1) (coneAff R m b (n + 1) c) =
      c - coneAff R m b n (affineBoundary R m n c) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy ↦ by
    simp only [map_add, hx, hy]
    abel) fun w r ↦ ?_
  rw [coneAff_single, affineBoundary_single, Fin.sum_univ_succ, affineBoundary_single, map_sum]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, map_smul, coneAff_single, ← sub_eq_add_neg]
  have h0 : Fin.cons b w ∘ (0 : Fin (n + 3)).succAbove = w := by
    funext i; simp
  have hs : ∀ j : Fin (n + 2),
      Fin.cons b w ∘ j.succ.succAbove = Fin.cons b (w ∘ j.succAbove) := by
    intro j
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro k
      simp only [Function.comp_apply, Fin.cons_succ]
      have hsub : j.succ.succAbove k.succ = (j.succAbove k).succ := by
        simp only [Fin.succAbove]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (Fin.castSucc_lt_iff_succ_le.mpr (by
            have := Fin.lt_def.mp h1; simp [Fin.le_def] at *; omega))
        · exfalso; exact h1 (by
            have := Fin.lt_def.mp h2; simp [Fin.lt_def] at *; omega)
        · rfl
      rw [hsub, Fin.cons_succ]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs j]

/-- Helper: support of a finite sum of `Finsupp`s is contained in the union of their supports. -/
private theorem mem_support_finset_sum {α ι M : Type*} [AddCommMonoid M]
    {S : Finset ι} {f : ι → α →₀ M} {x : α} (hx : x ∈ (∑ i ∈ S, f i).support) :
    ∃ i ∈ S, x ∈ (f i).support := by
  by_contra h
  push Not at h
  have h0 : (∑ i ∈ S, f i) x = 0 := by
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_zero]
    intro i hi
    exact Finsupp.notMem_support_iff.mp (h i hi)
  exact Finsupp.mem_support_iff.mp hx h0

/-- Barycentric subdivision on formal affine chains in `Δ^m`, defined recursively on degree. -/
def sdAff (R : Type) [CommRing R] (m : ℕ) :
    ∀ n : ℕ, AffineChain R m n →ₗ[R] AffineChain R m n :=
  fun n ↦ match n with
  | 0 => LinearMap.id
  | n + 1 =>
      Finsupp.lsum R fun w ↦
        LinearMap.smulRight (LinearMap.id (R := R) (M := R))
          (coneAff R m (barycenterOf w) n (sdAff R m n (affineBoundary R m n (Finsupp.single w 1))))

/-- In degree `0`, formal barycentric subdivision is the identity. -/
@[simp]
theorem sdAff_zero (R : Type) [CommRing R] (m : ℕ) :
    sdAff R m 0 = LinearMap.id := rfl

/-- Recursive formula for `sdAff` on a single `(n + 1)`-simplex. -/
theorem sdAff_succ_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → StdSimplex ℝ (Fin (m + 1))) (r : R) :
    sdAff R m (n + 1) (Finsupp.single w r) =
      r • coneAff R m (barycenterOf w) n
        (sdAff R m n (affineBoundary R m n (Finsupp.single w 1))) := by
  simp [sdAff]

/-- Barycentric subdivision on affine chains is a chain map. -/
theorem affineBoundary_comp_sdAff (R : Type) [CommRing R] (m : ℕ) (n : ℕ) :
    (affineBoundary R m n).comp (sdAff R m (n + 1)) =
      (sdAff R m n).comp (affineBoundary R m n) := by
  induction n with
  | zero =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, sdAff_zero,
        LinearMap.id_apply, map_smul, affineBoundary_zero_coneAff]
      have haug : affineAug R m (affineBoundary R m 0 (Finsupp.single w 1)) = 0 :=
        LinearMap.congr_fun (affineAug_comp_affineBoundary R m) (Finsupp.single w 1)
      rw [haug, zero_smul, sub_zero, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, map_smul,
        affineBoundary_succ_coneAff]
      have hdd : affineBoundary R m n (sdAff R m (n + 1)
          (affineBoundary R m (n + 1) (Finsupp.single w 1))) = 0 := by
        have h1 := LinearMap.congr_fun ih (affineBoundary R m (n + 1) (Finsupp.single w 1))
        have h2 := LinearMap.congr_fun
          (affineBoundary_comp_affineBoundary R m n) (Finsupp.single w 1)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
        rw [h1, h2, map_zero]
      rw [hdd, map_zero, sub_zero, ← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul,
        mul_one]

/-- Barycentric subdivision on affine chains is natural with respect to affine maps. -/
theorem pushAff_comp_sdAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → StdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (pushAff R u n).comp (sdAff R m n) = (sdAff R p n).comp (pushAff R u n) := by
  induction n with
  | zero =>
      simp [sdAff]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, pushAff_single,
        map_smul]
      congr 1
      have h1 := LinearMap.congr_fun (pushAff_comp_coneAff R u (barycenterOf w) n)
        (sdAff R m n (affineBoundary R m n (Finsupp.single w 1)))
      have h2 := LinearMap.congr_fun ih (affineBoundary R m n (Finsupp.single w 1))
      have h3 := LinearMap.congr_fun (affineBoundary_comp_pushAff R u n) (Finsupp.single w 1)
      simp only [LinearMap.comp_apply, pushAff_single] at h1 h2 h3
      rw [h1, h2, ← h3, affineSimplex_barycenterOf]

/-- Chain homotopy operator `T_aff : LC_n(Δ^m) → LC_{n+1}(Δ^m)` satisfying
`∂_L T_aff + T_aff ∂_L = id - sdAff`. -/
def homotopyAff (R : Type) [CommRing R] (m : ℕ) :
    ∀ n : ℕ, AffineChain R m n →ₗ[R] AffineChain R m (n + 1) :=
  fun n ↦ match n with
  | 0 => 0
  | n + 1 =>
      Finsupp.lsum R fun w ↦
        LinearMap.smulRight (LinearMap.id (R := R) (M := R))
          (coneAff R m (barycenterOf w) (n + 1)
            (Finsupp.single w 1 - sdAff R m (n + 1) (Finsupp.single w 1) -
              homotopyAff R m n (affineBoundary R m n (Finsupp.single w 1))))

/-- Recursive formula for `homotopyAff` on a single `(n + 1)`-simplex. -/
theorem homotopyAff_succ_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → StdSimplex ℝ (Fin (m + 1))) (r : R) :
    homotopyAff R m (n + 1) (Finsupp.single w r) =
      r • coneAff R m (barycenterOf w) (n + 1)
        (Finsupp.single w 1 - sdAff R m (n + 1) (Finsupp.single w 1) -
          homotopyAff R m n (affineBoundary R m n (Finsupp.single w 1))) := by
  simp [homotopyAff]

/-- Chain homotopy identity `∂_L T_aff + T_aff ∂_L = id - sdAff` on affine chains. -/
theorem homotopyAff_identity (R : Type) [CommRing R] (m : ℕ) (n : ℕ) :
    (affineBoundary R m (n + 1)).comp (homotopyAff R m (n + 1)) +
      (homotopyAff R m n).comp (affineBoundary R m n) =
    LinearMap.id - sdAff R m (n + 1) := by
  induction n with
  | zero =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, Finsupp.lsingle_apply]
      rw [homotopyAff_succ_single]
      have h0_zero : homotopyAff R m 0 = 0 := rfl
      rw [h0_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero, sub_zero, map_smul,
        affineBoundary_succ_coneAff]
      have h0 :
          affineBoundary R m 0 (Finsupp.single w 1 - sdAff R m 1 (Finsupp.single w 1)) = 0 := by
        rw [map_sub]
        have hsd := LinearMap.congr_fun (affineBoundary_comp_sdAff R m 0) (Finsupp.single w 1)
        simp only [LinearMap.comp_apply, sdAff_zero, LinearMap.id_apply] at hsd
        rw [hsd, sub_self]
      rw [h0, map_zero, sub_zero, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one,
        ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, Finsupp.lsingle_apply, homotopyAff_succ_single, map_smul,
        affineBoundary_succ_coneAff]
      have hinner : affineBoundary R m (n + 1)
          (Finsupp.single w 1 - sdAff R m (n + 2) (Finsupp.single w 1) -
            homotopyAff R m (n + 1) (affineBoundary R m (n + 1) (Finsupp.single w 1))) = 0 := by
        rw [map_sub, map_sub]
        have hsd := LinearMap.congr_fun (affineBoundary_comp_sdAff R m (n + 1)) (Finsupp.single w 1)
        have hih := LinearMap.congr_fun ih (affineBoundary R m (n + 1) (Finsupp.single w 1))
        have hdd := LinearMap.congr_fun (affineBoundary_comp_affineBoundary R m n)
          (Finsupp.single w 1)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.zero_apply] at hsd hih hdd
        rw [hdd, map_zero, add_zero] at hih
        rw [hsd, hih, sub_self]
      rw [hinner, map_zero, sub_zero, smul_sub, smul_sub]
      have hr1 : r • Finsupp.single w (1 : R) = Finsupp.single w r := by simp
      rw [← map_smul, ← map_smul, ← map_smul, hr1]
      abel

/-- Naturality of `homotopyAff` under affine maps. -/
theorem pushAff_comp_homotopyAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → StdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (pushAff R u (n + 1)).comp (homotopyAff R m n) =
      (homotopyAff R p n).comp (pushAff R u n) := by
  induction n with
  | zero =>
      simp [homotopyAff]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, homotopyAff_succ_single,
        pushAff_single, map_smul]
      congr 1
      have h1 := LinearMap.congr_fun (pushAff_comp_coneAff R u (barycenterOf w) (n + 1))
        (Finsupp.single w 1 - sdAff R m (n + 1) (Finsupp.single w 1) -
          homotopyAff R m n (affineBoundary R m n (Finsupp.single w 1)))
      have hsd := LinearMap.congr_fun (pushAff_comp_sdAff R u (n + 1)) (Finsupp.single w 1)
      have hih := LinearMap.congr_fun ih (affineBoundary R m n (Finsupp.single w 1))
      have hbd := LinearMap.congr_fun (affineBoundary_comp_pushAff R u n) (Finsupp.single w 1)
      simp only [LinearMap.comp_apply, pushAff_single] at h1 hsd hih hbd
      rw [h1, map_sub (pushAff R u (n + 1)), map_sub (pushAff R u (n + 1)), pushAff_single, hsd,
        hih, ← hbd, affineSimplex_barycenterOf]

/-! #### Mesh shrinking under barycentric subdivision -/

/-- Sup-norm distance between two points of `Δ^m` via their weight vectors in
`Fin (m + 1) → ℝ`. -/
def simplexDist {m : ℕ} (x y : StdSimplex ℝ (Fin (m + 1))) : ℝ :=
  dist (fun j ↦ x.weights j) (fun j ↦ y.weights j)

/-- Characterization of `simplexDist x y ≤ d` by coordinatewise weight differences. -/
theorem simplexDist_le_iff {m : ℕ} {x y : StdSimplex ℝ (Fin (m + 1))} {d : ℝ} (hd : 0 ≤ d) :
    simplexDist x y ≤ d ↔ ∀ j : Fin (m + 1), |x.weights j - y.weights j| ≤ d := by
  simp only [simplexDist, dist_pi_le_iff hd, Real.dist_eq]

/-- An affine `n`-simplex with vertices `w` has mesh at most `d` if all pairwise vertex distances
are at most `d`. -/
def HasMesh {m n : ℕ} (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) (d : ℝ) : Prop :=
  ∀ i j : Fin (n + 1), simplexDist (w i) (w j) ≤ d

/-- `p` lies in the convex hull of the vertices `w`. -/
def InSimplexHull {m n : ℕ} (w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1)))
    (p : StdSimplex ℝ (Fin (m + 1))) : Prop :=
  ∃ t : StdSimplex ℝ (Fin (n + 1)), affineSimplex w t = p

/-- Any point of an affine simplex of mesh `d` lies within distance `d` of every vertex. -/
theorem simplexDist_affineSimplex_le {m n : ℕ} {w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))}
    {d : ℝ} (hd : 0 ≤ d) (hw : HasMesh w d) (t₁ t₂ : StdSimplex ℝ (Fin (n + 1))) :
    simplexDist (affineSimplex w t₁) (affineSimplex w t₂) ≤ d := by
  rw [simplexDist_le_iff hd]
  intro k
  rw [affineSimplex_weights_apply, affineSimplex_weights_apply]
  have hdiff :
      (∑ i : Fin (n + 1), t₁.weights i * (w i).weights k) -
        (∑ j : Fin (n + 1), t₂.weights j * (w j).weights k) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (t₁.weights i * t₂.weights j) * ((w i).weights k - (w j).weights k) := by
    have h1 : ∑ i : Fin (n + 1), t₁.weights i * (w i).weights k =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (t₁.weights i * t₂.weights j) * (w i).weights k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htot := t₂.total_of_fintype
      calc t₁.weights i * (w i).weights k
          = (t₁.weights i * (∑ j, t₂.weights j)) * (w i).weights k := by rw [htot, mul_one]
        _ = ∑ j, (t₁.weights i * t₂.weights j) * (w i).weights k := by
            rw [Finset.mul_sum, Finset.sum_mul]
    have h2 : ∑ j : Fin (n + 1), t₂.weights j * (w j).weights k =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (t₁.weights i * t₂.weights j) * (w j).weights k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htot := t₁.total_of_fintype
      calc t₂.weights j * (w j).weights k
          = ((∑ i, t₁.weights i) * t₂.weights j) * (w j).weights k := by rw [htot, one_mul]
        _ = ∑ i, (t₁.weights i * t₂.weights j) * (w j).weights k := by
            rw [Finset.sum_mul, Finset.sum_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff]
  calc |∑ i, ∑ j, (t₁.weights i * t₂.weights j) * ((w i).weights k - (w j).weights k)|
      ≤ ∑ i, |∑ j, (t₁.weights i * t₂.weights j) * ((w i).weights k - (w j).weights k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(t₁.weights i * t₂.weights j) * ((w i).weights k - (w j).weights k)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (t₁.weights i * t₂.weights j) * d := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (t₁.weights_nonneg i) (t₂.weights_nonneg j))]
        exact mul_le_mul_of_nonneg_left ((simplexDist_le_iff hd).mp (hw i j) k)
          (mul_nonneg (t₁.weights_nonneg i) (t₂.weights_nonneg j))
    _ = d := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, t₂.total_of_fintype, mul_one,
          t₁.total_of_fintype, one_mul]

/-- Distance from the barycenter of an `n`-simplex of mesh `d` to any vertex is at most
`(n / (n + 1)) * d`. -/
theorem simplexDist_barycenterOf_le {m n : ℕ} {w : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))}
    {d : ℝ} (hd : 0 ≤ d) (hw : HasMesh w d) {p : StdSimplex ℝ (Fin (m + 1))}
    (hp : InSimplexHull w p) :
    simplexDist (barycenterOf w) p ≤ ((n : ℝ) / (n + 1 : ℝ)) * d := by
  have hfrac_nonneg : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) * d :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity)) hd
  -- First prove the bound for every vertex `w i`.
  have hvertex : ∀ i : Fin (n + 1),
      simplexDist (barycenterOf w) (w i) ≤ ((n : ℝ) / (n + 1 : ℝ)) * d := by
    intro i
    rw [simplexDist_le_iff hfrac_nonneg]
    intro k
    rw [barycenterOf_weights_apply]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hdiff :
        (n + 1 : ℝ)⁻¹ * (∑ j : Fin (n + 1), (w j).weights k) - (w i).weights k =
        (n + 1 : ℝ)⁻¹ *
          ∑ j ∈ Finset.univ.erase i, ((w j).weights k - (w i).weights k) := by
      have hcard : (∑ _ : Fin (n + 1), (w i).weights k) = (n + 1 : ℝ) * (w i).weights k := by
        simp
      have hsum_sub :
          (∑ j : Fin (n + 1), (w j).weights k) - (n + 1 : ℝ) * (w i).weights k =
          ∑ j ∈ Finset.univ.erase i, ((w j).weights k - (w i).weights k) := by
        rw [← hcard, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          sub_self, zero_add]
      rw [← hsum_sub, mul_sub, inv_mul_cancel_left₀ (ne_of_gt hpos)]
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
    calc (n + 1 : ℝ)⁻¹ * |∑ j ∈ Finset.univ.erase i, ((w j).weights k - (w i).weights k)|
        ≤ (n + 1 : ℝ)⁻¹ *
            ∑ j ∈ Finset.univ.erase i, |(w j).weights k - (w i).weights k| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (n + 1 : ℝ)⁻¹ * ∑ _ ∈ Finset.univ.erase i, d := by
          gcongr with j _
          exact (simplexDist_le_iff hd).mp (hw j i) k
      _ = ((n : ℝ) / (n + 1 : ℝ)) * d := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, div_eq_inv_mul]
          ring
  rcases hp with ⟨t, rfl⟩
  rw [simplexDist_le_iff hfrac_nonneg]
  intro k
  rw [affineSimplex_weights_apply]
  have hdiff :
      (barycenterOf w).weights k - (∑ i : Fin (n + 1), t.weights i * (w i).weights k) =
      ∑ i : Fin (n + 1), t.weights i * ((barycenterOf w).weights k - (w i).weights k) := by
    have h1 : (barycenterOf w).weights k =
        ∑ i : Fin (n + 1), t.weights i * (barycenterOf w).weights k := by
      rw [← Finset.sum_mul, t.total_of_fintype, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdiff]
  calc |∑ i, t.weights i * ((barycenterOf w).weights k - (w i).weights k)|
      ≤ ∑ i, |t.weights i * ((barycenterOf w).weights k - (w i).weights k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, t.weights i * (((n : ℝ) / (n + 1 : ℝ)) * d) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (t.weights_nonneg i)]
        exact mul_le_mul_of_nonneg_left ((simplexDist_le_iff hfrac_nonneg).mp (hvertex i) k)
          (t.weights_nonneg i)
    _ = ((n : ℝ) / (n + 1 : ℝ)) * d := by
        rw [← Finset.sum_mul, t.total_of_fintype, one_mul]

/-- Every simplex in the support of `sdAff R m n (single w 1)` has all vertices in the convex hull
of `w` and mesh shrunk by `n / (n + 1)`. -/
theorem sdAff_support_props (R : Type) [CommRing R] (m : ℕ) (n : ℕ) :
    ∀ (w u : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))),
      u ∈ (sdAff R m n (Finsupp.single w 1)).support →
      (∀ a : Fin (n + 1), InSimplexHull w (u a)) ∧
      (∀ d : ℝ, 0 ≤ d → HasMesh w d → HasMesh u (((n : ℝ) / (n + 1 : ℝ)) * d)) := by
  induction n with
  | zero =>
      intro w u hu
      simp only [sdAff_zero, LinearMap.id_apply] at hu
      have hwu : w = u := by
        by_contra hne
        have : (Finsupp.single w (1 : R)) u = 0 := Finsupp.single_eq_of_ne (Ne.symm hne)
        exact Finsupp.mem_support_iff.mp hu this
      subst hwu
      refine ⟨fun a ↦ ⟨.single a, affineSimplex_single w a⟩, fun d _ _ i j ↦ ?_⟩
      fin_cases i; fin_cases j
      simp [simplexDist]
  | succ n ih =>
      intro w u hu
      classical
      rw [sdAff_succ_single, one_smul, affineBoundary_single, map_sum, map_sum] at hu
      obtain ⟨k, _, hk⟩ := mem_support_finset_sum hu
      rw [map_smul, map_smul] at hk
      have hk' := Finsupp.support_smul hk
      change u ∈ (Finsupp.mapDomain (Fin.cons (barycenterOf w))
        (sdAff R m n (Finsupp.single (w ∘ k.succAbove) 1))).support at hk'
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk')
      have ih' := ih (w ∘ k.succAbove) u' hu'
      have hface_hull : ∀ p, InSimplexHull (w ∘ k.succAbove) p → InSimplexHull w p := by
        rintro p ⟨t, rfl⟩
        refine ⟨stdFaceMap k t, ?_⟩
        exact ContinuousMap.congr_fun (affineSimplex_comp_stdFaceMap w k) t
      refine ⟨fun a ↦ ?_, fun d hd hw i j ↦ ?_⟩
      · refine Fin.cases ?_ ?_ a
        · exact ⟨StdSimplex.barycenter, rfl⟩
        · intro a'
          exact hface_hull (u' a') (ih'.1 a')
      · have hface_mesh : HasMesh (w ∘ k.succAbove) d :=
          fun a b ↦ hw (k.succAbove a) (k.succAbove b)
        have hfrac :
            (n : ℝ) / (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) := by
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero, simplexDist, dist_self]
          positivity
        · intro j'
          simpa using simplexDist_barycenterOf_le hd hw (hface_hull (u' j') (ih'.1 j'))
        · intro i'
          have hsymm : simplexDist (u' i') (barycenterOf w) =
              simplexDist (barycenterOf w) (u' i') := dist_comm _ _
          simpa [hsymm] using simplexDist_barycenterOf_le hd hw (hface_hull (u' i') (ih'.1 i'))
        · intro i' j'
          simpa using (ih'.2 d hd hface_mesh _ _).trans
            (mul_le_mul_of_nonneg_right hfrac hd)

/-- Support mesh bound after `k` iterations of `sdAff R m n`. -/
theorem sdAff_pow_support_mesh (R : Type) [CommRing R] (m n : ℕ) (k : ℕ) :
    ∀ (w u : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))),
      u ∈ (((sdAff R m n) ^ k) (Finsupp.single w 1)).support →
      ∀ d : ℝ, 0 ≤ d → HasMesh w d → HasMesh u (((n : ℝ) / (n + 1 : ℝ)) ^ k * d) := by
  induction k with
  | zero =>
      intro w u hu d _ hw
      simp only [pow_zero, one_apply_eq_self] at hu
      have hwu : w = u := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hu (Finsupp.single_eq_of_ne (Ne.symm hne))
      subst hwu
      simpa using hw
  | succ k ih =>
      intro w u hu d hd hw
      rw [pow_succ', mul_apply_eq_comp] at hu
      have hexp : ((sdAff R m n) ^ k) (Finsupp.single w 1) =
          ∑ v ∈ (((sdAff R m n) ^ k) (Finsupp.single w 1)).support,
            (((sdAff R m n) ^ k) (Finsupp.single w 1) v) • Finsupp.single v (1 : R) := by
        conv_lhs => rw [← Finsupp.sum_single (((sdAff R m n) ^ k) (Finsupp.single w 1))]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp
      rw [hexp, map_sum] at hu
      obtain ⟨v, hv, hvu⟩ := mem_support_finset_sum hu
      rw [map_smul] at hvu
      have hvu' := Finsupp.support_smul hvu
      have hv_mesh := ih w v hv d hd hw
      have hd' : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ k * d :=
        mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity)) k) hd
      have hu_mesh := (sdAff_support_props R m n v u hvu').2 _ hd' hv_mesh
      intro i j
      calc simplexDist (u i) (u j)
          ≤ ((n : ℝ) / (n + 1 : ℝ)) * (((n : ℝ) / (n + 1 : ℝ)) ^ k * d) := hu_mesh i j
        _ = ((n : ℝ) / (n + 1 : ℝ)) ^ (k + 1) * d := by rw [pow_succ']; ring

/-! #### Barycentric subdivision and chain homotopy on arbitrary topological spaces -/

/-- Barycentric subdivision on concrete singular `n`-chains of any topological space `X`. -/
def sdSingular (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (concreteMapChain R s n
        (evalAffine R n n (sdAff R n n (Finsupp.single StdSimplex.single 1))))

/-- Action of `sdSingular` on a single generator `Finsupp.single s r`. -/
theorem sdSingular_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (s : C(StdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    sdSingular R X n (Finsupp.single s r) =
      r • concreteMapChain R s n
        (evalAffine R n n (sdAff R n n (Finsupp.single StdSimplex.single 1))) := by
  simp [sdSingular]

/-- In degree `0`, `sdSingular` is the identity map. -/
theorem sdSingular_zero (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    sdSingular R X 0 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp [sdSingular_single]

/-- Naturality of `sdSingular` with respect to continuous maps. -/
theorem concreteMapChain_comp_sdSingular (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (concreteMapChain R f n).comp (sdSingular R X n) =
      (sdSingular R Y n).comp (concreteMapChain R f n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdSingular_single,
    concreteMapChain_single, map_smul]
  rw [← LinearMap.comp_apply, ← concreteMapChain_comp]

/-- `sdSingular` is a chain map on concrete singular chains. -/
theorem concreteBoundary_comp_sdSingular (R : Type) [CommRing R] (X : Type u)
    [TopologicalSpace X] (n : ℕ) :
    (concreteBoundary R X n).comp (sdSingular R X (n + 1)) =
      (sdSingular R X n).comp (concreteBoundary R X n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdSingular_single,
    concreteBoundary_single, map_smul, map_sum]
  rw [← LinearMap.comp_apply, concreteBoundary_comp_mapChain, LinearMap.comp_apply,
    ← LinearMap.comp_apply (concreteBoundary _ _ _), concreteBoundary_comp_evalAffine,
    LinearMap.comp_apply, ← LinearMap.comp_apply (affineBoundary _ _ _),
    affineBoundary_comp_sdAff,
    LinearMap.comp_apply, affineBoundary_single, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul]
  have hface : (StdSimplex.single : Fin (n + 2) → _) ∘ i.succAbove =
      fun j ↦
        affineSimplex (fun k ↦ StdSimplex.single (i.succAbove k)) (StdSimplex.single j) := by
    funext j; simp
  have haff_face :
      affineSimplex (fun k : Fin (n + 1) ↦ StdSimplex.single (R := ℝ) (i.succAbove k)) =
      stdFaceMap i := by
    have h := affineSimplex_comp_stdFaceMap (StdSimplex.single : Fin (n + 2) → _) i
    rw [affineSimplex_stdVertex, ContinuousMap.id_comp] at h
    exact h.symm
  have hpush : sdAff R (n + 1) n (Finsupp.single (StdSimplex.single ∘ i.succAbove) (1 : R)) =
      pushAff R (fun k ↦ StdSimplex.single (i.succAbove k)) n
        (sdAff R n n (Finsupp.single StdSimplex.single 1)) := by
    have h := LinearMap.congr_fun
      (pushAff_comp_sdAff R
        (fun k : Fin (n + 1) ↦ StdSimplex.single (R := ℝ) (i.succAbove k)) n)
      (Finsupp.single StdSimplex.single 1)
    simp only [LinearMap.comp_apply, pushAff_single] at h
    rw [hface]
    exact h.symm
  rw [hpush]
  have hev := LinearMap.congr_fun
    (evalAffine_comp_pushAff R
      (fun k : Fin (n + 1) ↦ StdSimplex.single (R := ℝ) (i.succAbove k)) n)
    (sdAff R n n (Finsupp.single StdSimplex.single 1))
  simp only [LinearMap.comp_apply] at hev
  rw [hev, haff_face, concreteMapChain_comp, LinearMap.comp_apply, smul_comm]

/-- Chain homotopy operator on concrete singular chains of `X`. -/
def homotopySingular (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X (n + 1) :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (concreteMapChain R s (n + 1)
        (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single StdSimplex.single 1))))

/-- Action of `homotopySingular` on a single generator `Finsupp.single s r`. -/
theorem homotopySingular_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (s : C(StdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    homotopySingular R X n (Finsupp.single s r) =
      r • concreteMapChain R s (n + 1)
        (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single StdSimplex.single 1))) := by
  simp [homotopySingular]

/-- In degree `0`, `homotopySingular` is the zero map. -/
theorem homotopySingular_zero (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    homotopySingular R X 0 = 0 := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp [homotopySingular_single, homotopyAff]

/-- Chain homotopy identity `∂ T + T ∂ = id - sd` on concrete singular chains. -/
theorem homotopySingular_identity (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) :
    (concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1)) +
      (homotopySingular R X n).comp (concreteBoundary R X n) =
    LinearMap.id - sdSingular R X (n + 1) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Finsupp.lsingle_apply, homotopySingular_single, concreteBoundary_single, sdSingular_single,
    map_smul, map_sum]
  rw [← LinearMap.comp_apply, concreteBoundary_comp_mapChain, LinearMap.comp_apply,
    ← LinearMap.comp_apply (concreteBoundary _ _ _), concreteBoundary_comp_evalAffine,
    LinearMap.comp_apply]
  -- Rewrite the second sum via `pushAff` naturality of `homotopyAff`.
  have hsecond :
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val •
        (r • concreteMapChain R (s.comp (stdFaceMap i)) (n + 1)
          (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single StdSimplex.single 1)))) =
      r • concreteMapChain R s (n + 1)
        (evalAffine R (n + 1) (n + 1)
          (homotopyAff R (n + 1) n (affineBoundary R (n + 1) n
            (Finsupp.single StdSimplex.single 1)))) := by
    rw [affineBoundary_single, map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul]
    have hface : (StdSimplex.single : Fin (n + 2) → _) ∘ i.succAbove =
        fun j ↦
          affineSimplex (fun k ↦ StdSimplex.single (i.succAbove k)) (StdSimplex.single j) := by
      funext j; simp
    have haff_face :
        affineSimplex (fun k : Fin (n + 1) ↦ StdSimplex.single (R := ℝ) (i.succAbove k)) =
        stdFaceMap i := by
      have h := affineSimplex_comp_stdFaceMap (StdSimplex.single : Fin (n + 2) → _) i
      rw [affineSimplex_stdVertex, ContinuousMap.id_comp] at h
      exact h.symm
    have hpush : homotopyAff R (n + 1) n
          (Finsupp.single (StdSimplex.single ∘ i.succAbove) (1 : R)) =
        pushAff R (fun k ↦ StdSimplex.single (i.succAbove k)) (n + 1)
          (homotopyAff R n n (Finsupp.single StdSimplex.single 1)) := by
      have h := LinearMap.congr_fun
        (pushAff_comp_homotopyAff R
          (fun k : Fin (n + 1) ↦ StdSimplex.single (R := ℝ) (i.succAbove k)) n)
        (Finsupp.single StdSimplex.single 1)
      simp only [LinearMap.comp_apply, pushAff_single] at h
      rw [hface]
      exact h.symm
    rw [hpush]
    have hev := LinearMap.congr_fun
      (evalAffine_comp_pushAff R
        (fun k : Fin (n + 1) ↦ StdSimplex.single (R := ℝ) (i.succAbove k))
        (n + 1))
      (homotopyAff R n n (Finsupp.single StdSimplex.single 1))
    simp only [LinearMap.comp_apply] at hev
    rw [hev, haff_face, concreteMapChain_comp, LinearMap.comp_apply, smul_comm]
  rw [hsecond, ← smul_add, ← map_add, ← map_add]
  have hid := LinearMap.congr_fun (homotopyAff_identity R (n + 1) n)
    (Finsupp.single StdSimplex.single 1)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply] at hid
  rw [hid, map_sub, map_sub, evalAffine_single, affineSimplex_stdVertex, concreteMapChain_single,
    ContinuousMap.comp_id, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Iterated chain homotopy `D_k = ∑_{j < k} T ∘ sd^j` satisfying
`∂ D_k + D_k ∂ = id - sd^k`. -/
def homotopySingularIter (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n k : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X (n + 1) :=
  ∑ j ∈ Finset.range k, (homotopySingular R X n).comp ((sdSingular R X n) ^ j)

/-- Iterated barycentric subdivision `sdSingular ^ k` commutes with `concreteBoundary`. -/
theorem concreteBoundary_comp_sdSingular_pow (R : Type) [CommRing R] (X : Type u)
    [TopologicalSpace X] (n k : ℕ) :
    (concreteBoundary R X n).comp ((sdSingular R X (n + 1)) ^ k) =
      ((sdSingular R X n) ^ k).comp (concreteBoundary R X n) := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.comp_id,
        LinearMap.id_comp]
  | succ k ih =>
      calc (concreteBoundary R X n).comp ((sdSingular R X (n + 1)) ^ (k + 1))
          = ((concreteBoundary R X n).comp (sdSingular R X (n + 1))).comp
              ((sdSingular R X (n + 1)) ^ k) := by
            rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]
        _ = (sdSingular R X n).comp
              ((concreteBoundary R X n).comp ((sdSingular R X (n + 1)) ^ k)) := by
            rw [concreteBoundary_comp_sdSingular, LinearMap.comp_assoc]
        _ = (sdSingular R X n).comp
              (((sdSingular R X n) ^ k).comp (concreteBoundary R X n)) := by
            rw [ih]
        _ = ((sdSingular R X n) ^ (k + 1)).comp (concreteBoundary R X n) := by
            rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- Chain homotopy identity `∂ D_k + D_k ∂ = id - sd^k` for `homotopySingularIter`. -/
theorem homotopySingularIter_identity (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n k : ℕ) :
    (concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
      (homotopySingularIter R X n k).comp (concreteBoundary R X n) =
    LinearMap.id - (sdSingular R X (n + 1)) ^ k := by
  induction k with
  | zero =>
      simp only [homotopySingularIter, Finset.range_zero, Finset.sum_empty, LinearMap.comp_zero,
        LinearMap.zero_comp, add_zero, pow_zero, Module.End.one_eq_id]
      exact (sub_self
        (LinearMap.id : ConcreteChain R X (n + 1) →ₗ[R] ConcreteChain R X (n + 1))).symm
  | succ k ih =>
      simp only [homotopySingularIter, Finset.sum_range_succ, LinearMap.comp_add,
        LinearMap.add_comp]
      have hterm :
          (concreteBoundary R X (n + 1)).comp
              ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
            ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
              (concreteBoundary R X n) =
          (sdSingular R X (n + 1)) ^ k - (sdSingular R X (n + 1)) ^ (k + 1) := by
        calc (concreteBoundary R X (n + 1)).comp
                ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
              ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
                (concreteBoundary R X n)
            = ((concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1))).comp
                ((sdSingular R X (n + 1)) ^ k) +
              (homotopySingular R X n).comp
                (((sdSingular R X n) ^ k).comp (concreteBoundary R X n)) := by
              simp only [LinearMap.comp_assoc]
          _ = ((concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1))).comp
                ((sdSingular R X (n + 1)) ^ k) +
              ((homotopySingular R X n).comp (concreteBoundary R X n)).comp
                ((sdSingular R X (n + 1)) ^ k) := by
              rw [← concreteBoundary_comp_sdSingular_pow, ← LinearMap.comp_assoc]
          _ = ((concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1)) +
                (homotopySingular R X n).comp (concreteBoundary R X n)).comp
                ((sdSingular R X (n + 1)) ^ k) := by
              rw [LinearMap.add_comp]
          _ = (LinearMap.id - sdSingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k) := by
              rw [homotopySingular_identity]
          _ = (sdSingular R X (n + 1)) ^ k - (sdSingular R X (n + 1)) ^ (k + 1) := by
              rw [LinearMap.sub_comp, LinearMap.id_comp, pow_succ', Module.End.mul_eq_comp]
      change (concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
          (concreteBoundary R X (n + 1)).comp
            ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
          ((homotopySingularIter R X n k).comp (concreteBoundary R X n) +
            ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
              (concreteBoundary R X n)) = _
      calc (concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
            (concreteBoundary R X (n + 1)).comp
              ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
            ((homotopySingularIter R X n k).comp (concreteBoundary R X n) +
              ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
                (concreteBoundary R X n))
          = ((concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
              (homotopySingularIter R X n k).comp (concreteBoundary R X n)) +
            ((concreteBoundary R X (n + 1)).comp
                ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
              ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
                (concreteBoundary R X n)) := by abel
        _ = (LinearMap.id - (sdSingular R X (n + 1)) ^ k) +
            ((sdSingular R X (n + 1)) ^ k - (sdSingular R X (n + 1)) ^ (k + 1)) := by
            rw [ih, hterm]
        _ = LinearMap.id - (sdSingular R X (n + 1)) ^ (k + 1) := by abel

/-- Formula for `k`-fold barycentric subdivision of a single singular `n`-simplex `s`. -/
theorem sdSingular_pow_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n k : ℕ) (s : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    ((sdSingular R X n) ^ k) (Finsupp.single s 1) =
      concreteMapChain R s n
        (evalAffine R n n (((sdAff R n n) ^ k) (Finsupp.single StdSimplex.single 1))) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      generalize ((sdAff R n n) ^ k) (Finsupp.single StdSimplex.single (1 : R)) = c
      refine Finsupp.induction_linear c (by simp) (fun a b ha hb ↦ by
        simp only [map_add, ha, hb]) fun w r ↦ ?_
      rw [evalAffine_single, concreteMapChain_single, sdSingular_single]
      have hpush := LinearMap.congr_fun (pushAff_comp_sdAff R w n)
        (Finsupp.single StdSimplex.single 1)
      simp only [LinearMap.comp_apply, pushAff_single] at hpush
      have hw : (fun i ↦ affineSimplex w (StdSimplex.single i)) = w := by
        funext i; simp
      rw [hw] at hpush
      rw [show Finsupp.single w r = r • Finsupp.single w (1 : R) by simp, map_smul, map_smul,
        map_smul, ← hpush]
      have hev := LinearMap.congr_fun (evalAffine_comp_pushAff R w n)
        (sdAff R n n (Finsupp.single StdSimplex.single 1))
      simp only [LinearMap.comp_apply] at hev
      rw [hev, concreteMapChain_comp, LinearMap.comp_apply]

/-! #### `{U, V}`-small singular chains and quasi-isomorphism -/

/-- A singular simplex is `{U, V}`-small if its image lies in `U` or in `V`. -/
def IsSmallSimplex {X : Type u} [TopologicalSpace X] (U V : Set X) {n : ℕ}
    (s : C(StdSimplex ℝ (Fin (n + 1)), X)) : Prop :=
  Set.range s ⊆ U ∨ Set.range s ⊆ V

/-- Precomposing a `{U, V}`-small simplex with any continuous map preserves smallness. -/
theorem isSmallSimplex_comp {X : Type u} [TopologicalSpace X] {U V : Set X} {m n : ℕ}
    {s : C(StdSimplex ℝ (Fin (n + 1)), X)} (hs : IsSmallSimplex U V s)
    (g : C(StdSimplex ℝ (Fin (m + 1)), StdSimplex ℝ (Fin (n + 1)))) :
    IsSmallSimplex U V (s.comp g) := by
  have hsub : Set.range (s.comp g) ⊆ Set.range s := by
    rintro _ ⟨t, rfl⟩
    exact ⟨g t, rfl⟩
  rcases hs with hU | hV
  · exact Or.inl (hsub.trans hU)
  · exact Or.inr (hsub.trans hV)

/-- Every simplex in the support of `sdSingular R X n c` factors through some simplex in `c`,
hence `sdSingular` preserves `{U, V}`-smallness. -/
theorem sdSingular_preserves_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (sdSingular R X n c).support, IsSmallSimplex U V t := by
  classical
  intro t ht
  have hexp : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rfl
  rw [hexp, map_sum] at ht
  obtain ⟨s, hs, hts⟩ := mem_support_finset_sum ht
  rw [sdSingular_single] at hts
  have hts' := Finsupp.support_smul hts
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hts')
  exact isSmallSimplex_comp (hc s hs) g

/-- `homotopySingular` preserves `{U, V}`-smallness. -/
theorem homotopySingular_preserves_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (homotopySingular R X n c).support, IsSmallSimplex U V t := by
  classical
  intro t ht
  have hexp : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rfl
  rw [hexp, map_sum] at ht
  obtain ⟨s, hs, hts⟩ := mem_support_finset_sum ht
  rw [homotopySingular_single] at hts
  have hts' := Finsupp.support_smul hts
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hts')
  exact isSmallSimplex_comp (hc s hs) g

/-- Iterated barycentric subdivision preserves `{U, V}`-smallness of singular chains. -/
theorem sdSingular_pow_preserves_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} (k : ℕ) {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (((sdSingular R X n) ^ k) c).support, IsSmallSimplex U V t := by
  induction k with
  | zero => exact hc
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact sdSingular_preserves_small R ih

/-- The iterated chain homotopy `homotopySingularIter` preserves `{U, V}`-smallness. -/
theorem homotopySingularIter_preserves_small (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} {n k : ℕ} {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (homotopySingularIter R X n k c).support, IsSmallSimplex U V t := by
  intro t ht
  simp only [homotopySingularIter, LinearMap.sum_apply, LinearMap.comp_apply] at ht
  obtain ⟨j, _, htj⟩ := mem_support_finset_sum ht
  exact homotopySingular_preserves_small R (sdSingular_pow_preserves_small R j hc) t htj

/-- Lebesgue number lemma for barycentric subdivision: for any open cover `{U, V}` of `X` and any
singular `n`-simplex `s : Δⁿ → X`, sufficiently many subdivisions of `s` produce only
`{U, V}`-small simplices. -/
theorem exists_sdSingular_pow_small_single (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} (s : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ k : ℕ, ∀ t ∈ (((sdSingular R X n) ^ k) (Finsupp.single s 1)).support,
      IsSmallSimplex U V t := by
  classical
  let emb : StdSimplex ℝ (Fin (n + 1)) → (Fin (n + 1) → ℝ) := fun x j ↦ x.weights j
  have hemb : Topology.IsEmbedding emb :=
    StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))
  have hS_compact : IsCompact (Set.range emb) := isCompact_range hemb.continuous
  obtain ⟨AU, hAU_open, hAU_eq⟩ := hemb.isOpen_iff.mp (hU.preimage s.continuous)
  obtain ⟨AV, hAV_open, hAV_eq⟩ := hemb.isOpen_iff.mp (hV.preimage s.continuous)
  have hcover : Set.range emb ⊆ ⋃ b : Bool, if b then AU else AV := by
    rintro _ ⟨x, rfl⟩
    have hx : s x ∈ U ∪ V := by rw [hUV]; exact Set.mem_univ _
    simp only [Set.mem_iUnion]
    rcases hx with hxU | hxV
    · refine ⟨true, ?_⟩
      have : x ∈ emb ⁻¹' AU := by rw [hAU_eq]; exact hxU
      simpa using this
    · refine ⟨false, ?_⟩
      have : x ∈ emb ⁻¹' AV := by rw [hAV_eq]; exact hxV
      simpa using this
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hS_compact
    (fun b : Bool ↦ by cases b <;> assumption) hcover
  -- Choose `k` such that `(n / (n + 1))^k < δ`.
  have hratio_lt : ((n : ℝ) / (n + 1 : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hratio_nonneg : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) :=
    div_nonneg (Nat.cast_nonneg n) (by positivity)
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((n : ℝ) / (n + 1 : ℝ)) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
  refine ⟨k, fun t ht ↦ ?_⟩
  rw [sdSingular_pow_single] at ht
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg)
  have hstd_mesh :
      HasMesh (StdSimplex.single : Fin (n + 1) → StdSimplex ℝ (Fin (n + 1))) 1 := by
    intro i j
    rw [simplexDist_le_iff zero_le_one]
    intro l
    simp only [StdSimplex.single, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hu_mesh : HasMesh u (((n : ℝ) / (n + 1 : ℝ)) ^ k * 1) :=
    sdAff_pow_support_mesh R n n k StdSimplex.single u hu 1 zero_le_one hstd_mesh
  have hball : Set.range (emb ∘ affineSimplex u) ⊆ Metric.ball (emb (u 0)) δ := by
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_ball]
    have hdist : simplexDist (affineSimplex u x) (affineSimplex u (.single 0)) ≤
        ((n : ℝ) / (n + 1 : ℝ)) ^ k * 1 :=
      simplexDist_affineSimplex_le
        (mul_nonneg (pow_nonneg hratio_nonneg k) zero_le_one) hu_mesh x (.single 0)
    rw [affineSimplex_single] at hdist
    calc dist (emb (affineSimplex u x)) (emb (u 0))
        = simplexDist (affineSimplex u x) (u 0) := rfl
      _ ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ k * 1 := hdist
      _ < δ := by linarith
  obtain ⟨b, hb⟩ := hleb (emb (u 0)) ⟨u 0, rfl⟩
  cases b with
  | true =>
      refine Or.inl ?_
      rintro _ ⟨x, rfl⟩
      have hx : emb (affineSimplex u x) ∈ AU := hb (hball ⟨x, rfl⟩)
      have hx' : affineSimplex u x ∈ emb ⁻¹' AU := hx
      rw [hAU_eq] at hx'
      exact hx'
  | false =>
      refine Or.inr ?_
      rintro _ ⟨x, rfl⟩
      have hx : emb (affineSimplex u x) ∈ AV := hb (hball ⟨x, rfl⟩)
      have hx' : affineSimplex u x ∈ emb ⁻¹' AV := hx
      rw [hAV_eq] at hx'
      exact hx'

/-- For any finite singular `n`-chain `c`, sufficiently many barycentric subdivisions make `c`
supported entirely on `{U, V}`-small simplices. -/
theorem exists_sdSingular_pow_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} (c : ConcreteChain R X n) :
    ∃ k : ℕ, ∀ t ∈ (((sdSingular R X n) ^ k) c).support, IsSmallSimplex U V t := by
  classical
  choose K hK using fun s : C(StdSimplex ℝ (Fin (n + 1)), X) ↦
    exists_sdSingular_pow_small_single R hU hV hUV s
  let m : ℕ := c.support.sup K
  refine ⟨m, fun t ht ↦ ?_⟩
  have hexp : c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp
  rw [hexp, map_sum] at ht
  obtain ⟨s, hs, hts⟩ := mem_support_finset_sum ht
  rw [map_smul] at hts
  have hts' := Finsupp.support_smul hts
  have hle : K s ≤ m := Finset.le_sup hs
  have hpow : ((sdSingular R X n) ^ m) (Finsupp.single s 1) =
      ((sdSingular R X n) ^ (m - K s)) (((sdSingular R X n) ^ (K s)) (Finsupp.single s 1)) := by
    rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hle]
  rw [hpow] at hts'
  exact sdSingular_pow_preserves_small R (m - K s) (hK s) t hts'

/-- The subtype of `{U, V}`-small singular `n`-simplices. -/
abbrev SmallSimplex {X : Type u} [TopologicalSpace X] (U V : Set X) (n : ℕ) : Type u :=
  { s : C(StdSimplex ℝ (Fin (n + 1)), X) // IsSmallSimplex U V s }

/-- The module of `{U, V}`-small singular `n`-chains on `X` with coefficients in `R`. -/
abbrev SmallChain (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Type u :=
  SmallSimplex U V n →₀ R

/-- Inclusion of `{U, V}`-small `n`-chains into all concrete singular `n`-chains. -/
def smallChainIncl (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : SmallChain R U V n →ₗ[R] ConcreteChain R X n :=
  Finsupp.lmapDomain R R (Subtype.val : SmallSimplex U V n → _)

/-- The inclusion `smallChainIncl` of `{U, V}`-small chains into all chains is injective. -/
theorem smallChainIncl_injective (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Function.Injective (smallChainIncl R U V n) :=
  Finsupp.mapDomain_injective Subtype.val_injective

/-- A singular chain lies in the range of `smallChainIncl` iff every simplex in its support is
`{U, V}`-small. -/
theorem mem_range_smallChainIncl_iff (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (c : ConcreteChain R X n) :
    c ∈ LinearMap.range (smallChainIncl R U V n) ↔
      ∀ s ∈ c.support, IsSmallSimplex U V s := by
  classical
  constructor
  · rintro ⟨a, rfl⟩ s hs
    obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    exact ht
  · intro hc
    let a : SmallChain R U V n :=
      Finsupp.comapDomain Subtype.val c (Subtype.val_injective.injOn)
    refine ⟨a, ?_⟩
    ext s
    by_cases hs : IsSmallSimplex U V s
    · have h1 : smallChainIncl R U V n a s = a ⟨s, hs⟩ := by
        change (Finsupp.mapDomain Subtype.val a) (Subtype.val (⟨s, hs⟩ : SmallSimplex U V n)) =
          a (⟨s, hs⟩ : SmallSimplex U V n)
        exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective a ⟨s, hs⟩
      rw [h1]
      exact Finsupp.comapDomain_apply _ _ _ _
    · have hc0 : c s = 0 := by
        by_contra hne
        exact hs (hc s (Finsupp.mem_support_iff.mpr hne))
      rw [hc0]
      by_contra hne
      obtain ⟨⟨t, ht⟩, _, hts⟩ := Finset.mem_image.mp
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne))
      exact hs (hts ▸ ht)

/-- Boundary map on `{U, V}`-small singular chains. -/
def smallBoundary (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : SmallChain R U V (n + 1) →ₗ[R] SmallChain R U V n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val •
        Finsupp.single
          (⟨s.val.comp (stdFaceMap i), isSmallSimplex_comp s.property (stdFaceMap i)⟩ :
          SmallSimplex U V n) (1 : R))

/-- Action of `smallBoundary` on a single `{U, V}`-small simplex generator. -/
@[simp]
theorem smallBoundary_single (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (s : SmallSimplex U V (n + 1)) (r : R) :
    smallBoundary R U V n (Finsupp.single s r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val •
        Finsupp.single
          (⟨s.val.comp (stdFaceMap i), isSmallSimplex_comp s.property (stdFaceMap i)⟩ :
          SmallSimplex U V n) r := by
  simp only [smallBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- `smallChainIncl` intertwines `smallBoundary` with `concreteBoundary`. -/
theorem smallChainIncl_comp_smallBoundary (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (smallChainIncl R U V n).comp (smallBoundary R U V n) =
      (concreteBoundary R X n).comp (smallChainIncl R U V (n + 1)) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, smallBoundary_single,
    smallChainIncl, Finsupp.lmapDomain_apply, map_sum, map_smul, Finsupp.mapDomain_single,
    concreteBoundary_single]

/-- The boundary of a small boundary is zero (`∂² = 0`). -/
theorem smallBoundary_comp_smallBoundary (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (smallBoundary R U V n).comp (smallBoundary R U V (n + 1)) = 0 := by
  refine LinearMap.ext fun c ↦ ?_
  apply smallChainIncl_injective R U V n
  rw [LinearMap.zero_apply, map_zero]
  have h1 := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V n)
    (smallBoundary R U V (n + 1) c)
  have h2 := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V (n + 1)) c
  have h3 := LinearMap.congr_fun (concreteBoundary_comp_concreteBoundary R X n)
    (smallChainIncl R U V (n + 2) c)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

/-- The chain complex of `{U, V}`-small singular chains on `X` with coefficients in `R`. -/
abbrev smallSingularChainComplex (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) : ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (SmallChain R U V n)
  d i j :=
    if h : j + 1 = i then
      eqToHom (by rw [h]) ≫ ModuleCat.ofHom (smallBoundary R U V j)
    else 0
  shape i j hij := by
    have hne : ¬ (j + 1 = i) := fun h ↦ hij h
    simp [hne]
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    subst hij
    subst hjk
    simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
    apply ModuleCat.hom_ext
    exact smallBoundary_comp_smallBoundary R U V k

/-- The differential `d (n + 1) n` of `smallSingularChainComplex` is `smallBoundary`. -/
theorem smallSingularChainComplex_d_succ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (j : ℕ) :
    (smallSingularChainComplex R U V).d (j + 1) j =
      ModuleCat.ofHom (smallBoundary R U V j) := by
  simp [smallSingularChainComplex]

/-- The inclusion morphism from `{U, V}`-small singular chains into all singular chains. -/
@[simps f]
def smallChainInclusion (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) :
    smallSingularChainComplex R U V ⟶ concreteSingularChainComplex R X where
  f n := ModuleCat.ofHom (smallChainIncl R U V n)
  comm' i j hij := by
    change j + 1 = i at hij
    subst hij
    rw [smallSingularChainComplex_d_succ, concreteSingularChainComplex_d_succ]
    apply ModuleCat.hom_ext
    exact (smallChainIncl_comp_smallBoundary R U V j).symm

private theorem chainComplex_d_eq_left {C : Type*} [Category C] [HasZeroMorphisms C]
    (K : ChainComplex C ℕ) {i i' j : ℕ} (h : i = i') :
    K.d i j = eqToHom (congrArg K.X h) ≫ K.d i' j := by
  subst h
  simp

private theorem chainComplex_d_eq_right {C : Type*} [Category C] [HasZeroMorphisms C]
    (K : ChainComplex C ℕ) {i j j' : ℕ} (h : j = j') :
    K.d i j = K.d i j' ≫ eqToHom (congrArg K.X h.symm) := by
  subst h
  simp

private theorem chainComplex_sc_f_eq {C : Type*} [Category C] [HasZeroMorphisms C]
    (K : ChainComplex C ℕ) (n : ℕ) :
    (K.sc n).f = eqToHom (congrArg K.X (by simp : (ComplexShape.down ℕ).prev n = n + 1)) ≫
      K.d (n + 1) n :=
  chainComplex_d_eq_left K (by simp)

private theorem chainComplex_sc_g_eq {C : Type*} [Category C] [HasZeroMorphisms C]
    (K : ChainComplex C ℕ) (m : ℕ) :
    (K.sc (m + 1)).g =
      K.d (m + 1) m ≫
        eqToHom (congrArg K.X (by simp : m = (ComplexShape.down ℕ).next (m + 1))) :=
  chainComplex_d_eq_right K (by simp)

private theorem smallChainInclusion_fMod_compat (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (a : LinearMap.ker ((smallSingularChainComplex R U V).sc n).g.hom) :
    (((smallSingularChainComplex R U V).sc n).moduleCatHomologyIso.inv ≫
      HomologicalComplex.homologyMap (smallChainInclusion R U V) n ≫
      ((concreteSingularChainComplex R X).sc n).moduleCatHomologyIso.hom)
      (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨((smallChainInclusion R U V).f n) a.val, by
        rw [LinearMap.mem_ker]
        let K := smallSingularChainComplex R U V
        let L := concreteSingularChainComplex R X
        let ι : K ⟶ L := smallChainInclusion R U V
        let q := (ComplexShape.down ℕ).next n
        have hcomm := congrArg (fun m : K.X n ⟶ L.X q ↦ m a.val) (ι.comm n q)
        have ha : (K.sc n).g a.val = 0 := a.property
        change (ι.f n ≫ L.d n q) a.val = 0
        rw [hcomm]
        change (ι.f q) ((K.sc n).g a.val) = 0
        rw [ha, map_zero]⟩ := by
  let K := smallSingularChainComplex R U V
  let L := concreteSingularChainComplex R X
  let ι : K ⟶ L := smallChainInclusion R U V
  let eK := (K.sc n).moduleCatHomologyIso
  let eL := (L.sc n).moduleCatHomologyIso
  let fMod : (K.sc n).moduleCatLeftHomologyData.H ⟶ (L.sc n).moduleCatLeftHomologyData.H :=
    eK.inv ≫ HomologicalComplex.homologyMap ι n ≫ eL.hom
  let sMap : K.sc n ⟶ L.sc n := (HomologicalComplex.shortComplexFunctor _ _ n).map ι
  have hcomm1 : (K.sc n).moduleCatLeftHomologyData.π ≫ fMod =
      (K.sc n).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap sMap ≫
        (L.sc n).moduleCatCyclesIso.hom ≫ (L.sc n).moduleCatLeftHomologyData.π := by
    dsimp only [fMod, eK, eL]
    change (K.sc n).moduleCatLeftHomologyData.π ≫ (K.sc n).moduleCatHomologyIso.inv ≫
      ShortComplex.homologyMap sMap ≫ (L.sc n).moduleCatHomologyIso.hom = _
    rw [← ShortComplex.moduleCatCyclesIso_inv_π_assoc]
    simp only [ShortComplex.homologyπ_naturality_assoc, ShortComplex.π_moduleCatCyclesIso_hom]
  change ((K.sc n).moduleCatLeftHomologyData.π ≫ fMod) a = _
  rw [hcomm1]
  simp only [ConcreteCategory.comp_apply]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  have hi_mor :
      (K.sc n).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap sMap ≫
          (L.sc n).moduleCatCyclesIso.hom ≫ (L.sc n).moduleCatLeftHomologyData.i =
        (K.sc n).moduleCatLeftHomologyData.i ≫ sMap.τ₂ := by
    rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
  have hi := congrArg (fun m ↦ m a) hi_mor
  simp only [ConcreteCategory.comp_apply] at hi
  exact hi

private theorem smallChainInclusion_fMod_injective (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    Function.Injective
      (((smallSingularChainComplex R U V).sc n).moduleCatHomologyIso.inv ≫
        HomologicalComplex.homologyMap (smallChainInclusion R U V) n ≫
        ((concreteSingularChainComplex R X).sc n).moduleCatHomologyIso.hom) := by
  let K := smallSingularChainComplex R U V
  let L := concreteSingularChainComplex R X
  let ι : K ⟶ L := smallChainInclusion R U V
  intro x₁ x₂ hx
  refine Submodule.Quotient.induction_on _ x₁ (fun a₁ ↦
    Submodule.Quotient.induction_on _ x₂ (fun a₂ ↦ ?_)) hx
  intro hEq
  rw [smallChainInclusion_fMod_compat, smallChainInclusion_fMod_compat,
    Submodule.Quotient.eq] at hEq
  rcases hEq with ⟨w, hw⟩
  have hw_val : (L.sc n).f w = (ι.f n) (a₁.val - a₂.val) := by
    have h := congrArg Subtype.val hw
    change (L.sc n).f w = (ι.f n) a₁.val - (ι.f n) a₂.val at h
    rw [← map_sub] at h
    exact h
  let w' : ConcreteChain R X (n + 1) :=
    (eqToHom (by simp) : L.X ((ComplexShape.down ℕ).prev n) ⟶ L.X (n + 1)) w
  have hdw' : concreteBoundary R X n w' = smallChainIncl R U V n (a₁.val - a₂.val) := by
    have hfL := congrArg (fun m ↦ m w) (chainComplex_sc_f_eq L n)
    rw [concreteSingularChainComplex_d_succ] at hfL
    exact hfL.symm.trans hw_val
  obtain ⟨k, hk⟩ := exists_sdSingular_pow_small R hU hV hUV w'
  obtain ⟨wSmall, hwSmall⟩ := (mem_range_smallChainIncl_iff R U V (n + 1) _).2 hk
  have hz_mem : a₁.val - a₂.val ∈ LinearMap.range (smallBoundary R U V n) := by
    cases n with
    | zero =>
        refine ⟨wSmall, ?_⟩
        apply smallChainIncl_injective R U V 0
        have hbd := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V 0) wSmall
        have hsd := LinearMap.congr_fun (concreteBoundary_comp_sdSingular_pow R X 0 k) w'
        simp only [LinearMap.comp_apply, sdSingular_zero] at hbd hsd
        rw [← Module.End.one_eq_id, one_pow, one_apply_eq_self] at hsd
        rw [hbd, hwSmall, hsd, hdw']
    | succ m =>
        have hsmall_z : ∀ s ∈ (smallChainIncl R U V (m + 1) (a₁.val - a₂.val)).support,
            IsSmallSimplex U V s :=
          (mem_range_smallChainIncl_iff R U V (m + 1) _).1 ⟨a₁.val - a₂.val, rfl⟩
        have hsmall_Dz : ∀ s ∈ (homotopySingularIter R X (m + 1) k
            (smallChainIncl R U V (m + 1) (a₁.val - a₂.val))).support,
            IsSmallSimplex U V s :=
          homotopySingularIter_preserves_small R hsmall_z
        obtain ⟨dSmall, hdSmall⟩ :=
          (mem_range_smallChainIncl_iff R U V (m + 2) _).2 hsmall_Dz
        refine ⟨wSmall + dSmall, ?_⟩
        apply smallChainIncl_injective R U V (m + 1)
        have hbd := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V (m + 1))
          (wSmall + dSmall)
        have hsd := LinearMap.congr_fun
          (concreteBoundary_comp_sdSingular_pow R X (m + 1) k) w'
        have hht := LinearMap.congr_fun (homotopySingularIter_identity R X m k)
          (smallChainIncl R U V (m + 1) (a₁.val - a₂.val))
        have hdz0 :
            concreteBoundary R X m (smallChainIncl R U V (m + 1) (a₁.val - a₂.val)) = 0 := by
          have hsub : (K.sc (m + 1)).g (a₁.val - a₂.val) = 0 := by
            rw [map_sub, LinearMap.mem_ker.1 a₁.property, LinearMap.mem_ker.1 a₂.property,
              sub_self]
          have hgK := congrArg (fun m' ↦ m' (a₁.val - a₂.val)) (chainComplex_sc_g_eq K m)
          rw [hsub] at hgK
          have hdiff0 : (K.d (m + 1) m) (a₁.val - a₂.val) = 0 := by
            have hinv :
                (eqToHom (by simp) : K.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ K.X m)
                ((K.d (m + 1) m ≫ eqToHom (by simp)) (a₁.val - a₂.val)) = 0 := by
              rw [← hgK, map_zero]
            have hcomp :
                (K.d (m + 1) m ≫
                  (eqToHom (by simp) :
                    K.X m ⟶ K.X ((ComplexShape.down ℕ).next (m + 1))) ≫
                  (eqToHom (by simp) : K.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ K.X m))
                    (a₁.val - a₂.val) = 0 := hinv
            simpa using hcomp
          rw [smallSingularChainComplex_d_succ] at hdiff0
          have hcb := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V m)
            (a₁.val - a₂.val)
          simp only [LinearMap.comp_apply] at hcb
          rw [← hcb]
          change smallChainIncl R U V m (smallBoundary R U V m (a₁.val - a₂.val)) = 0
          rw [show smallBoundary R U V m (a₁.val - a₂.val) = 0 from hdiff0, map_zero]
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply] at hbd hsd hht
        rw [hdz0, map_zero, add_zero] at hht
        rw [hbd, map_add, map_add, hwSmall, hdSmall, hsd, hdw', hht]
        abel
  rcases hz_mem with ⟨uSmall, huSmall⟩
  rw [Submodule.Quotient.eq]
  let u' : (K.sc n).X₁ :=
    (eqToHom (by simp) : K.X (n + 1) ⟶ K.X ((ComplexShape.down ℕ).prev n)) uSmall
  refine ⟨u', ?_⟩
  apply Subtype.ext
  have hcomp :
      ((eqToHom (by simp) : K.X (n + 1) ⟶ K.X ((ComplexShape.down ℕ).prev n)) ≫
        (K.sc n).f) = K.d (n + 1) n := by
    rw [chainComplex_sc_f_eq K n, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp]
  have hfK := congrArg (fun m ↦ m uSmall) hcomp
  rw [smallSingularChainComplex_d_succ] at hfK
  exact hfK.trans huSmall

private theorem smallChainInclusion_fMod_surjective (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    Function.Surjective
      (((smallSingularChainComplex R U V).sc n).moduleCatHomologyIso.inv ≫
        HomologicalComplex.homologyMap (smallChainInclusion R U V) n ≫
        ((concreteSingularChainComplex R X).sc n).moduleCatHomologyIso.hom) := by
  let K := smallSingularChainComplex R U V
  let L := concreteSingularChainComplex R X
  intro y
  refine Submodule.Quotient.induction_on _ y fun b ↦ ?_
  let bVal : ConcreteChain R X n := b.val
  obtain ⟨k, hk⟩ := exists_sdSingular_pow_small R hU hV hUV bVal
  obtain ⟨zSmall, hzSmall⟩ := (mem_range_smallChainIncl_iff R U V n _).2 hk
  have hz_ker : zSmall ∈ LinearMap.ker (K.sc n).g.hom := by
    rw [LinearMap.mem_ker]
    cases n with
    | zero =>
        have hshape : (K.sc 0).g = 0 := K.shape 0 _ (by simp)
        rw [hshape]; rfl
    | succ m =>
        have hb0 : concreteBoundary R X m bVal = 0 := by
          have hgL := congrArg (fun m' ↦ m' b.val) (chainComplex_sc_g_eq L m)
          rw [LinearMap.mem_ker.1 b.property] at hgL
          have hinv :
              (eqToHom (by simp) : L.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ L.X m)
              ((L.d (m + 1) m ≫ eqToHom (by simp)) b.val) = 0 := by
            rw [← hgL, map_zero]
          have hcomp :
              (L.d (m + 1) m ≫
                (eqToHom (by simp) : L.X m ⟶ L.X ((ComplexShape.down ℕ).next (m + 1))) ≫
                (eqToHom (by simp) : L.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ L.X m))
                  b.val = 0 := hinv
          have h1 : (L.d (m + 1) m) bVal = 0 := by simpa using hcomp
          rw [concreteSingularChainComplex_d_succ] at h1
          exact h1
        have hsm0 : smallBoundary R U V m zSmall = 0 := by
          apply smallChainIncl_injective R U V m
          have hcb := LinearMap.congr_fun (smallChainIncl_comp_smallBoundary R U V m) zSmall
          have hsd := LinearMap.congr_fun (concreteBoundary_comp_sdSingular_pow R X m k) bVal
          simp only [LinearMap.comp_apply] at hcb hsd
          rw [hcb, hzSmall, hsd, hb0, map_zero, map_zero]
        have hgK := congrArg (fun m' ↦ m' zSmall) (chainComplex_sc_g_eq K m)
        rw [smallSingularChainComplex_d_succ] at hgK
        change (K.sc (m + 1)).g zSmall = 0
        rw [hgK]
        change (eqToHom (by simp) : K.X m ⟶ _) (smallBoundary R U V m zSmall) = 0
        rw [hsm0, map_zero]
  refine ⟨Submodule.Quotient.mk ⟨zSmall, hz_ker⟩, ?_⟩
  rw [smallChainInclusion_fMod_compat, Submodule.Quotient.eq]
  cases n with
  | zero =>
      refine ⟨0, ?_⟩
      apply Subtype.ext
      simp only [map_zero, ZeroMemClass.coe_zero, AddSubgroupClass.coe_sub]
      have hsd : ((sdSingular R X 0) ^ k) bVal = bVal := by
        rw [sdSingular_zero, ← Module.End.one_eq_id, one_pow, one_apply_eq_self]
      change 0 = smallChainIncl R U V 0 zSmall - bVal
      rw [hzSmall, hsd, sub_self]
  | succ m =>
      have hb0 : concreteBoundary R X m bVal = 0 := by
        have hgL := congrArg (fun m' ↦ m' b.val) (chainComplex_sc_g_eq L m)
        rw [LinearMap.mem_ker.1 b.property] at hgL
        have hinv : (eqToHom (by simp) : L.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ L.X m)
            ((L.d (m + 1) m ≫ eqToHom (by simp)) b.val) = 0 := by
          rw [← hgL, map_zero]
        have hcomp :
            (L.d (m + 1) m ≫
              (eqToHom (by simp) : L.X m ⟶ L.X ((ComplexShape.down ℕ).next (m + 1))) ≫
              (eqToHom (by simp) : L.X ((ComplexShape.down ℕ).next (m + 1)) ⟶ L.X m))
                b.val = 0 := hinv
        have h1 : (L.d (m + 1) m) bVal = 0 := by simpa using hcomp
        rw [concreteSingularChainComplex_d_succ] at h1
        exact h1
      have hht := LinearMap.congr_fun (homotopySingularIter_identity R X m k) bVal
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at hht
      rw [hb0, map_zero, add_zero] at hht
      let w : ConcreteChain R X (m + 2) := -(homotopySingularIter R X (m + 1) k bVal)
      let w' : (L.sc (m + 1)).X₁ :=
        (eqToHom (congrArg L.X (by simp : m + 2 = (ComplexShape.down ℕ).prev (m + 1)))) w
      refine ⟨w', ?_⟩
      apply Subtype.ext
      have hcomp :
          (eqToHom (congrArg L.X (by simp : m + 2 = (ComplexShape.down ℕ).prev (m + 1))) ≫
            (L.sc (m + 1)).f) = L.d (m + 2) (m + 1) := by
        rw [chainComplex_sc_f_eq L (m + 1), ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp]
      have hfL := congrArg (fun m' ↦ m' w) hcomp
      rw [concreteSingularChainComplex_d_succ] at hfL
      change (L.sc (m + 1)).f w' = smallChainIncl R U V (m + 1) zSmall - bVal
      rw [show (L.sc (m + 1)).f w' = concreteBoundary R X (m + 1) w from hfL]
      change concreteBoundary R X (m + 1) (-(homotopySingularIter R X (m + 1) k bVal)) =
        smallChainIncl R U V (m + 1) zSmall - bVal
      rw [map_neg, hht, hzSmall, neg_sub]

/-- Small-chains theorem: for any open cover `U ∪ V = Set.univ` of `X`, the inclusion of
`{U, V}`-small singular chains induces an isomorphism on singular homology in every degree `n`. -/
theorem isIso_smallChainInclusion_homology (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) n) := by
  let K := smallSingularChainComplex R U V
  let L := concreteSingularChainComplex R X
  let ι : K ⟶ L := smallChainInclusion R U V
  have hbij : Function.Bijective (HomologicalComplex.homologyMap ι n).hom := by
    let eK := (K.sc n).moduleCatHomologyIso
    let eL := (L.sc n).moduleCatHomologyIso
    let fMod : (K.sc n).moduleCatLeftHomologyData.H ⟶ (L.sc n).moduleCatLeftHomologyData.H :=
      eK.inv ≫ HomologicalComplex.homologyMap ι n ≫ eL.hom
    have hfMod_bij : Function.Bijective fMod :=
      ⟨smallChainInclusion_fMod_injective R hU hV hUV n,
        smallChainInclusion_fMod_surjective R hU hV hUV n⟩
    have hEq : HomologicalComplex.homologyMap ι n = eK.hom ≫ fMod ≫ eL.inv := by
      dsimp only [fMod]; simp
    rw [hEq]
    have heK : Function.Bijective eK.hom.hom := eK.toLinearEquiv.bijective
    have heL : Function.Bijective eL.inv.hom := eL.symm.toLinearEquiv.bijective
    exact heL.comp (hfMod_bij.comp heK)
  let eqv := LinearEquiv.ofBijective (HomologicalComplex.homologyMap ι n).hom hbij
  refine ⟨⟨ModuleCat.ofHom eqv.symm.toLinearMap, ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext
    ext x
    exact eqv.symm_apply_apply x
  · apply ModuleCat.hom_ext
    ext x
    exact eqv.apply_symm_apply x

end BarycentricSubdivision

/-! ### Mayer–Vietoris long exact sequence -/

section MayerVietoris

/-- Naturality of the degree-`0` augmentation map `singularHomologyZeroAug`. -/
theorem singularHomologyZeroAug_naturality (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : SingularHomology R X 0) :
    singularHomologyZeroAug R Y (singularHomologyMap R f 0 x) = singularHomologyZeroAug R X x := by
  let SX := TopCat.toSSet.obj (TopCat.of X)
  let SY := TopCat.toSSet.obj (TopCat.of Y)
  let φ : SX ⟶ SY := TopCat.toSSet.map (TopCat.ofHom f)
  let M : ModuleCat.{u} R := ModuleCat.of R (ULift.{u} R)
  have hmor :
      HomologicalComplex.homologyMap (SSet.chainComplexMap φ M) 0 ≫ SY.homology₀ε M =
        SX.homology₀ε M := by
    have hshape : (SX.chainComplex M).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
      (SX.chainComplex M).shape 0 _ (by simp)
    have : IsIso ((SX.chainComplex M).iCycles 0) :=
      ShortComplex.isIso_iCycles ((SX.chainComplex M).sc 0) hshape
    rw [← cancel_epi ((SX.chainComplex M).homologyπ 0),
      ← cancel_epi (inv ((SX.chainComplex M).iCycles 0))]
    apply SSet.chainComplex_hom_ext
    intro s
    have hlift : SX.ιChainComplex s ≫ inv ((SX.chainComplex M).iCycles 0) =
        (SX.chainComplex M).liftCycles (SX.ιChainComplex s) 0 (by simp) (by simp) := by
      rw [← cancel_mono ((SX.chainComplex M).iCycles 0), Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, HomologicalComplex.liftCycles_i]
    calc SX.ιChainComplex s ≫ inv ((SX.chainComplex M).iCycles 0) ≫
            (SX.chainComplex M).homologyπ 0 ≫
            HomologicalComplex.homologyMap (SSet.chainComplexMap φ M) 0 ≫ SY.homology₀ε M
        = (SX.chainComplex M).liftCycles (SX.ιChainComplex s) 0 (by simp) (by simp) ≫
            ((SX.chainComplex M).homologyπ 0 ≫
              HomologicalComplex.homologyMap (SSet.chainComplexMap φ M) 0) ≫
            SY.homology₀ε M := by
          simp only [← Category.assoc, hlift]
      _ = (SX.chainComplex M).liftCycles (SX.ιChainComplex s) 0 (by simp) (by simp) ≫
            HomologicalComplex.cyclesMap (SSet.chainComplexMap φ M) 0 ≫
            (SY.chainComplex M).homologyπ 0 ≫ SY.homology₀ε M := by
          rw [HomologicalComplex.homologyπ_naturality]
          simp only [Category.assoc]
      _ = (SY.chainComplex M).liftCycles (SY.ιChainComplex (φ.app _ s)) 0 (by simp) (by simp) ≫
            (SY.chainComplex M).homologyπ 0 ≫ SY.homology₀ε M := by
          have hl : (SX.chainComplex M).liftCycles (SX.ιChainComplex s) 0 (by simp) (by simp) ≫
              HomologicalComplex.cyclesMap (SSet.chainComplexMap φ M) 0 =
              (SY.chainComplex M).liftCycles (SY.ιChainComplex (φ.app _ s)) 0
                (by simp) (by simp) := by
            rw [← cancel_mono ((SY.chainComplex M).iCycles 0), Category.assoc,
              HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
              HomologicalComplex.liftCycles_i, SSet.ι_chainComplexMap_f]
          rw [← Category.assoc, hl]
      _ = 𝟙 M := SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε SY M (φ.app _ s)
      _ = (SX.chainComplex M).liftCycles (SX.ιChainComplex s) 0 (by simp) (by simp) ≫
            (SX.chainComplex M).homologyπ 0 ≫ SX.homology₀ε M :=
          (SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε SX M s).symm
      _ = SX.ιChainComplex s ≫ inv ((SX.chainComplex M).iCycles 0) ≫
            (SX.chainComplex M).homologyπ 0 ≫ SX.homology₀ε M := by
          simp only [← Category.assoc, hlift]
  have hx := congrArg
    (fun m : SingularHomology R X 0 ⟶ M ↦ ULift.moduleEquiv (R := R) (m x)) hmor
  change ULift.moduleEquiv (R := R)
    ((HomologicalComplex.homologyMap (SSet.chainComplexMap φ M) 0 ≫
    SY.homology₀ε M) x) = ULift.moduleEquiv (R := R) (SX.homology₀ε M x)
  exact hx

/-- Naturality of `singularHomologyIsoConcrete` with respect to continuous maps. -/
theorem singularHomologyIsoConcrete_naturality (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R (ULift.{u} R))).map
        (TopCat.ofHom f) ≫ (singularHomologyIsoConcrete R Y n).hom =
      (singularHomologyIsoConcrete R X n).hom ≫
        HomologicalComplex.homologyMap (concreteSingularChainMap R f) n := by
  dsimp only [singularHomologyIsoConcrete, HomologicalComplex.homologyMapIso]
  change HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)) n ≫
      HomologicalComplex.homologyMap (singularChainComplexIsoConcrete R Y).hom n =
    HomologicalComplex.homologyMap (singularChainComplexIsoConcrete R X).hom n ≫
      HomologicalComplex.homologyMap (concreteSingularChainMap R f) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    singularChainComplexIsoConcrete_naturality]

/-- Product of two chain complexes of `R`-modules. -/
abbrev prodChainComplex {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (K.X n × L.X n)
  d i j := ModuleCat.ofHom ((K.d i j).hom.prodMap (L.d i j).hom)
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    apply Prod.ext
    · change (K.d i j).hom a = 0
      rw [K.shape i j h]; rfl
    · change (L.d i j).hom b = 0
      rw [L.shape i j h]; rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    apply Prod.ext
    · exact congrArg (fun m : K.X i ⟶ K.X k ↦ m a) (K.d_comp_d i j k)
    · exact congrArg (fun m : L.X i ⟶ L.X k ↦ m b) (L.d_comp_d i j k)

/-- First projection from `prodChainComplex K L` to `K`. -/
def prodChainFst {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainComplex K L ⟶ K where
  f n := ModuleCat.ofHom (LinearMap.fst R (K.X n) (L.X n))
  comm' _ _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩; rfl

/-- Second projection from `prodChainComplex K L` to `L`. -/
def prodChainSnd {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainComplex K L ⟶ L where
  f n := ModuleCat.ofHom (LinearMap.snd R (K.X n) (L.X n))
  comm' _ _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩; rfl

/-- First inclusion from `K` into `prodChainComplex K L`. -/
def prodChainInl {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    K ⟶ prodChainComplex K L where
  f n := ModuleCat.ofHom (LinearMap.inl R (K.X n) (L.X n))
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Prod.ext
    · rfl
    · simp

/-- Second inclusion from `L` into `prodChainComplex K L`. -/
def prodChainInr {R : Type} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    L ⟶ prodChainComplex K L where
  f n := ModuleCat.ofHom (LinearMap.inr R (K.X n) (L.X n))
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    apply Prod.ext
    · simp
    · rfl

private theorem prodChainInl_fst {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainInl K L ≫ prodChainFst K L = 𝟙 K := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl

private theorem prodChainInl_snd {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainInl K L ≫ prodChainSnd K L = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; rfl

private theorem prodChainInr_fst {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainInr K L ≫ prodChainFst K L = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro b; rfl

private theorem prodChainInr_snd {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainInr K L ≫ prodChainSnd K L = 𝟙 L := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro b; rfl

private theorem prodChain_total {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    prodChainFst K L ≫ prodChainInl K L + prodChainSnd K L ≫ prodChainInr K L =
      𝟙 (prodChainComplex K L) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a, b⟩
  apply Prod.ext
  · simp [prodChainFst, prodChainInl, prodChainSnd, prodChainInr]
  · simp [prodChainFst, prodChainInl, prodChainSnd, prodChainInr]

/-- Linear equivalence between the homology of `prodChainComplex K L` and the product of
homologies `K.homology n × L.homology n`. -/
def prodChainComplexHomologyEquiv {R : Type} [CommRing R]
    (K L : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (prodChainComplex K L).homology n ≃ₗ[R] K.homology n × L.homology n where
  toFun x := (HomologicalComplex.homologyMap (prodChainFst K L) n x,
    HomologicalComplex.homologyMap (prodChainSnd K L) n x)
  map_add' x y := by simp
  map_smul' r x := by simp
  invFun p := HomologicalComplex.homologyMap (prodChainInl K L) n p.1 +
    HomologicalComplex.homologyMap (prodChainInr K L) n p.2
  left_inv x := by
    have h := congrArg (fun m : (prodChainComplex K L).homology n ⟶ _ ↦ m x)
      (by rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
          ← HomologicalComplex.homologyMap_add, prodChain_total,
          HomologicalComplex.homologyMap_id] :
        HomologicalComplex.homologyMap (prodChainFst K L) n ≫
            HomologicalComplex.homologyMap (prodChainInl K L) n +
          HomologicalComplex.homologyMap (prodChainSnd K L) n ≫
            HomologicalComplex.homologyMap (prodChainInr K L) n = 𝟙 _)
    simpa using h
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext
    · have h1 := congrArg (fun m : K.homology n ⟶ _ ↦ m a)
        (by rw [← HomologicalComplex.homologyMap_comp, prodChainInl_fst,
            HomologicalComplex.homologyMap_id] :
          HomologicalComplex.homologyMap (prodChainInl K L) n ≫
            HomologicalComplex.homologyMap (prodChainFst K L) n = 𝟙 _)
      have h2 := congrArg (fun m : L.homology n ⟶ _ ↦ m b)
        (by rw [← HomologicalComplex.homologyMap_comp, prodChainInr_fst,
            HomologicalComplex.homologyMap_zero] :
          HomologicalComplex.homologyMap (prodChainInr K L) n ≫
            HomologicalComplex.homologyMap (prodChainFst K L) n = 0)
      simp only [map_add]
      change (HomologicalComplex.homologyMap (prodChainInl K L) n ≫
          HomologicalComplex.homologyMap (prodChainFst K L) n) a +
        (HomologicalComplex.homologyMap (prodChainInr K L) n ≫
          HomologicalComplex.homologyMap (prodChainFst K L) n) b = a
      simpa using congrArg₂ (· + ·) h1 h2
    · have h1 := congrArg (fun m : K.homology n ⟶ _ ↦ m a)
        (by rw [← HomologicalComplex.homologyMap_comp, prodChainInl_snd,
            HomologicalComplex.homologyMap_zero] :
          HomologicalComplex.homologyMap (prodChainInl K L) n ≫
            HomologicalComplex.homologyMap (prodChainSnd K L) n = 0)
      have h2 := congrArg (fun m : L.homology n ⟶ _ ↦ m b)
        (by rw [← HomologicalComplex.homologyMap_comp, prodChainInr_snd,
            HomologicalComplex.homologyMap_id] :
          HomologicalComplex.homologyMap (prodChainInr K L) n ≫
            HomologicalComplex.homologyMap (prodChainSnd K L) n = 𝟙 _)
      simp only [map_add]
      change (HomologicalComplex.homologyMap (prodChainInl K L) n ≫
          HomologicalComplex.homologyMap (prodChainSnd K L) n) a +
        (HomologicalComplex.homologyMap (prodChainInr K L) n ≫
          HomologicalComplex.homologyMap (prodChainSnd K L) n) b = b
      simpa using congrArg₂ (· + ·) h1 h2

/-- Inclusion `U ∩ V → U` as a continuous map. -/
def mvInclUVToU {X : Type u} [TopologicalSpace X] (U V : Set X) :
    C((U ∩ V : Set X), (U : Set X)) :=
  ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩

/-- Inclusion `U ∩ V → V` as a continuous map. -/
def mvInclUVToV {X : Type u} [TopologicalSpace X] (U V : Set X) :
    C((U ∩ V : Set X), (V : Set X)) :=
  ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩

/-- Inclusion `U → X` as a continuous map. -/
def mvInclUToX {X : Type u} [TopologicalSpace X] (U : Set X) : C((U : Set X), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Inclusion `V → X` as a continuous map. -/
def mvInclVToX {X : Type u} [TopologicalSpace X] (V : Set X) : C((V : Set X), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private theorem concreteMapChain_injective (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (concreteMapChain R f n) := by
  have hcomp : Function.Injective (fun s : C(StdSimplex ℝ (Fin (n + 1)), X) ↦ f.comp s) := by
    intro s₁ s₂ h
    ext t
    exact hf (congrArg (fun g : C(_, Y) ↦ g t) h)
  intro a b hab
  ext s
  have h1 := congrArg (fun c : ConcreteChain R Y n ↦ c (f.comp s)) hab
  change Finsupp.mapDomain (fun t ↦ f.comp t) a (f.comp s) =
    Finsupp.mapDomain (fun t ↦ f.comp t) b (f.comp s) at h1
  rwa [Finsupp.mapDomain_apply_of_injective hcomp,
    Finsupp.mapDomain_apply_of_injective hcomp] at h1

/-- Inclusion of singular chains on `U` into `{U, V}`-small chains on `X`. -/
def smallMapFromU (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : ConcreteChain R (U : Set X) n →ₗ[R] SmallChain R U V n :=
  Finsupp.lmapDomain R R fun s ↦
    ⟨(mvInclUToX U).comp s, Or.inl (by rintro _ ⟨t, rfl⟩; exact (s t).property)⟩

/-- Inclusion of singular chains on `V` into `{U, V}`-small chains on `X`. -/
def smallMapFromV (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : ConcreteChain R (V : Set X) n →ₗ[R] SmallChain R U V n :=
  Finsupp.lmapDomain R R fun s ↦
    ⟨(mvInclVToX V).comp s, Or.inr (by rintro _ ⟨t, rfl⟩; exact (s t).property)⟩

private theorem smallChainIncl_comp_smallMapFromU (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (smallChainIncl R U V n).comp (smallMapFromU R U V n) =
      concreteMapChain R (mvInclUToX U) n := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext
  intro r
  simp [smallChainIncl, smallMapFromU, concreteMapChain]

private theorem smallChainIncl_comp_smallMapFromV (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (smallChainIncl R U V n).comp (smallMapFromV R U V n) =
      concreteMapChain R (mvInclVToX V) n := by
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext
  intro r
  simp [smallChainIncl, smallMapFromV, concreteMapChain]

private theorem smallMapFromU_injective (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Function.Injective (smallMapFromU R U V n) := by
  intro a b hab
  apply concreteMapChain_injective R (f := mvInclUToX U) Subtype.val_injective n
  rw [← smallChainIncl_comp_smallMapFromU R U V n]
  simp only [LinearMap.comp_apply, hab]

private theorem smallMapFromV_injective (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Function.Injective (smallMapFromV R U V n) := by
  intro a b hab
  apply concreteMapChain_injective R (f := mvInclVToX V) Subtype.val_injective n
  rw [← smallChainIncl_comp_smallMapFromV R U V n]
  simp only [LinearMap.comp_apply, hab]

/-- Chain map from concrete singular chains on `U` into `{U, V}`-small chains on `X`. -/
def smallMapFromUChainMap (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) :
    concreteSingularChainComplex R (U : Set X) ⟶ smallSingularChainComplex R U V where
  f n := ModuleCat.ofHom (smallMapFromU R U V n)
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply smallChainIncl_injective R U V j
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    change ((smallChainIncl R U V j).comp (smallBoundary R U V j)) (smallMapFromU R U V (j + 1) a) =
      ((smallChainIncl R U V j).comp (smallMapFromU R U V j)) (concreteBoundary R (U : Set X) j a)
    rw [smallChainIncl_comp_smallBoundary, smallChainIncl_comp_smallMapFromU,
      LinearMap.comp_apply,
      show smallChainIncl R U V (j + 1) (smallMapFromU R U V (j + 1) a) =
        concreteMapChain R (mvInclUToX U) (j + 1) a from
        LinearMap.congr_fun (smallChainIncl_comp_smallMapFromU R U V (j + 1)) a]
    exact LinearMap.congr_fun (concreteBoundary_comp_mapChain R (mvInclUToX U) j) a

/-- Chain map from concrete singular chains on `V` into `{U, V}`-small chains on `X`. -/
def smallMapFromVChainMap (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) :
    concreteSingularChainComplex R (V : Set X) ⟶ smallSingularChainComplex R U V where
  f n := ModuleCat.ofHom (smallMapFromV R U V n)
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply smallChainIncl_injective R U V j
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    change ((smallChainIncl R U V j).comp (smallBoundary R U V j)) (smallMapFromV R U V (j + 1) a) =
      ((smallChainIncl R U V j).comp (smallMapFromV R U V j)) (concreteBoundary R (V : Set X) j a)
    rw [smallChainIncl_comp_smallBoundary, smallChainIncl_comp_smallMapFromV,
      LinearMap.comp_apply,
      show smallChainIncl R U V (j + 1) (smallMapFromV R U V (j + 1) a) =
        concreteMapChain R (mvInclVToX V) (j + 1) a from
        LinearMap.congr_fun (smallChainIncl_comp_smallMapFromV R U V (j + 1)) a]
    exact LinearMap.congr_fun (concreteBoundary_comp_mapChain R (mvInclVToX V) j) a

private theorem smallMapFromUChainMap_comp_incl (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) :
    smallMapFromUChainMap R U V ≫ smallChainInclusion R U V =
      concreteSingularChainMap R (mvInclUToX U) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext
  exact smallChainIncl_comp_smallMapFromU R U V n

private theorem smallMapFromVChainMap_comp_incl (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] (U V : Set X) :
    smallMapFromVChainMap R U V ≫ smallChainInclusion R U V =
      concreteSingularChainMap R (mvInclVToX V) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply ModuleCat.hom_ext
  exact smallChainIncl_comp_smallMapFromV R U V n

/-- The Mayer–Vietoris short exact complex of chain complexes
`0 ⟶ C_*(U ∩ V) ⟶ C_*(U) × C_*(V) ⟶ C_*^{U,V}(X) ⟶ 0`. -/
abbrev mayerVietorisShortComplex (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) where
  X₁ := concreteSingularChainComplex R (U ∩ V : Set X)
  X₂ := prodChainComplex (concreteSingularChainComplex R (U : Set X))
    (concreteSingularChainComplex R (V : Set X))
  X₃ := smallSingularChainComplex R U V
  f := concreteSingularChainMap R (mvInclUVToU U V) ≫ prodChainInl _ _ -
    concreteSingularChainMap R (mvInclUVToV U V) ≫ prodChainInr _ _
  g := prodChainFst _ _ ≫ smallMapFromUChainMap R U V +
    prodChainSnd _ _ ≫ smallMapFromVChainMap R U V
  zero := by
    rw [Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_add,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (prodChainInl _ _), ← Category.assoc (prodChainInl _ _),
      ← Category.assoc (prodChainInr _ _), ← Category.assoc (prodChainInr _ _),
      prodChainInl_fst, prodChainInl_snd, prodChainInr_fst, prodChainInr_snd,
      Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero,
      Limits.zero_comp, Limits.comp_zero, zero_add, Category.id_comp]
    rw [sub_eq_zero]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply smallChainIncl_injective R U V n
    have hcomp1 : (mvInclUToX U).comp (mvInclUVToU U V) =
        (mvInclVToX V).comp (mvInclUVToV U V) := rfl
    change smallChainIncl R U V n
        (smallMapFromU R U V n (concreteMapChain R (mvInclUVToU U V) n c)) =
      smallChainIncl R U V n
        (smallMapFromV R U V n (concreteMapChain R (mvInclUVToV U V) n c))
    rw [show smallChainIncl R U V n (smallMapFromU R U V n _) =
        concreteMapChain R (mvInclUToX U) n (concreteMapChain R (mvInclUVToU U V) n c) from
        LinearMap.congr_fun (smallChainIncl_comp_smallMapFromU R U V n) _,
      show smallChainIncl R U V n (smallMapFromV R U V n _) =
        concreteMapChain R (mvInclVToX V) n (concreteMapChain R (mvInclUVToV U V) n c) from
        LinearMap.congr_fun (smallChainIncl_comp_smallMapFromV R U V n) _,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← concreteMapChain_comp, ← concreteMapChain_comp, hcomp1]

/-- The Mayer–Vietoris short complex of chain complexes is short exact. -/
theorem mayerVietorisShortExact (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) : (mayerVietorisShortComplex R U V).ShortExact := by
  classical
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  apply ModuleCat.shortComplex_shortExact
  · -- Exactness at `C_n(U) × C_n(V)`.
    intro ⟨a, b⟩
    constructor
    · intro hgab
      have hab_eq : smallMapFromU R U V n a = -smallMapFromV R U V n b :=
        eq_neg_of_add_eq_zero_left hgab
      have hinc_eq : concreteMapChain R (mvInclUToX U) n a =
          -concreteMapChain R (mvInclVToX V) n b := by
        have h := congrArg (smallChainIncl R U V n) hab_eq
        rw [map_neg,
          show smallChainIncl R U V n (smallMapFromU R U V n a) =
            concreteMapChain R (mvInclUToX U) n a from
            LinearMap.congr_fun (smallChainIncl_comp_smallMapFromU R U V n) a,
          show smallChainIncl R U V n (smallMapFromV R U V n b) =
            concreteMapChain R (mvInclVToX V) n b from
            LinearMap.congr_fun (smallChainIncl_comp_smallMapFromV R U V n) b] at h
        exact h
      have hinjU : Function.Injective
          (fun s : C(StdSimplex ℝ (Fin (n + 1)), (U : Set X)) ↦ (mvInclUToX U).comp s) := by
        intro s₁ s₂ h
        ext t
        exact congrArg (fun g : C(_, X) ↦ g t) h
      have hsuppV : ∀ s ∈ a.support, ∀ t, (s t).val ∈ V := by
        intro s hs
        have hne : concreteMapChain R (mvInclUToX U) n a ((mvInclUToX U).comp s) ≠ 0 := by
          change Finsupp.mapDomain (fun u ↦ (mvInclUToX U).comp u) a ((mvInclUToX U).comp s) ≠ 0
          rw [Finsupp.mapDomain_apply_of_injective hinjU]
          exact Finsupp.mem_support_iff.mp hs
        rw [hinc_eq] at hne
        have hne' : concreteMapChain R (mvInclVToX V) n b ((mvInclUToX U).comp s) ≠ 0 := by
          simpa using hne
        have hmem : (mvInclUToX U).comp s ∈ (concreteMapChain R (mvInclVToX V) n b).support :=
          Finsupp.mem_support_iff.mpr hne'
        obtain ⟨sV, _, hsV⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
        intro t
        have ht : (sV t).val = (s t).val := congrArg (fun g : C(_, X) ↦ g t) hsV
        exact ht ▸ (sV t).property
      have hinjUV : Function.Injective
          (fun s : C(StdSimplex ℝ (Fin (n + 1)), (U ∩ V : Set X)) ↦
            (mvInclUVToU U V).comp s) := by
        intro s₁ s₂ h
        ext t
        exact congrArg (fun g : C(_, (U : Set X)) ↦ (g t).val) h
      let c : ConcreteChain R (U ∩ V : Set X) n :=
        Finsupp.comapDomain (fun s ↦ (mvInclUVToU U V).comp s) a hinjUV.injOn
      refine ⟨c, ?_⟩
      have hca : concreteMapChain R (mvInclUVToU U V) n c = a := by
        ext s
        by_cases hs : s ∈ a.support
        · let sUV : C(StdSimplex ℝ (Fin (n + 1)), (U ∩ V : Set X)) :=
            ⟨fun t ↦ ⟨(s t).val, (s t).property, hsuppV s hs t⟩,
              Continuous.subtype_mk (continuous_subtype_val.comp s.continuous) _⟩
          have hs_eq : s = (mvInclUVToU U V).comp sUV := by ext t; rfl
          rw [hs_eq]
          change Finsupp.mapDomain (fun u ↦ (mvInclUVToU U V).comp u) c
              ((mvInclUVToU U V).comp sUV) = a ((mvInclUVToU U V).comp sUV)
          rw [Finsupp.mapDomain_apply_of_injective hinjUV]
          exact Finsupp.comapDomain_apply _ _ _ _
        · have ha0 : a s = 0 := Finsupp.notMem_support_iff.mp hs
          rw [ha0]
          by_contra hne
          have hmem : s ∈ (concreteMapChain R (mvInclUVToU U V) n c).support :=
            Finsupp.mem_support_iff.mpr hne
          obtain ⟨sUV, hsUV, hEq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
          have hc0 : c sUV = 0 := by
            change Finsupp.comapDomain (fun u ↦ (mvInclUVToU U V).comp u) a hinjUV.injOn sUV = 0
            rw [Finsupp.comapDomain_apply, hEq, ha0]
          exact Finsupp.mem_support_iff.mp hsUV hc0
      have hcb : -concreteMapChain R (mvInclUVToV U V) n c = b := by
        apply smallMapFromV_injective R U V n
        have hzero : smallMapFromU R U V n (concreteMapChain R (mvInclUVToU U V) n c) +
            smallMapFromV R U V n (-concreteMapChain R (mvInclUVToV U V) n c) = 0 := by
          have hz := congrArg (fun m : (mayerVietorisShortComplex R U V).X₁.X n ⟶ _ ↦ m c)
            (congrArg (fun h ↦ h.f n) (mayerVietorisShortComplex R U V).zero)
          simpa [prodChainInl, prodChainInr, prodChainFst, prodChainSnd,
            smallMapFromUChainMap, smallMapFromVChainMap] using hz
        rw [hca] at hzero
        exact add_left_cancel (hzero.trans hgab.symm)
      apply Prod.ext
      · simpa [prodChainInl, prodChainInr] using hca
      · simpa [prodChainInl, prodChainInr] using hcb
    · rintro ⟨c, hc⟩
      rw [← hc]
      exact congrArg (fun m : (mayerVietorisShortComplex R U V).X₁.X n ⟶ _ ↦ m c)
        (congrArg (fun h ↦ h.f n) (mayerVietorisShortComplex R U V).zero)
  · -- Injectivity of `f_n`.
    intro c₁ c₂ h
    have h1 : concreteMapChain R (mvInclUVToU U V) n c₁ =
        concreteMapChain R (mvInclUVToU U V) n c₂ := by
      have hf := congrArg Prod.fst h
      simpa [prodChainInl, prodChainInr] using hf
    exact concreteMapChain_injective R (f := mvInclUVToU U V)
      (Set.inclusion_injective Set.inter_subset_left) n h1
  · -- Surjectivity of `g_n`.
    intro z
    refine Finsupp.induction_linear z ⟨(0, 0), by simp [prodChainFst, prodChainSnd]⟩
      (fun z₁ z₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦
        ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩) ?_
    intro ⟨s, hs⟩ r
    rcases hs with hsU | hsV
    · let sU : C(StdSimplex ℝ (Fin (n + 1)), (U : Set X)) :=
        ⟨fun t ↦ ⟨s t, hsU (Set.mem_range_self t)⟩, Continuous.subtype_mk s.continuous _⟩
      refine ⟨(Finsupp.single sU r, 0), ?_⟩
      change smallMapFromU R U V n (Finsupp.single sU r) + smallMapFromV R U V n 0 =
        Finsupp.single ⟨s, Or.inl hsU⟩ r
      simp only [map_zero, add_zero, smallMapFromU, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      rfl
    · let sV : C(StdSimplex ℝ (Fin (n + 1)), (V : Set X)) :=
        ⟨fun t ↦ ⟨s t, hsV (Set.mem_range_self t)⟩, Continuous.subtype_mk s.continuous _⟩
      refine ⟨(0, Finsupp.single sV r), ?_⟩
      change smallMapFromU R U V n 0 + smallMapFromV R U V n (Finsupp.single sV r) =
        Finsupp.single ⟨s, Or.inr hsV⟩ r
      simp only [map_zero, zero_add, smallMapFromV, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      rfl

/-- First map in the Mayer–Vietoris sequence:
`H_n(U ∩ V; R) →ₗ[R] H_n(U; R) × H_n(V; R)`, sending `x ↦ (i₁_* x, -i₂_* x)`. -/
def mayerVietorisIn (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    SingularHomology R (U ∩ V : Set X) n →ₗ[R]
      SingularHomology R (U : Set X) n × SingularHomology R (V : Set X) n :=
  (singularHomologyMap R (mvInclUVToU U V) n).hom.prod
    (-(singularHomologyMap R (mvInclUVToV U V) n).hom)

/-- Evaluation formula for `mayerVietorisIn`. -/
@[simp]
theorem mayerVietorisIn_apply (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (x : SingularHomology R (U ∩ V : Set X) n) :
    mayerVietorisIn R U V n x =
      (singularHomologyMap R (mvInclUVToU U V) n x,
        -singularHomologyMap R (mvInclUVToV U V) n x) :=
  rfl

/-- Second map in the Mayer–Vietoris sequence:
`H_n(U; R) × H_n(V; R) →ₗ[R] H_n(X; R)`, sending `(a, b) ↦ j₁_* a + j₂_* b`. -/
def mayerVietorisOut (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    SingularHomology R (U : Set X) n × SingularHomology R (V : Set X) n →ₗ[R]
      SingularHomology R X n :=
  (singularHomologyMap R (mvInclUToX U) n).hom.coprod
    (singularHomologyMap R (mvInclVToX V) n).hom

/-- Evaluation formula for `mayerVietorisOut`. -/
@[simp]
theorem mayerVietorisOut_apply (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (a : SingularHomology R (U : Set X) n)
    (b : SingularHomology R (V : Set X) n) :
    mayerVietorisOut R U V n (a, b) =
      singularHomologyMap R (mvInclUToX U) n a + singularHomologyMap R (mvInclVToX V) n b :=
  rfl

private def mvEquivX₁ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    SingularHomology R (U ∩ V : Set X) n ≃ₗ[R]
      (mayerVietorisShortComplex R U V).X₁.homology n :=
  (singularHomologyIsoConcrete R (U ∩ V : Set X) n).toLinearEquiv

private def mvEquivX₂ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (SingularHomology R (U : Set X) n × SingularHomology R (V : Set X) n) ≃ₗ[R]
      (mayerVietorisShortComplex R U V).X₂.homology n :=
  ((singularHomologyIsoConcrete R (U : Set X) n).toLinearEquiv.prodCongr
    (singularHomologyIsoConcrete R (V : Set X) n).toLinearEquiv).trans
    (prodChainComplexHomologyEquiv _ _ n).symm

private def mvEquivX₃ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    SingularHomology R X n ≃ₗ[R] (mayerVietorisShortComplex R U V).X₃.homology n :=
  haveI : IsIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) n) :=
    isIso_smallChainInclusion_homology R hU hV hUV n
  (singularHomologyIsoConcrete R X n).toLinearEquiv.trans
    (asIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) n)).symm.toLinearEquiv

/-- Connecting homomorphism `δ : H_{n+1}(X; R) →ₗ[R] H_n(U ∩ V; R)` in the Mayer–Vietoris
long exact sequence for an open cover `U ∪ V = Set.univ`. -/
def mayerVietorisBoundary (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    SingularHomology R X (n + 1) →ₗ[R] SingularHomology R (U ∩ V : Set X) n :=
  haveI : IsIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) (n + 1)) :=
    isIso_smallChainInclusion_homology R hU hV hUV (n + 1)
  ((singularHomologyIsoConcrete R (U ∩ V : Set X) n).symm.toLinearEquiv.toLinearMap.comp
    ((mayerVietorisShortExact R U V).δ (n + 1) n (by simp)).hom).comp
    (((singularHomologyIsoConcrete R X (n + 1)).toLinearEquiv.trans
      (asIso (HomologicalComplex.homologyMap (smallChainInclusion R U V)
        (n + 1))).symm.toLinearEquiv).toLinearMap)

private theorem mvEquiv_comm_f (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (x : SingularHomology R (U ∩ V : Set X) n) :
    mvEquivX₂ R U V n (mayerVietorisIn R U V n x) =
      HomologicalComplex.homologyMap (mayerVietorisShortComplex R U V).f n
        (mvEquivX₁ R U V n x) := by
  have h1 : (singularHomologyIsoConcrete R (U : Set X) n).hom
      (singularHomologyMap R (mvInclUVToU U V) n x) =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToU U V)) n
        ((singularHomologyIsoConcrete R (U ∩ V : Set X) n).hom x) :=
    congrArg (fun m ↦ m x) (singularHomologyIsoConcrete_naturality R (mvInclUVToU U V) n)
  have h2 : (singularHomologyIsoConcrete R (V : Set X) n).hom
      (singularHomologyMap R (mvInclUVToV U V) n x) =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToV U V)) n
        ((singularHomologyIsoConcrete R (U ∩ V : Set X) n).hom x) :=
    congrArg (fun m ↦ m x) (singularHomologyIsoConcrete_naturality R (mvInclUVToV U V) n)
  dsimp only [mvEquivX₂, mvEquivX₁, mayerVietorisShortComplex]
  rw [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  simp only [mayerVietorisIn_apply, Iso.toLinearEquiv_apply, map_neg, h1, h2]
  change HomologicalComplex.homologyMap (prodChainInl _ _) n
      (HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToU U V)) n _) +
    HomologicalComplex.homologyMap (prodChainInr _ _) n
      (-HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToV U V)) n _) = _
  rw [map_neg, ← sub_eq_add_neg]
  have hmap :
      HomologicalComplex.homologyMap
        (concreteSingularChainMap R (mvInclUVToU U V) ≫ prodChainInl _ _ -
          concreteSingularChainMap R (mvInclUVToV U V) ≫ prodChainInr _ _) n =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToU U V)) n ≫
        HomologicalComplex.homologyMap (prodChainInl _ _) n -
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUVToV U V)) n ≫
        HomologicalComplex.homologyMap (prodChainInr _ _) n := by
    rw [sub_eq_add_neg, HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_neg,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, ← sub_eq_add_neg]
  rw [hmap]
  rfl

private theorem mvEquiv_comm_g (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (p : SingularHomology R (U : Set X) n × SingularHomology R (V : Set X) n) :
    mvEquivX₃ R hU hV hUV n (mayerVietorisOut R U V n p) =
      HomologicalComplex.homologyMap (mayerVietorisShortComplex R U V).g n
        (mvEquivX₂ R U V n p) := by
  have : IsIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) n) :=
    isIso_smallChainInclusion_homology R hU hV hUV n
  apply (asIso
    (HomologicalComplex.homologyMap (smallChainInclusion R U V) n)).toLinearEquiv.injective
  rcases p with ⟨a, b⟩
  have h1 : (singularHomologyIsoConcrete R X n).hom
      (singularHomologyMap R (mvInclUToX U) n a) =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUToX U)) n
        ((singularHomologyIsoConcrete R (U : Set X) n).hom a) :=
    congrArg (fun m ↦ m a) (singularHomologyIsoConcrete_naturality R (mvInclUToX U) n)
  have h2 : (singularHomologyIsoConcrete R X n).hom
      (singularHomologyMap R (mvInclVToX V) n b) =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclVToX V)) n
        ((singularHomologyIsoConcrete R (V : Set X) n).hom b) :=
    congrArg (fun m ↦ m b) (singularHomologyIsoConcrete_naturality R (mvInclVToX V) n)
  have hLHS :
      (asIso (HomologicalComplex.homologyMap (smallChainInclusion R U V) n)).toLinearEquiv
        (mvEquivX₃ R hU hV hUV n (mayerVietorisOut R U V n (a, b))) =
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUToX U)) n
        ((singularHomologyIsoConcrete R (U : Set X) n).hom a) +
      HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclVToX V)) n
        ((singularHomologyIsoConcrete R (V : Set X) n).hom b) := by
    dsimp only [mvEquivX₃]
    rw [LinearEquiv.trans_apply]
    simp only [Iso.toLinearEquiv_apply, Iso.symm_hom, Iso.inv_hom_id_apply,
      mayerVietorisOut_apply, map_add, h1, h2]
  rw [hLHS]
  have hcomp :
      HomologicalComplex.homologyMap (mayerVietorisShortComplex R U V).g n ≫
        HomologicalComplex.homologyMap (smallChainInclusion R U V) n =
      HomologicalComplex.homologyMap (prodChainFst _ _) n ≫
        HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUToX U)) n +
      HomologicalComplex.homologyMap (prodChainSnd _ _) n ≫
        HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclVToX V)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_add]
    congr 1
    dsimp only [mayerVietorisShortComplex]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc,
      smallMapFromUChainMap_comp_incl, smallMapFromVChainMap_comp_incl]
  have hRHS := congrArg (fun m ↦ m (mvEquivX₂ R U V n (a, b))) hcomp
  have hp : prodChainComplexHomologyEquiv _ _ n (mvEquivX₂ R U V n (a, b)) =
      ((singularHomologyIsoConcrete R (U : Set X) n).hom a,
        (singularHomologyIsoConcrete R (V : Set X) n).hom b) := by
    dsimp only [mvEquivX₂]
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hfst : HomologicalComplex.homologyMap (prodChainFst _ _) n (mvEquivX₂ R U V n (a, b)) =
      (singularHomologyIsoConcrete R (U : Set X) n).hom a := congrArg Prod.fst hp
  have hsnd : HomologicalComplex.homologyMap (prodChainSnd _ _) n (mvEquivX₂ R U V n (a, b)) =
      (singularHomologyIsoConcrete R (V : Set X) n).hom b := congrArg Prod.snd hp
  change _ = (HomologicalComplex.homologyMap (mayerVietorisShortComplex R U V).g n ≫
    HomologicalComplex.homologyMap (smallChainInclusion R U V) n) (mvEquivX₂ R U V n (a, b))
  rw [hRHS]
  change _ = HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclUToX U)) n
      (HomologicalComplex.homologyMap (prodChainFst _ _) n (mvEquivX₂ R U V n (a, b))) +
    HomologicalComplex.homologyMap (concreteSingularChainMap R (mvInclVToX V)) n
      (HomologicalComplex.homologyMap (prodChainSnd _ _) n (mvEquivX₂ R U V n (a, b)))
  rw [hfst, hsnd]

private theorem mvEquiv_comm_δ (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    (x : SingularHomology R X (n + 1)) :
    mvEquivX₁ R U V n (mayerVietorisBoundary R hU hV hUV n x) =
      ((mayerVietorisShortExact R U V).δ (n + 1) n (by simp))
        (mvEquivX₃ R hU hV hUV (n + 1) x) := by
  dsimp only [mayerVietorisBoundary, mvEquivX₁, mvEquivX₃]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Iso.toLinearEquiv_apply,
    Iso.symm_hom, Iso.inv_hom_id_apply]

private theorem function_exact_of_shortComplex_exact {R : Type} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.Exact)
    (eA : A ≃ₗ[R] S.X₁) (eB : B ≃ₗ[R] S.X₂) (eC : C ≃ₗ[R] S.X₃)
    (hf : ∀ a, eB (f a) = S.f (eA a))
    (hg : ∀ b, eC (g b) = S.g (eB b)) :
    Function.Exact f g := by
  have hex : Function.Exact S.f S.g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
  intro b
  constructor
  · intro hgb
    have h1 : S.g (eB b) = 0 := by rw [← hg b, hgb, map_zero]
    obtain ⟨a', ha'⟩ := (hex (eB b)).mp h1
    refine ⟨eA.symm a', ?_⟩
    apply eB.injective
    rw [hf, LinearEquiv.apply_symm_apply, ha']
  · rintro ⟨a, rfl⟩
    apply eC.injective
    rw [hg, hf, map_zero]
    exact (hex (S.f (eA a))).mpr ⟨eA a, rfl⟩

/-- Exactness of the Mayer–Vietoris sequence at `H_n(U; R) × H_n(V; R)`:
`H_n(U ∩ V; R) → H_n(U; R) × H_n(V; R) → H_n(X; R)`. -/
theorem mayerVietoris_exact_mid (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Function.Exact (mayerVietorisIn R U V n) (mayerVietorisOut R U V n) :=
  function_exact_of_shortComplex_exact
    ((mayerVietorisShortExact R U V).homology_exact₂ n)
    (mvEquivX₁ R U V n) (mvEquivX₂ R U V n) (mvEquivX₃ R hU hV hUV n)
    (mvEquiv_comm_f R U V n) (mvEquiv_comm_g R hU hV hUV n)

/-- Exactness of the Mayer–Vietoris sequence at `H_{n+1}(X; R)`:
`H_{n+1}(U; R) × H_{n+1}(V; R) → H_{n+1}(X; R) → H_n(U ∩ V; R)`. -/
theorem mayerVietoris_exact_right (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Function.Exact (mayerVietorisOut R U V (n + 1)) (mayerVietorisBoundary R hU hV hUV n) :=
  function_exact_of_shortComplex_exact
    ((mayerVietorisShortExact R U V).homology_exact₃ (n + 1) n (by simp))
    (mvEquivX₂ R U V (n + 1)) (mvEquivX₃ R hU hV hUV (n + 1)) (mvEquivX₁ R U V n)
    (mvEquiv_comm_g R hU hV hUV (n + 1)) (mvEquiv_comm_δ R hU hV hUV n)

/-- Exactness of the Mayer–Vietoris sequence at `H_n(U ∩ V; R)`:
`H_{n+1}(X; R) → H_n(U ∩ V; R) → H_n(U; R) × H_n(V; R)`. -/
theorem mayerVietoris_exact_left (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Function.Exact (mayerVietorisBoundary R hU hV hUV n) (mayerVietorisIn R U V n) :=
  function_exact_of_shortComplex_exact
    ((mayerVietorisShortExact R U V).homology_exact₁ (n + 1) n (by simp))
    (mvEquivX₃ R hU hV hUV (n + 1)) (mvEquivX₁ R U V n) (mvEquivX₂ R U V n)
    (mvEquiv_comm_δ R hU hV hUV n) (mvEquiv_comm_f R U V n)

/-- In degree `0`, `H_0(U; R) × H_0(V; R) → H_0(X; R)` is surjective for any open cover
`U ∪ V = Set.univ`. -/
theorem mayerVietoris_surjective_zero (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    Function.Surjective (mayerVietorisOut R U V 0) := by
  let S := mayerVietorisShortComplex R U V
  have hS := mayerVietorisShortExact R U V
  have : Epi S.g := hS.epi_g
  have : Epi (S.g.f 0) :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS 0 |>.epi_g
  have : Epi (HomologicalComplex.opcyclesMap S.g 0) := by
    have hcomp : S.X₂.pOpcycles 0 ≫ HomologicalComplex.opcyclesMap S.g 0 =
        S.g.f 0 ≫ S.X₃.pOpcycles 0 := by simp
    have : Epi (S.X₂.pOpcycles 0 ≫ HomologicalComplex.opcyclesMap S.g 0) := by
      rw [hcomp]; infer_instance
    exact epi_of_epi (S.X₂.pOpcycles 0) (HomologicalComplex.opcyclesMap S.g 0)
  have : IsIso (S.X₂.homologyι 0) :=
    ShortComplex.isIso_homologyι (S.X₂.sc 0) (S.X₂.shape 0 _ (by simp))
  have : IsIso (S.X₃.homologyι 0) :=
    ShortComplex.isIso_homologyι (S.X₃.sc 0) (S.X₃.shape 0 _ (by simp))
  have : Epi (HomologicalComplex.homologyMap S.g 0) := by
    have hcomp : HomologicalComplex.homologyMap S.g 0 ≫ S.X₃.homologyι 0 =
        S.X₂.homologyι 0 ≫ HomologicalComplex.opcyclesMap S.g 0 := by simp
    have h' : HomologicalComplex.homologyMap S.g 0 =
        S.X₂.homologyι 0 ≫ HomologicalComplex.opcyclesMap S.g 0 ≫
          inv (S.X₃.homologyι 0) := by
      rw [← Category.assoc, ← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h']; infer_instance
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap S.g 0) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  intro x
  obtain ⟨y, hy⟩ := hsurj (mvEquivX₃ R hU hV hUV 0 x)
  refine ⟨(mvEquivX₂ R U V 0).symm y, ?_⟩
  apply (mvEquivX₃ R hU hV hUV 0).injective
  rw [mvEquiv_comm_g, LinearEquiv.apply_symm_apply, hy]

/-- Mayer–Vietoris isomorphism for a contractible open cover: if `U` and `V` are contractible open
sets covering `X`, then `H_{n+1}(X; R) ≃ₗ[R] H_n(U ∩ V; R)` for every `n ≥ 1`. -/
def mayerVietorisIsoOfContractibleCover (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U : Set X)] [ContractibleSpace (V : Set X)]
    {n : ℕ} (hn : 1 ≤ n) :
    SingularHomology R X (n + 1) ≃ₗ[R] SingularHomology R (U ∩ V : Set X) n :=
  LinearEquiv.ofBijective (mayerVietorisBoundary R hU hV hUV n) ⟨by
    intro x y hxy
    have h0 : mayerVietorisBoundary R hU hV hUV n (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    obtain ⟨p, hp⟩ := (mayerVietoris_exact_right R hU hV hUV n (x - y)).mp h0
    have : Subsingleton (SingularHomology R (U : Set X) (n + 1)) :=
      contractible_singularHomology_subsingleton R (by omega)
    have : Subsingleton (SingularHomology R (V : Set X) (n + 1)) :=
      contractible_singularHomology_subsingleton R (by omega)
    have hp0 : p = 0 := Subsingleton.elim p 0
    rw [hp0, map_zero] at hp
    exact sub_eq_zero.mp hp.symm, by
    intro y
    have : Subsingleton (SingularHomology R (U : Set X) n) :=
      contractible_singularHomology_subsingleton R hn
    have : Subsingleton (SingularHomology R (V : Set X) n) :=
      contractible_singularHomology_subsingleton R hn
    have hy0 : mayerVietorisIn R U V n y = 0 := Subsingleton.elim _ _
    exact (mayerVietoris_exact_left R hU hV hUV n y).mp hy0⟩

/-- For a contractible open cover `U ∪ V = Set.univ`, the connecting map
`H_1(X; R) →ₗ[R] H_0(U ∩ V; R)` is injective. -/
theorem mayerVietoris_boundary_zero_injective_of_contractible_cover (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U : Set X)] [ContractibleSpace (V : Set X)] :
    Function.Injective (mayerVietorisBoundary R hU hV hUV 0) := by
  intro x y hxy
  have h0 : mayerVietorisBoundary R hU hV hUV 0 (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨p, hp⟩ := (mayerVietoris_exact_right R hU hV hUV 0 (x - y)).mp h0
  have : Subsingleton (SingularHomology R (U : Set X) 1) :=
    contractible_singularHomology_subsingleton R le_rfl
  have : Subsingleton (SingularHomology R (V : Set X) 1) :=
    contractible_singularHomology_subsingleton R le_rfl
  have hp0 : p = 0 := Subsingleton.elim p 0
  rw [hp0, map_zero] at hp
  exact sub_eq_zero.mp hp.symm

/-- For a contractible open cover `U ∪ V = Set.univ`, `H_1(X; R)` is linearly equivalent to the
kernel of `mayerVietorisIn R U V 0 : H_0(U ∩ V; R) →ₗ[R] H_0(U; R) × H_0(V; R)`. -/
def mayerVietorisH1EquivKerOfContractibleCover (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U : Set X)] [ContractibleSpace (V : Set X)] :
    SingularHomology R X 1 ≃ₗ[R] LinearMap.ker (mayerVietorisIn R U V 0) :=
  LinearEquiv.ofBijective
    ((mayerVietorisBoundary R hU hV hUV 0).codRestrict (LinearMap.ker (mayerVietorisIn R U V 0))
      fun x ↦ (mayerVietoris_exact_left R hU hV hUV 0 _).mpr ⟨x, rfl⟩)
    ⟨fun x y h ↦ mayerVietoris_boundary_zero_injective_of_contractible_cover R hU hV hUV
        (congrArg Subtype.val h),
      fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx⟩ := (mayerVietoris_exact_left R hU hV hUV 0 y).mp hy
        exact ⟨x, Subtype.ext hx⟩⟩

/-- If `U` and `V` are contractible open sets covering `X` and `U ∩ V` is path-connected, then
`H_1(X; R)` is trivial. -/
theorem mayerVietoris_trivial_H1_of_pathConnected_inter (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U : Set X)] [ContractibleSpace (V : Set X)]
    [PathConnectedSpace (U ∩ V : Set X)] :
    Subsingleton (SingularHomology R X 1) := by
  have : Subsingleton (LinearMap.ker (mayerVietorisIn R U V 0)) := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
    have ha0 : a = 0 := by
      have hfst := congrArg Prod.fst ha
      simp only [mayerVietorisIn_apply, Prod.fst_zero] at hfst
      have haug := congrArg (singularHomologyZeroAug R (U : Set X)) hfst
      rw [singularHomologyZeroAug_naturality, map_zero] at haug
      exact (pathConnectedSingularHomologyZeroEquiv R).injective
        (by simpa [pathConnectedSingularHomologyZeroEquiv_apply] using haug)
    have hb0 : b = 0 := by
      have hfst := congrArg Prod.fst hb
      simp only [mayerVietorisIn_apply, Prod.fst_zero] at hfst
      have haug := congrArg (singularHomologyZeroAug R (U : Set X)) hfst
      rw [singularHomologyZeroAug_naturality, map_zero] at haug
      exact (pathConnectedSingularHomologyZeroEquiv R).injective
        (by simpa [pathConnectedSingularHomologyZeroEquiv_apply] using haug)
    change a = b
    rw [ha0, hb0]
  exact (mayerVietorisH1EquivKerOfContractibleCover R hU hV hUV).toEquiv.subsingleton

/-- Explicit linear equivalence `(R × R) ≃ₗ[R] H_0(Bool; R)` obtained from the clopen cover
`{false} ∪ {true}` of `Bool`. -/
def singularHomologyBoolZeroEquiv (R : Type) [CommRing R] :
    (R × R) ≃ₗ[R] SingularHomology R Bool 0 :=
  let U : Set Bool := {false}
  let V : Set Bool := {true}
  have hU : IsOpen U := isOpen_discrete U
  have hV : IsOpen V := isOpen_discrete V
  have hUV : U ∪ V = Set.univ := by ext b; cases b <;> simp [U, V]
  letI : Unique (U : Set Bool) := ⟨⟨⟨false, rfl⟩⟩, fun ⟨_, hb⟩ ↦ Subtype.ext hb⟩
  letI : Unique (V : Set Bool) := ⟨⟨⟨true, rfl⟩⟩, fun ⟨_, hb⟩ ↦ Subtype.ext hb⟩
  haveI : IsEmpty (U ∩ V : Set Bool) :=
    ⟨fun ⟨_, h1, h2⟩ ↦ Bool.false_ne_true (h1.symm.trans h2)⟩
  haveI : Subsingleton (SingularHomology R (U ∩ V : Set Bool) 0) :=
    isEmpty_singularHomology_subsingleton R 0
  have hout : Function.Bijective (mayerVietorisOut R U V 0) := ⟨by
    intro p q hpq
    have h0 : mayerVietorisOut R U V 0 (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    obtain ⟨c, hc⟩ := (mayerVietoris_exact_mid R hU hV hUV 0 (p - q)).mp h0
    have hc0 : c = 0 := Subsingleton.elim c 0
    rw [hc0, map_zero] at hc
    exact sub_eq_zero.mp hc.symm, mayerVietoris_surjective_zero R hU hV hUV⟩
  ((pathConnectedSingularHomologyZeroEquiv R).symm.prodCongr
    (pathConnectedSingularHomologyZeroEquiv R).symm).trans
    (LinearEquiv.ofBijective (mayerVietorisOut R U V 0) hout)

/-- Augmentation of `singularHomologyBoolZeroEquiv R (r₁, r₂)` under any continuous map from
`Bool` into a space `Z` equals `r₁ + r₂`. -/
theorem singularHomologyZeroAug_map_bool_equiv (R : Type) [CommRing R]
    {Z : Type} [TopologicalSpace Z] (g : C(Bool, Z)) (r₁ r₂ : R) :
    singularHomologyZeroAug R Z
      (singularHomologyMap R g 0 (singularHomologyBoolZeroEquiv R (r₁, r₂))) =
        r₁ + r₂ := by
  let U : Set Bool := {false}
  let V : Set Bool := {true}
  let : Unique (U : Set Bool) := ⟨⟨⟨false, rfl⟩⟩, fun ⟨_, hb⟩ ↦ Subtype.ext hb⟩
  let : Unique (V : Set Bool) := ⟨⟨⟨true, rfl⟩⟩, fun ⟨_, hb⟩ ↦ Subtype.ext hb⟩
  change singularHomologyZeroAug R Z
      (singularHomologyMap R g 0
        (singularHomologyMap R (mvInclUToX U) 0
            ((pathConnectedSingularHomologyZeroEquiv R).symm r₁) +
          singularHomologyMap R (mvInclVToX V) 0
            ((pathConnectedSingularHomologyZeroEquiv R).symm r₂))) = r₁ + r₂
  rw [map_add, map_add, singularHomologyZeroAug_naturality, singularHomologyZeroAug_naturality,
    singularHomologyZeroAug_naturality, singularHomologyZeroAug_naturality]
  rw [← pathConnectedSingularHomologyZeroEquiv_apply,
    ← pathConnectedSingularHomologyZeroEquiv_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- If `U` and `V` are contractible open sets covering a `Type`-valued space `X` and `U ∩ V` is
homotopy equivalent to `Bool`, then `H_1(X; R) ≃ₗ[R] R`. -/
def mayerVietorisH1OfBoolInter (R : Type) [CommRing R]
    {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [ContractibleSpace (U : Set X)] [ContractibleSpace (V : Set X)]
    (e : ContinuousMap.HomotopyEquiv (U ∩ V : Set X) Bool) :
    SingularHomology R X 1 ≃ₗ[R] R := by
  let eUV : (R × R) ≃ₗ[R] SingularHomology R (U ∩ V : Set X) 0 :=
    (singularHomologyBoolZeroEquiv R).trans (homotopyEquivSingularHomologyEquiv R e.symm 0)
  have hmem : ∀ r₁ r₂ : R,
      eUV (r₁, r₂) ∈ LinearMap.ker (mayerVietorisIn R U V 0) ↔ r₁ + r₂ = 0 := by
    intro r₁ r₂
    rw [LinearMap.mem_ker, mayerVietorisIn_apply, Prod.mk_eq_zero]
    have h1 :
        singularHomologyMap R (mvInclUVToU U V) 0 (eUV (r₁, r₂)) = 0 ↔ r₁ + r₂ = 0 := by
      have haug : singularHomologyZeroAug R (U : Set X)
          (singularHomologyMap R (mvInclUVToU U V) 0 (eUV (r₁, r₂))) = r₁ + r₂ := by
        rw [singularHomologyZeroAug_naturality]
        exact singularHomologyZeroAug_map_bool_equiv R e.invFun r₁ r₂
      constructor
      · intro h0; rw [h0, map_zero] at haug; exact haug.symm
      · intro hr
        apply (pathConnectedSingularHomologyZeroEquiv R).injective
        rw [map_zero, pathConnectedSingularHomologyZeroEquiv_apply, haug, hr]
    have h2 :
        -singularHomologyMap R (mvInclUVToV U V) 0 (eUV (r₁, r₂)) = 0 ↔ r₁ + r₂ = 0 := by
      rw [neg_eq_zero]
      have haug : singularHomologyZeroAug R (V : Set X)
          (singularHomologyMap R (mvInclUVToV U V) 0 (eUV (r₁, r₂))) = r₁ + r₂ := by
        rw [singularHomologyZeroAug_naturality]
        exact singularHomologyZeroAug_map_bool_equiv R e.invFun r₁ r₂
      constructor
      · intro h0; rw [h0, map_zero] at haug; exact haug.symm
      · intro hr
        apply (pathConnectedSingularHomologyZeroEquiv R).injective
        rw [map_zero, pathConnectedSingularHomologyZeroEquiv_apply, haug, hr]
    exact ⟨fun ⟨ha, _⟩ ↦ h1.mp ha, fun hr ↦ ⟨h1.mpr hr, h2.mpr hr⟩⟩
  let eKer : LinearMap.ker (mayerVietorisIn R U V 0) ≃ₗ[R] R :=
    { toFun := fun x ↦ (eUV.symm x.val).1
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp
      invFun := fun r ↦ ⟨eUV (r, -r), (hmem r (-r)).mpr (add_neg_cancel r)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        rcases hxy : eUV.symm x with ⟨r₁, r₂⟩
        have hx' : eUV (r₁, r₂) = x := by rw [← hxy, LinearEquiv.apply_symm_apply]
        have hsum : r₁ + r₂ = 0 := (hmem r₁ r₂).mp (hx'.symm ▸ hx)
        have hr2 : r₂ = -r₁ := eq_neg_of_add_eq_zero_right hsum
        simpa [hxy, hr2] using hx'
      right_inv := fun r ↦ by simp }
  exact (mayerVietorisH1EquivKerOfContractibleCover R hU hV hUV).trans eKer

end MayerVietoris

/-! ### Singular homology of spheres and the circle -/

section SphereHomology

/-- The unit `k`-sphere in `EuclideanSpace ℝ (Fin (k + 1))`. -/
abbrev EuclSphere (k : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The squared Euclidean coordinates of a point on `EuclSphere k` sum to `1`. -/
theorem euclSphere_norm_sq {k : ℕ} (x : EuclSphere k) :
    ∑ i : Fin (k + 1), (x.val i) ^ 2 = 1 := by
  have h1 : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 1) ↦ ℝ) x.val
  simp only [Real.norm_eq_abs, sq_abs] at h2
  rw [h1, one_pow] at h2
  exact h2.symm

/-- A vector in `EuclideanSpace ℝ (Fin (k + 1))` lies on the unit sphere iff the sum of squares
of its coordinates equals `1`. -/
theorem euclSphere_mem_iff {k : ℕ} (v : EuclideanSpace ℝ (Fin (k + 1))) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↔
      ∑ i : Fin (k + 1), (v i) ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 1) ↦ ℝ) v
  simp only [Real.norm_eq_abs, sq_abs] at h2
  constructor
  · intro h; rw [← h2, h, one_pow]
  · intro h
    have hsq : ‖v‖ ^ 2 = 1 := h2.trans h
    nlinarith [norm_nonneg v]

/-- Homeomorphism `EuclSphere 0 ≃ₜ Bool`. -/
def euclSphereZeroHomeomorphBool : EuclSphere 0 ≃ₜ Bool where
  toFun x := decide (0 ≤ x.val 0)
  invFun b := ⟨WithLp.toLp 2 (fun _ ↦ if b then (1 : ℝ) else -1), by
    rw [euclSphere_mem_iff]
    cases b <;> simp⟩
  left_inv x := by
    have hx : (x.val 0) ^ 2 = 1 := by simpa using euclSphere_norm_sq x
    have hcases : x.val 0 = 1 ∨ x.val 0 = -1 := sq_eq_one_iff.mp hx
    apply Subtype.ext
    ext i
    fin_cases i
    rcases hcases with h1 | h2
    · simp [h1]
    · simp [h2]
  right_inv b := by cases b <;> simp
  continuous_toFun := by
    rw [continuous_discrete_rng]
    intro b
    have hcont : Continuous (fun x : EuclSphere 0 ↦ x.val 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val
    cases b
    · have heq : (fun x : EuclSphere 0 ↦ decide (0 ≤ x.val 0)) ⁻¹' {false} =
          (fun x : EuclSphere 0 ↦ x.val 0) ⁻¹' Set.Iio 0 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_le,
          Set.mem_Iio]
      rw [heq]
      exact isOpen_Iio.preimage hcont
    · have heq : (fun x : EuclSphere 0 ↦ decide (0 ≤ x.val 0)) ⁻¹' {true} =
          (fun x : EuclSphere 0 ↦ x.val 0) ⁻¹' Set.Ioi (-1 : ℝ) := by
        ext x
        have hx : (x.val 0) ^ 2 = 1 := by simpa using euclSphere_norm_sq x
        rcases sq_eq_one_iff.mp hx with h | h <;> simp [h]
      rw [heq]
      exact isOpen_Ioi.preimage hcont
  continuous_invFun := continuous_of_discreteTopology

/-- Homeomorphism `Circle ≃ₜ EuclSphere 1`. -/
def circleHomeomorphEuclSphereOne : Circle ≃ₜ EuclSphere 1 where
  toFun z := ⟨WithLp.toLp 2 ![z.val.re, z.val.im], by
    rw [euclSphere_mem_iff, Fin.sum_univ_two]
    have hz : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    have hsq : z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
      have h := Complex.sq_norm z.val
      rw [hz, one_pow] at h
      simpa [Complex.normSq_apply, sq] using h.symm
    simpa using hsq⟩
  invFun x := ⟨⟨x.val 0, x.val 1⟩, by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm]
    have hx : (x.val 0) ^ 2 + (x.val 1) ^ 2 = 1 := by
      simpa [Fin.sum_univ_two] using euclSphere_norm_sq x
    have hsq : ‖(⟨x.val 0, x.val 1⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [sq] using hx
    nlinarith [norm_nonneg (⟨x.val 0, x.val 1⟩ : ℂ)]⟩
  left_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  right_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have heq : (fun x : EuclSphere 1 ↦ (⟨x.val 0, x.val 1⟩ : ℂ)) =
        fun x ↦ (x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val)).mul
        continuous_const)

private def euclSphereSouthPole (k : ℕ) : EuclSphere (k + 1) :=
  ⟨WithLp.toLp 2 (fun i : Fin (k + 2) ↦ if i = Fin.last (k + 1) then (-1 : ℝ) else 0), by
    rw [euclSphere_mem_iff]
    simp⟩

/-- The lower open cap `{x ∈ S^{k+1} | x_{k+1} < 1}` (the sphere minus the north pole). -/
def euclSphereLower (k : ℕ) : Set (EuclSphere (k + 1)) :=
  {x | x.val (Fin.last (k + 1)) < 1}

/-- The upper open cap `{x ∈ S^{k+1} | -1 < x_{k+1}}` (the sphere minus the south pole). -/
def euclSphereUpper (k : ℕ) : Set (EuclSphere (k + 1)) :=
  {x | -1 < x.val (Fin.last (k + 1))}

/-- `euclSphereLower k` is open in `EuclSphere (k + 1)`. -/
theorem isOpen_euclSphereLower (k : ℕ) : IsOpen (euclSphereLower k) :=
  isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).comp
    continuous_subtype_val) continuous_const

/-- `euclSphereUpper k` is open in `EuclSphere (k + 1)`. -/
theorem isOpen_euclSphereUpper (k : ℕ) : IsOpen (euclSphereUpper k) :=
  isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).comp
      continuous_subtype_val)

/-- `euclSphereLower k` and `euclSphereUpper k` cover `EuclSphere (k + 1)`. -/
theorem euclSphereLower_union_upper (k : ℕ) :
    euclSphereLower k ∪ euclSphereUpper k = Set.univ := by
  ext x
  simp only [Set.mem_union, euclSphereLower, euclSphereUpper, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  by_contra h
  push Not at h
  linarith

/-- `euclSphereLower k` is contractible (via straight-line contraction to the south pole). -/
theorem euclSphereLower_contractible (k : ℕ) :
    ContractibleSpace (euclSphereLower k : Set (EuclSphere (k + 1))) := by
  let s₀ : (euclSphereLower k : Set (EuclSphere (k + 1))) :=
    ⟨euclSphereSouthPole k, by simp [euclSphereLower, euclSphereSouthPole]⟩
  let w : unitInterval × (euclSphereLower k : Set (EuclSphere (k + 1))) →
      EuclideanSpace ℝ (Fin (k + 2)) :=
    fun p ↦ (1 - (p.1 : ℝ)) • p.2.val.val + (p.1 : ℝ) • (euclSphereSouthPole k).val
  have hw_cont : Continuous w := by
    have ht : Continuous (fun p : unitInterval × (euclSphereLower k : Set (EuclSphere (k + 1))) ↦
        (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun p : unitInterval × (euclSphereLower k : Set (EuclSphere (k + 1))) ↦
        p.2.val.val) := continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub ht).smul hx).add (ht.smul continuous_const)
  have hw_ne : ∀ p, w p ≠ 0 := by
    rintro ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ h0
    have hlast : (1 - t) * x.val (Fin.last (k + 1)) - t = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 2)) ↦ v (Fin.last (k + 1))) h0
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclSphereSouthPole,
        ↓reduceIte, mul_neg, mul_one, PiLp.zero_apply] at h
      linarith
    have hother : ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → (1 - t) * x.val i = 0 := by
      intro i hi
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 2)) ↦ v i) h0
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclSphereSouthPole,
        hi, ↓reduceIte, mul_zero, add_zero, PiLp.zero_apply] at h
      exact h
    by_cases ht1' : t = 1
    · subst ht1'; linarith
    · have h1mt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht1')
      have hxother : ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → x.val i = 0 := by
        intro i hi
        exact (mul_eq_zero.mp (hother i hi)).resolve_left (ne_of_gt h1mt)
      have hsq : (x.val (Fin.last (k + 1))) ^ 2 = 1 := by
        have hsum := euclSphere_norm_sq x
        rw [Fin.sum_univ_castSucc] at hsum
        have hzero : ∑ i : Fin (k + 1), (x.val i.castSucc) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [hxother i.castSucc (Fin.castSucc_ne_last i), zero_pow (by norm_num)]
        linarith
      have hxlt : x.val (Fin.last (k + 1)) < 1 := hxU
      rcases sq_eq_one_iff.mp hsq with h1 | hneg1
      · linarith
      · rw [hneg1] at hlast
        linarith
  have hw_mem : ∀ p,
      (‖w p‖⁻¹ • w p) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := by
    intro p
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne p))]
  have hw_lower : ∀ p, (‖w p‖⁻¹ • w p) (Fin.last (k + 1)) < 1 := by
    rintro ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩
    have hpos : 0 < ‖w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩‖ := norm_pos_iff.mpr (hw_ne _)
    change ‖w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩‖⁻¹ *
      w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ (Fin.last (k + 1)) < 1
    rw [inv_mul_lt_iff₀ hpos, mul_one]
    by_contra hge
    push Not at hge
    have hnormsq : ‖w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩‖ ^ 2 =
        (∑ i : Fin (k + 1), (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc) ^ 2) +
          (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ (Fin.last (k + 1))) ^ 2 := by
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 2) ↦ ℝ)
        (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩)
      simp only [Real.norm_eq_abs, sq_abs] at h
      rw [h, Fin.sum_univ_castSucc]
    have hsum_nonneg :
        0 ≤ ∑ i : Fin (k + 1), (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum_le :
        ∑ i : Fin (k + 1), (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc) ^ 2 ≤ 0 := by
      nlinarith
    have hsum0 :
        ∑ i : Fin (k + 1), (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc) ^ 2 = 0 :=
      le_antisymm hsum_le hsum_nonneg
    have hw_zero : ∀ i : Fin (k + 1), w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc = 0 := by
      intro i
      have hsq0 : (w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ i.castSucc) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq0
    have hw_last : w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ (Fin.last (k + 1)) =
        (1 - t) * x.val (Fin.last (k + 1)) - t := by
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclSphereSouthPole,
        ↓reduceIte, mul_neg, mul_one]
      ring
    by_cases ht1' : t = 1
    · have hval : w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ (Fin.last (k + 1)) = -1 := by
        rw [hw_last, ht1']; ring
      linarith
    · have h1mt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht1')
      have hxother : ∀ i : Fin (k + 1), x.val i.castSucc = 0 := by
        intro i
        have hi := hw_zero i
        simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclSphereSouthPole,
          Fin.castSucc_ne_last i, ↓reduceIte, mul_zero, add_zero] at hi
        exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt h1mt)
      have hsq : (x.val (Fin.last (k + 1))) ^ 2 = 1 := by
        have hsum := euclSphere_norm_sq x
        rw [Fin.sum_univ_castSucc] at hsum
        have hz : ∑ i : Fin (k + 1), (x.val i.castSucc) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [hxother i, zero_pow (by norm_num)]
        linarith
      have hxlt : x.val (Fin.last (k + 1)) < 1 := hxU
      rcases sq_eq_one_iff.mp hsq with h1 | hneg1
      · linarith
      · have hval : w ⟨⟨t, ht0, ht1⟩, ⟨x, hxU⟩⟩ (Fin.last (k + 1)) = -1 := by
          rw [hw_last, hneg1]; ring
        linarith
  have hH_cont :
      Continuous (fun p : unitInterval × (euclSphereLower k : Set (EuclSphere (k + 1))) ↦
      (⟨⟨‖w p‖⁻¹ • w p, hw_mem p⟩, hw_lower p⟩ :
        (euclSphereLower k : Set (EuclSphere (k + 1))))) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (hw_cont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (hw_ne p)).smul hw_cont
  let H : ContinuousMap.Homotopy
      (ContinuousMap.id (euclSphereLower k : Set (EuclSphere (k + 1))))
      (ContinuousMap.const _ s₀) :=
    { toFun := fun p ↦ ⟨⟨‖w p‖⁻¹ • w p, hw_mem p⟩, hw_lower p⟩
      continuous_toFun := hH_cont
      map_zero_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hw0 : w (0, x) = x.val.val := by simp [w]
        change ‖w (0, x)‖⁻¹ • w (0, x) = x.val.val
        rw [hw0, mem_sphere_zero_iff_norm.mp x.val.property, inv_one, one_smul]
      map_one_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hw1 : w (1, x) = (euclSphereSouthPole k).val := by simp [w]
        change ‖w (1, x)‖⁻¹ • w (1, x) = (euclSphereSouthPole k).val
        rw [hw1, mem_sphere_zero_iff_norm.mp (euclSphereSouthPole k).property, inv_one, one_smul] }
  refine ⟨⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ s₀
    left_inv := ⟨H.symm⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

private def euclSphereLowerHomeomorphUpper (k : ℕ) :
    (euclSphereLower k : Set (EuclSphere (k + 1))) ≃ₜ
      (euclSphereUpper k : Set (EuclSphere (k + 1))) where
  toFun x := ⟨⟨-x.val.val, by simp [mem_sphere_zero_iff_norm.mp x.val.property]⟩,
    by
      have hx : x.val.val (Fin.last (k + 1)) < 1 := x.property
      simp only [euclSphereUpper, Set.mem_ofPred_eq, PiLp.neg_apply]; linarith⟩
  invFun y := ⟨⟨-y.val.val, by simp [mem_sphere_zero_iff_norm.mp y.val.property]⟩,
    by
      have hy : -1 < y.val.val (Fin.last (k + 1)) := y.property
      simp only [euclSphereLower, Set.mem_ofPred_eq, PiLp.neg_apply]; linarith⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact neg_neg x.val.val
  right_inv y := by apply Subtype.ext; apply Subtype.ext; exact neg_neg y.val.val
  continuous_toFun := Continuous.subtype_mk
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val).neg _) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val).neg _) _

/-- `euclSphereUpper k` is contractible (homeomorphic to `euclSphereLower k` via negation). -/
theorem euclSphereUpper_contractible (k : ℕ) :
    ContractibleSpace (euclSphereUpper k : Set (EuclSphere (k + 1))) :=
  have : ContractibleSpace (euclSphereLower k : Set (EuclSphere (k + 1))) :=
    euclSphereLower_contractible k
  (euclSphereLowerHomeomorphUpper k).symm.contractibleSpace

/-- Homotopy equivalence between the equatorial band `euclSphereLower k ∩ euclSphereUpper k` of
`EuclSphere (k + 1)` and `EuclSphere k`. -/
def euclSphereInterHomotopyEquiv (k : ℕ) :
    ContinuousMap.HomotopyEquiv
      ((euclSphereLower k ∩ euclSphereUpper k : Set (EuclSphere (k + 1))) : Type)
      (EuclSphere k) := by
  let ISet := (euclSphereLower k ∩ euclSphereUpper k : Set (EuclSphere (k + 1)))
  let proj : ISet → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin (k + 1) ↦ x.val.val i.castSucc)
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) i.castSucc).comp
        (continuous_subtype_val.comp continuous_subtype_val))
  have hproj_norm_sq : ∀ x : ISet,
      ‖proj x‖ ^ 2 = 1 - (x.val.val (Fin.last (k + 1))) ^ 2 := by
    intro x
    have h1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 1) ↦ ℝ) (proj x)
    simp only [Real.norm_eq_abs, sq_abs, proj] at h1
    have h2 := euclSphere_norm_sq x.val
    rw [Fin.sum_univ_castSucc] at h2
    linarith
  have hproj_pos : ∀ x : ISet, 0 < ‖proj x‖ := by
    intro x
    have hsq : 0 < ‖proj x‖ ^ 2 := by
      rw [hproj_norm_sq x]
      have hlt : x.val.val (Fin.last (k + 1)) < 1 := x.property.1
      have hgt : -1 < x.val.val (Fin.last (k + 1)) := x.property.2
      nlinarith
    nlinarith [norm_nonneg (proj x)]
  have hproj_mem : ∀ x : ISet,
      ‖proj x‖⁻¹ • proj x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
    intro x
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (ne_of_gt (hproj_pos x))]
  let toFun : C(ISet, EuclSphere k) :=
    ⟨fun x ↦ ⟨‖proj x‖⁻¹ • proj x, hproj_mem x⟩,
      Continuous.subtype_mk
        ((hproj_cont.norm.inv₀ fun x ↦ ne_of_gt (hproj_pos x)).smul hproj_cont) _⟩
  have hsnoc_mem : ∀ y : EuclSphere k,
      WithLp.toLp 2 (Fin.snoc (fun i : Fin (k + 1) ↦ y.val i) (0 : ℝ)) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := by
    intro y
    rw [euclSphere_mem_iff, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact euclSphere_norm_sq y
  have hsnoc_inter : ∀ y : EuclSphere k,
      (⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin (k + 1) ↦ y.val i) (0 : ℝ)), hsnoc_mem y⟩ :
        EuclSphere (k + 1)) ∈ euclSphereLower k ∩ euclSphereUpper k := by
    intro y
    simp only [Set.mem_inter_iff, euclSphereLower, euclSphereUpper, Set.mem_ofPred_eq,
      Fin.snoc_last]
    constructor <;> norm_num
  let invFun : C(EuclSphere k, ISet) :=
    ⟨fun y ↦
        ⟨⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin (k + 1) ↦ y.val i) (0 : ℝ)), hsnoc_mem y⟩,
        hsnoc_inter y⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _) _
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact continuous_const
      · simp only [Fin.snoc_castSucc]
        exact (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) j).comp
          continuous_subtype_val⟩
  have hright : toFun.comp invFun = ContinuousMap.id _ := by
    ext y
    have hp : proj (invFun y) = y.val := by
      ext i
      simp [proj, invFun]
    change (‖proj (invFun y)‖⁻¹ • proj (invFun y)) _ = y.val _
    rw [hp, mem_sphere_zero_iff_norm.mp y.property, inv_one, one_smul]
  -- Deformation retraction `invFun.comp toFun ≃ id` via shrinking the last coordinate.
  let v : unitInterval × ISet → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun p ↦ WithLp.toLp 2
      (Fin.snoc (fun i : Fin (k + 1) ↦ p.2.val.val i.castSucc)
        ((1 - (p.1 : ℝ)) * p.2.val.val (Fin.last (k + 1))))
  have hv_cont : Continuous v := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    · simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 (fun _ : Fin (k + 2) ↦ ℝ) j.castSucc).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hv_norm_sq : ∀ p : unitInterval × ISet,
      ‖v p‖ ^ 2 =
        ‖proj p.2‖ ^ 2 + ((1 - (p.1 : ℝ)) * p.2.val.val (Fin.last (k + 1))) ^ 2 := by
    intro p
    have h1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 2) ↦ ℝ) (v p)
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [h1, Fin.sum_univ_castSucc]
    have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (k + 1) ↦ ℝ) (proj p.2)
    simp only [Real.norm_eq_abs, sq_abs, proj] at h2
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← h2]
  have hv_pos : ∀ p : unitInterval × ISet, 0 < ‖v p‖ := by
    intro p
    have hp := hproj_pos p.2
    have hsq : 0 < ‖v p‖ ^ 2 := by rw [hv_norm_sq p]; nlinarith
    nlinarith [norm_nonneg (v p)]
  have hv_mem : ∀ p : unitInterval × ISet,
      ‖v p‖⁻¹ • v p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := by
    intro p
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (ne_of_gt (hv_pos p))]
  have hv_inter : ∀ p : unitInterval × ISet,
      (⟨‖v p‖⁻¹ • v p, hv_mem p⟩ : EuclSphere (k + 1)) ∈
        euclSphereLower k ∩ euclSphereUpper k := by
    intro p
    have hpos : 0 < ‖v p‖ := hv_pos p
    have hlast_sq : (v p (Fin.last (k + 1))) ^ 2 < ‖v p‖ ^ 2 := by
      have hp := hproj_pos p.2
      rw [hv_norm_sq p]
      simp only [v, Fin.snoc_last]
      nlinarith
    have habs : |v p (Fin.last (k + 1))| < ‖v p‖ := by
      have h1 : |v p (Fin.last (k + 1))| ^ 2 < ‖v p‖ ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg (v p (Fin.last (k + 1)))]
    have hlt1 : ‖v p‖⁻¹ * v p (Fin.last (k + 1)) < 1 := by
      rw [inv_mul_lt_iff₀ hpos, mul_one]
      exact lt_of_le_of_lt (le_abs_self _) habs
    have hgt1 : -1 < ‖v p‖⁻¹ * v p (Fin.last (k + 1)) := by
      have hneg : -(‖v p‖) < v p (Fin.last (k + 1)) := (abs_lt.mp habs).1
      rw [lt_inv_mul_iff₀ hpos]
      linarith
    exact ⟨hlt1, hgt1⟩
  have hH_cont : Continuous (fun p : unitInterval × ISet ↦
      (⟨⟨‖v p‖⁻¹ • v p, hv_mem p⟩, hv_inter p⟩ : ISet)) :=
    Continuous.subtype_mk (Continuous.subtype_mk
      ((hv_cont.norm.inv₀ fun p ↦ ne_of_gt (hv_pos p)).smul hv_cont) _) _
  let H : ContinuousMap.Homotopy (ContinuousMap.id ISet) (invFun.comp toFun) :=
    { toFun := fun p ↦ ⟨⟨‖v p‖⁻¹ • v p, hv_mem p⟩, hv_inter p⟩
      continuous_toFun := hH_cont
      map_zero_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hv0 : v (0, x) = x.val.val := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [v]
          · simp [v]
        change ‖v (0, x)‖⁻¹ • v (0, x) = x.val.val
        rw [hv0, mem_sphere_zero_iff_norm.mp x.val.property, inv_one, one_smul]
      map_one_left := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hv1_norm : ‖v (1, x)‖ = ‖proj x‖ := by
          have hsq : ‖v (1, x)‖ ^ 2 = ‖proj x‖ ^ 2 := by
            rw [hv_norm_sq (1, x)]; simp
          nlinarith [norm_nonneg (v (1, x)), norm_nonneg (proj x)]
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · change ‖v (1, x)‖⁻¹ * v (1, x) (Fin.last (k + 1)) = _
          simp [v, invFun]
        · change ‖v (1, x)‖⁻¹ * v (1, x) j.castSucc = _
          rw [hv1_norm]
          simp [v, invFun, toFun, proj] }
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := ⟨H.symm⟩
      right_inv := by rw [hright] }

/-- Path-connectedness is preserved under homotopy equivalence. -/
theorem pathConnectedSpace_of_homotopyEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) [PathConnectedSpace Y] : PathConnectedSpace X := by
  have hne : Nonempty X := ⟨e.invFun (Classical.arbitrary Y)⟩
  refine ⟨hne, fun x y ↦ ?_⟩
  have h1 : Joined (e.toFun x) (e.toFun y) := PathConnectedSpace.joined _ _
  have h2 : Joined (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) :=
    h1.map e.invFun.continuous
  have hL : Joined (e.invFun (e.toFun x)) x := by
    obtain ⟨H⟩ := e.left_inv
    exact ⟨{
      toFun := fun t ↦ H (t, x)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.map_zero_left x
      target' := H.map_one_left x }⟩
  have hR : Joined (e.invFun (e.toFun y)) y := by
    obtain ⟨H⟩ := e.left_inv
    exact ⟨{
      toFun := fun t ↦ H (t, y)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.map_zero_left y
      target' := H.map_one_left y }⟩
  exact (hL.symm.trans h2).trans hR

/-- Every Euclidean sphere `EuclSphere (k + 1)` of dimension `≥ 1` is path-connected. -/
theorem euclSphere_pathConnected (k : ℕ) : PathConnectedSpace (EuclSphere (k + 1)) := by
  have : ContractibleSpace (euclSphereLower k : Set (EuclSphere (k + 1))) :=
    euclSphereLower_contractible k
  have : ContractibleSpace (euclSphereUpper k : Set (EuclSphere (k + 1))) :=
    euclSphereUpper_contractible k
  let z : EuclSphere (k + 1) :=
    ⟨WithLp.toLp 2 (fun i : Fin (k + 2) ↦ if i = 0 then (1 : ℝ) else 0), by
      rw [euclSphere_mem_iff]; simp⟩
  have hzU : z ∈ euclSphereLower k := by
    have h0ne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [euclSphereLower, z, h0ne.symm]
  have hzV : z ∈ euclSphereUpper k := by
    have h0ne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [euclSphereUpper, z, h0ne.symm]
  have hjoin : ∀ x : EuclSphere (k + 1), Joined z x := by
    intro x
    have hx : x ∈ euclSphereLower k ∨ x ∈ euclSphereUpper k := by
      have := euclSphereLower_union_upper k
      rw [← Set.mem_union, this]
      trivial
    rcases hx with hxU | hxV
    · exact (PathConnectedSpace.joined
        (⟨z, hzU⟩ : (euclSphereLower k : Set (EuclSphere (k + 1))))
        ⟨x, hxU⟩).map continuous_subtype_val
    · exact (PathConnectedSpace.joined
        (⟨z, hzV⟩ : (euclSphereUpper k : Set (EuclSphere (k + 1))))
        ⟨x, hxV⟩).map continuous_subtype_val
  exact ⟨⟨z⟩, fun x y ↦ (hjoin x).symm.trans (hjoin y)⟩

/-- Top-degree singular homology of the `k`-sphere `EuclSphere k`:
for every `k ≥ 1`, `H_k(S^k; R) ≃ₗ[R] R`. -/
def singularHomologyEuclSphereTopEquiv (R : Type) [CommRing R] :
    ∀ k : ℕ, 1 ≤ k → SingularHomology R (EuclSphere k) k ≃ₗ[R] R :=
  fun k hk ↦ match k, hk with
  | 0, hk => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _ =>
      haveI : ContractibleSpace (euclSphereLower 0 : Set (EuclSphere 1)) :=
        euclSphereLower_contractible 0
      haveI : ContractibleSpace (euclSphereUpper 0 : Set (EuclSphere 1)) :=
        euclSphereUpper_contractible 0
      mayerVietorisH1OfBoolInter R (isOpen_euclSphereLower 0) (isOpen_euclSphereUpper 0)
        (euclSphereLower_union_upper 0)
        ((euclSphereInterHomotopyEquiv 0).trans euclSphereZeroHomeomorphBool.toHomotopyEquiv)
  | k + 2, _ =>
      haveI : ContractibleSpace (euclSphereLower (k + 1) : Set (EuclSphere (k + 2))) :=
        euclSphereLower_contractible (k + 1)
      haveI : ContractibleSpace (euclSphereUpper (k + 1) : Set (EuclSphere (k + 2))) :=
        euclSphereUpper_contractible (k + 1)
      ((mayerVietorisIsoOfContractibleCover R (isOpen_euclSphereLower (k + 1))
        (isOpen_euclSphereUpper (k + 1)) (euclSphereLower_union_upper (k + 1))
        (Nat.succ_le_succ (Nat.zero_le k))).trans
        (homotopyEquivSingularHomologyEquiv R
          (euclSphereInterHomotopyEquiv (k + 1)) (k + 1))).trans
        (singularHomologyEuclSphereTopEquiv R (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))

/-- For every `k ≥ 1`, `H_0(S^k; R) ≃ₗ[R] R`. -/
def singularHomologyEuclSphereZeroEquiv (R : Type) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    SingularHomology R (EuclSphere k) 0 ≃ₗ[R] R :=
  match k, hk with
  | k' + 1, _ =>
      haveI : PathConnectedSpace (EuclSphere (k' + 1)) := euclSphere_pathConnected k'
      pathConnectedSingularHomologyZeroEquiv R

/-- For every `k ≥ 1` and every `m ≠ 0` with `m ≠ k`, `H_m(S^k; R)` is trivial. -/
theorem singularHomology_euclSphere_subsingleton (R : Type) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    ∀ m : ℕ, m ≠ 0 → m ≠ k → Subsingleton (SingularHomology R (EuclSphere k) m) := by
  induction k with
  | zero => exact (Nat.not_succ_le_zero 0 hk).elim
  | succ k ih =>
      cases k with
      | zero =>
          intro m hm0 hm1
          have : ContractibleSpace (euclSphereLower 0 : Set (EuclSphere 1)) :=
            euclSphereLower_contractible 0
          have : ContractibleSpace (euclSphereUpper 0 : Set (EuclSphere 1)) :=
            euclSphereUpper_contractible 0
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          have hn : 1 ≤ n := by omega
          let e := (mayerVietorisIsoOfContractibleCover R (isOpen_euclSphereLower 0)
            (isOpen_euclSphereUpper 0) (euclSphereLower_union_upper 0) hn).trans
            (homotopyEquivSingularHomologyEquiv R
              ((euclSphereInterHomotopyEquiv 0).trans
                euclSphereZeroHomeomorphBool.toHomotopyEquiv) n)
          have : Subsingleton (SingularHomology R Bool n) :=
            totallyDisconnected_singularHomology_subsingleton R hn
          exact e.toEquiv.subsingleton
      | succ k =>
          intro m hm0 hmk
          have : ContractibleSpace (euclSphereLower (k + 1) : Set (EuclSphere (k + 2))) :=
            euclSphereLower_contractible (k + 1)
          have : ContractibleSpace (euclSphereUpper (k + 1) : Set (EuclSphere (k + 2))) :=
            euclSphereUpper_contractible (k + 1)
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          by_cases hn0 : n = 0
          · subst hn0
            have : PathConnectedSpace (EuclSphere (k + 1)) := euclSphere_pathConnected k
            have : PathConnectedSpace
                ((euclSphereLower (k + 1) ∩ euclSphereUpper (k + 1) :
                  Set (EuclSphere (k + 2))) : Type) :=
              pathConnectedSpace_of_homotopyEquiv (euclSphereInterHomotopyEquiv (k + 1))
            exact mayerVietoris_trivial_H1_of_pathConnected_inter R (isOpen_euclSphereLower (k + 1))
              (isOpen_euclSphereUpper (k + 1)) (euclSphereLower_union_upper (k + 1))
          · have hn : 1 ≤ n := by omega
            let e := (mayerVietorisIsoOfContractibleCover R (isOpen_euclSphereLower (k + 1))
              (isOpen_euclSphereUpper (k + 1)) (euclSphereLower_union_upper (k + 1)) hn).trans
              (homotopyEquivSingularHomologyEquiv R (euclSphereInterHomotopyEquiv (k + 1)) n)
            have : Subsingleton (SingularHomology R (EuclSphere (k + 1)) n) :=
              ih (by omega) n hn0 (by omega)
            exact e.toEquiv.subsingleton

/-- Singular homology of `Circle` with coefficients in any commutative ring `R`:
`H_0(Circle; R) ≃ₗ[R] R`, `H_1(Circle; R) ≃ₗ[R] R`, and
`H_n(Circle; R) = 0` for `n ≥ 2`. -/
def singularHomologyCircleEquiv (R : Type) [CommRing R] :
    PProd (SingularHomology R Circle 0 ≃ₗ[R] R)
      (PProd (SingularHomology R Circle 1 ≃ₗ[R] R)
        (∀ n : ℕ, 2 ≤ n → Subsingleton (SingularHomology R Circle n))) :=
  let e := circleHomeomorphEuclSphereOne.toHomotopyEquiv
  ⟨(homotopyEquivSingularHomologyEquiv R e 0).trans
      (singularHomologyEuclSphereZeroEquiv R 1 le_rfl),
    ⟨(homotopyEquivSingularHomologyEquiv R e 1).trans
        (singularHomologyEuclSphereTopEquiv R 1 le_rfl),
      fun n hn ↦ by
        have : Subsingleton (SingularHomology R (EuclSphere 1) n) :=
          singularHomology_euclSphere_subsingleton R 1 le_rfl n (by omega) (by omega)
        exact (homotopyEquivSingularHomologyEquiv R e n).toEquiv.subsingleton⟩⟩

/-- Singular homology of the 2-sphere `S² = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`:
`H_0(S²; R) ≃ₗ[R] R`, `H_1(S²; R) = 0`, `H_2(S²; R) ≃ₗ[R] R`, and
`H_n(S²; R) = 0` for `n ≥ 3`. -/
def singularHomologySphereEquiv (R : Type) [CommRing R] :
    PProd (SingularHomology R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 ≃ₗ[R] R)
      (PProd
        (Subsingleton (SingularHomology R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1))
        (PProd (SingularHomology R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 ≃ₗ[R] R)
          (∀ n : ℕ, 3 ≤ n →
            Subsingleton
              (SingularHomology R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) n)))) :=
  ⟨singularHomologyEuclSphereZeroEquiv R 2 (by omega),
    ⟨singularHomology_euclSphere_subsingleton R 2 (by omega) 1 (by omega) (by omega),
      ⟨singularHomologyEuclSphereTopEquiv R 2 (by omega),
        fun n hn ↦ singularHomology_euclSphere_subsingleton R 2 (by omega) n
          (by omega) (by omega)⟩⟩⟩

/-- Singular homology of the 3-sphere `S³ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`:
`H_0(S³; R) ≃ₗ[R] R`, `H_1(S³; R) = 0`, `H_2(S³; R) = 0`, `H_3(S³; R) ≃ₗ[R] R`, and
`H_n(S³; R) = 0` for `n ≥ 4`. -/
def singularHomologySphere3Equiv (R : Type) [CommRing R] :
    PProd (SingularHomology R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 ≃ₗ[R] R)
      (PProd
        (Subsingleton (SingularHomology R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1))
        (PProd
          (Subsingleton (SingularHomology R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2))
          (PProd
            (SingularHomology R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 ≃ₗ[R] R)
            (∀ n : ℕ, 4 ≤ n →
              Subsingleton
                (SingularHomology R (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n))))) :=
  ⟨singularHomologyEuclSphereZeroEquiv R 3 (by omega),
    ⟨singularHomology_euclSphere_subsingleton R 3 (by omega) 1 (by omega) (by omega),
      ⟨singularHomology_euclSphere_subsingleton R 3 (by omega) 2 (by omega) (by omega),
        ⟨singularHomologyEuclSphereTopEquiv R 3 (by omega),
          fun n hn ↦ singularHomology_euclSphere_subsingleton R 3 (by omega) n
            (by omega) (by omega)⟩⟩⟩⟩

end SphereHomology

/-! ### Künneth splitting for `Circle × Y` and homology of the 2-torus -/

section TorusHomology

/-- Singular homology of `Bool × Y` splits as `H_n(Y; R) × H_n(Y; R)` in every degree `n`. -/
def boolProdSingularHomologyEquiv (R : Type) [CommRing R]
    (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    (SingularHomology R Y n × SingularHomology R Y n) ≃ₗ[R]
      SingularHomology R (Bool × Y) n :=
  let U : Set (Bool × Y) := ({false} : Set Bool) ×ˢ Set.univ
  let V : Set (Bool × Y) := ({true} : Set Bool) ×ˢ Set.univ
  have hU : IsOpen U := (isOpen_discrete _).prod isOpen_univ
  have hV : IsOpen V := (isOpen_discrete _).prod isOpen_univ
  have hUV : U ∪ V = Set.univ := by
    ext ⟨b, y⟩; cases b <;> simp [U, V]
  haveI : IsEmpty (U ∩ V : Set (Bool × Y)) :=
    ⟨fun ⟨⟨_, _⟩, ⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ Bool.false_ne_true (h1.symm.trans h2)⟩
  have hout : Function.Bijective (mayerVietorisOut R U V n) := ⟨by
    intro p q hpq
    have h0 : mayerVietorisOut R U V n (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    obtain ⟨c, hc⟩ := (mayerVietoris_exact_mid R hU hV hUV n (p - q)).mp h0
    have : Subsingleton (SingularHomology R (U ∩ V : Set (Bool × Y)) n) :=
      isEmpty_singularHomology_subsingleton R n
    have hc0 : c = 0 := Subsingleton.elim c 0
    rw [hc0, map_zero] at hc
    exact sub_eq_zero.mp hc.symm, by
    cases n with
    | zero => exact mayerVietoris_surjective_zero R hU hV hUV
    | succ m =>
        intro z
        have : Subsingleton (SingularHomology R (U ∩ V : Set (Bool × Y)) m) :=
          isEmpty_singularHomology_subsingleton R m
        have hz0 : mayerVietorisBoundary R hU hV hUV m z = 0 := Subsingleton.elim _ _
        exact (mayerVietoris_exact_right R hU hV hUV m z).mp hz0⟩
  let eF : Y ≃ₜ (U : Set (Bool × Y)) :=
    { toFun := fun y ↦ ⟨(false, y), rfl, trivial⟩
      invFun := fun x ↦ x.val.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨b, y⟩, hb, _⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · exact hb.symm
        · rfl
      continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _
      continuous_invFun := continuous_snd.comp continuous_subtype_val }
  let eT : Y ≃ₜ (V : Set (Bool × Y)) :=
    { toFun := fun y ↦ ⟨(true, y), rfl, trivial⟩
      invFun := fun x ↦ x.val.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨b, y⟩, hb, _⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · exact hb.symm
        · rfl
      continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _
      continuous_invFun := continuous_snd.comp continuous_subtype_val }
  ((homotopyEquivSingularHomologyEquiv R eF.toHomotopyEquiv n).prodCongr
    (homotopyEquivSingularHomologyEquiv R eT.toHomotopyEquiv n)).trans
    (LinearEquiv.ofBijective (mayerVietorisOut R U V n) hout)

/-- Pushing `boolProdSingularHomologyEquiv R Y n (a, b)` forward along
`Prod.snd : Bool × Y → Y` gives `a + b`. -/
theorem singularHomologyMap_snd_boolProd_equiv (R : Type) [CommRing R]
    (Y : Type) [TopologicalSpace Y] (n : ℕ) (a b : SingularHomology R Y n) :
    singularHomologyMap R ContinuousMap.snd n (boolProdSingularHomologyEquiv R Y n (a, b)) =
      a + b := by
  let U : Set (Bool × Y) := ({false} : Set Bool) ×ˢ Set.univ
  let V : Set (Bool × Y) := ({true} : Set Bool) ×ˢ Set.univ
  let eF : C(Y, (U : Set (Bool × Y))) :=
    ⟨fun y ↦ ⟨(false, y), rfl, trivial⟩,
      Continuous.subtype_mk (continuous_const.prodMk continuous_id) _⟩
  let eT : C(Y, (V : Set (Bool × Y))) :=
    ⟨fun y ↦ ⟨(true, y), rfl, trivial⟩,
      Continuous.subtype_mk (continuous_const.prodMk continuous_id) _⟩
  change singularHomologyMap R ContinuousMap.snd n
      (singularHomologyMap R (mvInclUToX U) n (singularHomologyMap R eF n a) +
        singularHomologyMap R (mvInclVToX V) n (singularHomologyMap R eT n b)) = a + b
  rw [map_add]
  have hF : (ContinuousMap.snd.comp (mvInclUToX U)).comp eF = ContinuousMap.id Y := rfl
  have hT : (ContinuousMap.snd.comp (mvInclVToX V)).comp eT = ContinuousMap.id Y := rfl
  have h1 : singularHomologyMap R ContinuousMap.snd n
      (singularHomologyMap R (mvInclUToX U) n (singularHomologyMap R eF n a)) = a := by
    have hm : singularHomologyMap R eF n ≫ singularHomologyMap R (mvInclUToX U) n ≫
        singularHomologyMap R ContinuousMap.snd n = 𝟙 _ := by
      rw [← singularHomologyMap_comp, ← singularHomologyMap_comp, hF, singularHomologyMap_id]
    simpa using congrArg (fun m ↦ m a) hm
  have h2 : singularHomologyMap R ContinuousMap.snd n
      (singularHomologyMap R (mvInclVToX V) n (singularHomologyMap R eT n b)) = b := by
    have hm : singularHomologyMap R eT n ≫ singularHomologyMap R (mvInclVToX V) n ≫
        singularHomologyMap R ContinuousMap.snd n = 𝟙 _ := by
      rw [← singularHomologyMap_comp, ← singularHomologyMap_comp, hT, singularHomologyMap_id]
    simpa using congrArg (fun m ↦ m b) hm
  rw [h1, h2]

/-- Projection `A × Y → Y` is a homotopy equivalence whenever `A` is contractible. -/
def prodContractibleSndHomotopyEquiv (A Y : Type) [TopologicalSpace A]
    [TopologicalSpace Y] [ContractibleSpace A] :
    ContinuousMap.HomotopyEquiv (A × Y) Y :=
  let eA := Classical.choice (ContractibleSpace.hequiv A Unit)
  let a₀ : A := eA.invFun ()
  let toFun : C(A × Y, Y) := ContinuousMap.snd
  let invFun : C(Y, A × Y) := ⟨fun y ↦ (a₀, y), continuous_const.prodMk continuous_id⟩
  { toFun := toFun
    invFun := invFun
    left_inv := by
      obtain ⟨HA⟩ := eA.left_inv
      exact ⟨{
        toFun := fun p ↦ (HA (p.1, p.2.1), p.2.2)
        continuous_toFun :=
          (HA.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd)
        map_zero_left := fun ⟨a, y⟩ ↦ Prod.ext (HA.map_zero_left a) rfl
        map_one_left := fun ⟨a, y⟩ ↦ Prod.ext (HA.map_one_left a) rfl }⟩
    right_inv := ContinuousMap.Homotopic.refl _ }

/-- Homeomorphism between `(S ×ˢ Set.univ : Set (A × B))` and `↥S × B`. -/
def prodSetUnivHomeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (S : Set A) :
    ↥(S ×ˢ (Set.univ : Set B)) ≃ₜ ↥S × B where
  toFun x := (⟨x.val.1, x.property.1⟩, x.val.2)
  invFun p := ⟨(p.1.val, p.2), p.1.property, trivial⟩
  left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  continuous_toFun :=
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) _

/-- Product of a homotopy equivalence `A ≃ₕ B` on the left with the identity on `Y`. -/
def homotopyEquivProdRight {A B Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv A B) :
    ContinuousMap.HomotopyEquiv (A × Y) (B × Y) where
  toFun := ⟨fun p ↦ (e.toFun p.1, p.2),
    (e.toFun.continuous.comp continuous_fst).prodMk continuous_snd⟩
  invFun := ⟨fun p ↦ (e.invFun p.1, p.2),
    (e.invFun.continuous.comp continuous_fst).prodMk continuous_snd⟩
  left_inv := by
    obtain ⟨HL⟩ := e.left_inv
    exact ⟨{
      toFun := fun p ↦ (HL (p.1, p.2.1), p.2.2)
      continuous_toFun :=
        (HL.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)
      map_zero_left := fun ⟨a, y⟩ ↦ Prod.ext (HL.map_zero_left a) rfl
      map_one_left := fun ⟨a, y⟩ ↦ Prod.ext (HL.map_one_left a) rfl }⟩
  right_inv := by
    obtain ⟨HR⟩ := e.right_inv
    exact ⟨{
      toFun := fun p ↦ (HR (p.1, p.2.1), p.2.2)
      continuous_toFun :=
        (HR.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)
      map_zero_left := fun ⟨b, y⟩ ↦ Prod.ext (HR.map_zero_left b) rfl
      map_one_left := fun ⟨b, y⟩ ↦ Prod.ext (HR.map_one_left b) rfl }⟩

/-- Künneth splitting for a product with `Circle`: for any commutative ring `R`, any space `Y`,
and any `n : ℕ`, `H_{n+1}(Circle × Y; R) ≃ₗ[R] H_{n+1}(Y; R) × H_n(Y; R)`. -/
def singularHomologyCircleProdSuccEquiv (R : Type) [CommRing R]
    (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    SingularHomology R (Circle × Y) (n + 1) ≃ₗ[R]
      SingularHomology R Y (n + 1) × SingularHomology R Y n := by
  let eCirc : (Circle × Y) ≃ₜ (EuclSphere 1 × Y) :=
    circleHomeomorphEuclSphereOne.prodCongr (Homeomorph.refl Y)
  suffices hS1 : SingularHomology R (EuclSphere 1 × Y) (n + 1) ≃ₗ[R]
      SingularHomology R Y (n + 1) × SingularHomology R Y n by
    exact (homotopyEquivSingularHomologyEquiv R eCirc.toHomotopyEquiv (n + 1)).trans hS1
  let X := EuclSphere 1 × Y
  let U : Set X := euclSphereLower 0 ×ˢ Set.univ
  let V : Set X := euclSphereUpper 0 ×ˢ Set.univ
  have hU : IsOpen U := (isOpen_euclSphereLower 0).prod isOpen_univ
  have hV : IsOpen V := (isOpen_euclSphereUpper 0).prod isOpen_univ
  have hUV : U ∪ V = Set.univ := by
    ext ⟨x, y⟩
    have hx : x ∈ euclSphereLower 0 ∪ euclSphereUpper 0 := by
      rw [euclSphereLower_union_upper 0]; trivial
    rcases hx with h1 | h2
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ⟨h1, trivial⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr ⟨h2, trivial⟩⟩
  haveI : ContractibleSpace (euclSphereLower 0 : Set (EuclSphere 1)) :=
    euclSphereLower_contractible 0
  haveI : ContractibleSpace (euclSphereUpper 0 : Set (EuclSphere 1)) :=
    euclSphereUpper_contractible 0
  let hEqU : ContinuousMap.HomotopyEquiv (U : Set X) Y :=
    (prodSetUnivHomeomorph (B := Y) (euclSphereLower 0)).toHomotopyEquiv.trans
      (prodContractibleSndHomotopyEquiv (euclSphereLower 0 : Set (EuclSphere 1)) Y)
  let hEqV : ContinuousMap.HomotopyEquiv (V : Set X) Y :=
    (prodSetUnivHomeomorph (B := Y) (euclSphereUpper 0)).toHomotopyEquiv.trans
      (prodContractibleSndHomotopyEquiv (euclSphereUpper 0 : Set (EuclSphere 1)) Y)
  let eU : ∀ m : ℕ, SingularHomology R (U : Set X) m ≃ₗ[R] SingularHomology R Y m :=
    fun m ↦ homotopyEquivSingularHomologyEquiv R hEqU m
  let eV : ∀ m : ℕ, SingularHomology R (V : Set X) m ≃ₗ[R] SingularHomology R Y m :=
    fun m ↦ homotopyEquivSingularHomologyEquiv R hEqV m
  let homeoUV : (U ∩ V : Set X) ≃ₜ
      ((euclSphereLower 0 ∩ euclSphereUpper 0 : Set (EuclSphere 1)) × Y) :=
    { toFun := fun x ↦ (⟨x.val.1, x.property.1.1, x.property.2.1⟩, x.val.2)
      invFun := fun p ↦
        ⟨(p.1.val, p.2), ⟨p.1.property.1, trivial⟩, ⟨p.1.property.2, trivial⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      continuous_toFun :=
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) _ }
  let hUVEq : ContinuousMap.HomotopyEquiv (U ∩ V : Set X) (Bool × Y) :=
    homeoUV.toHomotopyEquiv.trans
      (homotopyEquivProdRight
        ((euclSphereInterHomotopyEquiv 0).trans euclSphereZeroHomeomorphBool.toHomotopyEquiv))
  let eUV : ∀ m : ℕ,
      (SingularHomology R Y m × SingularHomology R Y m) ≃ₗ[R]
        SingularHomology R (U ∩ V : Set X) m :=
    fun m ↦ (boolProdSingularHomologyEquiv R Y m).trans
      (homotopyEquivSingularHomologyEquiv R hUVEq.symm m)
  have hpU_eq : hEqU.toFun = ContinuousMap.snd.comp (mvInclUToX U) := rfl
  have hpV_eq : hEqV.toFun = ContinuousMap.snd.comp (mvInclVToX V) := rfl
  have hmvIn_fst : ∀ (m : ℕ) (a b : SingularHomology R Y m),
      eU m (mayerVietorisIn R U V m (eUV m (a, b))).1 = a + b := by
    intro m a b
    have hcomp : (hEqU.toFun.comp (mvInclUVToU U V)).comp hUVEq.invFun = ContinuousMap.snd := by
      ext ⟨b', y⟩; rfl
    have hm : singularHomologyMap R hUVEq.invFun m ≫
        singularHomologyMap R (mvInclUVToU U V) m ≫ singularHomologyMap R hEqU.toFun m =
        singularHomologyMap R ContinuousMap.snd m := by
      rw [← singularHomologyMap_comp, ← singularHomologyMap_comp, hcomp]
    have hval := congrArg (fun f ↦ f (boolProdSingularHomologyEquiv R Y m (a, b))) hm
    change (singularHomologyMap R hUVEq.invFun m ≫ singularHomologyMap R (mvInclUVToU U V) m ≫
      singularHomologyMap R hEqU.toFun m) (boolProdSingularHomologyEquiv R Y m (a, b)) = a + b
    rw [hval]
    exact singularHomologyMap_snd_boolProd_equiv R Y m a b
  have hmvIn_snd : ∀ (m : ℕ) (a b : SingularHomology R Y m),
      eV m (mayerVietorisIn R U V m (eUV m (a, b))).2 = -(a + b) := by
    intro m a b
    have hcomp : (hEqV.toFun.comp (mvInclUVToV U V)).comp hUVEq.invFun = ContinuousMap.snd := by
      ext ⟨b', y⟩; rfl
    have hm : singularHomologyMap R hUVEq.invFun m ≫
        singularHomologyMap R (mvInclUVToV U V) m ≫ singularHomologyMap R hEqV.toFun m =
        singularHomologyMap R ContinuousMap.snd m := by
      rw [← singularHomologyMap_comp, ← singularHomologyMap_comp, hcomp]
    have hval := congrArg (fun f ↦ f (boolProdSingularHomologyEquiv R Y m (a, b))) hm
    change eV m (-singularHomologyMap R (mvInclUVToV U V) m
      (singularHomologyMap R hUVEq.invFun m (boolProdSingularHomologyEquiv R Y m (a, b)))) =
      -(a + b)
    rw [map_neg]
    congr 1
    change (singularHomologyMap R hUVEq.invFun m ≫ singularHomologyMap R (mvInclUVToV U V) m ≫
      singularHomologyMap R hEqV.toFun m) (boolProdSingularHomologyEquiv R Y m (a, b)) = a + b
    rw [hval]
    exact singularHomologyMap_snd_boolProd_equiv R Y m a b
  have hsnd_out : ∀ (u : SingularHomology R (U : Set X) (n + 1))
      (v : SingularHomology R (V : Set X) (n + 1)),
      singularHomologyMap R ContinuousMap.snd (n + 1) (mayerVietorisOut R U V (n + 1) (u, v)) =
        eU (n + 1) u + eV (n + 1) v := by
    intro u v
    rw [mayerVietorisOut_apply, map_add]
    have h1 : singularHomologyMap R (mvInclUToX U) (n + 1) ≫
        singularHomologyMap R ContinuousMap.snd (n + 1) =
        singularHomologyMap R hEqU.toFun (n + 1) := by
      rw [← singularHomologyMap_comp, ← hpU_eq]
    have h2 : singularHomologyMap R (mvInclVToX V) (n + 1) ≫
        singularHomologyMap R ContinuousMap.snd (n + 1) =
        singularHomologyMap R hEqV.toFun (n + 1) := by
      rw [← singularHomologyMap_comp, ← hpV_eq]
    have hu := congrArg (fun f ↦ f u) h1
    have hv := congrArg (fun f ↦ f v) h2
    exact congrArg₂ (· + ·) hu hv
  let pMap : SingularHomology R X (n + 1) →ₗ[R] SingularHomology R Y (n + 1) :=
    (singularHomologyMap R ContinuousMap.snd (n + 1)).hom
  let qMap : SingularHomology R X (n + 1) →ₗ[R] SingularHomology R Y n :=
    ((LinearMap.fst R (SingularHomology R Y n) (SingularHomology R Y n)).comp
      (eUV n).symm.toLinearMap).comp (mayerVietorisBoundary R hU hV hUV n)
  let Φ : SingularHomology R X (n + 1) →ₗ[R]
      SingularHomology R Y (n + 1) × SingularHomology R Y n :=
    pMap.prod qMap
  refine LinearEquiv.ofBijective Φ ⟨?_, ?_⟩
  · -- Injectivity of `Φ`.
    intro z₁ z₂ hz
    have h0 : Φ (z₁ - z₂) = 0 := by rw [map_sub, hz, sub_self]
    suffices hsub : z₁ - z₂ = 0 from sub_eq_zero.mp hsub
    set z := z₁ - z₂
    have hp0 : pMap z = 0 := congrArg Prod.fst h0
    have hq0 : qMap z = 0 := congrArg Prod.snd h0
    have hδ0 : mayerVietorisBoundary R hU hV hUV n z = 0 := by
      rcases hab : (eUV n).symm (mayerVietorisBoundary R hU hV hUV n z) with ⟨a, b⟩
      have hδeq : mayerVietorisBoundary R hU hV hUV n z = eUV n (a, b) := by
        rw [← hab, LinearEquiv.apply_symm_apply]
      have ha0 : a = 0 := by
        have hq : qMap z = a := by simp [qMap, hab]
        rw [← hq, hq0]
      have hin0 : mayerVietorisIn R U V n (eUV n (a, b)) = 0 := by
        rw [← hδeq]
        exact (mayerVietoris_exact_left R hU hV hUV n _).mpr ⟨z, rfl⟩
      have hsum : a + b = 0 := by
        have hf := congrArg (fun p ↦ eU n p.1) hin0
        rw [hmvIn_fst n a b] at hf
        simpa using hf
      have hb0 : b = 0 := by rw [ha0, zero_add] at hsum; exact hsum
      rw [hδeq, ha0, hb0]
      exact map_zero (eUV n)
    obtain ⟨⟨u, v⟩, huv⟩ := (mayerVietoris_exact_right R hU hV hUV n z).mp hδ0
    have hsum : eU (n + 1) u + eV (n + 1) v = 0 := by
      have hp := hsnd_out u v
      rw [huv] at hp
      exact hp.symm.trans hp0
    have heq : mayerVietorisIn R U V (n + 1) (eUV (n + 1) (eU (n + 1) u, 0)) = (u, v) := by
      apply Prod.ext
      · apply (eU (n + 1)).injective
        rw [hmvIn_fst (n + 1) (eU (n + 1) u) 0, add_zero]
      · apply (eV (n + 1)).injective
        rw [hmvIn_snd (n + 1) (eU (n + 1) u) 0, add_zero]
        exact (eq_neg_of_add_eq_zero_right hsum).symm
    rw [← huv]
    exact (mayerVietoris_exact_mid R hU hV hUV (n + 1) (u, v)).mpr
      ⟨eUV (n + 1) (eU (n + 1) u, 0), heq⟩
  · -- Surjectivity of `Φ`.
    rintro ⟨y₁, y₀⟩
    have hin0 : mayerVietorisIn R U V n (eUV n (y₀, -y₀)) = 0 := by
      apply Prod.ext
      · apply (eU n).injective
        rw [hmvIn_fst n y₀ (-y₀), add_neg_cancel, Prod.fst_zero, map_zero]
      · apply (eV n).injective
        rw [hmvIn_snd n y₀ (-y₀), add_neg_cancel, neg_zero, Prod.snd_zero, map_zero]
    obtain ⟨z₀, hz₀⟩ :=
      (mayerVietoris_exact_left R hU hV hUV n (eUV n (y₀, -y₀))).mp hin0
    let z := z₀ + mayerVietorisOut R U V (n + 1) ((eU (n + 1)).symm (y₁ - pMap z₀), 0)
    refine ⟨z, Prod.ext ?_ ?_⟩
    · change pMap z = y₁
      dsimp only [z, pMap]
      rw [map_add]
      change pMap z₀ + singularHomologyMap R ContinuousMap.snd (n + 1)
          (mayerVietorisOut R U V (n + 1) ((eU (n + 1)).symm (y₁ - pMap z₀), 0)) = y₁
      rw [hsnd_out, LinearEquiv.apply_symm_apply, map_zero, add_zero, add_sub_cancel]
    · change qMap z = y₀
      have hδout : mayerVietorisBoundary R hU hV hUV n
          (mayerVietorisOut R U V (n + 1) ((eU (n + 1)).symm (y₁ - pMap z₀), 0)) = 0 :=
        (mayerVietoris_exact_right R hU hV hUV n _).mpr ⟨_, rfl⟩
      simp only [z, qMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_add, hδout,
        map_zero, add_zero, hz₀, LinearEquiv.symm_apply_apply, LinearMap.fst_apply]

/-- Singular homology of the 2-torus `T² = Circle × Circle` with coefficients in any commutative
ring `R`: `H_0(T²; R) ≃ₗ[R] R`, `H_1(T²; R) ≃ₗ[R] R × R`, `H_2(T²; R) ≃ₗ[R] R`, and
`H_n(T²; R) = 0` for `n ≥ 3`. -/
def singularHomologyTorusEquiv (R : Type) [CommRing R] :
    PProd (SingularHomology R (Circle × Circle) 0 ≃ₗ[R] R)
      (PProd (SingularHomology R (Circle × Circle) 1 ≃ₗ[R] R × R)
        (PProd (SingularHomology R (Circle × Circle) 2 ≃ₗ[R] R)
          (∀ n : ℕ, 3 ≤ n → Subsingleton (SingularHomology R (Circle × Circle) n)))) :=
  haveI : PathConnectedSpace (EuclSphere 1) := euclSphere_pathConnected 0
  haveI : PathConnectedSpace Circle :=
    pathConnectedSpace_of_homotopyEquiv circleHomeomorphEuclSphereOne.toHomotopyEquiv
  let eC := singularHomologyCircleEquiv R
  ⟨pathConnectedSingularHomologyZeroEquiv R,
    ⟨(singularHomologyCircleProdSuccEquiv R Circle 0).trans (eC.2.1.prodCongr eC.1),
      ⟨(singularHomologyCircleProdSuccEquiv R Circle 1).trans
          ({ toFun := fun p ↦ eC.2.1 p.2
             map_add' := fun p q ↦ by simp
             map_smul' := fun r p ↦ by simp
             invFun := fun r ↦ (0, eC.2.1.symm r)
             left_inv := fun ⟨a, b⟩ ↦ by
               have : Subsingleton (SingularHomology R Circle 2) := eC.2.2 2 le_rfl
               exact Prod.ext (Subsingleton.elim 0 a) (eC.2.1.symm_apply_apply b)
             right_inv := fun r ↦ eC.2.1.apply_symm_apply r }),
        fun n hn ↦ by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have : Subsingleton (SingularHomology R Circle (m + 1)) := eC.2.2 (m + 1) (by omega)
          have : Subsingleton (SingularHomology R Circle m) := eC.2.2 m (by omega)
          exact (singularHomologyCircleProdSuccEquiv R Circle m).toEquiv.subsingleton⟩⟩⟩

end TorusHomology

end TopologyByExample
