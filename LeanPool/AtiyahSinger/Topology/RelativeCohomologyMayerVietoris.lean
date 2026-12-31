/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.RelativeCohomologySequence

/-!
# Mayer–Vietoris for the original relative singular cochains

Public module ID: M2065.

The diagonal-and-difference sequence of relative chains is split in each
individual degree: delete exactly the simplices lying in either subspace.
Dualizing those splittings gives the cochain Mayer–Vietoris sequence over
any commutative coefficient ring. The splitting is not asserted to commute
with the differential. The existing open-union excision comparison identifies
its first cohomology term with the cohomology of the actual union pair.

This is the ordinary singular-chain proof of relative Mayer–Vietoris,
Hatcher, Algebraic Topology, sections 2.1 and 3.1. It supplies the native
connecting morphisms needed for compact-support gluing.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial

universe u

variable (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The first difference component is the original union quotient. -/
theorem relative_mayerVietoris_difference_inl {Z : Type u} [TopologicalSpace Z]
    (U V : Set Z) :
    relativeSingularChainsProjection R U ≫ biprod.inl ≫
      (relativeSingularMayerVietorisShortComplex R U V).g =
        relativeUnionSingularChainsProjection R U V := by
  change cokernel.π (singularSubspaceChains R U) ≫ biprod.inl ≫ biprod.desc _ _ = _
  erw [biprod.inl_desc]
  exact cokernel.π_desc _ _ _

/-- The second difference component is the negative of the original union quotient. -/
theorem relative_mayerVietoris_difference_inr {Z : Type u} [TopologicalSpace Z]
    (U V : Set Z) :
    relativeSingularChainsProjection R V ≫ biprod.inr ≫
      (relativeSingularMayerVietorisShortComplex R U V).g =
        -relativeUnionSingularChainsProjection R U V := by
  change cokernel.π (singularSubspaceChains R V) ≫ biprod.inr ≫ biprod.desc _ (-_) = _
  erw [biprod.inr_desc, Preadditive.comp_neg]
  exact congrArg Neg.neg (cokernel.π_desc _ _ _)

/-- Dual of the actual relative diagonal-and-difference chain sequence. -/
def relativeSingularCochainMayerVietorisSequence (A B : Set X) :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ) :=
  (relativeSingularMayerVietorisShortComplex R A B).op.map (singularCochainDualFunctor R)

/-- The relative cochain Mayer–Vietoris sequence is short exact
over every commutative coefficient ring. -/
theorem shortExact_relativeSingularCochainMayerVietorisSequence (A B : Set X) :
    (relativeSingularCochainMayerVietorisSequence R A B).ShortExact := by
  classical
  let S := relativeSingularMayerVietorisShortComplex R A B
  apply shortExact_singularCochainDual_of_degreewiseSplit R S
  intro n
  let ev := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) n
  let D := S.map ev
  have hD : D.ShortExact :=
    (shortExact_relativeSingularMayerVietorisShortComplex R A B).map_of_exact ev
  let C := singularChains R X
  let Q := relativeUnionSingularChainsProjection R A B
  let inc (U : Set X) := TopCat.toSSet.map
    (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)))
  let J (U : Set X) := Set.range ((inc U).app (op ⦋n⦌))
  -- On the free simplex generators, retain just the complement of both subspace images.
  let P : C.X n ⟶ C.X n := Sigma.desc fun σ ↦
    if σ ∈ J A ∪ J B then 0 else (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ
  have hP (σ : (TopCat.toSSet.obj (TopCat.of X)).obj (op ⦋n⦌)) :
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ P =
        if σ ∈ J A ∪ J B then 0 else
          (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ := Sigma.ι_comp_desc _ _
  have hkill (U : Set X) (hU : J U ⊆ J A ∪ J B) :
      (singularSubspaceChains R U).f n ≫ P = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    change (TopCat.toSSet.obj (TopCat.of U)).ιChainComplex σ ≫
      (SSet.chainComplexMap (inc U) (singularCoefficient R)).f n ≫ P = _
    rw [← Category.assoc, SSet.ι_chainComplexMap_f, hP]
    simp only [hU ⟨σ, rfl⟩, ↓reduceIte]
    symm
    exact comp_zero
  have hkillA := hkill A Set.subset_union_left
  have hkillB := hkill B Set.subset_union_right
  have hkillSum : (singularSubspaceSumChains R A B).f n ≫ P = 0 := by
    have hsum := congrArg (fun f ↦ f.f n)
      (biprod.desc_eq (f := singularSubspaceChains R A) (g := singularSubspaceChains R B))
    change (singularSubspaceSumChains R A B).f n = _ at hsum
    rw [hsum]
    change ((biprod.fst : singularChains R A ⊞ singularChains R B ⟶
      singularChains R A).f n ≫ (singularSubspaceChains R A).f n +
      (biprod.snd : singularChains R A ⊞ singularChains R B ⟶
      singularChains R B).f n ≫ (singularSubspaceChains R B).f n) ≫ P = 0
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, hkillA, hkillB]
    simp
  have hquot (U : Set X) (hU : U = A ∨ U = B) :
      (singularSubspaceChains R U).f n ≫ Q.f n = 0 := by
    rcases hU with hU | hU
    · subst U
      have h := congrArg (fun f ↦
        (biprod.inl : singularChains R A ⟶ singularChains R A ⊞ singularChains R B) ≫ f)
        (show singularSubspaceSumChains R A B ≫ Q = 0 from cokernel.condition _)
      rw [← Category.assoc] at h
      change (biprod.inl ≫ biprod.desc (singularSubspaceChains R A)
        (singularSubspaceChains R B)) ≫ Q = _ at h
      rw [biprod.inl_desc, comp_zero] at h
      exact congrArg (fun f ↦ f.f n) h
    · subst U
      have h := congrArg (fun f ↦
        (biprod.inr : singularChains R B ⟶ singularChains R A ⊞ singularChains R B) ≫ f)
        (show singularSubspaceSumChains R A B ≫ Q = 0 from cokernel.condition _)
      rw [← Category.assoc] at h
      change (biprod.inr ≫ biprod.desc (singularSubspaceChains R A)
        (singularSubspaceChains R B)) ≫ Q = _ at h
      rw [biprod.inr_desc, comp_zero] at h
      exact congrArg (fun f ↦ f.f n) h
  have hfix : P ≫ Q.f n = Q.f n := by
    apply SSet.chainComplex_hom_ext
    intro σ
    erw [← Category.assoc, hP]
    by_cases hσ : σ ∈ J A ∪ J B
    · erw [ite_eq_left hσ, zero_comp]
      rcases hσ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
      · have h := congrArg (fun f ↦
          (TopCat.toSSet.obj (TopCat.of A)).ιChainComplex τ ≫ f) (hquot A (Or.inl rfl))
        change (TopCat.toSSet.obj (TopCat.of A)).ιChainComplex τ ≫
          (SSet.chainComplexMap (inc A) (singularCoefficient R)).f n ≫ Q.f n = _ at h
        erw [← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero] at h
        exact h.symm
      · have h := congrArg (fun f ↦
          (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex τ ≫ f) (hquot B (Or.inr rfl))
        change (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex τ ≫
          (SSet.chainComplexMap (inc B) (singularCoefficient R)).f n ≫ Q.f n = _ at h
        erw [← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero] at h
        exact h.symm
    · exact congrArg (fun f ↦ f ≫ Q.f n) (ite_eq_right hσ)
  -- Descend that degreewise projection through precisely the original sum quotient.
  let colim := isColimitOfHasCokernelOfPreservesColimit ev (singularSubspaceSumChains R A B)
  let sectionQ := CokernelCofork.IsColimit.desc' colim P hkillSum
  have hsectionQ : Q.f n ≫ sectionQ.val = P := sectionQ.property
  have hleft : relativeSingularChainsProjection R A ≫
      (biprod.inl : relativeSingularChains R A ⟶
        relativeSingularChains R A ⊞ relativeSingularChains R B) ≫ S.g = Q := by
    exact relative_mayerVietoris_difference_inl R A B
  let s : D.X₃ ⟶ D.X₂ := sectionQ.val ≫ (relativeSingularChainsProjection R A).f n ≫
    (biprod.inl : relativeSingularChains R A ⟶
      relativeSingularChains R A ⊞ relativeSingularChains R B).f n
  have hs : s ≫ D.g = 𝟙 _ := by
    apply (cancel_epi (Q.f n)).mp
    change Q.f n ≫ (sectionQ.val ≫ (relativeSingularChainsProjection R A).f n ≫
      (biprod.inl : relativeSingularChains R A ⟶
        relativeSingularChains R A ⊞ relativeSingularChains R B).f n) ≫ S.g.f n = _
    have hleftn := congrArg (fun f ↦ ev.map f) hleft
    simp only [Functor.map_comp] at hleftn
    change (relativeSingularChainsProjection R A).f n ≫
      (biprod.inl : relativeSingularChains R A ⟶
        relativeSingularChains R A ⊞ relativeSingularChains R B).f n ≫ S.g.f n = Q.f n at hleftn
    have hcompose : Q.f n ≫ (sectionQ.val ≫ (relativeSingularChainsProjection R A).f n ≫
        (biprod.inl : relativeSingularChains R A ⟶
          relativeSingularChains R A ⊞ relativeSingularChains R B).f n) ≫ S.g.f n =
        Q.f n ≫ sectionQ.val ≫ Q.f n := by
      let l := (relativeSingularChainsProjection R A).f n
      let i := (biprod.inl : relativeSingularChains R A ⟶
        relativeSingularChains R A ⊞ relativeSingularChains R B).f n
      let g := S.g.f n
      have ha : (sectionQ.val ≫ l ≫ i) ≫ g = sectionQ.val ≫ l ≫ i ≫ g :=
        (Category.assoc sectionQ.val (l ≫ i) g).trans
          (congrArg (sectionQ.val ≫ ·) (Category.assoc l i g))
      exact (congrArg (Q.f n ≫ ·) ha).trans
        (congrArg (fun f ↦ Q.f n ≫ sectionQ.val ≫ f) hleftn)
    exact hcompose.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun f ↦ f ≫ Q.f n) hsectionQ).trans
        (hfix.trans (Category.comp_id _).symm)))
  -- The split chain sequence dualizes in reverse order; no exactness of arbitrary duals is used.
  exact ShortComplex.Splitting.ofExactOfSection D hD.exact s hs hD.mono_f


/-- The first diagonal component is the quotient to the first relative complex. -/
theorem relative_mayerVietoris_diagonal_fst {Z : Type u} [TopologicalSpace Z]
    (U V : Set Z) :
    relativeSingularChainsProjection R (U ∩ V) ≫
      (relativeSingularMayerVietorisShortComplex R U V).f ≫ biprod.fst =
        relativeSingularChainsProjection R U := by
  simp [relativeSingularMayerVietorisShortComplex, relativeSingularChainsFunctor,
    relativeSingularChainsMap, relativeSingularChainsProjection]

/-- The second diagonal component is the quotient to the second relative complex. -/
theorem relative_mayerVietoris_diagonal_snd {Z : Type u} [TopologicalSpace Z]
    (U V : Set Z) :
    relativeSingularChainsProjection R (U ∩ V) ≫
      (relativeSingularMayerVietorisShortComplex R U V).f ≫ biprod.snd =
        relativeSingularChainsProjection R V := by
  simp [relativeSingularMayerVietorisShortComplex, relativeSingularChainsFunctor,
    relativeSingularChainsMap, relativeSingularChainsProjection]

private theorem diagonal_natural_of_quotient {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C]
    {X Y A B A' B' J J' : C} (F : X ⟶ Y) (a : A ⟶ A') (b : B ⟶ B') (c : J ⟶ J')
    (qa : X ⟶ A) (qb : X ⟶ B) (qj : X ⟶ J) [Epi qj]
    (qa' : Y ⟶ A') (qb' : Y ⟶ B') (qj' : Y ⟶ J')
    (s : J ⟶ A ⊞ B) (t : J' ⟶ A' ⊞ B')
    (ha : qa ≫ a = F ≫ qa') (hb : qb ≫ b = F ≫ qb') (hj : qj ≫ c = F ≫ qj')
    (hsa : qj ≫ s ≫ biprod.fst = qa) (hsb : qj ≫ s ≫ biprod.snd = qb)
    (hta : qj' ≫ t ≫ biprod.fst = qa') (htb : qj' ≫ t ≫ biprod.snd = qb') :
    c ≫ t = s ≫ biprod.map a b := by
  apply biprod.hom_ext
  · apply (cancel_epi qj).mp
    rw [Category.assoc, ← Category.assoc qj c, hj, Category.assoc, hta,
      Category.assoc, biprod.map_fst]
    simpa only [Category.assoc] using ((congrArg (· ≫ a) hsa).trans ha).symm
  · apply (cancel_epi qj).mp
    rw [Category.assoc, ← Category.assoc qj c, hj, Category.assoc, htb,
      Category.assoc, biprod.map_snd]
    simpa only [Category.assoc] using ((congrArg (· ≫ b) hsb).trans hb).symm

private theorem difference_natural_of_quotient {C : Type*} [Category C]
    [Preadditive C] [HasBinaryBiproducts C]
    {X Y A B A' B' J J' : C} (F : X ⟶ Y) (a : A ⟶ A') (b : B ⟶ B') (c : J ⟶ J')
    (qa : X ⟶ A) (qb : X ⟶ B) (qj : X ⟶ J) [Epi qa] [Epi qb]
    (qa' : Y ⟶ A') (qb' : Y ⟶ B') (qj' : Y ⟶ J')
    (s : A ⊞ B ⟶ J) (t : A' ⊞ B' ⟶ J')
    (ha : qa ≫ a = F ≫ qa') (hb : qb ≫ b = F ≫ qb') (hj : qj ≫ c = F ≫ qj')
    (hsa : qa ≫ biprod.inl ≫ s = qj) (hsb : qb ≫ biprod.inr ≫ s = -qj)
    (hta : qa' ≫ biprod.inl ≫ t = qj') (htb : qb' ≫ biprod.inr ≫ t = -qj') :
    biprod.map a b ≫ t = s ≫ c := by
  apply biprod.hom_ext'
  · apply (cancel_epi qa).mp
    rw [biprod.inl_map_assoc, ← Category.assoc qa a, ha, Category.assoc, hta]
    simpa only [Category.assoc] using ((congrArg (· ≫ c) hsa).trans hj).symm
  · apply (cancel_epi qb).mp
    rw [biprod.inr_map_assoc, ← Category.assoc qb b, hb, Category.assoc, htb,
      Preadditive.comp_neg]
    have h := congrArg (· ≫ c) hsb
    rw [Preadditive.neg_comp, hj] at h
    simpa only [Category.assoc] using h.symm

/-- Naturality of the diagonal follows from the three original quotient squares. -/
theorem relative_mayerVietoris_diagonal_natural {Y : Type u} [TopologicalSpace Y]
    {A B : Set X} {A' B' : Set Y} (F : singularChains R X ⟶ singularChains R Y)
    (a : relativeSingularChains R A ⟶ relativeSingularChains R A')
    (b : relativeSingularChains R B ⟶ relativeSingularChains R B')
    (c : relativeSingularChains R (A ∩ B) ⟶ relativeSingularChains R (A' ∩ B'))
    (hqa : relativeSingularChainsProjection R A ≫ a = F ≫ relativeSingularChainsProjection R A')
    (hqb : relativeSingularChainsProjection R B ≫ b = F ≫ relativeSingularChainsProjection R B')
    (hqc : relativeSingularChainsProjection R (A ∩ B) ≫ c =
      F ≫ relativeSingularChainsProjection R (A' ∩ B')) :
    c ≫ (relativeSingularMayerVietorisShortComplex R A' B').f =
      (relativeSingularMayerVietorisShortComplex R A B).f ≫ biprod.map a b := by
  exact diagonal_natural_of_quotient F a b c
    (relativeSingularChainsProjection R A) (relativeSingularChainsProjection R B)
    (relativeSingularChainsProjection R (A ∩ B))
    (relativeSingularChainsProjection R A') (relativeSingularChainsProjection R B')
    (relativeSingularChainsProjection R (A' ∩ B')) _ _ hqa hqb hqc
    (relative_mayerVietoris_diagonal_fst R A B) (relative_mayerVietoris_diagonal_snd R A B)
    (relative_mayerVietoris_diagonal_fst R A' B') (relative_mayerVietoris_diagonal_snd R A' B')

/-- Naturality of the difference retains the signs of both original quotient components. -/
theorem relative_mayerVietoris_difference_natural {Y : Type u} [TopologicalSpace Y]
    {A B : Set X} {A' B' : Set Y} (F : singularChains R X ⟶ singularChains R Y)
    (a : relativeSingularChains R A ⟶ relativeSingularChains R A')
    (b : relativeSingularChains R B ⟶ relativeSingularChains R B')
    (C : relativeUnionSingularChains R A B ⟶ relativeUnionSingularChains R A' B')
    (hqa : relativeSingularChainsProjection R A ≫ a = F ≫ relativeSingularChainsProjection R A')
    (hqb : relativeSingularChainsProjection R B ≫ b = F ≫ relativeSingularChainsProjection R B')
    (hqC : relativeUnionSingularChainsProjection R A B ≫ C =
      F ≫ relativeUnionSingularChainsProjection R A' B') :
    biprod.map a b ≫ (relativeSingularMayerVietorisShortComplex R A' B').g =
      (relativeSingularMayerVietorisShortComplex R A B).g ≫ C := by
  exact difference_natural_of_quotient F a b C
    (relativeSingularChainsProjection R A) (relativeSingularChainsProjection R B)
    (relativeUnionSingularChainsProjection R A B)
    (relativeSingularChainsProjection R A') (relativeSingularChainsProjection R B')
    (relativeUnionSingularChainsProjection R A' B') _ _ hqa hqb hqC
    (relative_mayerVietoris_difference_inl R A B) (relative_mayerVietoris_difference_inr R A B)
    (relative_mayerVietoris_difference_inl R A' B') (relative_mayerVietoris_difference_inr R A' B')

/-- An actual map of two subspace pairs gives a map of their original Mayer–Vietoris sequences.
Dualizing this map supplies naturality of the connecting maps, including support enlargement. -/
def relativeSingularMayerVietorisMap {Y : Type u} [TopologicalSpace Y]
    (f : C(X, Y)) {A B : Set X} {A' B' : Set Y}
    (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B') :
    relativeSingularMayerVietorisShortComplex R A B ⟶
      relativeSingularMayerVietorisShortComplex R A' B' := by
  let F := (singularChainsFunctor R).map (TopCat.ofHom f)
  let fA : C(A, A') := ⟨fun x ↦ ⟨f x.val, hfA x.property⟩,
    (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let fB : C(B, B') := ⟨fun x ↦ ⟨f x.val, hfB x.property⟩,
    (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let FA := (singularChainsFunctor R).map (TopCat.ofHom fA)
  let FB := (singularChainsFunctor R).map (TopCat.ofHom fB)
  have hA : singularSubspaceChains R A ≫ F = FA ≫ singularSubspaceChains R A' := by
    simp only [F, FA, singularSubspaceChains, ← Functor.map_comp]
    rfl
  have hB : singularSubspaceChains R B ≫ F = FB ≫ singularSubspaceChains R B' := by
    simp only [F, FB, singularSubspaceChains, ← Functor.map_comp]
    rfl
  -- Both quotient maps come from the same ambient chain map, before any dualization.
  let C := cokernel.map (singularSubspaceSumChains R A B)
    (singularSubspaceSumChains R A' B') (biprod.map FA FB) F (by
      apply biprod.hom_ext'
      · simpa only [singularSubspaceSumChains, biprod.inl_desc_assoc,
          biprod.inl_map_assoc, biprod.inl_desc, Category.assoc] using hA.symm
      · simpa only [singularSubspaceSumChains, biprod.inr_desc_assoc,
          biprod.inr_map_assoc, biprod.inr_desc, Category.assoc] using hB.symm)
  let a := relativeSingularChainsMap R f hfA
  let b := relativeSingularChainsMap R f hfB
  let c := relativeSingularChainsMap R f
    (A := A ∩ B) (B := A' ∩ B') (fun _ hx ↦ ⟨hfA hx.1, hfB hx.2⟩)
  have hqa : relativeSingularChainsProjection R A ≫ a =
      F ≫ relativeSingularChainsProjection R A' := by
    simp [a, F, relativeSingularChainsMap, relativeSingularChainsProjection]
  have hqb : relativeSingularChainsProjection R B ≫ b =
      F ≫ relativeSingularChainsProjection R B' := by
    simp [b, F, relativeSingularChainsMap, relativeSingularChainsProjection]
  have hqc : relativeSingularChainsProjection R (A ∩ B) ≫ c =
      F ≫ relativeSingularChainsProjection R (A' ∩ B') := by
    simp [c, F, relativeSingularChainsMap, relativeSingularChainsProjection]
  have hqC : relativeUnionSingularChainsProjection R A B ≫ C =
      F ≫ relativeUnionSingularChainsProjection R A' B' := by
    simp [C]
  exact {
    τ₁ := c
    τ₂ := biprod.map a b
    τ₃ := C
    comm₁₂ := relative_mayerVietoris_diagonal_natural R F a b c hqa hqb hqc
    comm₂₃ := relative_mayerVietoris_difference_natural R F a b C hqa hqb hqC }


end AtiyahSinger
