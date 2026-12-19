/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.HermitianCompactness
public import LeanPool.AtiyahSinger.Topology.HermitianMetricPullback
public import LeanPool.AtiyahSinger.Topology.ProjectiveLineExtension
public import LeanPool.AtiyahSinger.Topology.ProjectiveStableDegreeDetection

/-!
# Detection after extending a finite family of actual complex lines

Public module ID: M2023.

Over a compact Hausdorff base and in a specified even degree, successive
projectivizations of a line plus a sufficiently large trivial complement extend
a finite family of actual line bundles to a compact Hausdorff common space.
Their specified sections recover the original lines by actual pullback Isos.
If a rational class in that degree is annihilated by the product of the extended
first Chern classes, its restriction along the common section vanishes.

The proof cancels the newest projective root in its stable degree range and
then pulls back along that same section before treating the preceding root.
It never cancels an Euler class on the original base or assumes injectivity
of an earlier root after a later projectivization.

Source: the projective bundle theorem and its stable-degree splitting argument,
Hatcher, Vector Bundles and K-Theory, Section 3.1; SG III.11--III.12.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle CategoryTheory

universe u

attribute [local instance] sumTopology isFiniteRank_sum trivialTopology isFiniteRank_trivial
  isFiniteRank_pullback hermitianProjectiveTopology hermitianProjectiveLineTopology
  isFiniteRank_hermitianProjectiveLine

-- The finite tower retains dependent original norm and topology witnesses in every pullback.
private abbrev projectiveLineNormedSpace {X : Type u} [TopologicalSpace X] (r : ℕ)
    (E : X → Type u) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    (h : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      ContinuousHermitianMetric E) (z : HermitianProjectiveBundle r E h) :
    NormedSpace ℂ (HermitianProjectiveLine r E h z) :=
  SubmoduleClass.toNormedSpace (LinearMap.range z.2.val.toLinearMap)

private theorem iteratedPullback_lineIso {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Z → Type u) (B : Y → Type u) (C : X → Type u)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)] [TopologicalSpace (TotalSpace Unit A)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [TopologicalSpace (TotalSpace Unit B)]
    [∀ x, AddCommGroup (C x)] [∀ x, Module ℂ (C x)] [TopologicalSpace (TotalSpace Unit C)]
    (q : C(Y, Z)) (s : C(X, Y))
    (i : Iso ((q : Y → Z) *ᵖ A) B) (j : Iso ((s : X → Y) *ᵖ B) C) :
    Nonempty (Iso ((q.comp s : C(X, Z)) *ᵖ A) C) :=
  ⟨((pullbackCompIso (E := A) q s).symm.trans (i.pullback s)).trans j⟩

private theorem product_roots_eq_zero_of_last_root {Q : Type u} [TopologicalSpace Q]
    (r k : ℕ) (roots : Fin r → singularCohomology ℚ Q 2) (t : singularCohomology ℚ Q 2)
    (hcancel : Function.Injective ((singularCohomologyEvenCup ℚ Q (r + k) 1).flip t))
    (a : singularCohomology ℚ Q (2 * k))
    (ha : singularEvenCohomologyOf ℚ Q 1 t *
      (∏ i : Fin r, singularEvenCohomologyOf ℚ Q 1 (roots i)) *
        singularEvenCohomologyOf ℚ Q k a = 0) :
    (∏ i : Fin r, singularEvenCohomologyOf ℚ Q 1 (roots i)) *
      singularEvenCohomologyOf ℚ Q k a = 0 := by
  let c := singularCohomologyElementarySymmetric ℚ Q (List.ofFn roots) r
  let z := singularCohomologyEvenCup ℚ Q r k c a
  have hc : singularEvenCohomologyOf ℚ Q r c =
      ∏ i : Fin r, singularEvenCohomologyOf ℚ Q 1 (roots i) := by
    rw [singularEvenCohomologyOf_elementarySymmetric, ← Fin.univ_val_map,
      Multiset.map_map, Finset.esymm_map_val]
    have hp : (Finset.univ : Finset (Fin r)).powersetCard r = {Finset.univ} := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.powersetCard_self (Finset.univ : Finset (Fin r)))
    rw [hp, Finset.sum_singleton]
    rfl
  have hz : singularEvenCohomologyOf ℚ Q (r + k) z =
      (∏ i : Fin r, singularEvenCohomologyOf ℚ Q 1 (roots i)) *
        singularEvenCohomologyOf ℚ Q k a := by
    rw [singularEvenCohomologyOf_cup, hc]
  have hzt : singularCohomologyEvenCup ℚ Q (r + k) 1 z t = 0 := by
    apply singularEvenCohomologyOf_injective ℚ Q (r + k + 1)
    rw [singularEvenCohomologyOf_cup, map_zero, hz]
    rwa [mul_comm _ (singularEvenCohomologyOf ℚ Q 1 t), ← mul_assoc]
  have hz0 : z = 0 := hcancel (hzt.trans (map_zero _).symm)
  exact hz.symm.trans ((congrArg (singularEvenCohomologyOf ℚ Q (r + k)) hz0).trans (map_zero _))

private theorem pullback_zero_of_detectingRoots {X Y Q : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q]
    (r k : ℕ) (s : C(X, Y)) (sectionMap : C(Y, Q))
    (roots : Fin r → singularCohomology ℚ Q 2)
    (previousRoots : Fin r → singularCohomology ℚ Y 2)
    (hroot : ∀ i, singularEvenCohomologyPullback ℚ sectionMap
      (singularEvenCohomologyOf ℚ Q 1 (roots i)) =
        singularEvenCohomologyOf ℚ Y 1 (previousRoots i))
    (hdet : ∀ b : singularCohomology ℚ Y (2 * k),
      (∏ i, singularEvenCohomologyOf ℚ Y 1 (previousRoots i)) *
          singularEvenCohomologyOf ℚ Y k b = 0 →
        singularCohomologyPullback ℚ s (2 * k) b = 0)
    (a : singularCohomology ℚ Q (2 * k))
    (ha : (∏ i, singularEvenCohomologyOf ℚ Q 1 (roots i)) *
      singularEvenCohomologyOf ℚ Q k a = 0) :
    singularCohomologyPullback ℚ (sectionMap.comp s) (2 * k) a = 0 := by
  have hback := congrArg (singularEvenCohomologyPullback ℚ sectionMap) ha
  rw [map_mul, map_prod, map_zero, singularEvenCohomologyPullback_of] at hback
  simp_rw [hroot] at hback
  have hs0 := hdet (singularCohomologyPullback ℚ sectionMap (2 * k) a) hback
  have hcomp := congrArg (fun f ↦ f a)
    ((singularCohomologyFunctor ℚ (2 * k)).map_comp
      (TopCat.ofHom sectionMap).op (TopCat.ofHom s).op)
  exact hcomp.trans hs0

-- Cancel the new root before pulling the surviving product back along the section.
private theorem pullback_zero_of_detectingRoots_succ {X Y Q : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q]
    (r k : ℕ) (s : C(X, Y)) (sectionMap : C(Y, Q))
    (roots : Fin (r + 1) → singularCohomology ℚ Q 2)
    (previousRoots : Fin r → singularCohomology ℚ Y 2)
    (hcancel : Function.Injective ((singularCohomologyEvenCup ℚ Q (r + k) 1).flip (roots 0)))
    (hroot : ∀ i : Fin r, singularEvenCohomologyPullback ℚ sectionMap
      (singularEvenCohomologyOf ℚ Q 1 (roots i.succ)) =
        singularEvenCohomologyOf ℚ Y 1 (previousRoots i))
    (hdet : ∀ b : singularCohomology ℚ Y (2 * k),
      (∏ i, singularEvenCohomologyOf ℚ Y 1 (previousRoots i)) *
          singularEvenCohomologyOf ℚ Y k b = 0 →
        singularCohomologyPullback ℚ s (2 * k) b = 0)
    (a : singularCohomology ℚ Q (2 * k))
    (ha : (∏ i, singularEvenCohomologyOf ℚ Q 1 (roots i)) *
      singularEvenCohomologyOf ℚ Q k a = 0) :
    singularCohomologyPullback ℚ (sectionMap.comp s) (2 * k) a = 0 := by
  rw [Fin.prod_univ_succ] at ha
  exact pullback_zero_of_detectingRoots r k s sectionMap (fun i ↦ roots i.succ)
    previousRoots hroot hdet a
    (product_roots_eq_zero_of_last_root r k (fun i ↦ roots i.succ) (roots 0) hcancel a ha)

private theorem rationalChernRoot_pullback_eq_of_iso {Q Y : Type u}
    [TopologicalSpace Q] [TopologicalSpace Y]
    (P : Q → Type u) [∀ z, NormedAddCommGroup (P z)] [∀ z, NormedSpace ℂ (P z)]
    [TopologicalSpace (TotalSpace Unit P)] [IsFiniteRank P]
    (hP : ∀ z, Module.finrank ℂ (P z) = 1) (f : C(Y, Q))
    {M : Y → Type u} [∀ y, NormedAddCommGroup (M y)] [∀ y, NormedSpace ℂ (M y)]
    [TopologicalSpace (TotalSpace Unit M)] [IsFiniteRank M]
    (hM : ∀ y, Module.finrank ℂ (M y) = 1) (e : Iso ((f : Y → Q) *ᵖ P) M) :
    singularEvenCohomologyPullback ℚ f
      (singularEvenCohomologyOf ℚ Q 1
        (singularCohomologyRationalization Q 2 (firstChernClass P hP))) =
      singularEvenCohomologyOf ℚ Y 1
        (singularCohomologyRationalization Y 2 (firstChernClass M hM)) := by
  let : ∀ y, NormedAddCommGroup (((f : Y → Q) *ᵖ P) y) :=
    fun y ↦ inferInstanceAs (NormedAddCommGroup (P (f y)))
  let : ∀ y, NormedSpace ℂ (((f : Y → Q) *ᵖ P) y) :=
    fun y ↦ inferInstanceAs (NormedSpace ℂ (P (f y)))
  have hchern := (firstChernClass_pullback P hP f).symm.trans
    (firstChernClass_eq_of_iso ((f : Y → Q) *ᵖ P) (fun y ↦ hP (f y)) hM e)
  let c := firstChernClass P hP
  have hcoeff := singularCohomologyRationalization_naturality f 2 c
  exact (singularEvenCohomologyPullback_of ℚ f 1 (singularCohomologyRationalization Q 2 c)).trans
    (congrArg (singularEvenCohomologyOf ℚ Y 1)
      (hcoeff.symm.trans (congrArg (singularCohomologyRationalization Y 2) hchern)))

/-- A finite actual line family admits a common section detecting classes after its root product. -/
theorem exists_projectiveSplitDetection (r k : ℕ)
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (L : Fin r → X → Type u)
    [∀ i x, NormedAddCommGroup (L i x)] [∀ i x, NormedSpace ℂ (L i x)]
    [∀ i, TopologicalSpace (TotalSpace Unit (L i))] [∀ i, IsFiniteRank (L i)]
    (hL : ∀ i, ContinuousHermitianMetric (L i))
    (hline : ∀ i x, Module.finrank ℂ (L i x) = 1) :
    ∃ (Q : TopCat.{u}) (_ : CompactSpace Q) (_ : T2Space Q)
      (M : Fin r → Q → Type u) (normM : ∀ i y, NormedAddCommGroup (M i y)),
      letI := normM
      ∃ spaceM : ∀ i y, NormedSpace ℂ (M i y),
        letI := spaceM
        ∃ topologyM : ∀ i, TopologicalSpace (TotalSpace Unit (M i)),
          letI := topologyM
          ∃ finiteM : ∀ i, IsFiniteRank (M i),
            letI := finiteM
            ∃ (_hM : ∀ i, ContinuousHermitianMetric (M i))
              (hlineM : ∀ i y, Module.finrank ℂ (M i y) = 1)
              (p : C(Q, X)) (s : C(X, Q)),
              p.comp s = ContinuousMap.id X ∧
              (∀ i, Nonempty (Iso ((s : X → Q) *ᵖ (M i)) (L i))) ∧
              ∀ a : singularCohomology ℚ Q (2 * k),
                (∏ i : Fin r, singularEvenCohomologyOf ℚ Q 1
                    (singularCohomologyRationalization Q 2 (firstChernClass (M i) (hlineM i)))) *
                    singularEvenCohomologyOf ℚ Q k a = 0 →
                  singularCohomologyPullback ℚ s (2 * k) a = 0 := by
  classical
  induction r generalizing X with
  | zero =>
    let M : Fin 0 → X → Type u := L
    refine ⟨TopCat.of X, inferInstance, inferInstance, M, inferInstance, inferInstance,
      inferInstance, inferInstance, hL, hline, ContinuousMap.id X, ContinuousMap.id X,
      rfl, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro a ha
      have hz : a = 0 := by
        apply singularEvenCohomologyOf_injective ℚ X k
        rw [map_zero]
        simpa using ha
      rw [hz, map_zero]
  -- Check the successor construction separately from the induction recursor.
  | succ r ih => as_aux_lemma =>
    obtain ⟨Y, cY, tY, M, nM, sM, τM, fM, hM, hm, p, s, hps, hiso, hdet⟩ :=
      ih (fun i ↦ L i.succ) (fun i ↦ hL i.succ) (fun i ↦ hline i.succ)
    let := cY
    let := tY
    let := nM
    let := sM
    let := τM
    let := fM
    -- Extend the remaining original line over the same previously constructed space.
    let nL : ∀ i x, NormedAddCommGroup (L i x) := inferInstance
    let sL : ∀ i x, NormedSpace ℂ (L i x) := inferInstance
    let A := (p : Y → X) *ᵖ (L 0)
    let : ∀ y, NormedAddCommGroup (A y) := fun y ↦ nL 0 (p y)
    let : ∀ y, NormedSpace ℂ (A y) := fun y ↦ sL 0 (p y)
    let finiteRankA : IsFiniteRank A := isFiniteRank_pullback (E := L 0) p
    let hA := (hL 0).pullback p
    let N := k + r + 1
    let U := Bundle.Trivial Y (ULift.{u} (EuclideanSpace ℂ (Fin N)))
    let := modelTopology (ULift.{u} (EuclideanSpace ℂ (Fin N))) U
    let := isFiniteRank_model (ULift.{u} (EuclideanSpace ℂ (Fin N))) U
    let hU : ContinuousHermitianMetric U := (nonempty_continuousHermitianMetric U).some
    have hAline : ∀ y, Module.finrank ℂ (A y) = 1 := fun y ↦ hline 0 (p y)
    have hUrank : ∀ y, Module.finrank ℂ (U y) = N := by
      intro y
      exact ULift.moduleEquiv.finrank_eq.trans finrank_euclideanSpace_fin
    obtain ⟨b, v, qsection, hqsection, ⟨eA⟩⟩ :=
      @exists_hermitianProjective_sum_line_section Y _ A U _ _ _ _ _ finiteRankA _ _ N
        hA hU hAline hUrank
    let D := A ×ᵇ U
    let V := EuclideanSpace ℂ (Fin (1 + N))
    let := nativeModelTopology D V
    let := b
    let := v
    let hD := (hA.sum hU).normedNativeModelMetric D (1 + N)
    let Q := HermitianProjectiveBundle (1 + N) D hD
    let T := HermitianProjectiveLine (1 + N) D hD
    let q := hermitianProjectiveProjection (1 + N) D hD
    let : CompactSpace Q := compactSpace_hermitianProjectiveBundle (1 + N) D hD
    let : T2Space Q := t2Space_hermitianProjectiveBundle (1 + N) D hD
    let nT (z : Q) : NormedAddCommGroup (T z) :=
      Submodule.normedAddCommGroup (LinearMap.range z.2.val.toLinearMap)
    let sT (z : Q) : NormedSpace ℂ (T z) := projectiveLineNormedSpace (1 + N) D hD z
    let τT : TopologicalSpace (TotalSpace Unit T) := hermitianProjectiveLineTopology (1 + N) D hD
    let fT : IsFiniteRank T := isFiniteRank_hermitianProjectiveLine (1 + N) D hD
    let hT : ContinuousHermitianMetric T :=
      (@nonempty_continuousHermitianMetric Q _ T _ _ τT _ _ fT).some
    let P (i : Fin r) := (q : Q → Y) *ᵖ (M i)
    let : ∀ i z, NormedAddCommGroup (P i z) := fun i z ↦ nM i (q z)
    let : ∀ i z, NormedSpace ℂ (P i z) := fun i z ↦ sM i (q z)
    let : ∀ i, IsFiniteRank (P i) := fun i ↦ isFiniteRank_pullback (E := M i) q
    let hP (i : Fin r) := (hM i).pullback q
    let hTline : ∀ z, Module.finrank ℂ (T z) = 1 := fun z ↦ z.2.property.2.1
    let hPline (i : Fin r) (z : Q) : Module.finrank ℂ (P i z) = 1 := hm i (q z)
    let nP : ∀ i z, NormedAddCommGroup (P i z) := inferInstance
    let sP : ∀ i z, NormedSpace ℂ (P i z) := inferInstance
    let τP (i : Fin r) : TopologicalSpace (TotalSpace Unit (P i)) :=
      @Pullback.TotalSpace.topologicalSpace Y Unit (M i) Q (q : Q → Y) _ (τM i)
    let fP : ∀ i, IsFiniteRank (P i) := inferInstance
    let B : Fin (r + 1) → Q → Type u := Fin.cases T P
    let nB : ∀ i z, NormedAddCommGroup (B i z) := Fin.cases nT nP
    let sB : ∀ i z, NormedSpace ℂ (B i z) := Fin.cases sT sP
    let τB : ∀ i, TopologicalSpace (TotalSpace Unit (B i)) := Fin.cases τT τP
    let fB : ∀ i, IsFiniteRank (B i) := Fin.cases fT fP
    let hB : ∀ i, ContinuousHermitianMetric (B i) := Fin.cases hT hP
    have hBline (i : Fin (r + 1)) (z : Q) : Module.finrank ℂ (B i z) = 1 := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hTline z
      · exact hPline _ z
    -- The same local sections and their vector-preserving pullback Isos compose.
    change q.comp qsection = ContinuousMap.id Y at hqsection
    let eBase : Iso ((s : X → Y) *ᵖ A) (L 0) := by
      have e := pullbackCompIso (E := L 0) p s
      rw [hps] at e
      exact e.trans (pullbackIdIso (E := L 0))
    let pulledAdd (i : Fin r) (y : Y) : AddCommGroup (((qsection : Y → Q) *ᵖ (P i)) y) :=
      (nP i (qsection y)).toAddCommGroup
    let pulledModule (i : Fin r) (y : Y) : Module ℂ (((qsection : Y → Q) *ᵖ (P i)) y) :=
      (sP i (qsection y)).toModule
    let pulledTopology (i : Fin r) : TopologicalSpace (TotalSpace Unit
        ((qsection : Y → Q) *ᵖ (P i))) :=
      @Pullback.TotalSpace.topologicalSpace Q Unit (P i) Y (qsection : Y → Q) _ (τP i)
    let eP (i : Fin r) : @Iso Y ((qsection : Y → Q) *ᵖ (P i)) (M i)
        (pulledAdd i) (pulledModule i) _ _ (pulledTopology i) (τM i) := by
      have e := pullbackCompIso (E := M i) q qsection
      rw [hqsection] at e
      exact e.trans (pullbackIdIso (E := M i))
    refine ⟨TopCat.of Q, inferInstance, inferInstance, B, nB, sB, τB, fB, hB, hBline,
      p.comp q, qsection.comp s, ?_, ?_, ?_⟩
    · apply ContinuousMap.ext
      intro x
      change p (q (qsection (s x))) = x
      rw [show q (qsection (s x)) = s x from congrArg (fun f ↦ f (s x)) hqsection]
      exact congrArg (fun f ↦ f x) hps
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact iteratedPullback_lineIso T A (L 0) qsection s eA eBase
      · exact iteratedPullback_lineIso (P j) (M j) (L j.succ)
          qsection s (eP j) (hiso j).some
    · intro a ha
      let roots (i : Fin (r + 1)) : singularCohomology ℚ Q 2 :=
        singularCohomologyRationalization Q 2
          (@firstChernClass Q _ (B i) (nB i) (sB i) (τB i) (fB i) (hBline i))
      have ht : singularCohomologyChangeCoefficients ℚ Q 2
          (hermitianProjectiveChernRoot (1 + N) D hD) = roots 0 := by
        rw [singularCohomologyChangeCoefficients_rat]
        rfl
      have hcancel := hermitianProjectiveChernRoot_evenCup_injective ℚ (1 + N) D hD
        (r + k) (by dsimp only [N]; omega)
      rw [ht] at hcancel
      have hroot (i : Fin r) : singularEvenCohomologyPullback ℚ qsection
          (singularEvenCohomologyOf ℚ Q 1 (roots i.succ)) =
          singularEvenCohomologyOf ℚ Y 1
            (singularCohomologyRationalization Y 2 (firstChernClass (M i) (hm i))) :=
        @rationalChernRoot_pullback_eq_of_iso Q Y _ _ (P i) (nP i) (sP i) (τP i) (fP i)
          (hPline i) qsection (M i) (nM i) (sM i) (τM i) (fM i) (hm i) (eP i)
      change (∏ i, singularEvenCohomologyOf ℚ Q 1 (roots i)) *
        singularEvenCohomologyOf ℚ Q k a = 0 at ha
      have hdetect := @pullback_zero_of_detectingRoots_succ X Y Q _ _ _ r k s qsection roots
        (fun i ↦ singularCohomologyRationalization Y 2 (firstChernClass (M i) (hm i)))
        hcancel hroot hdet a
      exact hdetect ha

end AtiyahSinger.ComplexBundle
