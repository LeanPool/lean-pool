/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ProjectiveDegreeTwoDetection
public import LeanPool.AtiyahSinger.Topology.ProjectiveLowDegreeCohomology
public import LeanPool.AtiyahSinger.Topology.ProjectivePullbackLifts
public import LeanPool.AtiyahSinger.Topology.ProjectiveSumLines
public import LeanPool.AtiyahSinger.Topology.SupportTensorAction
public import LeanPool.AtiyahSinger.Topology.TrivialLineTensor

/-!
# The normalized first Chern class of a tensor product of lines

Public module ID: M1713.

The tensor formula follows on arbitrary bases by enlarging the two given
lines to projective line bundles. The tensor defect restricts to zero on the
two trivial-summand axes. The two degree-two Leray--Hirsch terms detect this
defect, and the original lines are recovered by their other summand sections.
Every class uses the original complex Thom normalization and every comparison
is an actual continuous complex bundle isomorphism.

Source: the line tensor formula in SG III.11, Note 11.5. The double-projective
argument supplies its extension to arbitrary topological bases without a
classifying-map or CW hypothesis.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle CategoryTheory
open scoped TensorProduct

universe u

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  hermitianProjectiveTopology hermitianProjectiveLineTopology
  isFiniteRank_hermitianProjectiveLine isFiniteRank_pullback

private theorem firstChernClass_pullback_eq_of_iso {Y Z : Type u}
    [TopologicalSpace Y] [TopologicalSpace Z]
    (J : Y → Type u) [∀ y, NormedAddCommGroup (J y)] [∀ y, NormedSpace ℂ (J y)]
    [TopologicalSpace (TotalSpace Unit J)] [IsFiniteRank J]
    (hJ : ∀ y, Module.finrank ℂ (J y) = 1) (f : C(Z, Y))
    {K : Z → Type u} [∀ z, NormedAddCommGroup (K z)] [∀ z, NormedSpace ℂ (K z)]
    [TopologicalSpace (TotalSpace Unit K)] [IsFiniteRank K]
    (hK : ∀ z, Module.finrank ℂ (K z) = 1) (i : Iso ((f : Z → Y) *ᵖ J) K) :
    singularCohomologyPullback ℤ f 2 (firstChernClass J hJ) = firstChernClass K hK := by
  let : ∀ z, NormedAddCommGroup (((f : Z → Y) *ᵖ J) z) :=
    fun z ↦ inferInstanceAs (NormedAddCommGroup (J (f z)))
  let : ∀ z, NormedSpace ℂ (((f : Z → Y) *ᵖ J) z) :=
    fun z ↦ inferInstanceAs (NormedSpace ℂ (J (f z)))
  exact (firstChernClass_pullback J hJ f).symm.trans
    (firstChernClass_eq_of_iso ((f : Z → Y) *ᵖ J) (fun z ↦ hJ (f z)) hK i)

private theorem firstChernClass_tensorDifference_pullback {Q : Type u} [TopologicalSpace Q]
    (A B : Q → Type u)
    [∀ z, NormedAddCommGroup (A z)] [∀ z, NormedSpace ℂ (A z)]
    [TopologicalSpace (TotalSpace Unit A)] [rankA : IsFiniteRank A]
    [∀ z, NormedAddCommGroup (B z)] [∀ z, NormedSpace ℂ (B z)]
    [TopologicalSpace (TotalSpace Unit B)] [rankB : IsFiniteRank B]
    (hAline : ∀ z, Module.finrank ℂ (A z) = 1) (hBline : ∀ z, Module.finrank ℂ (B z) = 1)
    (hTline : ∀ z, Module.finrank ℂ (A z ⊗[ℂ] B z) = 1) :
    letI (z : Q) : FiniteDimensional ℂ (A z) := finite_fiber (E := A) z
    letI (z : Q) : FiniteDimensional ℂ (B z) := finite_fiber (E := B) z
    let T := fun z : Q ↦ A z ⊗[ℂ] B z
    let d (z : Q) := LinearEquiv.ofFinrankEq (T z) ℂ
      ((hTline z).trans (Module.finrank_self ℂ).symm)
    letI : ∀ z, NormedAddCommGroup (T z) := fun z ↦
      NormedAddCommGroup.induced (T z) ℂ (d z).toAddMonoidHom (d z).injective
    letI : ∀ z, NormedSpace ℂ (T z) := fun z ↦
      NormedSpace.induced ℂ (T z) ℂ (d z).toLinearMap
    letI : TopologicalSpace (TotalSpace Unit T) := tensorTopology (E := A) (F := B)
    letI : IsFiniteRank T := isFiniteRank_tensor (E := A) (F := B)
    ∀ {Y : Type u} [TopologicalSpace Y] (f : C(Y, Q))
      {P R S : Y → Type u}
      [∀ y, NormedAddCommGroup (P y)] [∀ y, NormedSpace ℂ (P y)]
      [TopologicalSpace (TotalSpace Unit P)] [IsFiniteRank P]
      [∀ y, NormedAddCommGroup (R y)] [∀ y, NormedSpace ℂ (R y)]
      [TopologicalSpace (TotalSpace Unit R)] [IsFiniteRank R]
      [∀ y, NormedAddCommGroup (S y)] [∀ y, NormedSpace ℂ (S y)]
      [TopologicalSpace (TotalSpace Unit S)] [IsFiniteRank S]
      (hP : ∀ y, Module.finrank ℂ (P y) = 1)
      (hR : ∀ y, Module.finrank ℂ (R y) = 1)
      (hS : ∀ y, Module.finrank ℂ (S y) = 1),
      Iso ((f : Y → Q) *ᵖ A) P → Iso ((f : Y → Q) *ᵖ B) R →
      Iso S (fun y ↦ P y ⊗[ℂ] R y) →
      singularCohomologyPullback ℤ f 2
        (firstChernClass T hTline - firstChernClass A hAline - firstChernClass B hBline) =
        firstChernClass S hS - firstChernClass P hP - firstChernClass R hR := by
  intro T d Y YTopology f P R S pNorm pSpace pTopology pRank rNorm rSpace rTopology rRank
    sNorm sSpace sTopology sRank hP hR hS iA iB iS
  let : TopologicalSpace (TotalSpace Unit T) := tensorTopology (E := A) (F := B)
  let : IsFiniteRank T := isFiniteRank_tensor (E := A) (F := B)
  let : ∀ z, NormedAddCommGroup (T z) := fun z ↦
    NormedAddCommGroup.induced (T z) ℂ (d z).toAddMonoidHom (d z).injective
  let : ∀ z, NormedSpace ℂ (T z) := fun z ↦
    NormedSpace.induced ℂ (T z) ℂ (d z).toLinearMap
  let iT := ((pullbackTensorIso (E := A) (F := B) f).trans
    (iA.tensor iB)).trans iS.symm
  rw [map_sub, map_sub, firstChernClass_pullback_eq_of_iso T hTline f hS iT]
  erw [@firstChernClass_pullback_eq_of_iso Q Y _ _ A _ _ _ rankA hAline f P _ _ _ _ hP iA,
    @firstChernClass_pullback_eq_of_iso Q Y _ _ B _ _ _ rankB hBline f R _ _ _ _ hR iB]

private def pullbackAlongSectionIso {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (E : X → Type u) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (p : C(Y, X)) (s : C(X, Y)) (h : p.comp s = ContinuousMap.id X) :
    Iso ((s : X → Y) *ᵖ ((p : Y → X) *ᵖ E)) E := by
  have iso := pullbackCompIso (E := E) p s
  rw [h] at iso
  exact iso.trans (pullbackIdIso (E := E))

private def pullbackAcrossSquareIso {X Y Z W : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (E : W → Type u) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)]
    (F : Z → Type u) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)]
    (g : C(Y, W)) (a : C(X, Y)) (t : C(Z, W)) (p : C(X, Z))
    (h : g.comp a = t.comp p) (j : Iso ((t : Z → W) *ᵖ E) F) :
    Iso ((a : X → Y) *ᵖ ((g : Y → W) *ᵖ E)) ((p : X → Z) *ᵖ F) := by
  have iso := pullbackCompIso (E := E) g a
  rw [h] at iso
  exact (iso.trans (pullbackCompIso (E := E) t p).symm).trans (j.pullback p)

variable {X : Type u} [TopologicalSpace X]
  (E F : X → Type u)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]

private theorem firstChernClass_eq_add_of_tensor_of_axes
    {Q₁ Q₂ Q : Type u} [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q]
    (L₁ : Q₁ → Type u) (L₂ : Q₂ → Type u)
    [normL₁ : ∀ y, NormedAddCommGroup (L₁ y)]
    [spaceL₁ : ∀ y, NormedSpace ℂ (L₁ y)]
    [TopologicalSpace (TotalSpace Unit L₁)] [IsFiniteRank L₁]
    [normL₂ : ∀ y, NormedAddCommGroup (L₂ y)]
    [spaceL₂ : ∀ y, NormedSpace ℂ (L₂ y)]
    [TopologicalSpace (TotalSpace Unit L₂)] [IsFiniteRank L₂]
    (hL₁line : ∀ y, Module.finrank ℂ (L₁ y) = 1) (hL₂line : ∀ y, Module.finrank ℂ (L₂ y) = 1)
    (p₁ : C(Q₁, X)) (p₂ : C(Q₂, X)) (q : C(Q, Q₁)) (g : C(Q, Q₂))
    (s₁ t₁ : C(X, Q₁)) (s₂ t₂ : C(X, Q₂))
    (a : C(Q₁, Q)) (b : C(Q₂, Q)) (j : C(X, Q))
    (hqa : q.comp a = ContinuousMap.id Q₁) (hgb : g.comp b = ContinuousMap.id Q₂)
    (hga : g.comp a = t₂.comp p₁) (hqb : q.comp b = t₁.comp p₂)
    (hqj : q.comp j = s₁) (hgj : g.comp j = s₂) (hpqb : p₁.comp (q.comp b) = p₂)
    (hbase : Function.Surjective (singularCohomologyPullback ℤ p₁ 0))
    (hq : Function.Surjective (fun v : singularCohomology ℤ Q₁ 2 ×
        singularCohomology ℤ Q₁ 0 ↦ singularCohomologyPullback ℤ q 2 v.1 +
      singularCohomologyCup ℤ Q 0 2 (singularCohomologyPullback ℤ q 0 v.2)
        (singularCohomologyPullback ℤ g 2 (firstChernClass L₂ hL₂line))))
    (hp₂ : Function.Injective (fun v : singularCohomology ℤ X 2 ×
        singularCohomology ℤ X 0 ↦ singularCohomologyPullback ℤ p₂ 2 v.1 +
      singularCohomologyCup ℤ Q₂ 0 2 (singularCohomologyPullback ℤ p₂ 0 v.2)
        (firstChernClass L₂ hL₂line)))
    (hlineE : ∀ x, Module.finrank ℂ (E x) = 1) (hlineF : ∀ x, Module.finrank ℂ (F x) = 1)
    {G : X → Type u} [∀ x, NormedAddCommGroup (G x)] [∀ x, NormedSpace ℂ (G x)]
    [TopologicalSpace (TotalSpace Unit G)] [IsFiniteRank G]
    (hlineG : ∀ x, Module.finrank ℂ (G x) = 1)
    (e : Iso G (fun x ↦ E x ⊗[ℂ] F x))
    (iE : Iso ((s₁ : X → Q₁) *ᵖ L₁) E) (iF : Iso ((s₂ : X → Q₂) *ᵖ L₂) F) :
    let U := Bundle.Trivial X (ULift.{u} ℂ)
    letI := modelTopology (ULift.{u} ℂ) U
    letI := isFiniteRank_model (ULift.{u} ℂ) U
    ∀ (hlineU : ∀ x : X, Module.finrank ℂ (U x) = 1),
      firstChernClass U hlineU = 0 →
      Iso ((t₁ : X → Q₁) *ᵖ L₁) U → Iso ((t₂ : X → Q₂) *ᵖ L₂) U →
        firstChernClass G hlineG = firstChernClass E hlineE + firstChernClass F hlineF := by
  intro U hlineU hUzero iU₁ iU₂
  let := modelTopology (ULift.{u} ℂ) U
  let := isFiniteRank_model (ULift.{u} ℂ) U
  -- The tautological factors and their tensor product are the actual algebraic bundles on Q.
  let A := (q : Q → Q₁) *ᵖ L₁
  let B := (g : Q → Q₂) *ᵖ L₂
  let : ∀ z : Q, NormedAddCommGroup (A z) := fun z ↦
    normL₁ (q z)
  let : ∀ z : Q, NormedSpace ℂ (A z) := fun z ↦
    spaceL₁ (q z)
  let : ∀ z : Q, NormedAddCommGroup (B z) := fun z ↦
    normL₂ (g z)
  let : ∀ z : Q, NormedSpace ℂ (B z) := fun z ↦
    spaceL₂ (g z)
  let rankA : IsFiniteRank A := isFiniteRank_pullback (E := L₁) q
  let rankB : IsFiniteRank B := isFiniteRank_pullback (E := L₂) g
  let : ∀ z : Q, FiniteDimensional ℂ (A z) := fun z ↦ finite_fiber (E := A) z
  let : ∀ z : Q, FiniteDimensional ℂ (B z) := fun z ↦ finite_fiber (E := B) z
  have hAline : ∀ z : Q, Module.finrank ℂ (A z) = 1 := fun z ↦ hL₁line (q z)
  have hBline : ∀ z : Q, Module.finrank ℂ (B z) = 1 := fun z ↦ hL₂line (g z)
  let T := fun z : Q ↦ A z ⊗[ℂ] B z
  let : TopologicalSpace (TotalSpace Unit T) := tensorTopology (E := A) (F := B)
  let : IsFiniteRank T := isFiniteRank_tensor (E := A) (F := B)
  have hTline : ∀ z : Q, Module.finrank ℂ (T z) = 1 := by
    intro z
    exact (Module.finrank_tensorProduct (R := ℂ) (S := ℂ) (M := A z) (M' := B z)).trans
      (by rw [hAline, hBline, one_mul])
  let d (z : Q) : T z ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq (T z) ℂ
    ((hTline z).trans (Module.finrank_self ℂ).symm)
  let : ∀ z : Q, NormedAddCommGroup (T z) := fun z ↦
    NormedAddCommGroup.induced (T z) ℂ (d z).toAddMonoidHom (d z).injective
  let : ∀ z : Q, NormedSpace ℂ (T z) := fun z ↦
    NormedSpace.induced ℂ (T z) ℂ (d z).toLinearMap
  let firstA := @firstChernClass Q _ A _ _ _ rankA hAline
  let firstB := @firstChernClass Q _ B _ _ _ rankB hBline
  let δ := firstChernClass T hTline - firstA - firstB
  -- Naturality and a specified Iso compare classes without changing either fiber norm.
  let hrestrict := @firstChernClass_tensorDifference_pullback Q _ A B
    _ _ _ rankA _ _ _ rankB hAline hBline hTline
  let U₁ := (p₁ : Q₁ → X) *ᵖ U
  let U₂ := (p₂ : Q₂ → X) *ᵖ U
  let : ∀ y : Q₁, NormedAddCommGroup (U₁ y) := fun _ ↦ ULift.normedAddCommGroup
  let : ∀ y : Q₁, NormedSpace ℂ (U₁ y) := fun _ ↦ ULift.normedSpace
  let : ∀ y : Q₂, NormedAddCommGroup (U₂ y) := fun _ ↦ ULift.normedAddCommGroup
  let : ∀ y : Q₂, NormedSpace ℂ (U₂ y) := fun _ ↦ ULift.normedSpace
  let rankU₁ : IsFiniteRank U₁ := isFiniteRank_pullback (E := U) p₁
  let rankU₂ : IsFiniteRank U₂ := isFiniteRank_pullback (E := U) p₂
  have hU₁line : ∀ y : Q₁, Module.finrank ℂ (U₁ y) = 1 := fun y ↦ hlineU (p₁ y)
  have hU₂line : ∀ y : Q₂, Module.finrank ℂ (U₂ y) = 1 := fun y ↦ hlineU (p₂ y)
  have hU₁zero : @firstChernClass Q₁ _ U₁ _ _ _ rankU₁ hU₁line = 0 := by
    exact (firstChernClass_pullback U hlineU p₁).trans
      ((congrArg (singularCohomologyPullback ℤ p₁ 2) hUzero).trans (map_zero _))
  have hU₂zero : @firstChernClass Q₂ _ U₂ _ _ _ rankU₂ hU₂line = 0 := by
    exact (firstChernClass_pullback U hlineU p₂).trans
      ((congrArg (singularCohomologyPullback ℤ p₂ 2) hUzero).trans (map_zero _))
  -- The comparisons use the same summand sections that define the two axes.
  let iaA : Iso ((a : Q₁ → Q) *ᵖ A) L₁ :=
    pullbackAlongSectionIso L₁ q a hqa
  let iaB : Iso ((a : Q₁ → Q) *ᵖ B) U₁ :=
    pullbackAcrossSquareIso L₂ U g a t₂ p₁ hga iU₂
  let ibA : Iso ((b : Q₂ → Q) *ᵖ A) U₂ :=
    pullbackAcrossSquareIso L₁ U q b t₁ p₂ hqb iU₁
  let ibB : Iso ((b : Q₂ → Q) *ᵖ B) L₂ :=
    pullbackAlongSectionIso L₂ g b hgb
  let := modelTopology (ULift.{u} ℂ) (Bundle.Trivial Q₁ (ULift.{u} ℂ))
  let := isFiniteRank_model (ULift.{u} ℂ) (Bundle.Trivial Q₁ (ULift.{u} ℂ))
  let := modelTopology (ULift.{u} ℂ) (Bundle.Trivial Q₂ (ULift.{u} ℂ))
  let := isFiniteRank_model (ULift.{u} ℂ) (Bundle.Trivial Q₂ (ULift.{u} ℂ))
  let iaT : Iso L₁ (fun y ↦ L₁ y ⊗[ℂ] U₁ y) :=
    (tensorTrivialLineIso L₁).symm.trans
      ((Iso.refl L₁).tensor (pullbackTrivialLineIso p₁).symm)
  let ibT : Iso L₂ (fun y ↦ U₂ y ⊗[ℂ] L₂ y) :=
    (trivialLineTensorIso L₂).symm.trans
      ((pullbackTrivialLineIso p₂).symm.tensor (Iso.refl L₂))
  let c₁ := firstChernClass L₁ hL₁line
  let c₂ := firstChernClass L₂ hL₂line
  have hδa : singularCohomologyPullback ℤ a 2 δ = 0 :=
    (@hrestrict Q₁ _ a L₁ U₁ L₁ _ _ _ _ _ _ _ rankU₁ _ _ _ _
      hL₁line hU₁line hL₁line iaA iaB iaT).trans
      ((congrArg (fun x : singularCohomology ℤ Q₁ 2 ↦ c₁ - c₁ - x) hU₁zero).trans
        ((sub_zero _).trans (sub_self c₁)))
  have hδb : singularCohomologyPullback ℤ b 2 δ = 0 :=
    (@hrestrict Q₂ _ b U₂ L₂ L₂ _ _ _ rankU₂ _ _ _ _ _ _ _ _
      hU₂line hL₂line hL₂line ibA ibB ibT).trans
      ((congrArg (fun x : singularCohomology ℤ Q₂ 2 ↦ c₂ - x - c₂) hU₂zero).trans
        ((congrArg (· - c₂) (sub_zero _)).trans (sub_self c₂)))
  -- Degree-two Leray--Hirsch and degree-zero pullback rule out every remaining coefficient.
  let η := firstB
  let τ := firstChernClass L₂ hL₂line
  have hη : η = singularCohomologyPullback ℤ g 2 τ :=
    firstChernClass_pullback L₂ hL₂line g
  have hηa : singularCohomologyPullback ℤ a 2 η = 0 :=
    (@firstChernClass_pullback_eq_of_iso Q Q₁ _ _ B _ _ _ rankB hBline a
      U₁ _ _ _ rankU₁ hU₁line iaB).trans hU₁zero
  have hηb : singularCohomologyPullback ℤ b 2 η = τ :=
    @firstChernClass_pullback_eq_of_iso Q Q₂ _ _ B _ _ _ rankB hBline b L₂ _ _ _ _ hL₂line ibB
  -- The remaining two sections return the original pair of line bundles.
  let ijA : Iso ((j : X → Q) *ᵖ A) E := by
    have comparison := pullbackCompIso (E := L₁) q j
    rw [hqj] at comparison
    exact comparison.trans iE
  let ijB : Iso ((j : X → Q) *ᵖ B) F := by
    have comparison := pullbackCompIso (E := L₂) g j
    rw [hgj] at comparison
    exact comparison.trans iF
  have hz := hrestrict j hlineE hlineF hlineG ijA ijB e
  have hqη : Function.Surjective (fun v : singularCohomology ℤ Q₁ 2 ×
      singularCohomology ℤ Q₁ 0 ↦ singularCohomologyPullback ℤ q 2 v.1 +
        singularCohomologyCup ℤ Q 0 2 (singularCohomologyPullback ℤ q 0 v.2) η) :=
    hη.symm ▸ hq
  have hδ : δ = 0 :=
    singularCohomology_eq_zero_of_projective_axes ℤ p₁ p₂ q a b hqa hpqb η τ hηa hηb
      hbase
      (fun c ↦ let ⟨v, hv⟩ := hqη c; ⟨v.1, v.2, hv.symm⟩) hp₂ δ hδa hδb
  have hzero : singularCohomologyPullback ℤ j 2 δ = 0 :=
    (congrArg (singularCohomologyPullback ℤ j 2) hδ).trans (map_zero _)
  apply sub_eq_zero.mp
  simpa only [sub_add_eq_sub_sub] using hz.symm.trans hzero

-- The two successive native projective models retain their dependent fiber and norm instances.
/-- The original normalized first Chern class adds under the specified tensor line Iso. -/
theorem firstChernClass_eq_add_of_tensor
    (hE : ContinuousHermitianMetric E) (hF : ContinuousHermitianMetric F)
    (hlineE : ∀ x, Module.finrank ℂ (E x) = 1)
    (hlineF : ∀ x, Module.finrank ℂ (F x) = 1)
    {G : X → Type u} [∀ x, NormedAddCommGroup (G x)] [∀ x, NormedSpace ℂ (G x)]
    [TopologicalSpace (TotalSpace Unit G)] [IsFiniteRank G]
    (hlineG : ∀ x, Module.finrank ℂ (G x) = 1)
    (e : Iso G (fun x ↦ E x ⊗[ℂ] F x)) :
    firstChernClass G hlineG = firstChernClass E hlineE + firstChernClass F hlineF := by
  classical
  let U := Bundle.Trivial X (ULift.{u} ℂ)
  let := modelTopology (ULift.{u} ℂ) U
  let := isFiniteRank_model (ULift.{u} ℂ) U
  let hU := trivialLineMetric X
  have hlineU : ∀ x : X, Module.finrank ℂ (U x) = 1 := by
    intro x
    exact (ULift.moduleEquiv : ULift.{u} ℂ ≃ₗ[ℂ] ℂ).finrank_eq.trans
      (Module.finrank_self ℂ)
  have hUzero : firstChernClass U hlineU = 0 := by
    apply firstChernClass_eq_zero_of_nonvanishing_section U hlineU (fun _ ↦ 1)
    · apply (continuous_modelTotal_iff (ULift.{u} ℂ) U _).mpr
      exact (Bundle.Trivial.homeomorphProd X (ULift.{u} ℂ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    · intro x
      exact one_ne_zero
  -- The two summand projective bundles retain the actual original line fibers and norms.
  let D₁ := E ×ᵇ U
  let D₂ := F ×ᵇ U
  let V := EuclideanSpace ℂ (Fin 2)
  obtain ⟨b₁, v₁, A₁, C₁, hA₁, hC₁, ⟨iE⟩, ⟨iU₁⟩⟩ :=
    exists_hermitianProjective_sum_line_sections E U hE hU hlineE hlineU
  let := nativeModelTopology D₁ V
  let := b₁
  let := v₁
  let h₁ := (hE.sum hU).normedNativeModelMetric D₁ 2
  let Q₁ := HermitianProjectiveBundle 2 D₁ h₁
  let L₁ := HermitianProjectiveLine 2 D₁ h₁
  let p₁ := hermitianProjectiveProjection 2 D₁ h₁
  let s₁ := hermitianProjectiveSection 2 D₁ h₁ A₁ hA₁
  let t₁ := hermitianProjectiveSection 2 D₁ h₁ C₁ hC₁
  obtain ⟨b₂, v₂, A₂, C₂, hA₂, hC₂, ⟨iF⟩, ⟨iU₂⟩⟩ :=
    exists_hermitianProjective_sum_line_sections F U hF hU hlineF hlineU
  let := nativeModelTopology D₂ V
  let := b₂
  let := v₂
  let h₂ := (hF.sum hU).normedNativeModelMetric D₂ 2
  let Q₂ := HermitianProjectiveBundle 2 D₂ h₂
  let L₂ := HermitianProjectiveLine 2 D₂ h₂
  let p₂ := hermitianProjectiveProjection 2 D₂ h₂
  let s₂ := hermitianProjectiveSection 2 D₂ h₂ A₂ hA₂
  let t₂ := hermitianProjectiveSection 2 D₂ h₂ C₂ hC₂
  -- The product over X is the second native projective bundle over the first one.
  let D := (p₁ : Q₁ → X) *ᵖ D₂
  let : ∀ y : Q₁, NormedAddCommGroup (D y) := fun _ ↦ Prod.normedAddCommGroup
  let : ∀ y : Q₁, NormedSpace ℂ (D y) := fun _ ↦ Prod.normedSpace
  let fiberBundle := FiberBundle.pullback (F := V) (E := D₂) p₁
  let vectorBundle := VectorBundle.pullback ℂ (F := V) (E := D₂) p₁
  let h := hermitianProjectivePullbackMetric 2 D₂ h₂ p₁
  let Q := HermitianProjectiveBundle 2 D h
  let : TopologicalSpace Q := @hermitianProjectiveTopology 2 Q₁ _ D _ _ _
    h fiberBundle vectorBundle
  let q := @hermitianProjectiveProjection 2 Q₁ _ D _ _ _ h fiberBundle vectorBundle
  let g : C(Q, Q₂) := hermitianProjectivePullback 2 D₂ h₂ p₁
  let a : C(Q₁, Q) := hermitianProjectivePullbackLift 2 D₂ h₂ p₁
    (ContinuousMap.id Q₁) (fun y ↦ C₂ (p₁ y)) (hC₂.comp p₁.continuous)
  have hQ₂ : Continuous (fun z : Q₂ ↦ (⟨p₂ z, z.2.val⟩ :
      TotalSpace (V →L[ℂ] V) (fun x ↦ D₂ x →L[ℂ] D₂ x))) := by
    have hpair : Continuous (fun z : Q₂ ↦
        (z.1, (⟨z.1, z.2.val⟩ :
          TotalSpace (V →L[ℂ] V) (fun x ↦ D₂ x →L[ℂ] D₂ x)))) :=
      continuous_induced_dom
    exact hpair.snd
  let b : C(Q₂, Q) := hermitianProjectivePullbackLift 2 D₂ h₂ p₁
    (t₁.comp p₂) (fun z ↦ z.2) hQ₂
  let j : C(X, Q) := hermitianProjectivePullbackLift 2 D₂ h₂ p₁ s₁ A₂ hA₂
  have hL₁line : ∀ y : Q₁, Module.finrank ℂ (L₁ y) = 1 := fun y ↦ y.2.property.2.1
  have hL₂line : ∀ y : Q₂, Module.finrank ℂ (L₂ y) = 1 := fun y ↦ y.2.property.2.1
  let root := @hermitianProjectiveChernRoot 2 Q₁ _ D _ _ _ h fiberBundle vectorBundle
  have hroot : singularCohomologyPullback ℤ g 2 (firstChernClass L₂ hL₂line) = root :=
    hermitianProjectiveChernRoot_pullback 2 D₂ h₂ p₁
  have hq := singularCohomology_two_term_bijective_of_powerCombination ℤ q root
    (@hermitianProjectivePowerCombination_int_bijective 2 Q₁ _ D _ _ _ fiberBundle vectorBundle h 1
      (fun i ↦ Nat.le_of_lt_succ i.isLt))
  have hp₂ := singularCohomology_two_term_bijective_of_powerCombination ℤ p₂
    (hermitianProjectiveChernRoot 2 D₂ h₂)
    (hermitianProjectivePowerCombination_int_bijective 2 D₂ h₂ 1
      (fun i ↦ Nat.le_of_lt_succ i.isLt))
  exact firstChernClass_eq_add_of_tensor_of_axes E F L₁ L₂ hL₁line hL₂line p₁ p₂ q g
    s₁ t₁ s₂ t₂ a b j rfl rfl rfl rfl rfl rfl rfl
    (hermitianProjectiveProjection_cohomologyZero_bijective ℤ 2 D₁ h₁ (by decide)).surjective
    (hroot.symm ▸ hq.surjective) hp₂.injective hlineE hlineF hlineG e iE iF
    hlineU hUzero iU₁ iU₂

end AtiyahSinger.ComplexBundle
