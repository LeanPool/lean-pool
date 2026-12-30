/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ThomDirectSumComparison
public import LeanPool.AtiyahSinger.Topology.ThomDirectSumCutoffComparison
public import LeanPool.AtiyahSinger.Topology.ThomZeroRank

/-!
# Direct sums and the zero-rank normalization of the supported Thom operator

Public module ID: M2246.

The standard multiplicativity of the complex Thom construction is stated for
the actual noncompact supported operators. First apply the Thom operator for E,
then that for the original pullback of F to E. The target is identified with
the total space of E plus F by its specified reassociation homeomorphism.
The order is E first, F second, matching the ordered exterior tensor product.

KA IV.1.7--1.8 proves the compact-base exterior-class formula. The supported
operator version uses IV.1.10 and a common compact control for its homotopies;
it is not an equality of bare noncompact Thom classes. No compact-support
pullback along the generally nonproper bundle projection is used.

The zero-rank statement identifies the actual map with transport by the zero
section. Ordered exterior multiplication preserves the graded sum of the
actual wedge-minus-contraction symbols.
The direct-sum operator comparison follows from an affine cutoff homotopy on
one common compact control, retaining the actual native tensor boundaries.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]

private def HasTransportedDirectThomSumRepresentative
    (hE : ContinuousHermitianMetric E) (hF : ContinuousHermitianMetric F)
    (a : SupportBundleTriple X) (ρ : C(X, I)) (L : Set X) : Prop := by
  letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
  letI : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
    InnerProductSpace.ofCore (hE.toCore x).toCore
  letI : ∀ x, NormedAddCommGroup (F x) := fun x ↦ (hF.toCore x).toNormedAddCommGroup
  letI : ∀ x, InnerProductSpace ℂ (F x) := fun x ↦
    InnerProductSpace.ofCore (hF.toCore x).toCore
  letI : ∀ x, NormedAddCommGroup ((E ×ᵇ F) x) :=
    fun x ↦ ((hE.sum hF).toCore x).toNormedAddCommGroup
  letI : ∀ x, SeminormedAddCommGroup ((E ×ᵇ F) x) :=
    fun x ↦ ((hE.sum hF).toCore x).toNormedAddCommGroup.toSeminormedAddCommGroup
  letI : ∀ x, InnerProductSpace ℂ ((E ×ᵇ F) x) := fun x ↦
    InnerProductSpace.ofCore ((hE.sum hF).toCore x).toCore
  let Y := TotalSpace Unit E
  let p : C(Y, X) := ⟨π Unit E, continuous_proj⟩
  let Fp := p *ᵖ F
  letI : IsFiniteRank Fp := isFiniteRank_pullback p
  let Z := TotalSpace Unit Fp
  let q : C(Z, Y) := ⟨π Unit Fp, continuous_proj⟩
  let s := sumTotalPullbackHomeomorph (E := E) (F := F)
  let r : C(Z, TotalSpace Unit (E ×ᵇ F)) := ⟨s.symm, s.symm.continuous⟩
  let P (i : ZMod 2) : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
  let Qp (i : ZMod 2) : Y → Type _ :=
    p *ᵖ (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i)
  let S (i : ZMod 2) : X → Type _ := fun x ↦
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((E ×ᵇ F) x)) i
  let A := fun x ↦ (a.source.Fiber x ⊗[ℂ] P 0 x) × (a.target.Fiber x ⊗[ℂ] P 1 x)
  let B := fun x ↦ (a.target.Fiber x ⊗[ℂ] P 0 x) × (a.source.Fiber x ⊗[ℂ] P 1 x)
  let D (y : Y) : (p *ᵖ A) y →ₗ[ℂ] (p *ᵖ B) y :=
    thomTensorSymbol (a.datum.cutoffLinearMap ρ y.proj)
      (a.datum.inverse.cutoffLinearMap ρ y.proj) y.snd
  let G (y : Y) : (p *ᵖ B) y →ₗ[ℂ] (p *ᵖ A) y :=
    thomTensorSymbolReverse (a.datum.cutoffLinearMap ρ y.proj)
      (a.datum.inverse.cutoffLinearMap ρ y.proj) y.snd
  let C₀ := fun x ↦ (a.source.Fiber x ⊗[ℂ] S 0 x) × (a.target.Fiber x ⊗[ℂ] S 1 x)
  let C₁ := fun x ↦ (a.target.Fiber x ⊗[ℂ] S 0 x) × (a.source.Fiber x ⊗[ℂ] S 1 x)
  let _pS : C(TotalSpace Unit (E ×ᵇ F), X) := ⟨π Unit _, continuous_proj⟩
  let J₀ := fun y : Y ↦ ((p *ᵖ A) y ⊗[ℂ] Qp 0 y) × ((p *ᵖ B) y ⊗[ℂ] Qp 1 y)
  let J₁ := fun y : Y ↦ ((p *ᵖ B) y ⊗[ℂ] Qp 0 y) × ((p *ᵖ A) y ⊗[ℂ] Qp 1 y)
  let finalSymbol (z : Z) : J₀ (q z) →ₗ[ℂ] J₁ (q z) :=
    thomTensorSymbol (F := (p *ᵖ A) z.proj) (G := (p *ᵖ B) z.proj)
      (V := F (p z.proj)) (D z.proj) (-G z.proj) z.snd
  let direct (z : TotalSpace Unit (E ×ᵇ F)) : C₀ z.proj →ₗ[ℂ] C₁ z.proj :=
    thomTensorSymbol (a.datum.cutoffLinearMap ρ z.proj)
      (a.datum.inverse.cutoffLinearMap ρ z.proj) z.snd
  letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) :=
    exteriorParityTopology (E := E) i
  letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (Qp i)) :=
    exteriorParityTopology (E := Fp) i
  letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (S i)) :=
    exteriorParityTopology (E := E ×ᵇ F) i
  letI : TopologicalSpace (TotalSpace Unit A) :=
    exteriorTensorSumTopology a.source.Fiber a.target.Fiber E
  letI : TopologicalSpace (TotalSpace Unit B) :=
    exteriorTensorSumTopology a.target.Fiber a.source.Fiber E
  let tJ₀ : TopologicalSpace (TotalSpace Unit J₀) :=
    inferInstanceAs (TopologicalSpace (TotalSpace Unit (fun y : Y ↦
      ((p *ᵖ A) y ⊗[ℂ] Qp 0 y) × ((p *ᵖ B) y ⊗[ℂ] Qp 1 y))))
  let tJ₁ : TopologicalSpace (TotalSpace Unit J₁) :=
    inferInstanceAs (TopologicalSpace (TotalSpace Unit (fun y : Y ↦
      ((p *ᵖ B) y ⊗[ℂ] Qp 0 y) × ((p *ᵖ A) y ⊗[ℂ] Qp 1 y))))
  let tC₀ : TopologicalSpace (TotalSpace Unit C₀) :=
    exteriorTensorSumTopology a.source.Fiber a.target.Fiber (E ×ᵇ F)
  let tC₁ : TopologicalSpace (TotalSpace Unit C₁) :=
    exteriorTensorSumTopology a.target.Fiber a.source.Fiber (E ×ᵇ F)
  letI := tJ₀
  letI := tJ₁
  letI := tC₀
  letI := tC₁
  exact ∃ (rank₀ : IsFiniteRank (q *ᵖ J₀)) (rank₁ : IsFiniteRank (q *ᵖ J₁)),
    letI := rank₀
    letI := rank₁
    Nonempty (TransportedThomRepresentative (q *ᵖ J₀) (q *ᵖ J₁)
      (compactSupportKZeroHomeomorph s ((hE.sum hF).supportedThomHom a.compactSupportClass))
      (r ⁻¹' {z : TotalSpace Unit (E ×ᵇ F) | z.proj ∈ L ∧ z.snd = 0}) finalSymbol)

private theorem exists_transportedDirectThomSumRepresentative
    (hE : ContinuousHermitianMetric E) (hF : ContinuousHermitianMetric F)
    (a : SupportBundleTriple X) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U) (ha : a.datum.control ⊆ U)
    (hρzero : ∀ x ∈ U, ρ x = 0) (L : Set X) (hL : IsCompact L) (hρone : ∀ x ∉ L, ρ x = 1) :
    HasTransportedDirectThomSumRepresentative hE hF a ρ L := by
  delta HasTransportedDirectThomSumRepresentative
  classical
  intro Y p Fp Z q s r P Qp S A B D G C₀ C₁ pS J₀ J₁ finalSymbol direct tJ₀ tJ₁ tC₀ tC₁
  let : IsFiniteRank Fp := isFiniteRank_pullback p
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) := exteriorParityTopology (E := E) i
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (Qp i)) :=
    exteriorParityTopology (E := Fp) i
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (S i)) :=
    exteriorParityTopology (E := E ×ᵇ F) i
  let : TopologicalSpace (TotalSpace Unit A) :=
    exteriorTensorSumTopology a.source.Fiber a.target.Fiber E
  let : TopologicalSpace (TotalSpace Unit B) :=
    exteriorTensorSumTopology a.target.Fiber a.source.Fiber E
  let := tJ₀
  let := tJ₁
  let := tC₀
  let := tC₁
  let : TopologicalSpace (TotalSpace Unit (q *ᵖ J₀)) :=
    Pullback.TotalSpace.topologicalSpace Unit J₀ q
  let : TopologicalSpace (TotalSpace Unit (q *ᵖ J₁)) :=
    Pullback.TotalSpace.topologicalSpace Unit J₁ q
  obtain ⟨c₀, hsum, hc₀Control, hc₀value⟩ :=
    exists_supportedThomRepresentative (hE.sum hF) a ρ U hU ha hρzero L hL hρone
  let comparisons := Classical.choice (exists_supportedThomSumComparison hE hF a ρ)
  let R₀ := comparisons.val.1
  let R₁ := comparisons.val.2
  have hcomm := comparisons.property
  let : IsFiniteRank C₀ := isFiniteRank_exteriorTensorSum (F := E ×ᵇ F)
    a.source.Fiber a.target.Fiber
  let : IsFiniteRank C₁ := isFiniteRank_exteriorTensorSum (F := E ×ᵇ F)
    a.target.Fiber a.source.Fiber
  let : IsFiniteRank (q *ᵖ J₀) := R₀.symm.isFiniteRank
  let : IsFiniteRank (q *ᵖ J₁) := R₁.symm.isFiniteRank
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact exists_homeomorphTransportedThomRepresentative (C := q *ᵖ J₀) (D := q *ᵖ J₁)
    s c₀ _ _ hsum hc₀Control
    direct finalSymbol hc₀value R₀ R₁ hcomm

private theorem subset_of_supportedThom_projection
    {X Y Z : Type*} (p : Y → X) (q : Z → Y) (L : Set X) (M : Set Y)
    (source target : Set Z) (zeroFirst : Y → Prop) (zeroSecond : Z → Prop)
    (hsource : ∀ z ∈ source, p (q z) ∈ L ∧ zeroFirst (q z) ∧ zeroSecond z)
    (hfirst : ∀ y, p y ∈ L → zeroFirst y → y ∈ M)
    (htarget : ∀ z, q z ∈ M → zeroSecond z → z ∈ target) : source ⊆ target := by
  intro z hz
  obtain ⟨hL, hzero₀, hzero₁⟩ := hsource z hz
  exact htarget z (hfirst (q z) hL hzero₀) hzero₁

private def HasThomSumForCutoff (hE : ContinuousHermitianMetric E)
    (hF : ContinuousHermitianMetric F) (a : SupportBundleTriple X)
    (ρ : C(X, I)) (L : Set X) : Prop :=
    letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (E x) :=
      fun x ↦ InnerProductSpace.ofCore (hE.toCore x).toCore
    let Y := TotalSpace Unit E
    let p : C(Y, X) := ⟨π Unit E, continuous_proj⟩
    letI := isFiniteRank_pullback (E := F) p
    let P (i : ZMod 2) : X → Type _ := fun x ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
    let A := fun x ↦ (a.source.Fiber x ⊗[ℂ] P 0 x) × (a.target.Fiber x ⊗[ℂ] P 1 x)
    let B := fun x ↦ (a.target.Fiber x ⊗[ℂ] P 0 x) × (a.source.Fiber x ⊗[ℂ] P 1 x)
    let D (y : Y) : (p *ᵖ A) y →ₗ[ℂ] (p *ᵖ B) y :=
      thomTensorSymbol (a.datum.cutoffLinearMap ρ y.proj)
        (a.datum.inverse.cutoffLinearMap ρ y.proj) y.snd
    let G (y : Y) : (p *ᵖ B) y →ₗ[ℂ] (p *ᵖ A) y :=
      thomTensorSymbolReverse (a.datum.cutoffLinearMap ρ y.proj)
        (a.datum.inverse.cutoffLinearMap ρ y.proj) y.snd
    let aScalar (y : Y) : ℝ := (ρ y.proj : ℝ) ^ 2 + ‖y.snd‖ ^ 2
    ∀ _first : SupportedThomFirstStage (p *ᵖ A) (p *ᵖ B) D G aScalar
      {y : Y | y.proj ∈ L ∧ y.snd = (0 : E y.proj)} (hE.supportedThomHom a.compactSupportClass),
      HasTransportedDirectThomSumRepresentative hE hF a ρ L →
      compactSupportKZeroHomeomorph (sumTotalPullbackHomeomorph (E := E) (F := F))
          ((hE.sum hF).supportedThomHom a.compactSupportClass) =
        (hF.pullback p).supportedThomHom (hE.supportedThomHom a.compactSupportClass)

private theorem supportedThomHom_sum_of_cutoff (hE : ContinuousHermitianMetric E)
    (hF : ContinuousHermitianMetric F) (a : SupportBundleTriple X) (ρ : C(X, I)) (L : Set X) :
    HasThomSumForCutoff hE hF a ρ L := by
  classical
  delta HasThomSumForCutoff
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦ InnerProductSpace.ofCore (hE.toCore x).toCore
  intro Y p
  let := isFiniteRank_pullback (E := F) p
  intro P A B D G aScalar first directData
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) :=
    exteriorParityTopology (E := E) i
  let : TopologicalSpace (TotalSpace Unit A) :=
    exteriorTensorSumTopology a.source.Fiber a.target.Fiber E
  let : TopologicalSpace (TotalSpace Unit B) :=
    exteriorTensorSumTopology a.target.Fiber a.source.Fiber E
  let : ∀ x, NormedAddCommGroup (F x) := fun x ↦ (hF.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (F x) := fun x ↦
    InnerProductSpace.ofCore (hF.toCore x).toCore
  let : ∀ x, NormedAddCommGroup ((E ×ᵇ F) x) :=
    fun x ↦ ((hE.sum hF).toCore x).toNormedAddCommGroup
  let : ∀ x, SeminormedAddCommGroup ((E ×ᵇ F) x) :=
    fun x ↦ ((hE.sum hF).toCore x).toNormedAddCommGroup.toSeminormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ ((E ×ᵇ F) x) := fun x ↦
    InnerProductSpace.ofCore ((hE.sum hF).toCore x).toCore
  let Fp := p *ᵖ F
  let : IsFiniteRank Fp := isFiniteRank_pullback p
  let : ∀ y, NormedAddCommGroup (Fp y) :=
    fun y ↦ ((hF.pullback p).toCore y).toNormedAddCommGroup
  let : ∀ y, InnerProductSpace ℂ (Fp y) := fun y ↦
    InnerProductSpace.ofCore ((hF.pullback p).toCore y).toCore
  let Z := TotalSpace Unit Fp
  let : LocallyCompactSpace Z := locallyCompactSpace_totalSpace (E := Fp)
  let q : C(Z, Y) := ⟨π Unit Fp, continuous_proj⟩
  let s := sumTotalPullbackHomeomorph (E := E) (F := F)
  let r : C(Z, TotalSpace Unit (E ×ᵇ F)) := ⟨s.symm, s.symm.continuous⟩
  let b := first.representative
  let n₀ := first.source
  let n₁ := first.target
  -- The second cutoff vanishes near the entire first control, including any enlargement.
  obtain ⟨V, hV, hb, M, hM, hVM, ψ, hψzero, hψone⟩ :=
    exists_time_cutoff b.datum.control b.datum.isCompact_control
  have hcutoff := first.cutoff_maps ψ (fun y hy ↦ hψzero y (hb hy))
  have hd (y : Y) (w : b.source.Fiber y) :
      (n₁.linearEquiv y).symm (b.datum.cutoffLinearMap ψ y w) =
        (ψ y : ℂ) • D y ((n₀.linearEquiv y).symm w) := hcutoff.1 y w
  have hd' (y : Y) (w : b.target.Fiber y) :
      (n₀.linearEquiv y).symm (b.datum.inverse.cutoffLinearMap ψ y w) =
        (((ψ y : ℝ) / aScalar y : ℝ) : ℂ) • (-G y) ((n₁.linearEquiv y).symm w) :=
    hcutoff.2 y w
  let d₂ (y : Y) : (p *ᵖ A) y →ₗ[ℂ] (p *ᵖ B) y := (ψ y : ℂ) • D y
  let d₂' (y : Y) : (p *ᵖ B) y →ₗ[ℂ] (p *ᵖ A) y :=
    (((ψ y : ℝ) / aScalar y : ℝ) : ℂ) • (-G y)
  obtain ⟨rank₀, rank₁, direct⟩ := directData
  let Kt := {z : Z | z.proj ∈ M ∧ z.snd = (0 : Fp z.proj)}
  let Kc := r ⁻¹' {z : TotalSpace Unit (E ×ᵇ F) | z.proj ∈ L ∧ z.snd = 0}
  have hct : Kc ⊆ Kt := by
    apply subset_of_supportedThom_projection p q L M Kc Kt
      (fun y : Y ↦ y.snd = 0) (fun z : Z ↦ z.snd = 0)
    · intro z hz
      have hcoords : (r z).proj ∈ L ∧ (r z).snd = 0 := hz
      exact ⟨hcoords.1, congrArg Prod.fst hcoords.2, congrArg Prod.snd hcoords.2⟩
    · intro y hy hzero
      exact hVM (hb ((Set.ext_iff.mp first.control_eq y).mpr ⟨hy, hzero⟩))
    · intro z hz hzero
      exact ⟨hz, hzero⟩
  have hnonneg (y : Y) : 0 ≤ aScalar y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hScalarPositive (y : Y) (hyM : y ∉ M) : 0 < aScalar y := by
    have hy : y ∉ b.datum.control := fun hy ↦ hyM (hVM (hb hy))
    have hn := first.scalar_ne_zero y hy
    exact lt_of_le_of_ne (hnonneg y) (Ne.symm hn)
  have hpositive (z : Z) (hz : z ∉ Kt) :
      0 < (ψ z.proj : ℝ) * aScalar z.proj + ‖z.snd‖ ^ 2 :=
    cutoff_sum_pos ψ aScalar M hnonneg hψone hScalarPositive z.proj z.snd hz
  let Qp (i : ZMod 2) : Y → Type _ :=
    p *ᵖ (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i)
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (Qp i)) :=
    exteriorParityTopology (E := Fp) i
  let : TopologicalSpace (TotalSpace Unit (fun y : Y ↦
      ((p *ᵖ A) y ⊗[ℂ] Qp 0 y) × ((p *ᵖ B) y ⊗[ℂ] Qp 1 y))) := inferInstance
  let : TopologicalSpace (TotalSpace Unit (fun y : Y ↦
      ((p *ᵖ B) y ⊗[ℂ] Qp 0 y) × ((p *ᵖ A) y ⊗[ℂ] Qp 1 y))) := inferInstance
  let := rank₀
  let := rank₁
  refine transportedThomClasses_eq_of_cutoff p q (p *ᵖ A) (p *ᵖ B) F ψ aScalar
    D G (fun z ↦ z.snd) (fun y ↦ (first.square y).1) (fun y ↦ (first.square y).2)
    hnonneg (hF.pullback p).supportedThomHom _ _ first.class_eq _ Kt Kc
    ?_ ?_ hct hpositive
  · have iterated := @exists_transportedSupportedThomRepresentative_pullback.{u_1, u_2, u_3, u_1}
      Y _ _ _ X _ F _ _ _ _ p hF b ψ V hV hb hψzero M hM hψone (p *ᵖ A) (p *ᵖ B)
      _ _ _ _ _ _ _ _ n₀.symm n₁.symm d₂ d₂' hd hd'
    dsimp only [Pullback, pullbackAddCommGroup, instModulePullback] at iterated ⊢
    exact @iterated rank₀ rank₁
  · dsimp only [A, B, D, G, p, q, r, Kc, Fp, Y, Z, s,
      Pullback, pullbackAddCommGroup, instModulePullback] at direct ⊢
    with_reducible_and_instances exact direct

-- Normalize the direct-sum supported Thom map and its prescribed iterated operator.
-- Human-verified.
-- - Naturality, direct sums, and the zero section for the Thom construction. The review covers the
--   theorem statement and its documented mathematical correspondence.
private theorem supportedThomHom_sum_on_representative (hE : ContinuousHermitianMetric E)
    (hF : ContinuousHermitianMetric F) (a : SupportBundleTriple X) :
    let proj : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
    letI := isFiniteRank_pullback (E := F) proj
    compactSupportKZeroHomeomorph (sumTotalPullbackHomeomorph (E := E) (F := F))
        ((hE.sum hF).supportedThomHom a.compactSupportClass) =
      (hF.pullback proj).supportedThomHom (hE.supportedThomHom a.compactSupportClass) := by
  /- Stage 1: fix an original support representative and one admissible base
  cutoff rho with enlarged compact control L. The first Thom tensor symbol F_E
  has reverse block G_E and F_E G_E = G_E F_E = -A, where
  A = rho^2 + norm(e)^2. Its control is the zero section over L.
  Stage 2: applying the second Thom operator chooses another cutoff psi on E,
  equal to one outside a compact M containing that first control. Its two base
  maps are psi F_E and psi F_E^{-1}, extended by zero near the first control.
  They are not literally F_E and -G_E. On A nonzero interpolate their scalar
  coefficients to 1 and 1: (1-t)psi+t and (1-t)psi/A+t. Continuity uses the
  affine family of the two actual continuous endpoint boundary maps. The
  composite scalar is nonnegative everywhere and positive off M. Together
  with the negative-square F exterior symbol, this yields an invertible homotopy
  off the zero section of the pulled-back F over M. That set is compact for
  the whole homotopy. No arbitrary properness of the projection is required.
  Stage 3: at the final endpoint the odd operator is the genuine graded sum
  D_a tensor 1 + Gamma_a tensor C_E tensor 1 + Gamma_a Gamma_E tensor C_F.
  Use the standard exterior tensor isomorphism in the E-before-F order:
  xi tensor eta maps to inclusion_E(xi) wedge inclusion_F(eta).
  It preserves parity and identifies this symbol with the original symbol for
  E plus F with its orthogonal sum metric. The actual reassociation sends
  (x,(e,f)) to ((x,e),f), and the compact supports correspond under this map.
  Stage 4: the common-control homotopy, original representative formula and
  surjectivity of support representatives give the equality of homomorphisms.
  This extends the source compact-class formula to supported operators. It
  neither pulls a Kc class back along pi_E nor treats the first output symbol
  and its cutoff inverse as equal to their final homotopic normalizations. -/
  classical
  obtain ⟨U, hU, ha, L, hL, _, ρ, hρzero, hρone⟩ :=
    exists_time_cutoff a.datum.control a.datum.isCompact_control
  obtain ⟨first⟩ := exists_supportedThomFirstStage hE a ρ U hU ha hρzero L hL hρone
  exact supportedThomHom_sum_of_cutoff hE hF a ρ L first
    (exists_transportedDirectThomSumRepresentative hE hF a ρ U hU ha hρzero L hL hρone)

/-- Thom multiplication for an orthogonal direct sum is the prescribed iterated operator. -/
theorem supportedThomHom_sum (hE : ContinuousHermitianMetric E)
    (hF : ContinuousHermitianMetric F) :
    let proj : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
    letI := isFiniteRank_pullback (E := F) proj
    (compactSupportKZeroHomeomorph (sumTotalPullbackHomeomorph (E := E) (F := F))).comp
        (hE.sum hF).supportedThomHom =
      (hF.pullback proj).supportedThomHom.comp hE.supportedThomHom := by
  apply AddMonoidHom.ext
  intro ξ
  obtain ⟨a, rfl⟩ := supportBundleTriple_compactSupportClass_surjective ξ
  exact supportedThomHom_sum_on_representative hE hF a

private theorem exists_unit_tensor_sum {X : Type*} [TopologicalSpace X] {P Q : X → Type _}
    [∀ x, AddCommGroup (P x)] [∀ x, Module ℂ (P x)]
    [∀ x, AddCommGroup (Q x)] [∀ x, Module ℂ (Q x)] [∀ x, Subsingleton (Q x)]
    [TopologicalSpace (TotalSpace Unit P)] [IsFiniteRank P]
    [TopologicalSpace (TotalSpace Unit Q)] [IsFiniteRank Q]
    (u : letI := modelTopology ℂ (Bundle.Trivial X ℂ)
      Iso (Bundle.Trivial X ℂ) P) (J K : FiniteBundle X) :
    letI := modelTopology ℂ (Bundle.Trivial X ℂ)
    ∃ e : Iso J.Fiber (fun x ↦ (J.Fiber x ⊗[ℂ] P x) × (K.Fiber x ⊗[ℂ] Q x)),
      ∀ x w, e.linearEquiv x w = (w ⊗ₜ[ℂ] u.linearEquiv x 1, 0) := by
  let := modelTopology ℂ (Bundle.Trivial X ℂ)
  let := isFiniteRank_model ℂ (Bundle.Trivial X ℂ)
  let T : X → Type _ := fun x ↦ J.Fiber x ⊗[ℂ] P x
  let Z : X → Type _ := fun x ↦ K.Fiber x ⊗[ℂ] Q x
  let l (x : X) : J.Fiber x ≃ₗ[ℂ] T x :=
    (TensorProduct.rid ℂ (J.Fiber x)).symm.trans
      (TensorProduct.congr (LinearEquiv.refl ℂ (J.Fiber x)) (u.linearEquiv x))
  have hl (x : X) (w : J.Fiber x) : l x w = w ⊗ₜ[ℂ] u.linearEquiv x 1 := by
    change (TensorProduct.congr (LinearEquiv.refl ℂ (J.Fiber x)) (u.linearEquiv x))
      (w ⊗ₜ[ℂ] 1) = _
    rfl
  have hunit : Continuous (fun x : X ↦ (⟨x, u.linearEquiv x 1⟩ : TotalSpace Unit P)) := by
    have hscalar : Continuous (fun x : X ↦ (⟨x, (1 : ℂ)⟩ :
        TotalSpace Unit (Bundle.Trivial X ℂ))) := by
      apply (continuous_modelTotal_iff ℂ (Bundle.Trivial X ℂ) _).mpr
      exact (Bundle.Trivial.homeomorphProd X ℂ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact u.continuous_total.comp hscalar
  have htensor : Continuous (fun z : TotalSpace Unit J.Fiber ↦
      (⟨z.proj, z.snd ⊗ₜ[ℂ] u.linearEquiv z.proj 1⟩ : TotalSpace Unit T)) := by
    let D := TotalSpace Unit (fun x ↦ (Fin 1 → J.Fiber x) × (Fin 1 → P x))
    let : TopologicalSpace D := TopologicalSpace.induced
      (fun z : D ↦ (z.proj,
        (fun i : Fin 1 ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit J.Fiber)),
        (fun i : Fin 1 ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit P)))) inferInstance
    let lift (z : TotalSpace Unit J.Fiber) : D :=
      ⟨z.proj, (fun _ ↦ z.snd, fun _ ↦ u.linearEquiv z.proj 1)⟩
    have hL : Continuous lift := by
      apply continuous_induced_rng.mpr
      exact continuous_proj.prodMk ((continuous_pi fun _ ↦ continuous_id).prodMk
        (continuous_pi fun _ ↦ hunit.comp continuous_proj))
    have hgen : Continuous (fun z : D ↦
        (⟨z.proj, ∑ i : Fin 1, z.snd.1 i ⊗ₜ[ℂ] z.snd.2 i⟩ : TotalSpace Unit T)) :=
      continuous_iSup_rng (i := 1) continuous_coinduced_rng
    simpa [lift, Function.comp_def] using hgen.comp hL
  let F : Hom J.Fiber (fun x ↦ T x × Z x) :=
    { linearMap x := (l x).toLinearMap.prod 0
      continuous_total := by
        have h := htensor.prodMk ((continuous_zero_section Z).comp continuous_proj)
        apply continuous_induced_rng.mpr
        exact h.congr (fun z ↦ by simp only [hl, LinearMap.prod_apply,
          LinearMap.zero_apply, Function.prod_apply, Function.comp_apply,
            LinearEquiv.coe_toLinearMap]) }
  have hbij (x : X) : Function.Bijective (F.linearMap x) := by
    constructor
    · intro v w h
      exact (l x).injective (congrArg Prod.fst h)
    · intro w
      refine ⟨(l x).symm w.1, ?_⟩
      exact Prod.ext ((l x).apply_symm_apply w.1) (Subsingleton.elim _ _)
  refine ⟨F.toIso hbij, ?_⟩
  intro x w
  change (l x w, 0) = _
  rw [hl]

private theorem compactSupportClass_eq_of_enlarged_square
    {X : Type _} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {E F G H : X → Type _}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    [TopologicalSpace (TotalSpace Unit G)] [IsFiniteRank G]
    [TopologicalSpace (TotalSpace Unit H)] [IsFiniteRank H]
    (a : CompactSupportTriple E F) (b : CompactSupportTriple G H)
    (u : Iso E G) (v : Iso F H) (K : Set X) (hK : IsCompact K)
    (ha : a.control ⊆ K) (hb : b.control ⊆ K)
    (hs : ∀ (x : (Kᶜ : Set X)) (w : E x.val),
      v.linearEquiv x.val ((a.enlarge K hK ha).boundary.linearEquiv x w) =
        (b.enlarge K hK hb).boundary.linearEquiv x (u.linearEquiv x.val w)) :
    a.compactSupportClass = b.compactSupportClass := by
  rw [← a.compactSupportClass_congr u v]
  apply CompactSupportTriple.compactSupportClass_eq_of_homotopic
  have heq : ((a.congr u v).enlarge K hK ha).boundary =
      (b.enlarge K hK hb).boundary := by
    apply Iso.ext
    intro x
    apply LinearEquiv.ext
    intro w
    have h := hs x ((u.linearEquiv x.val).symm w)
    erw [LinearEquiv.apply_symm_apply] at h
    have hl := (a.congr u v).enlarge_apply K hK ha x w
    have hc := a.congr_apply u v ⟨x.val, fun hx ↦ x.property (ha hx)⟩ w
    have hv := a.enlarge_apply K hK ha x ((u.linearEquiv x.val).symm w)
    exact hl.trans (hc.trans ((congrArg (v.linearEquiv x.val) hv.symm).trans h))
  refine ⟨K, hK, ha, hb, ?_⟩
  rw [heq]
  exact IsoHomotopy.nonempty_refl _

end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
