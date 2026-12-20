/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.BundlePullback
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Basic

/-!
# Continuous transport in one original bundle frame

Public module ID: M1116.

A fiberwise linear transport between two pullbacks, continuous in both native
total-space directions, has a continuous invertible coefficient family wherever
the two base maps lie in the same original frame. Its coordinate expression
retains the specified transport exactly. If that transport is vector identity
at a point, the coefficient is identity there as well.

This local-coordinate lemma is used for nested tubular maps. It introduces no
smoothness assumption on transport: smoothness belongs to the original frame
and the geometric maps in the subsequent factorization.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Set

open scoped Manifold ContDiff in
/-- A moving base point and independent fiber coordinates give a smooth section of the frame. -/
theorem contMDiffOn_trivialization_symm_of_contMDiff
    {X Y F EX HX EY HY : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace HX] [TopologicalSpace HY] [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace HX X] [ChartedSpace HY Y]
    {IX : ModelWithCorners ℝ EX HX} {IY : ModelWithCorners ℝ EY HY}
    {B : Y → Type*} [∀ y, AddCommGroup (B y)] [∀ y, Module ℝ (B y)]
    [∀ y, TopologicalSpace (B y)] [TopologicalSpace (TotalSpace F B)]
    [FiberBundle F B] [VectorBundle ℝ F B] [ContMDiffVectorBundle ∞ F B IY]
    (b : X → Y) (hb : ContMDiff IX IY ∞ b)
    (e : Trivialization F (π F B)) [MemTrivializationAtlas e] :
    ContMDiffOn (IX.prod 𝓘(ℝ, F)) (IY.prod 𝓘(ℝ, F)) ∞
      (fun p : X × F ↦ (⟨b p.1, e.symm (b p.1) p.2⟩ : TotalSpace F B))
      ((b ⁻¹' e.baseSet) ×ˢ univ) := by
  have h := e.contMDiffOn_symm.comp ((hb.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    (fun p (hp : p ∈ (b ⁻¹' e.baseSet) ×ˢ univ) ↦ e.mem_target.mpr hp.1)
  exact h.congr (fun p hp ↦ e.mk_symm hp.1 p.2)

/-- In a frame chart, a zero fiber coordinate follows the chosen map on the zero section. -/
theorem eventuallyEq_frame_zeroSection {X Y F Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F] [Zero F]
    {B : Y → Type*} [∀ y, Zero (B y)] [∀ y, Nonempty (B y)] [TopologicalSpace (TotalSpace F B)]
    (e : Trivialization F (π F B)) (b : X → Y) (x : X) (hb : ContinuousAt b x)
    (hx : b x ∈ e.baseSet) (q : TotalSpace F B → Z) (g : Y → Z)
    (he : ∀ y ∈ e.baseSet, e.symm y 0 = (0 : B y))
    (hzero : ∀ y, q ⟨y, 0⟩ = g y) :
    (fun v ↦ q ⟨b v, e.symm (b v) 0⟩) =ᶠ[nhds x] g ∘ b := by
  filter_upwards [hb (e.open_baseSet.mem_nhds hx)] with v hv
  change q ⟨b v, e.symm (b v) 0⟩ = g (b v)
  rw [he _ hv]
  exact hzero _

open scoped Manifold ContDiff in
/-- Smoothness of a pullback total-space map with smooth base is equivalent to that of its lift. -/
theorem contMDiff_pullbackLift_iff {P Q W EP EQ EW HW V : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [NormedAddCommGroup EW] [NormedSpace ℝ EW] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] [ChartedSpace EP P] [TopologicalSpace Q] [ChartedSpace EQ Q]
    [TopologicalSpace W] [TopologicalSpace HW] [ChartedSpace HW W]
    {IW : ModelWithCorners ℝ EW HW}
    {D : Q → Type*} [TopologicalSpace (TotalSpace V D)] [∀ x, TopologicalSpace (D x)]
    [∀ x, Nonempty (D x)] [FiberBundle V D] (f : ContMDiffMap 𝓘(ℝ, EP) 𝓘(ℝ, EQ) P Q ∞)
    (g : W → TotalSpace V ((f : P → Q) *ᵖ D))
    (hbase : ContMDiff IW 𝓘(ℝ, EP) ∞ (fun w ↦ (g w).proj)) :
    letI := FiberBundle.pullback (F := V) (E := D) (⟨f, f.contMDiff.continuous⟩ : C(P, Q))
    ContMDiff IW (𝓘(ℝ, EP).prod 𝓘(ℝ, V)) ∞ g ↔
      ContMDiff IW (𝓘(ℝ, EQ).prod 𝓘(ℝ, V)) ∞
        (Pullback.lift (f : P → Q) ∘ g) := by
  let := FiberBundle.pullback (F := V) (E := D) (⟨f, f.contMDiff.continuous⟩ : C(P, Q))
  constructor
  · intro h w
    exact Bundle.contMDiffAt_totalSpace_iff.mpr
      ⟨f.contMDiff.contMDiffAt.comp w (hbase w),
        (Bundle.contMDiffAt_totalSpace_iff.mp (h w)).2⟩
  · intro h w
    exact Bundle.contMDiffAt_totalSpace_iff.mpr
      ⟨hbase w, (Bundle.contMDiffAt_totalSpace_iff.mp (h w)).2⟩

open scoped Manifold ContDiff in
/-- Two lifts agreeing in the original bundle have the same smooth fiber coordinates. -/
theorem contMDiff_pullback_of_lift_eq {P Q R W EP EQ ER EW HW V : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [NormedAddCommGroup ER] [NormedSpace ℝ ER] [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] [ChartedSpace EP P] [TopologicalSpace Q] [ChartedSpace EQ Q]
    [TopologicalSpace R] [ChartedSpace ER R] [TopologicalSpace W] [TopologicalSpace HW]
    [ChartedSpace HW W] {IW : ModelWithCorners ℝ EW HW}
    {D : R → Type*} [TopologicalSpace (TotalSpace V D)] [∀ x, TopologicalSpace (D x)]
    [∀ x, Nonempty (D x)] [FiberBundle V D]
    (f : ContMDiffMap 𝓘(ℝ, EP) 𝓘(ℝ, ER) P R ∞)
    (g : ContMDiffMap 𝓘(ℝ, EQ) 𝓘(ℝ, ER) Q R ∞)
    (u : W → TotalSpace V ((f : P → R) *ᵖ D))
    (v : W → TotalSpace V ((g : Q → R) *ᵖ D))
    (hu : letI := FiberBundle.pullback (F := V) (E := D) (⟨f, f.contMDiff.continuous⟩ : C(P, R))
      ContMDiff IW (𝓘(ℝ, EP).prod 𝓘(ℝ, V)) ∞ u)
    (hv : ContMDiff IW 𝓘(ℝ, EQ) ∞ (fun w ↦ (v w).proj))
    (h : ∀ w, Pullback.lift (f : P → R) (u w) = Pullback.lift (g : Q → R) (v w)) :
    letI := FiberBundle.pullback (F := V) (E := D) (⟨g, g.contMDiff.continuous⟩ : C(Q, R))
    ContMDiff IW (𝓘(ℝ, EQ).prod 𝓘(ℝ, V)) ∞ v := by
  let := FiberBundle.pullback (F := V) (E := D) (⟨f, f.contMDiff.continuous⟩ : C(P, R))
  let := FiberBundle.pullback (F := V) (E := D) (⟨g, g.contMDiff.continuous⟩ : C(Q, R))
  have hbase : ContMDiff IW 𝓘(ℝ, EP) ∞ (fun w ↦ (u w).proj) :=
    (Bundle.contMDiff_proj ((f : P → R) *ᵖ D)).comp hu
  have hlift := (contMDiff_pullbackLift_iff f u hbase).mp hu
  exact (contMDiff_pullbackLift_iff g v hv).mpr (hlift.congr fun w ↦ (h w).symm)

variable {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Y → Type*} [∀ y, AddCommGroup (B y)] [∀ y, Module ℝ (B y)]
  [TopologicalSpace (TotalSpace F B)]

/-- Actual bundle transport is a continuous invertible coefficient in the same original frame. -/
theorem exists_bundleTransport_coefficients (a b : C(X, Y))
    (R : ∀ x, B (a x) ≃ₗ[ℝ] B (b x))
    (hR : Continuous (fun z : TotalSpace F ((a : X → Y) *ᵖ B) ↦
      (⟨b z.proj, R z.proj z.snd⟩ : TotalSpace F B)))
    (hRi : Continuous (fun z : TotalSpace F ((b : X → Y) *ᵖ B) ↦
      (⟨a z.proj, (R z.proj).symm z.snd⟩ : TotalSpace F B)))
    (e : Trivialization F (π F B)) [e.IsLinear ℝ] :
    ∃ A : X → F ≃L[ℝ] F,
      ContinuousOn (fun p : X × F ↦ A p.1 p.2)
        ((a ⁻¹' e.baseSet ∩ b ⁻¹' e.baseSet) ×ˢ univ) ∧
      ContinuousOn (fun p : X × F ↦ (A p.1).symm p.2)
        ((a ⁻¹' e.baseSet ∩ b ⁻¹' e.baseSet) ×ˢ univ) ∧
      (∀ x, a x ∈ e.baseSet → b x ∈ e.baseSet → ∀ w : F,
        R x (e.symm (a x) w) = e.symm (b x) (A x w)) ∧
      (∀ x, a x ∈ e.baseSet → b x ∈ e.baseSet →
        (∀ v : B (a x), (⟨b x, R x v⟩ : TotalSpace F B) = ⟨a x, v⟩) →
          A x = ContinuousLinearEquiv.refl ℝ F) := by
  classical
  let S := a ⁻¹' e.baseSet ∩ b ⁻¹' e.baseSet
  let A (x : X) : F ≃L[ℝ] F :=
    if hx : x ∈ S then
      (((e.linearEquivAt ℝ (a x) hx.1).symm.trans (R x)).trans
        (e.linearEquivAt ℝ (b x) hx.2)).toContinuousLinearEquiv
    else ContinuousLinearEquiv.refl ℝ F
  have hA (x : X) (hx : x ∈ S) (w : F) :
      A x w = (e (⟨b x, R x (e.symm (a x) w)⟩ : TotalSpace F B)).2 := by
    dsimp only [A]
    rw [dite_eq_left hx]
    rfl
  have hAi (x : X) (hx : x ∈ S) (w : F) :
      (A x).symm w = (e (⟨a x, (R x).symm (e.symm (b x) w)⟩ : TotalSpace F B)).2 := by
    dsimp only [A]
    rw [dite_eq_left hx]
    rfl
  -- Use the original pullback topology to move through the chosen frame and transport.
  have hcoord (c d : C(X, Y)) (T : ∀ x, B (c x) ≃ₗ[ℝ] B (d x))
      (hT : Continuous (fun z : TotalSpace F ((c : X → Y) *ᵖ B) ↦
        (⟨d z.proj, T z.proj z.snd⟩ : TotalSpace F B))) :
      ContinuousOn (fun p : X × F ↦
        (e (⟨d p.1, T p.1 (e.symm (c p.1) p.2)⟩ : TotalSpace F B)).2)
        ((c ⁻¹' e.baseSet ∩ d ⁻¹' e.baseSet) ×ˢ univ) := by
    let L : X × F → TotalSpace F ((c : X → Y) *ᵖ B) :=
      fun p ↦ ⟨p.1, e.symm (c p.1) p.2⟩
    have hL : ContinuousOn L ((c ⁻¹' e.baseSet ∩ d ⁻¹' e.baseSet) ×ˢ univ) := by
      rw [(inducing_pullbackTotalSpaceEmbedding F B c).continuousOn_iff]
      exact continuous_fst.continuousOn.prodMk
        (e.continuousOn_symm.comp
          ((c.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
          (fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩))
    exact (e.continuousOn.comp (hT.comp_continuousOn hL)
      (fun p hp ↦ e.mem_source.mpr hp.1.2)).snd
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · exact (hcoord a b R hR).congr (fun p hp ↦ hA p.1 hp.1 p.2)
  · apply ((hcoord b a (fun x ↦ (R x).symm) hRi).mono ?_).congr
      (fun p hp ↦ hAi p.1 (Set.mem_prod.mp hp).1 p.2)
    intro p hp
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · intro x ha hb w
    rw [hA x ⟨ha, hb⟩ w, e.symm_apply_apply_mk hb]
  · -- Exact identity in the native total space becomes exact identity in this same frame.
    intro x ha hb hzero
    apply ContinuousLinearEquiv.ext
    funext w
    rw [hA x ⟨ha, hb⟩ w, hzero, e.apply_mk_symm ha]
    rfl

end AtiyahSinger
