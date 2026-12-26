/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.SupportedThomRepresentative

/-!
# Additivity of the supported Thom representatives

Tensor distributivity identifies the representative of a direct sum with the sum of its
representatives.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (hinner : Continuous (fun z : TotalSpace Unit (E ×ᵇ E) ↦ inner ℂ z.snd.1 z.snd.2))
  (a : SupportBundleTriple X)

local notation "Even" => fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0
local notation "Odd" => fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1
local notation "Source" => fun x : X ↦
  (a.source.Fiber x ⊗[ℂ] Even x) × (a.target.Fiber x ⊗[ℂ] Odd x)
local notation "Target" => fun x : X ↦
  (a.target.Fiber x ⊗[ℂ] Even x) × (a.source.Fiber x ⊗[ℂ] Odd x)
local notation "PullSource" => (π Unit E) *ᵖ Source
local notation "PullTarget" => (π Unit E) *ᵖ Target

-- Identify the original direct-sum tensor symbol with the sum of its two support classes.
private theorem thomTensorSymbol_sum_compatibility
    {A₀ : Type _} {A₁ : Type _} {B₀ : Type _} {B₁ : Type _} {W : Type _}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (u₀ : ((A₀ × B₀) ⊗[ℂ] (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0)) ≃ₗ[ℂ] ((A₀ ⊗[ℂ]
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0)) × (B₀ ⊗[ℂ] (CliffordAlgebra.evenOdd (0
      : QuadraticForm ℂ W) 0))))
    (u₁ : ((A₁ × B₁) ⊗[ℂ] (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1)) ≃ₗ[ℂ] ((A₁ ⊗[ℂ]
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1)) × (B₁ ⊗[ℂ] (CliffordAlgebra.evenOdd (0
      : QuadraticForm ℂ W) 1))))
    (v₀ : ((A₁ × B₁) ⊗[ℂ] (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0)) ≃ₗ[ℂ] ((A₁ ⊗[ℂ]
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0)) × (B₁ ⊗[ℂ] (CliffordAlgebra.evenOdd (0
      : QuadraticForm ℂ W) 0))))
    (v₁ : ((A₀ × B₀) ⊗[ℂ] (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1)) ≃ₗ[ℂ] ((A₀ ⊗[ℂ]
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1)) × (B₀ ⊗[ℂ] (CliffordAlgebra.evenOdd (0
      : QuadraticForm ℂ W) 1))))
    (hu₀ : ∀ r s, u₀ (r ⊗ₜ[ℂ] s) = (r.1 ⊗ₜ[ℂ] s, r.2 ⊗ₜ[ℂ] s))
    (hu₁ : ∀ r s, u₁ (r ⊗ₜ[ℂ] s) = (r.1 ⊗ₜ[ℂ] s, r.2 ⊗ₜ[ℂ] s))
    (hv₀ : ∀ r s, v₀ (r ⊗ₜ[ℂ] s) = (r.1 ⊗ₜ[ℂ] s, r.2 ⊗ₜ[ℂ] s))
    (hv₁ : ∀ r s, v₁ (r ⊗ₜ[ℂ] s) = (r.1 ⊗ₜ[ℂ] s, r.2 ⊗ₜ[ℂ] s))
    (U : (((A₀ × B₀) ⊗[ℂ] (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0)) × ((A₁ × B₁) ⊗[ℂ]
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1))) ≃ₗ[ℂ]
      (((A₀ ⊗[ℂ] (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0)) × (A₁ ⊗[ℂ]
        (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1))) × ((B₀ ⊗[ℂ] (CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ W) 0)) × (B₁ ⊗[ℂ] (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)
        1)))))
    (V : (((A₁ × B₁) ⊗[ℂ] (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0)) × ((A₀ × B₀) ⊗[ℂ]
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1))) ≃ₗ[ℂ]
      (((A₁ ⊗[ℂ] (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 0)) × (A₀ ⊗[ℂ]
        (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) 1))) × ((B₁ ⊗[ℂ] (CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ W) 0)) × (B₀ ⊗[ℂ] (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W)
        1)))))
    (hU : ∀ r, U r = (((u₀ r.1).1, (u₁ r.2).1), ((u₀ r.1).2, (u₁ r.2).2)))
    (hV : ∀ r, V r = (((v₀ r.1).1, (v₁ r.2).1), ((v₀ r.1).2, (v₁ r.2).2)))
    (d : (A₀ × B₀) →ₗ[ℂ] (A₁ × B₁))
    (d' : (A₁ × B₁) →ₗ[ℂ] (A₀ × B₀))
    (d₀ : A₀ →ₗ[ℂ] A₁) (d₁ : B₀ →ₗ[ℂ] B₁)
    (d₀' : A₁ →ₗ[ℂ] A₀) (d₁' : B₁ →ₗ[ℂ] B₀)
    (hd : ∀ r, d r = (d₀ r.1, d₁ r.2))
    (hd' : ∀ r, d' r = (d₀' r.1, d₁' r.2)) (w : W) :
    V.toLinearMap.comp (thomTensorSymbol d d' w) =
      ((thomTensorSymbol d₀ d₀' w).prodMap
        (thomTensorSymbol d₁ d₁' w)).comp U.toLinearMap := by
  as_aux_lemma =>
    -- Each original summand is determined by its pure tensors, including both parity signs.
    apply LinearMap.prod_ext <;> apply TensorProduct.ext' <;> rintro ⟨r₀, r₁⟩ s <;>
      simp only [thomTensorSymbol, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.prod_apply, Function.prod,
        LinearMap.coprod_apply, LinearMap.prodMap_apply, LinearMap.neg_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        map_zero, map_neg, zero_add, add_zero,
        Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg,
        hd, hd', hU, hV, hu₀, hu₁, hv₀, hv₁]

omit [LocallyCompactSpace X] [T2Space X] in
private theorem exists_thomTensor_distribution (J J' : FiniteBundle X) (i : ZMod 2) :
    ∃ e : Iso (fun x ↦ (J.Fiber x × J'.Fiber x) ⊗[ℂ]
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i)
      (fun x ↦ (J.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd
          (0 : QuadraticForm ℂ (E x)) i) ×
        (J'.Fiber x ⊗[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i)),
      ∀ x u v, e.linearEquiv x (u ⊗ₜ[ℂ] v) = (u.1 ⊗ₜ[ℂ] v, u.2 ⊗ₜ[ℂ] v) := by
  let W : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
  let S := fun x ↦ (J.Fiber x × J'.Fiber x) ⊗[ℂ] W x
  let T₀ := fun x ↦ J.Fiber x ⊗[ℂ] W x
  let T₁ := fun x ↦ J'.Fiber x ⊗[ℂ] W x
  let f : Hom S T₀ := (sumFst (E := J.Fiber) (F := J'.Fiber)).tensor (Hom.id W)
  let g : Hom S T₁ := (sumSnd (E := J.Fiber) (F := J'.Fiber)).tensor (Hom.id W)
  let d (x : X) := TensorProduct.prodLeft ℂ ℂ (J.Fiber x) (J'.Fiber x) (W x)
  have hd (x : X) (w : S x) : d x w = (f.linearMap x w, g.linearMap x w) := by
    have hm : (d x).toLinearMap = (f.linearMap x).prod (g.linearMap x) := by
      apply TensorProduct.ext'
      intro u v
      rfl
    exact LinearMap.congr_fun hm w
  let D : Hom S (T₀ ×ᵇ T₁) :=
    { linearMap x := (d x).toLinearMap
      continuous_total := by
        apply continuous_induced_rng.mpr
        apply (f.continuous_total.prodMk g.continuous_total).congr
        intro z
        exact congrArg (fun w ↦
          ((⟨z.proj, w.1⟩ : TotalSpace Unit T₀),
            (⟨z.proj, w.2⟩ : TotalSpace Unit T₁))) (hd z.proj z.snd).symm }
  exact ⟨D.toIso (fun x ↦ (d x).bijective), fun _ _ _ ↦ rfl⟩

omit [LocallyCompactSpace X] [T2Space X] in
private theorem exists_thomTensor_shuffle (J J' K K' : FiniteBundle X) :
    ∃ e : Iso (fun x ↦ ((J.Fiber x ⊗[ℂ] Even x) × (J'.Fiber x ⊗[ℂ] Even x)) ×
        ((K.Fiber x ⊗[ℂ] Odd x) × (K'.Fiber x ⊗[ℂ] Odd x)))
      (fun x ↦ ((J.Fiber x ⊗[ℂ] Even x) × (K.Fiber x ⊗[ℂ] Odd x)) ×
        ((J'.Fiber x ⊗[ℂ] Even x) × (K'.Fiber x ⊗[ℂ] Odd x))),
      ∀ x w, e.linearEquiv x w = ((w.1.1, w.2.1), (w.1.2, w.2.2)) := by
  let S₀ := fun x ↦ J.Fiber x ⊗[ℂ] Even x
  let S₁ := fun x ↦ J'.Fiber x ⊗[ℂ] Even x
  let T₀ := fun x ↦ K.Fiber x ⊗[ℂ] Odd x
  let T₁ := fun x ↦ K'.Fiber x ⊗[ℂ] Odd x
  let S := (S₀ ×ᵇ S₁) ×ᵇ (T₀ ×ᵇ T₁)
  let p₁ : Hom S S₀ := sumFst.comp sumFst
  let p₂ : Hom S S₁ := sumSnd.comp sumFst
  let p₃ : Hom S T₀ := sumFst.comp sumSnd
  let p₄ : Hom S T₁ := sumSnd.comp sumSnd
  let f : Hom S (S₀ ×ᵇ T₀) :=
    { linearMap x := (p₁.linearMap x).prod (p₃.linearMap x)
      continuous_total := continuous_induced_rng.mpr
        (p₁.continuous_total.prodMk p₃.continuous_total) }
  let g : Hom S (S₁ ×ᵇ T₁) :=
    { linearMap x := (p₂.linearMap x).prod (p₄.linearMap x)
      continuous_total := continuous_induced_rng.mpr
        (p₂.continuous_total.prodMk p₄.continuous_total) }
  let q : Hom S ((S₀ ×ᵇ T₀) ×ᵇ (S₁ ×ᵇ T₁)) :=
    { linearMap x := (LinearEquiv.prodProdProdComm ℂ (S₀ x) (S₁ x)
          (T₀ x) (T₁ x)).toLinearMap
      continuous_total := continuous_induced_rng.mpr
        (f.continuous_total.prodMk g.continuous_total) }
  exact ⟨q.toIso (fun x ↦ (LinearEquiv.prodProdProdComm ℂ (S₀ x) (S₁ x)
    (T₀ x) (T₁ x)).bijective), fun _ _ ↦ rfl⟩

private def pullbackSumOutputIso {Y : Type*} [TopologicalSpace Y] (p : C(Y, X))
    {A B C : X → Type*}
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)] [TopologicalSpace (TotalSpace Unit A)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [TopologicalSpace (TotalSpace Unit B)]
    [∀ x, AddCommGroup (C x)] [∀ x, Module ℂ (C x)] [TopologicalSpace (TotalSpace Unit C)]
    [IsFiniteRank ((p : Y → X) *ᵖ A)] [IsFiniteRank ((p : Y → X) *ᵖ B)]
    [IsFiniteRank ((p : Y → X) *ᵖ C)]
    (e : Iso A (B ×ᵇ C)) :
    Iso ((p : Y → X) *ᵖ A) (((p : Y → X) *ᵖ B) ×ᵇ ((p : Y → X) *ᵖ C)) := by
  let eₚ := (e.pullback p).toHom
  let b := ((sumFst (E := B) (F := C)).pullback p).comp eₚ
  let c := ((sumSnd (E := B) (F := C)).pullback p).comp eₚ
  let f : Hom ((p : Y → X) *ᵖ A) (((p : Y → X) *ᵖ B) ×ᵇ ((p : Y → X) *ᵖ C)) :=
    { linearMap z := (e.linearEquiv (p z)).toLinearMap
      continuous_total := continuous_induced_rng.mpr
        (b.continuous_total.prodMk c.continuous_total) }
  exact f.toIso (fun z ↦ (e.linearEquiv (p z)).bijective)

/-- Tensoring the actual direct-sum representative adds its two prescribed support classes. -/
theorem supportedThomProductClass_sum
    (b : SupportBundleTriple X) (ρ : C(X, I)) (U : Set X) (hU : IsOpen U)
    (ha : a.datum.control ⊆ U) (hb : b.datum.control ⊆ U)
    (hzero : ∀ x ∈ U, ρ x = 0) (L : Set X) (hL : IsCompact L)
    (hone : ∀ x ∉ L, ρ x = 1) :
    supportedThomProductClass E hinner (a.sum b) ρ U hU
        (Set.union_subset ha hb) hzero L hL hone =
      supportedThomProductClass E hinner a ρ U hU ha hzero L hL hone +
        supportedThomProductClass E hinner b ρ U hU hb hzero L hL hone := by
  classical
  let Z := TotalSpace Unit E
  let p : C(Z, X) := ⟨π Unit E, continuous_proj⟩
  obtain ⟨u₀, hu₀⟩ := exists_thomTensor_distribution E a.source b.source 0
  obtain ⟨u₁, hu₁⟩ := exists_thomTensor_distribution E a.target b.target 1
  obtain ⟨v₀, hv₀⟩ := exists_thomTensor_distribution E a.target b.target 0
  obtain ⟨v₁, hv₁⟩ := exists_thomTensor_distribution E a.source b.source 1
  obtain ⟨U₀, hU₀⟩ := exists_thomTensor_shuffle E a.source b.source a.target b.target
  obtain ⟨V₀, hV₀⟩ := exists_thomTensor_shuffle E a.target b.target a.source b.source
  let Ubase := (u₀.sum u₁).trans U₀
  let Vbase := (v₀.sum v₁).trans V₀
  have hUv (x : X) (w) : Ubase.linearEquiv x w =
      (((u₀.linearEquiv x w.1).1, (u₁.linearEquiv x w.2).1),
        ((u₀.linearEquiv x w.1).2, (u₁.linearEquiv x w.2).2)) :=
    hU₀ x _
  have hVv (x : X) (w) : Vbase.linearEquiv x w =
      (((v₀.linearEquiv x w.1).1, (v₁.linearEquiv x w.2).1),
        ((v₀.linearEquiv x w.1).2, (v₁.linearEquiv x w.2).2)) :=
    hV₀ x _
  clear_value Ubase Vbase
  let source (c : SupportBundleTriple X) : X → Type _ := fun x ↦
    (c.source.Fiber x ⊗[ℂ] Even x) × (c.target.Fiber x ⊗[ℂ] Odd x)
  let target (c : SupportBundleTriple X) : X → Type _ := fun x ↦
    (c.target.Fiber x ⊗[ℂ] Even x) × (c.source.Fiber x ⊗[ℂ] Odd x)
  let (c : SupportBundleTriple X) : IsFiniteRank (p *ᵖ (source c)) :=
    isFiniteRank_pullback (E := source c) p
  let (c : SupportBundleTriple X) : IsFiniteRank (p *ᵖ (target c)) :=
    isFiniteRank_pullback (E := target c) p
  let e := pullbackSumOutputIso p (B := source a) (C := source b) Ubase
  let f := pullbackSumOutputIso p (B := target a) (C := target b) Vbase
  have he (z : Z) (w) : e.linearEquiv z w = Ubase.linearEquiv z.proj w := rfl
  have hf (z : Z) (w) : f.linearEquiv z w = Vbase.linearEquiv z.proj w := rfl
  clear_value e f
  let Aab := supportedThomTriple E hinner (a.sum b) ρ U hU
    (Set.union_subset ha hb) hzero L hL hone
  let Aa := supportedThomTriple E hinner a ρ U hU ha hzero L hL hone
  let Ab := supportedThomTriple E hinner b ρ U hU hb hzero L hL hone
  change Aab.compactSupportClass = Aa.compactSupportClass + Ab.compactSupportClass
  let K : Set Z := {z | z.proj ∈ L ∧ z.snd = 0}
  have hK : IsCompact K := Aab.isCompact_control
  have habK : Aab.control ⊆ K := fun _ hz ↦ hz
  have haK : Aa.control ⊆ K := fun _ hz ↦ hz
  have hbK : Ab.control ⊆ K := fun _ hz ↦ hz
  have hab_formula (z : (Kᶜ : Set Z)) (w : (p *ᵖ (source (a.sum b))) z.val) :
      Aab.boundary.linearEquiv ⟨z.val, fun hz ↦ z.property (habK hz)⟩ w =
        thomTensorSymbol ((a.sum b).datum.cutoffLinearMap ρ z.val.proj)
          ((a.sum b).datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w := by
    change thomTensorSymbol ((a.sum b).datum.cutoffLinearMap ρ z.val.proj)
      ((a.sum b).datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w =
        thomTensorSymbol ((a.sum b).datum.cutoffLinearMap ρ z.val.proj)
          ((a.sum b).datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w
    rfl
  have ha_formula (z : (Kᶜ : Set Z)) (w : (p *ᵖ (source a)) z.val) :
      Aa.boundary.linearEquiv ⟨z.val, fun hz ↦ z.property (haK hz)⟩ w =
        thomTensorSymbol (a.datum.cutoffLinearMap ρ z.val.proj)
          (a.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w := by
    change thomTensorSymbol (a.datum.cutoffLinearMap ρ z.val.proj)
      (a.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w =
        thomTensorSymbol (a.datum.cutoffLinearMap ρ z.val.proj)
          (a.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w
    rfl
  have hb_formula (z : (Kᶜ : Set Z)) (w : (p *ᵖ (source b)) z.val) :
      Ab.boundary.linearEquiv ⟨z.val, fun hz ↦ z.property (hbK hz)⟩ w =
        thomTensorSymbol (b.datum.cutoffLinearMap ρ z.val.proj)
          (b.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w := by
    change thomTensorSymbol (b.datum.cutoffLinearMap ρ z.val.proj)
      (b.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w =
        thomTensorSymbol (b.datum.cutoffLinearMap ρ z.val.proj)
          (b.datum.inverse.cutoffLinearMap ρ z.val.proj) z.val.snd w
    rfl
  clear_value Aab Aa Ab
  rw [← Aa.compactSupportClass_sum Ab]
  have hsubset : (Aa.sum Ab).control ⊆ K := fun _ hz ↦ hz.elim (fun h ↦ haK h) (fun h ↦ hbK h)
  refine Aab.compactSupportClass_eq_of_boundary_restrictions (Aa.sum Ab) e f K hK
    habK hsubset ?_
  -- The base cutoff maps commute with direct sums, including the common zero region.
  have hcutoffs (x : X) := cutoffSymbol_sum a.source a.target b.source b.target
    a.datum b.datum ρ (fun y hy ↦ hzero y (hy.elim (fun h ↦ ha h) (fun h ↦ hb h))) x
  intro z w
  have hsquare := thomTensorSymbol_sum_compatibility
      (u₀.linearEquiv z.val.proj) (u₁.linearEquiv z.val.proj)
      (v₀.linearEquiv z.val.proj) (v₁.linearEquiv z.val.proj)
      (hu₀ z.val.proj) (hu₁ z.val.proj) (hv₀ z.val.proj) (hv₁ z.val.proj)
      (Ubase.linearEquiv z.val.proj) (Vbase.linearEquiv z.val.proj)
      (hUv z.val.proj) (hVv z.val.proj)
      ((a.sum b).datum.cutoffLinearMap ρ z.val.proj)
      ((a.sum b).datum.inverse.cutoffLinearMap ρ z.val.proj)
      (a.datum.cutoffLinearMap ρ z.val.proj) (b.datum.cutoffLinearMap ρ z.val.proj)
      (a.datum.inverse.cutoffLinearMap ρ z.val.proj)
      (b.datum.inverse.cutoffLinearMap ρ z.val.proj)
      (hcutoffs z.val.proj).1 (hcutoffs z.val.proj).2 z.val.snd
  let zsum : (((Aa.sum Ab).control)ᶜ : Set Z) :=
    ⟨z.val, fun hz ↦ z.property (hsubset hz)⟩
  have hl := (hf z.val _).trans
    (congrArg (Vbase.linearEquiv z.val.proj) (hab_formula z w))
  have hpair := congrArg₂
    (fun (r : (p *ᵖ (target a)) z.val) (s : (p *ᵖ (target b)) z.val) ↦ (r, s))
    (ha_formula z (Ubase.linearEquiv z.val.proj w).1)
    (hb_formula z (Ubase.linearEquiv z.val.proj w).2)
  have hraw := CompactSupportTriple.sum_boundary_apply Aa Ab zsum
    (Ubase.linearEquiv z.val.proj w)
  have hr := (congrArg ((Aa.sum Ab).boundary.linearEquiv zsum) (he z.val w)).trans
    (hraw.trans hpair)
  exact hl.trans ((LinearMap.congr_fun hsquare w).trans hr.symm)

end AtiyahSinger.ComplexBundle
