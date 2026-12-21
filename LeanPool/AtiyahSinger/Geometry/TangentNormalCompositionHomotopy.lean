/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.DoubleExactSequenceHomotopy
public import LeanPool.AtiyahSinger.Geometry.TangentNormalComposition
public import LeanPool.AtiyahSinger.Geometry.NormalEmbeddingComposition
public import LeanPool.AtiyahSinger.Geometry.TangentNormalBundle
public import LeanPool.AtiyahSinger.Geometry.TangentVerticalNaturality

/-!
# Actual homotopy between the two ordered normal comparisons

Public module ID: M1492.

The original four normal injection/projection squares identify the two endpoint
splittings in a genuine three-shear homotopy. All maps act on the original
quotients, pullbacks and native product bundles. The resulting whole real
parameter cylinder is a homeomorphism, with a jointly continuous inverse.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Manifold Topology
open scoped ContDiff

attribute [local instance] tangentBundleFullChartedSpace tangentBundle_full_isManifold
attribute [local instance] normalBundleTopology

section Composition

variable {E F G M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ, G) ∞ P]
  (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
  (g : ContMDiffMap 𝓘(ℝ, F) 𝓘(ℝ, G) N P ∞)
  (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
  (hg : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g)
  (hgf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (g.comp f))

local notation "TM" => TangentBundle 𝓘(ℝ, E) M
local notation "TN" => TangentBundle 𝓘(ℝ, F) N
local notation "TP" => TangentBundle 𝓘(ℝ, G) P
local notation "Tf" => smoothTangentMap f
local notation "Tg" => smoothTangentMap g
local notation "Tgf" => smoothTangentMap (g.comp f)
local notation "νf" => NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f
local notation "νg" => NormalBundle 𝓘(ℝ, F) 𝓘(ℝ, G) g
local notation "νgf" => NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, G) (g.comp f)
local notation "νTf" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, F × F) Tf
local notation "νTg" => NormalBundle 𝓘(ℝ, F × F) 𝓘(ℝ, G × G) Tg
local notation "νTgf" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) Tgf
local notation "νTC" => NormalBundle 𝓘(ℝ, E × E) 𝓘(ℝ, G × G)
  (ContMDiffMap.comp (smoothTangentMap g) (smoothTangentMap f))

local notation "Vf" => NormalModel E F
local notation "Vg" => NormalModel F G
local notation "Vgf" => NormalModel E G
local notation "VTf" => NormalModel (E × E) (F × F)
local notation "VTg" => NormalModel (F × F) (G × G)
local notation "VTgf" => NormalModel (E × E) (G × G)
local notation "AP" => ((smoothTangentBundleProjection E M : TM → M) *ᵖ νf)
local notation "BP" => ((fun z : TM ↦ f (Bundle.TotalSpace.proj z)) *ᵖ νg)
local notation "CP" => ((smoothTangentBundleProjection E M : TM → M) *ᵖ νgf)
local notation "GP" => ((Tf : TM → TN) *ᵖ νTg)
local notation "N₀" => TotalSpace VTgf νTgf
local notation "N₁" => TotalSpace (VTf × VTg) (νTf ×ᵇ GP)
local notation "XX" => TotalSpace ((Vf × Vg) × (Vf × Vg)) ((AP ×ᵇ BP) ×ᵇ (AP ×ᵇ BP))
local notation "YY" => TotalSpace ((Vf × Vf) × (Vg × Vg)) ((AP ×ᵇ AP) ×ᵇ (BP ×ᵇ BP))

private def bundleFiberwiseHomeomorph {B V W : Type*}
    {E F : B → Type*} [TopologicalSpace (TotalSpace V E)] [TopologicalSpace (TotalSpace W F)]
    (e : ∀ x, E x ≃ F x)
    (he : Continuous (fun z : TotalSpace V E ↦ (⟨z.proj, e z.proj z.snd⟩ : TotalSpace W F)))
    (hei : Continuous (fun z : TotalSpace W F ↦
      (⟨z.proj, (e z.proj).symm z.snd⟩ : TotalSpace V E))) :
    TotalSpace V E ≃ₜ TotalSpace W F where
  toFun z := ⟨z.proj, e z.proj z.snd⟩
  invFun z := ⟨z.proj, (e z.proj).symm z.snd⟩
  left_inv z := TotalSpace.ext rfl (heq_of_eq ((e z.proj).symm_apply_apply z.snd))
  right_inv z := TotalSpace.ext rfl (heq_of_eq ((e z.proj).apply_symm_apply z.snd))
  continuous_toFun := he
  continuous_invFun := hei

private def bundleProdHomeomorph {B V W V' W' : Type*}
    {E F E' F' : B → Type*}
    [TopologicalSpace (TotalSpace V E)] [TopologicalSpace (TotalSpace W F)]
    [TopologicalSpace (TotalSpace V' E')] [TopologicalSpace (TotalSpace W' F')]
    (e : ∀ x, E x ≃ E' x) (f : ∀ x, F x ≃ F' x)
    (he : Continuous (fun z : TotalSpace V E ↦ (⟨z.proj, e z.proj z.snd⟩ : TotalSpace V' E')))
    (he' : Continuous (fun z : TotalSpace V' E' ↦ (⟨z.proj, (e z.proj).symm z.snd⟩ :
      TotalSpace V E)))
    (hf : Continuous (fun z : TotalSpace W F ↦ (⟨z.proj, f z.proj z.snd⟩ : TotalSpace W' F')))
    (hf' : Continuous (fun z : TotalSpace W' F' ↦ (⟨z.proj, (f z.proj).symm z.snd⟩ :
      TotalSpace W F))) :
    TotalSpace (V × W) (E ×ᵇ F) ≃ₜ TotalSpace (V' × W') (E' ×ᵇ F') where
  toFun z := ⟨z.proj, e z.proj z.snd.1, f z.proj z.snd.2⟩
  invFun z := ⟨z.proj, (e z.proj).symm z.snd.1, (f z.proj).symm z.snd.2⟩
  left_inv z := TotalSpace.ext rfl (heq_of_eq
    (Prod.ext ((e z.proj).symm_apply_apply _) ((f z.proj).symm_apply_apply _)))
  right_inv z := TotalSpace.ext rfl (heq_of_eq
    (Prod.ext ((e z.proj).apply_symm_apply _) ((f z.proj).apply_symm_apply _)))
  continuous_toFun :=
    let hd := (FiberBundle.Prod.isInducing_diag V E W F).continuous
    (FiberBundle.Prod.isInducing_diag V' E' W' F').continuous_iff.mpr
      ((he.comp hd.fst).prodMk (hf.comp hd.snd))
  continuous_invFun :=
    let hd := (FiberBundle.Prod.isInducing_diag V' E' W' F').continuous
    (FiberBundle.Prod.isInducing_diag V E W F).continuous_iff.mpr
      ((he'.comp hd.fst).prodMk (hf'.comp hd.snd))

private def normalCompositionPullbackHomeomorph
    (S : NormalEmbeddingCompositionSplitting f g hf.isImmersion hg.isImmersion hgf.isImmersion) :
    TotalSpace Vgf CP ≃ₜ TotalSpace (Vf × Vg) (AP ×ᵇ BP) := by
  let := normalBundleFiberBundle f hf.isImmersion
  let := normalBundleVectorBundle f hf.isImmersion
  let := normalBundleContMDiffVectorBundle f hf.isImmersion
  let := normalBundleFiberBundle g hg.isImmersion
  let := normalBundleVectorBundle g hg.isImmersion
  let := normalBundleContMDiffVectorBundle g hg.isImmersion
  let := normalBundleFiberBundle (g.comp f) hgf.isImmersion
  let := normalBundleVectorBundle (g.comp f) hgf.isImmersion
  let := normalBundleContMDiffVectorBundle (g.comp f) hgf.isImmersion
  let πM := smoothTangentBundleProjection E M
  let b : C(TM, N) := ⟨fun z ↦ f z.proj, f.contMDiff.continuous.comp πM.contMDiff.continuous⟩
  let : FiberBundle Vg BP := FiberBundle.pullback (F := Vg) (E := νg) b
  have hS := S.contMDiff_toFun.continuous
  have hSi := S.contMDiff_invFun.continuous
  exact
    { toFun z := ⟨z.proj, S.equiv z.proj.proj z.snd⟩
      invFun z := ⟨z.proj, (S.equiv z.proj.proj).symm z.snd⟩
      left_inv z := by
        apply TotalSpace.ext
        · rfl
        · exact heq_of_eq ((S.equiv z.proj.proj).symm_apply_apply z.snd)
      right_inv z := by
        apply TotalSpace.ext
        · rfl
        · exact heq_of_eq ((S.equiv z.proj.proj).apply_symm_apply z.snd)
      continuous_toFun := by
        have h := hS.comp (Pullback.continuous_lift Vgf νgf πM)
        have hd := (FiberBundle.Prod.isInducing_diag Vf νf Vg ((f : M → N) *ᵖ νg)).continuous.comp h
        apply (FiberBundle.Prod.isInducing_diag Vf AP Vg BP).continuous_iff.mpr
        apply Continuous.prodMk
        · apply (inducing_pullbackTotalSpaceEmbedding Vf νf πM).continuous_iff.mpr
          exact (Pullback.continuous_proj Vgf νgf πM).prodMk hd.fst
        · apply (inducing_pullbackTotalSpaceEmbedding Vg νg
            (fun z : TM ↦ f z.proj)).continuous_iff.mpr
          exact (Pullback.continuous_proj Vgf νgf πM).prodMk
            ((Pullback.continuous_lift Vg νg f).comp hd.snd)
      continuous_invFun := by
        have hd := (FiberBundle.Prod.isInducing_diag Vf AP Vg BP).continuous
        have hb := FiberBundle.continuous_proj (Vf × Vg) (AP ×ᵇ BP)
        have ha := (Pullback.continuous_lift Vf νf πM).comp hd.fst
        have hg := (Pullback.continuous_lift Vg νg (fun z : TM ↦ f z.proj)).comp hd.snd
        have hgp : Continuous (fun z : TotalSpace (Vf × Vg) (AP ×ᵇ BP) ↦
            (⟨z.proj.proj, z.snd.2⟩ : TotalSpace Vg ((f : M → N) *ᵖ νg))) :=
          (inducing_pullbackTotalSpaceEmbedding Vg νg f).continuous_iff.mpr
            ((πM.contMDiff.continuous.comp hb).prodMk hg)
        have hp : Continuous (fun z : TotalSpace (Vf × Vg) (AP ×ᵇ BP) ↦
            (⟨z.proj.proj, z.snd⟩ : TotalSpace (Vf × Vg) (νf ×ᵇ ((f : M → N) *ᵖ νg)))) :=
          (FiberBundle.Prod.isInducing_diag Vf νf Vg ((f : M → N) *ᵖ νg)).continuous_iff.mpr
            (ha.prodMk hgp)
        exact (inducing_pullbackTotalSpaceEmbedding Vgf νgf πM).continuous_iff.mpr
          (hb.prodMk (hSi.comp hp)) }

private def tangentNormalPullbackHomeomorph (Sg : TangentNormalSplitting g hg) :
    TotalSpace VTg GP ≃ₜ TotalSpace (Vg × Vg) (BP ×ᵇ BP) := by
  let := normalBundleFiberBundle g hg.isImmersion
  let := normalBundleVectorBundle g hg.isImmersion
  let := normalBundleFiberBundle Tg (isImmersion_smoothTangentMap g hg)
  let := normalBundleVectorBundle Tg (isImmersion_smoothTangentMap g hg)
  let πN := smoothTangentBundleProjection F N
  let πM := smoothTangentBundleProjection E M
  let b : C(TM, N) := ⟨fun z ↦ f z.proj, f.contMDiff.continuous.comp πM.contMDiff.continuous⟩
  let : FiberBundle Vg BP := FiberBundle.pullback (F := Vg) (E := νg) b
  exact
    { toFun z := ⟨z.proj, Sg.equiv (Tf z.proj) z.snd⟩
      invFun z := ⟨z.proj, (Sg.equiv (Tf z.proj)).symm z.snd⟩
      left_inv z := by
        apply TotalSpace.ext
        · rfl
        · exact heq_of_eq ((Sg.equiv (Tf z.proj)).symm_apply_apply _)
      right_inv z := by
        apply TotalSpace.ext
        · rfl
        · exact heq_of_eq ((Sg.equiv (Tf z.proj)).apply_symm_apply _)
      continuous_toFun := by
        have h := (Sg.totalHomeomorph g hg).continuous.comp
          (Pullback.continuous_lift VTg νTg Tf)
        have hd := (FiberBundle.Prod.isInducing_diag Vg ((πN : TN → N) *ᵖ νg)
          Vg ((πN : TN → N) *ᵖ νg)).continuous.comp h
        have hb := Pullback.continuous_proj VTg νTg Tf
        apply (FiberBundle.Prod.isInducing_diag Vg BP Vg BP).continuous_iff.mpr
        exact ((inducing_pullbackTotalSpaceEmbedding Vg νg
            (fun z : TM ↦ f z.proj)).continuous_iff.mpr
          (hb.prodMk ((Pullback.continuous_lift Vg νg πN).comp hd.fst))).prodMk
            ((inducing_pullbackTotalSpaceEmbedding Vg νg (fun z : TM ↦ f z.proj)).continuous_iff.mpr
              (hb.prodMk ((Pullback.continuous_lift Vg νg πN).comp hd.snd)))
      continuous_invFun := by
        have hd := (FiberBundle.Prod.isInducing_diag Vg BP Vg BP).continuous
        have hb := FiberBundle.continuous_proj (Vg × Vg) (BP ×ᵇ BP)
        have hbase := (Tf).contMDiff.continuous.comp hb
        have h1 := (Pullback.continuous_lift Vg νg (fun z : TM ↦ f z.proj)).comp hd.fst
        have h2 := (Pullback.continuous_lift Vg νg (fun z : TM ↦ f z.proj)).comp hd.snd
        have ht : Continuous (fun z : TotalSpace (Vg × Vg) (BP ×ᵇ BP) ↦
            (⟨Tf z.proj, z.snd⟩ : TotalSpace (Vg × Vg)
              (((πN : TN → N) *ᵖ νg) ×ᵇ ((πN : TN → N) *ᵖ νg)))) :=
          (FiberBundle.Prod.isInducing_diag Vg ((πN : TN → N) *ᵖ νg)
            Vg ((πN : TN → N) *ᵖ νg)).continuous_iff.mpr
              (((inducing_pullbackTotalSpaceEmbedding Vg νg πN).continuous_iff.mpr
                (hbase.prodMk h1)).prodMk
                  ((inducing_pullbackTotalSpaceEmbedding Vg νg πN).continuous_iff.mpr
                    (hbase.prodMk h2)))
        exact (inducing_pullbackTotalSpaceEmbedding VTg νTg Tf).continuous_iff.mpr
          (hb.prodMk ((Sg.totalHomeomorph g hg).symm.continuous.comp ht)) }

private theorem tangentNormalComposition_shear_identities
    (hTC : IsImmersion 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) ∞ ((Tg).comp Tf))
    (S : NormalEmbeddingCompositionSplitting f g hf.isImmersion hg.isImmersion hgf.isImmersion)
    (ST : NormalEmbeddingCompositionSplitting Tf Tg
      (isImmersion_smoothTangentMap f hf) (isImmersion_smoothTangentMap g hg) hTC)
    (Sf : TangentNormalSplitting f hf) (Sg : TangentNormalSplitting g hg)
    (Sgf : TangentNormalSplitting (g.comp f) hgf)
    (c : ∀ z : TM, νTC z ≃L[ℝ] νTgf z)
    (hs₁ : ∀ (z : TM) (v : νTf z),
      tangentNormalProjection (g.comp f) hgf z (c z (ST.injection z v)) =
        S.injection z.proj (tangentNormalProjection f hf z v))
    (hs₂ : ∀ (z : TM) (v : νf z.proj),
      c z (ST.injection z (tangentNormalVerticalMap f hf z v)) =
        tangentNormalVerticalMap (g.comp f) hgf z (S.injection z.proj v))
    (hs₃ : ∀ (z : TM) (v : νTgf z),
      tangentNormalProjection g hg (Tf z) (ST.projection z ((c z).symm v)) =
        S.projection z.proj (tangentNormalProjection (g.comp f) hgf z v))
    (hs₄ : ∀ (z : TM) (v : νgf z.proj),
      ST.projection z ((c z).symm (tangentNormalVerticalMap (g.comp f) hgf z v)) =
        tangentNormalVerticalMap g hg (Tf z) (S.projection z.proj v)) :
    let RS (z : TM) := (Sgf.equiv z).trans ((S.equiv z.proj).prodCongr (S.equiv z.proj))
    let RT (z : TM) := (Sf.equiv z).prodCongr (Sg.equiv (Tf z))
    let L (z : TM) := (((RS z).symm.trans (c z).symm).trans (ST.equiv z)).trans (RT z)
    (∀ (z : TM) (a d : νf z.proj), ((L z).symm ((a, d), 0)).1 = (a, 0)) ∧
    (∀ (z : TM) (a : νf z.proj), (L z).symm ((0, a), 0) = ((0, 0), (a, 0))) ∧
    (∀ (z : TM) (v : (νf z.proj × νg (f z.proj)) ×
      (νf z.proj × νg (f z.proj))), (L z v).2.1 = v.1.2) ∧
    (∀ (z : TM) (v : νf z.proj × νg (f z.proj)), (L z (0, v)).2 = (0, v.2)) := by
  intro RS RT L
  -- The actual four squares become precisely the four three-shear normalization identities.
  have hST (z : TM) (v : νTf z) : (ST.equiv z).symm (v, 0) = ST.injection z v := by
    exact (ST.equiv z).symm_apply_eq.mpr (ST.equiv_injection z v).symm
  have hSTzero (z : TM) (u : νTf z) :
      (ST.equiv z).symm (u, (Sg.equiv (Tf z)).symm 0) = ST.injection z u := by
    have hzero : (Sg.equiv (Tf z)).symm 0 = 0 := (Sg.equiv (Tf z)).symm.map_zero
    exact (congrArg (fun w ↦ (ST.equiv z).symm (u, w)) hzero).trans (hST z u)
  have hfV (z : TM) (a : νf z.proj) :
      (Sf.equiv z).symm (0, a) = tangentNormalVerticalMap f hf z a := by
    exact (Sf.equiv z).symm_apply_eq.mpr (Sf.equiv_vertical z a).symm
  have hgfV (z : TM) (a : νgf z.proj) :
      (Sgf.equiv z).symm (0, a) = tangentNormalVerticalMap (g.comp f) hgf z a := by
    exact (Sgf.equiv z).symm_apply_eq.mpr (Sgf.equiv_vertical z a).symm
  have hbase (z : TM) (a d : νf z.proj) : ((L z).symm ((a, d), 0)).1 = (a, 0) := by
    let u := (Sf.equiv z).symm (a, d)
    let p (x : νTC z) := (Sgf.equiv z (c z x)).1
    have h₁ := hSTzero z u
    have h₂ : p (ST.injection z u) = S.injection z.proj (tangentNormalProjection f hf z u) :=
      (Sgf.fst_equiv z (c z (ST.injection z u))).trans (hs₁ z u)
    have h₃ : tangentNormalProjection f hf z u = a :=
      (Sf.fst_equiv z u).symm.trans (congrArg Prod.fst ((Sf.equiv z).apply_symm_apply (a, d)))
    have h₄ := (congrArg p h₁).trans
      (h₂.trans (congrArg (S.injection z.proj) h₃))
    exact (congrArg (S.equiv z.proj) h₄).trans (S.equiv_injection z.proj a)
  have hvertical (z : TM) (a : νf z.proj) :
      (L z).symm ((0, a), 0) = ((0, 0), (a, 0)) := by
    let u : νTf z := (Sf.equiv z).symm ((0 : νf z.proj), a)
    let p (x : νTgf z) := ((S.equiv z.proj).prodCongr (S.equiv z.proj)) (Sgf.equiv z x)
    have h₁ := hSTzero z u
    have h₂ : c z ((ST.equiv z).symm (u, (Sg.equiv (Tf z)).symm 0)) =
        tangentNormalVerticalMap (g.comp f) hgf z (S.injection z.proj a) := by
      calc
        _ = c z (ST.injection z u) := congrArg (c z) h₁
        _ = c z (ST.injection z (tangentNormalVerticalMap f hf z a)) :=
          congrArg (fun w ↦ c z (ST.injection z w)) (hfV z a)
        _ = _ := hs₂ z a
    have h₃ := congrArg ((S.equiv z.proj).prodCongr (S.equiv z.proj))
      (Sgf.equiv_vertical z (S.injection z.proj a))
    exact (congrArg p h₂).trans
      (h₃.trans (Prod.ext ((S.equiv z.proj).map_zero) (S.equiv_injection z.proj a)))
  have hproj (z : TM) (v : (νf z.proj × νg (f z.proj)) ×
      (νf z.proj × νg (f z.proj))) : (L z v).2.1 = v.1.2 := by
    change (Sg.equiv (Tf z)
      (ST.equiv z ((c z).symm ((RS z).symm v))).2).1 = v.1.2
    rw [Sg.fst_equiv, ST.snd_equiv, hs₃, ← Sgf.fst_equiv]
    change S.projection z.proj
      (Sgf.equiv z ((Sgf.equiv z).symm
        ((S.equiv z.proj).symm v.1, (S.equiv z.proj).symm v.2))).1 = v.1.2
    rw [(Sgf.equiv z).apply_symm_apply, ← S.snd_equiv, (S.equiv z.proj).apply_symm_apply]
  have hprojVertical (z : TM) (v : νf z.proj × νg (f z.proj)) :
      (L z (0, v)).2 = (0, v.2) := by
    change Sg.equiv (Tf z) (ST.equiv z ((c z).symm
      ((Sgf.equiv z).symm ((S.equiv z.proj).symm 0, (S.equiv z.proj).symm v)))).2 = _
    rw [map_zero, hgfV, ST.snd_equiv, hs₄]
    have h := Sg.equiv_vertical (Tf z) (S.projection z.proj ((S.equiv z.proj).symm v))
    refine h.trans (congrArg (fun b : νg (f z.proj) ↦ (0, b)) ?_)
    exact (S.snd_equiv z.proj _).symm.trans
      (congrArg Prod.snd ((S.equiv z.proj).apply_symm_apply v))
  exact ⟨hbase, hvertical, hproj, hprojVertical⟩

-- Several original quotient and iterated-pullback atlases occur in the same commuting diagram.
/-- The actual normal comparisons are joined by an invertible whole-cylinder homotopy. -/
theorem exists_tangentNormalComposition_homotopy
    (hTC : IsImmersion 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) ∞ ((Tg).comp Tf))
    (S : NormalEmbeddingCompositionSplitting f g hf.isImmersion hg.isImmersion hgf.isImmersion)
    (ST : NormalEmbeddingCompositionSplitting Tf Tg
      (isImmersion_smoothTangentMap f hf) (isImmersion_smoothTangentMap g hg) hTC)
    (Sf : TangentNormalSplitting f hf) (Sg : TangentNormalSplitting g hg)
    (Sgf : TangentNormalSplitting (g.comp f) hgf) :
    ∃ (c : ∀ z : TM, νTC z ≃L[ℝ] νTgf z)
      (A : ℝ → ∀ z : TM, νTgf z ≃L[ℝ] (νTf z × νTg (Tf z)))
      (H : (ℝ × N₀) ≃ₜ (ℝ × N₁)),
      (∀ (z : TM) (v : G × G),
        c z ((LinearMap.range
          (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) ((Tg).comp Tf) z).toLinearMap).mkQ v) =
        (LinearMap.range (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, G × G) Tgf z).toLinearMap).mkQ v) ∧
      (∀ (t : ℝ) (z : N₀), H (t, z) = (t, (⟨z.proj, A t z.proj z.snd⟩ : N₁))) ∧
      (∀ (z : TM) (v : νTgf z), A 0 z v = ST.equiv z ((c z).symm v)) ∧
      (∀ (z : TM) (v : νTgf z), A 1 z v =
        ((Sf.equiv z).symm
          ((S.equiv z.proj (Sgf.equiv z v).1).1,
            (S.equiv z.proj (Sgf.equiv z v).2).1),
          (Sg.equiv (Tf z)).symm
            ((S.equiv z.proj (Sgf.equiv z v).1).2,
              (S.equiv z.proj (Sgf.equiv z v).2).2))) := by
  classical
  let := normalBundleFiberBundle f hf.isImmersion
  let := normalBundleVectorBundle f hf.isImmersion
  let := normalBundleContMDiffVectorBundle f hf.isImmersion
  let := normalBundleFiberBundle g hg.isImmersion
  let := normalBundleVectorBundle g hg.isImmersion
  let := normalBundleContMDiffVectorBundle g hg.isImmersion
  let := normalBundleFiberBundle (g.comp f) hgf.isImmersion
  let := normalBundleVectorBundle (g.comp f) hgf.isImmersion
  let := normalBundleContMDiffVectorBundle (g.comp f) hgf.isImmersion
  let := normalBundleFiberBundle Tf (isImmersion_smoothTangentMap f hf)
  let := normalBundleVectorBundle Tf (isImmersion_smoothTangentMap f hf)
  let := normalBundleContMDiffVectorBundle Tf (isImmersion_smoothTangentMap f hf)
  let := normalBundleFiberBundle Tg (isImmersion_smoothTangentMap g hg)
  let := normalBundleVectorBundle Tg (isImmersion_smoothTangentMap g hg)
  let := normalBundleContMDiffVectorBundle Tg (isImmersion_smoothTangentMap g hg)
  let := normalBundleFiberBundle Tgf (isImmersion_smoothTangentMap (g.comp f) hgf)
  let := normalBundleVectorBundle Tgf (isImmersion_smoothTangentMap (g.comp f) hgf)
  let := normalBundleContMDiffVectorBundle Tgf (isImmersion_smoothTangentMap (g.comp f) hgf)
  let := normalBundleFiberBundle ((Tg).comp Tf) hTC
  let := normalBundleVectorBundle ((Tg).comp Tf) hTC
  let := normalBundleContMDiffVectorBundle ((Tg).comp Tf) hTC
  let normalComparison := exists_tangentNormalComposition_comparison f g hf hg hgf hTC S ST
  let c := normalComparison.choose
  have hc := normalComparison.choose_spec.1
  have hcs := normalComparison.choose_spec.2.1
  have hs₁ := normalComparison.choose_spec.2.2.1
  have hs₂ := normalComparison.choose_spec.2.2.2.1
  have hs₃ := normalComparison.choose_spec.2.2.2.2.1
  have hs₄ := normalComparison.choose_spec.2.2.2.2.2
  have shear :=
    tangentNormalComposition_shear_identities f g hf hg hgf hTC S ST Sf Sg Sgf c hs₁ hs₂ hs₃ hs₄
  let πM := smoothTangentBundleProjection E M
  let b : C(TM, N) :=
    ⟨fun z ↦ f z.proj, f.contMDiff.continuous.comp πM.contMDiff.continuous⟩
  let firstFiber : FiberBundle Vf AP := FiberBundle.pullback (F := Vf) (E := νf) πM
  let := firstFiber
  let firstVector : VectorBundle ℝ Vf AP := VectorBundle.pullback ℝ πM
  let := firstVector
  let secondFiber : FiberBundle Vg BP := FiberBundle.pullback (F := Vg) (E := νg) b
  let := secondFiber
  let secondVector : VectorBundle ℝ Vg BP := VectorBundle.pullback ℝ b
  let := secondVector
  -- Expose the original quotient algebra beneath the two pullback abbreviations.
  let (z : TM) : AddCommGroup (AP z) := by
    change AddCommGroup (νf z.proj)
    infer_instance
  let (z : TM) : AddCommGroup (BP z) := by
    change AddCommGroup (νg (f z.proj))
    infer_instance
  let firstModule (z : TM) : Module ℝ (AP z) := by
    change Module ℝ (νf z.proj)
    infer_instance
  let := firstModule
  let secondModule (z : TM) : Module ℝ (BP z) := by
    change Module ℝ (νg (f z.proj))
    infer_instance
  let := secondModule
  let (z : TM) : IsTopologicalAddGroup (AP z) := by
    change IsTopologicalAddGroup (νf z.proj)
    infer_instance
  let (z : TM) : IsTopologicalAddGroup (BP z) := by
    change IsTopologicalAddGroup (νg (f z.proj))
    infer_instance
  let firstSMul (z : TM) : ContinuousSMul ℝ (AP z) := by
    change ContinuousSMul ℝ (νf z.proj)
    infer_instance
  let := firstSMul
  let secondSMul (z : TM) : ContinuousSMul ℝ (BP z) := by
    change ContinuousSMul ℝ (νg (f z.proj))
    infer_instance
  let := secondSMul
  let K := normalCompositionPullbackHomeomorph f g hf hg hgf S
  let KS : TotalSpace (Vgf × Vgf) (CP ×ᵇ CP) ≃ₜ XX :=
    bundleProdHomeomorph (V := Vgf) (W := Vgf) (V' := Vf × Vg) (W' := Vf × Vg)
      (fun z : TM ↦ (S.equiv z.proj).toEquiv)
      (fun z : TM ↦ (S.equiv z.proj).toEquiv) K.continuous K.symm.continuous
      K.continuous K.symm.continuous
  let CS := (Sgf.totalHomeomorph (g.comp f) hgf).trans KS
  let KG := tangentNormalPullbackHomeomorph f g hg Sg
  let CT : N₁ ≃ₜ YY :=
    bundleProdHomeomorph (V := VTf) (W := VTg) (V' := Vf × Vf) (W' := Vg × Vg)
      (fun z : TM ↦ (Sf.equiv z).toEquiv)
      (fun z : TM ↦ (Sg.equiv (Tf z)).toEquiv)
      (Sf.totalHomeomorph f hf).continuous (Sf.totalHomeomorph f hf).symm.continuous
      KG.continuous KG.symm.continuous
  let c₀ (z : TM) : νTgf z ≃ (νTf ×ᵇ GP) z :=
    ((c z).symm.trans (ST.equiv z)).toEquiv
  let C₀ : N₀ ≃ₜ N₁ := bundleFiberwiseHomeomorph c₀
    (ST.contMDiff_toFun.continuous.comp hcs.2.continuous)
    (hcs.1.continuous.comp ST.contMDiff_invFun.continuous)
  let RS (z : TM) := (Sgf.equiv z).trans ((S.equiv z.proj).prodCongr (S.equiv z.proj))
  let RT (z : TM) := (Sf.equiv z).prodCongr (Sg.equiv (Tf z))
  let L (z : TM) := (((RS z).symm.trans (c z).symm).trans (ST.equiv z)).trans (RT z)
  let comparison := (CS.symm.trans C₀).trans CT
  have hL := comparison.continuous
  have hLi := comparison.symm.continuous
  have hCylinder := @exists_doubleSplitShearCylinder TM Vf Vg _ _ _ _ _
    AP BP _ _ firstModule _ firstSMul _ _ secondModule _ secondSMul
    _ firstFiber firstVector _ secondFiber secondVector L hL hLi
  let H := hCylinder.choose
  have hH := hCylinder.choose_spec
  let A (t : ℝ) (z : TM) := ((RS z).trans (doubleSplitShearPath (L z) t)).trans (RT z).symm
  let C := (((Homeomorph.refl ℝ).prodCongr CS).trans H).trans
    ((Homeomorph.refl ℝ).prodCongr CT.symm)
  have hCS (z : N₀) : CS z = (⟨z.proj, RS z.proj z.snd⟩ : XX) := rfl
  have hCT (z : YY) : CT.symm z = (⟨z.proj, (RT z.proj).symm z.snd⟩ : N₁) := rfl
  let endpoints (z : TM) := doubleSplitShearPath_endpoints (L z)
    (shear.1 z) (shear.2.1 z) (shear.2.2.1 z) (shear.2.2.2 z)
  refine ⟨c, A, C, hc, ?_, ?_, ?_⟩
  · intro t z
    change ((H (t, CS z)).1, CT.symm (H (t, CS z)).2) = _
    refine (congrArg (Prod.map (id : ℝ → ℝ) (CT.symm : YY → N₁)) (hH t (CS z))).trans ?_
    apply congrArg (t, ·)
    let pathValue (w : XX) : YY := ⟨w.proj, doubleSplitShearPath (L w.proj) t w.snd⟩
    exact (congrArg CT.symm (congrArg pathValue (hCS z))).trans (hCT _)
  · intro z v
    change (RT z).symm (doubleSplitShearPath (L z) 0 (RS z v)) = _
    refine (congrArg (RT z).symm ((endpoints z).1 (RS z v))).trans ?_
    exact ((RT z).symm_apply_apply _).trans
      (congrArg (fun w ↦ ST.equiv z ((c z).symm w)) ((RS z).symm_apply_apply v))
  · intro z v
    change (RT z).symm (doubleSplitShearPath (L z) 1 (RS z v)) = _
    exact congrArg (RT z).symm ((endpoints z).2 (RS z v))

end Composition

end AtiyahSinger
