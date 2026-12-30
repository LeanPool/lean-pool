/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Jet.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Smooth.Operations
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Smooth.LinearMaps
import Mathlib.Topology.Instances.RealVectorSpace

/-! Further jet rules for linear maps on real normed spaces. -/

namespace ExoticFourSphere

public section
namespace Yamabe.Manifolds.Jet

variable {X : Type*} [TopologicalSpace X] [Space X] {n : ℕ∞}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set X} {x : X} {f : X → E}
  {A : Type*} [FunLike A E F]

@[jet 20]
theorem addCont_apply [AddMonoidHomClass A E F] [ContinuousMapClass A E F]
    (a : A) (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun z => a (f z)) s x :=
  hf.clm ((AddMonoidHom.ofClass a).toRealLinearMap (map_continuous a))

@[jet 19]
theorem lin_apply [LinearMapClass A ℝ E F] [FiniteDimensional ℝ E]
    (a : A) (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun z => a (f z)) s x :=
  let l : E →ₗ[ℝ] F := LinearMap.ofClass a
  hf.clm ⟨l, l.continuous_of_finiteDimensional⟩

section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
  {L : X → (E →L[𝕜] F)}

@[jet]
theorem clm_restrict (hL : SmoothWithin n L s x) :
    SmoothWithin n (fun z => (L z).restrictScalars ℝ) s x :=
  hL.clm (ContinuousLinearMap.restrictScalarsL 𝕜 E F ℝ ℝ)

@[jet 50]
theorem clm_apply' (hL : SmoothWithin n L s x) (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun z => L z (f z)) s x :=
  (clm_restrict hL).clm_apply hf

end

@[jet]
theorem smulRight {a : X → E →L[ℝ] ℝ} {b : X → F}
    (ha : SmoothWithin n a s x) (hb : SmoothWithin n b s x) :
    SmoothWithin n (fun z => (a z).smulRight (b z)) s x :=
  (ha.clm (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F)).clm_apply hb

@[jet]
theorem clm_pi {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {a : X → ∀ i, E →L[ℝ] V i}
    (ha : SmoothWithin n a s x) :
    SmoothWithin n (fun z => ContinuousLinearMap.pi (a z)) s x :=
  ha.clm (ContinuousLinearMap.piEquivL ℝ E V).toContinuousLinearMap

end Yamabe.Manifolds.Jet

end

end ExoticFourSphere
