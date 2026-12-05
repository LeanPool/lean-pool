/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.Forms
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.OrthogonalAction.OrientationAction
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Form.ExteriorDerivative
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.Pullback
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.Regularity
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.AlternatingBundle
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.VectorSections
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Tensors
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Space.Basic

/-! Smoothness in solder fields. -/

namespace ExoticFourSphere

public section
noncomputable section


namespace Yamabe.Manifolds

open Set Filter Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {d p : ℕ}
variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [OrthogonalAction G (Rn d)]

namespace Solder.RegularWithin

variable [FiniteDimensional ℝ E]
  {θ : Solder X (Rn d)} {P : Bundle X G} {Q : VectorBundle X V}
  {n : ℕ∞} {s : Set X} {x : X}

lemma smoothSectionWithin_unsolder {R : VectorBundle X (Rn d)} (hθ : θ.RegularWithin R n s x)
    {ω : Form X V p} (hω : (Q.forms p).SmoothSectionWithin n ω s x) :
    (R.alternatingTensors Q p).SmoothSectionWithin n (θ.unsolder ω) s x :=
  hθ.smoothSectionWithin_inverse.alternatingTensors_pull hω

lemma smoothSectionWithin_frame (hθ : θ.RegularWithin 1 n s x) (i : Fin d) :
    (tangentBundle X).SmoothSectionWithin n (fun y => θ.frame y i) s x :=
  hθ.smoothSectionWithin_inverse.clm_apply smoothWithin_const

lemma smoothSectionWithin_topScalar_one (hθ : θ.RegularWithin 1 n s x)
    {ω : Form X V d} (hω : (Q.forms d).SmoothSectionWithin n ω s x) :
    Q.SmoothSectionWithin n (θ.topScalar ω) s x :=
  hω.alternatingTensors_apply hθ.smoothSectionWithin_frame

lemma smoothSectionWithin_topScalar [OrthogonalAction.Oriented G (Rn d)]
    (hθ : P.SmoothSolderWithin n θ s x)
    {ω : Form X V d} (hω : (Q.forms d).SmoothSectionWithin n ω s x) :
    Q.SmoothSectionWithin n (θ.topScalar ω) s x := by
  have h := hθ.rotate_frame_inv.smoothSectionWithin_topScalar_one hω
  rw [topScalar_rotate] at h
  exact h

lemma smoothWithin_topScalar_one (hθ : θ.RegularWithin 1 n s x)
    {ω : Form X V d} (hω : ((1 : VectorBundle X V).forms d).SmoothSectionWithin n ω s x) :
    SmoothWithin n (θ.topScalar ω) s x :=
  hθ.smoothSectionWithin_topScalar_one hω

lemma smoothWithin_topScalar [OrthogonalAction.Oriented G (Rn d)] (hθ
  : P.SmoothSolderWithin n θ s x)
    {ω : Form X V d} (hω : ((1 : VectorBundle X V).forms d).SmoothSectionWithin n ω s x) :
    SmoothWithin n (θ.topScalar ω) s x :=
  hθ.smoothSectionWithin_topScalar hω

lemma continuousWithinAt_altNorm_one (hθ : θ.RegularWithin 1 n s x)
    {ω : Form X V p} (hω : ((1 : VectorBundle X V).forms p).SmoothSectionWithin n ω s x) :
    ContinuousWithinAt (θ.altNorm ω) s x := by
  have h : SmoothWithin n (θ.unsolder ω) s x := hθ.smoothSectionWithin_unsolder hω
  exact h.continuousWithinAt.norm

lemma continuousWithinAt_altNorm (hθ : P.SmoothSolderWithin n θ s x)
    {ω : Form X V p} (hω : ((1 : VectorBundle X V).forms p).SmoothSectionWithin n ω s x) :
    ContinuousWithinAt (θ.altNorm ω) s x := by
  have h := hθ.rotate_frame_inv.continuousWithinAt_altNorm_one hω
  rw [altNorm_rotate] at h
  exact h

end Solder.RegularWithin
end Yamabe.Manifolds

end

end

end ExoticFourSphere
