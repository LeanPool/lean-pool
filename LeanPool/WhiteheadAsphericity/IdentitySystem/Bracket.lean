/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Basic

/-! Brackets for a product incidence map with shared input variables.

The coupled factor sees only the input projection. The frame factor is
coordinatewise, so its derivative can be computed by the one-block lemma.
-/

@[expose] public section

noncomputable section

open OAI OAI.KervaireIncidenceCurrent
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]

private def inputProj : (ℝ × Frames K R) →L[ℝ] (ℝ × Inputs K) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.fst ℝ (Mat (K i)) (Mat (K i ⊕ R i) × Mat (R i))).comp
        (ContinuousLinearMap.proj (φ := fun j => Alg (K j) (R j)) i))

private def frameProj (i : ι) :
    (ℝ × Frames K R) →L[ℝ] (ℝ × Alg (K i) (R i)) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.proj (φ := fun j => Alg (K j) (R j)) i)

private def frameFactor (q : ℝ × Frames K R) : Target K R :=
  fun i => incidence (fun _ => 1) (q.1, q.2 i)

omit [Fintype ι] in
private lemma inc_factorization (F : ℝ × Inputs K → Target K R) :
    inc F = (F ∘ inputProj) * frameFactor := by
  funext q i
  change _ = F (q.1, xs q.2) i * incidence (fun _ => 1) (q.1, q.2 i)
  simp only [inc, incidence, one_mul, mul_assoc]

private lemma contDiff_frameFactor :
    ContDiff ℝ ∞ (frameFactor (K := K) (R := R)) := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_incidence (K := K i) (R := R i) (f := fun _ => 1) contDiff_const).comp
    (frameProj (K := K) (R := R) i).contDiff

theorem contDiff_inc {F : ℝ × Inputs K → Target K R} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (inc F) := by
  rw [inc_factorization]
  have hi := hF.comp (inputProj (K := K) (R := R)).contDiff
  have hg := contDiff_frameFactor (K := K) (R := R)
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_pi.mp hi i).mul (contDiff_pi.mp hg i)

/-- The pointwise effective bracket accounts for the diagonal part of the frame
commutator, including when every output depends on every input. -/
def bracketAt (p : unitary (Frames K R)) (h g : Tangents K R) : Tangents K R :=
  fun i => effectiveBracket
    ⟨(frameAt p i).val.2.2, (unitary_alg_parts (frameAt p i)).2.2⟩ (h i) (g i)

private lemma fderiv_product_eq {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing S] [NormedAlgebra ℝ S] {f g : E → S} {x v w : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h₁ : fderiv ℝ f x v = fderiv ℝ f x w) (h₂ : fderiv ℝ g x v = fderiv ℝ g x w) :
    fderiv ℝ (f * g) x v = fderiv ℝ (f * g) x w := by
  rw [fderiv_mul' hf hg]
  simp only [_root_.add_apply, _root_.smul_apply, h₁, h₂]

theorem fderiv_dirs_bracket {F : ℝ × Inputs K → Target K R} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (p : unitary (Frames K R)) (h g : Tangents K R) :
    fderiv ℝ (inc F) (t, p.val)
      (0, p.val * ((dirs h).val * (dirs g).val - (dirs g).val * (dirs h).val)) =
    fderiv ℝ (inc F) (t, p.val) (0, p.val * (dirs (bracketAt p h g)).val) := by
  let x := (t, p.val)
  let v : ℝ × Frames K R :=
    (0, p.val * ((dirs h).val * (dirs g).val - (dirs g).val * (dirs h).val))
  let w : ℝ × Frames K R := (0, p.val * (dirs (bracketAt p h g)).val)
  let P : (ℝ × Frames K R) →L[ℝ] (ℝ × Inputs K) := inputProj (K := K) (R := R)
  have hx : P v = P w := by
    refine Prod.ext rfl (funext fun i => ?_)
    rfl
  have hFrame : DifferentiableAt ℝ frameFactor x :=
    contDiff_frameFactor.differentiable (by simp) x
  have hF' := hF.differentiable (by simp) (P x)
  rw [inc_factorization]
  apply fderiv_product_eq (hF'.comp x P.differentiableAt) hFrame
  · change fderiv ℝ (F ∘ P) x v = fderiv ℝ (F ∘ P) x w
    rw [fderiv_comp x hF' P.differentiableAt, P.fderiv]
    exact congrArg (fderiv ℝ F (P x)) hx
  · funext i
    have h₁ := contDiff_incidence (K := K i) (R := R i) (f := fun _ => 1) contDiff_const
    let L := frameProj (K := K) (R := R) i
    have h₂ := (h₁.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
    have e := (hasFDerivAt_pi'.mp hFrame.hasFDerivAt i).unique h₂
    change (ContinuousLinearMap.proj i |>.comp (fderiv ℝ frameFactor x)) v =
      (ContinuousLinearMap.proj i |>.comp (fderiv ℝ frameFactor x)) w
    rw [e]
    exact fderiv_direction_bracket (f := fun _ => 1) contDiff_const t
      (frameAt p i) (h i) (g i)

end IdentitySystem.Fixed
