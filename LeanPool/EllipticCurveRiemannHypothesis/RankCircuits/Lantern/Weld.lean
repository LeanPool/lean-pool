/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank: sparse ink codes.
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lantern.Seed
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.DrivePerm

/-! # Shuffling and driving casts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Igneous Square Tunnel

section

namespace Archive
variable (z : Archive) [z.Printer] [z.Ukulele]

/-- The cast `x` shuffled by the permutation `p`, sending `i` to `x (p.symm i)`. -/
@[internal] def shuffleCast (p : HPerm (Actor z.E)) (x : z.Cast) : z.Cast :=
  ★(fun i => x (p.symm i))

omit [z.Ukulele] in
@[simp] theorem shuffleCast_apply (p : HPerm (Actor z.E)) (x : z.Cast) (i) :
    z.shuffleCast p x i = x (p⁻¹ i) := by standardize; rfl

/-- Arithmetic conjugacy of page assemblies. -/
class Weld : Prop where
  perm (p : HPerm (Actor z.E)) (x : z.Cast) :
    z.permActor p (z.enact x) = z.enact (z.shuffleCast p x)
  fixed (x : z.Cast)
      (A : ActorMat z.E) (h : NF.Audition A)
      (s : ∀ i j, A i j ≠ 0 → x i = x j) :
    z.driveActor A (z.enact x) = z.enact x

end Archive

end

theorem Square.NF.Full.contains_pm {k : NF} {I : Obj.{0}} [i : HFinite I]
    {A : k.mat I I} (h : NF.Full A) :
    ∃ p : HPerm I, ∀ j : I, A (p j) j ≠ 0 := by
  standardize with i h
  classical
  let := Fintype.ofFinite I
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h
  have t := h.ne_zero
  rw [Matrix.det_apply'] at t
  obtain ⟨p,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero t
  exact ⟨p, fun j => Finset.prod_ne_zero_iff.mp
    (mul_ne_zero_iff.mp e).2 j (Finset.mem_univ j)⟩

namespace Archive

variable (z : Archive) [z.Printer] [z.Ukulele] [z.Weld]

theorem permActor_enact {x y : z.Cast} (p : HPerm (Actor z.E))
    (s : ∀ j, y (p j) = x j) :
    z.permActor p (z.enact x) = z.enact y := by
  rw [Weld.perm]
  refine congrArg z.enact (arr_ext fun i => ?_)
  rw [shuffleCast_apply, ← s]
  simp

theorem driveActor_enact {x y : z.Cast}
    {A : ActorMat z.E} (h : NF.Audition A)
    (s : ∀ i j, A i j ≠ 0 → y i = x j) :
    z.driveActor A (z.enact x) = z.enact y := by
  obtain ⟨p,k⟩ := h.full.contains_pm
  have key (i) := s _ _ (k i)
  have ep := z.permActor_enact p key
  have e : z.driveActor (z.k.pm p⁻¹ * A) (z.enact x) = z.enact x := by
    refine Weld.fixed x _ ((NF.audition_pm ..).mul h) ?_
    intro i j n
    have q := NF.pm_mul_apply p⁻¹ A (p i) j
    have r : p⁻¹ (p i) = i := by standardize; simp
    rw [r] at q
    rw [← key i]
    exact s _ _ (q ▸ n)
  rw [z.driveActor_mul (NF.audition_pm ..) h, Arena.Obj.Iso.mul_apply,
    ← permActor, permActor_inv] at e
  rw [← ep]
  conv_rhs => rw [← e]
  simp

end Archive
end OAI.NumberTheory.RankCircuits
