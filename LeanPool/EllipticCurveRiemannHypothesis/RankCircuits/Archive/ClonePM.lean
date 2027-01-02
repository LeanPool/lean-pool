/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Clones
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Grid.Permute

/-! Repeating permutations and clearing bounds. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA

namespace NSA
variable {I J : Obj.{0}}

/-- The product of two permutations acting on the product type. -/
@[internal] def pprod (f : HPerm I) (g : HPerm J) : HPerm (I ×ᵢ J) :=
  ★(f.prodCongr g)

theorem pprod_pair (f : HPerm I) (g : HPerm J) (i j) :
    pprod f g (ipair i j) = ipair (f i) (g j) := by standardize; rfl

end NSA

namespace Square.NF
variable (k : NF) {I : Obj.{0}} (J : Obj.{0})

theorem ditto_pm (f : HPerm I) :
    k.ditto J (k.pm f) = k.pm (pprod 1 f) := by
  standardize; classical
  ext u v
  rcases u with ⟨u,i⟩; rcases v with ⟨v,j⟩
  simp [Pas.bundle_apply,ite_and]

theorem strand_pm (f : HPerm I) :
    k.strand J (k.pm f) = k.pm (pprod f 1) := by
  standardize; classical
  ext u v
  rcases u with ⟨i,u⟩; rcases v with ⟨j,v⟩
  simp [Pas.strand_apply,and_comm (a := i = _),ite_and]

variable {k J}

theorem Clones.clears [HFinite I] [HFinite J] {F : k.mat I I → k.mat J J}
    (f : Clones F) {A b r} (h : Clears A b r) : Clears (F A) b r := by
  have t := f.passes A; standardize with t h; exact t _ _ h

end Square.NF
end OAI.NumberTheory.RankCircuits
