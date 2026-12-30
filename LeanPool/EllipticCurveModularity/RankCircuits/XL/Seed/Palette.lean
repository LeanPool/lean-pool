/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Hum
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Density

/-! # Character values as a smooth quotient of divisors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField

open North Filter Topology

namespace Hum
variable {K : Type} [Field K] [NumberField K] (χ : Hum K)

open scoped Classical in
lemma tint_mem (J) : χ.tint J ∈ χ.tones := by
  induction J using D.induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | neg _ a => rw [map_neg]; exact neg_mem a
  | atom v => rw [atom]; exact ping_tone χ v

open scoped Classical in
/-- The character `χ.tint` with codomain restricted to the value group `χ.tones`. -/
def palette : D K →+ χ.tones :=
  χ.tint.codRestrict _ χ.tint_mem

open scoped Classical in
lemma palette_val (J) : (χ.palette J).val = χ.tint J := rfl

end Hum

open scoped Classical in
/-- Weak Artin reciprocity, totally complex fields; XL seam. -/
class Ells : Prop where
  law {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    {χ : Hum K} {S : Finset Nat.Primes} (nonempty : S.Nonempty) (h : χ.On S) :
    IsSmoothQuot (over K S) χ.palette

open scoped Classical in
/-- Density for conjugacy classes in finite quotients when the
field fixed by the cyclic subgroup is totally complex. -/
class Scout : Prop where
  score {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (π : GQ →* G) (lc : IsLocallyConstant π) (surj : Function.Surjective π)
    (g : G) (dark : ∀ x : G, x⁻¹ * π conjInf * x ∉ Subgroup.zpowers g) :
    Score (fun p ↦ ∑ x : G, if x⁻¹ * π (fr p) * x = g then 1 else 0) 1

end OAI.NumberTheory.RankCircuits.XL.Seed
