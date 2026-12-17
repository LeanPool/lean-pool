/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelCommonKey
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Cubic Opposite Panel Dual -/

@[expose] public section

namespace U1.Chi
open Submodule
noncomputable section

/-- The nonzero common clean character label in the literal lower panel span. -/
def lowerPanelKey (R : ℕ) : lowerPanelSpan R :=
  ⟨oppositePanelRatio ^ (2 * R),
    by
    have h : oppositePanelRatio ^ (2 * R) ∈ lowerPanelSpan R ⊓ upperPanelSpan R :=
      by
      rw [oppositePanel_common_key]
      exact subset_span (Set.mem_singleton _)
    exact h.1⟩

/-- The same common clean character label in the literal upper panel span. -/
def upperPanelKey (R : ℕ) : upperPanelSpan R :=
  ⟨oppositePanelRatio ^ (2 * R),
    by
    have h : oppositePanelRatio ^ (2 * R) ∈ lowerPanelSpan R ⊓ upperPanelSpan R :=
      by
      rw [oppositePanel_common_key]
      exact subset_span (Set.mem_singleton _)
    exact h.2⟩

/-- Clean linear characters on the two actual normalized spans. -/
abbrev LowerPanelDual (R : ℕ) :=
  Module.Dual (ZMod 2) ↥(lowerPanelSpan R)
/-- Binary linear functionals on the span of the normalized upper panel labels. -/
abbrev UpperPanelDual (R : ℕ) :=
  Module.Dual (ZMod 2) ↥(upperPanelSpan R)

/-- Clean linear characters on the join of the two actual normalized spans. -/
abbrev OppositePanelDual (R : ℕ) :=
  Module.Dual (ZMod 2) ↥(lowerPanelSpan R ⊔ upperPanelSpan R)

/-- Inclusion of the normalized lower span in the joint span. -/
def lowerIntoPanels (R : ℕ) :
    ↥(lowerPanelSpan R) →ₗ[ZMod 2] ↥(lowerPanelSpan R ⊔ upperPanelSpan R) :=
  inclusion le_sup_left

/-- Inclusion of the normalized upper span in the joint span. -/
def upperIntoPanels (R : ℕ) :
    ↥(upperPanelSpan R) →ₗ[ZMod 2] ↥(lowerPanelSpan R ⊔ upperPanelSpan R) :=
  inclusion le_sup_right

/-- Restriction of one clean character to the actual two panels. -/
def oppositePanelDualRestrict (R : ℕ) :
    OppositePanelDual R →ₗ[ZMod 2] LowerPanelDual R × UpperPanelDual R
    where
  toFun l := (l.comp (lowerIntoPanels R), l.comp (upperIntoPanels R))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The common label in the joined normalized span. -/
def oppositePanelKey (R : ℕ) : ↥(lowerPanelSpan R ⊔ upperPanelSpan R) :=
  lowerIntoPanels R (lowerPanelKey R)

theorem oppositePanelDualRestrict_leftKey (R : ℕ) (l : OppositePanelDual R) :
    (oppositePanelDualRestrict R l).1 (lowerPanelKey R) = l (oppositePanelKey R) :=
  rfl

theorem oppositePanelDualRestrict_keys_eq (R : ℕ) (l : OppositePanelDual R) :
    (oppositePanelDualRestrict R l).1 (lowerPanelKey R) =
      (oppositePanelDualRestrict R l).2 (upperPanelKey R) :=
  by
  change l (lowerIntoPanels R (lowerPanelKey R)) = l (upperIntoPanels R (upperPanelKey R))
  exact congrArg l (Subtype.ext rfl)

theorem oppositePanelDualRestrict_injective (R : ℕ) :
    Function.Injective (oppositePanelDualRestrict R) :=
  by
  intro l m h
  ext p
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp p.property
  let a' : lowerPanelSpan R := ⟨a, ha⟩
  let b' : upperPanelSpan R := ⟨b, hb⟩
  have hp : lowerIntoPanels R a' + upperIntoPanels R b' = p := Subtype.ext hab
  rw [← hp, map_add, map_add]
  exact congrArg₂ (· + ·) (congrArg (fun q => q.1 a') h) (congrArg (fun q => q.2 b') h)

private theorem oppositePanelDualRestrict_extension (R : ℕ) (f : LowerPanelDual R)
    (g : UpperPanelDual R) (hkey : f (lowerPanelKey R) = g (upperPanelKey R)) :
    ∃ l : OppositePanelDual R, oppositePanelDualRestrict R l = (f, g) :=
  by
  let q := (lowerIntoPanels R).coprod (upperIntoPanels R)
  let u := f.coprod g
  have hq : Function.Surjective q := by
    intro p
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp p.property
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  have hker : LinearMap.ker q ≤ LinearMap.ker u :=
    by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have hsum : (p.1 : RF) + (p.2 : RF) = 0 := congrArg Subtype.val hp
    have hneg : (p.1 : RF) = -(p.2 : RF) := eq_neg_of_add_eq_zero_left hsum
    have hmem : (p.1 : RF) ∈ lowerPanelSpan R ⊓ upperPanelSpan R :=
      ⟨p.1.property, hneg.symm ▸ (upperPanelSpan R).neg_mem p.2.property⟩
    rw [oppositePanel_common_key] at hmem
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hmem
    have ha : p.1 = c • lowerPanelKey R := Subtype.ext hc.symm
    have hb : p.2 = -(c • upperPanelKey R) :=
      by
      apply Subtype.ext
      change (p.2 : RF) = -(c • oppositePanelRatio ^ (2 * R))
      rw [hc, hneg, neg_neg]
    simp only [u, LinearMap.coprod_apply, ha, hb, map_neg, map_smul, hkey, add_neg_cancel]
  let l :=
    ((LinearMap.ker q).liftQ u hker).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hl (p : ↥(lowerPanelSpan R) × ↥(upperPanelSpan R)) : l (q p) = u p := by simp [l]
  refine ⟨l, Prod.ext (LinearMap.ext fun a => ?_) (LinearMap.ext fun b => ?_)⟩
  · simpa [oppositePanelDualRestrict, q, u] using hl (a, 0)
  · simpa [oppositePanelDualRestrict, q, u] using hl (0, b)

/-- Each matching pair corresponds to exactly one clean character on the joined panel span. -/
def oppositePanelDualEquiv (R : ℕ) :
    OppositePanelDual R ≃
      { p : LowerPanelDual R × UpperPanelDual R //
        p.1 (lowerPanelKey R) = p.2 (upperPanelKey R) } :=
  Equiv.ofBijective
    (fun l => ⟨oppositePanelDualRestrict R l, oppositePanelDualRestrict_keys_eq R l⟩)
    ⟨fun _ _ h => oppositePanelDualRestrict_injective R (congrArg Subtype.val h), fun p =>
      by
      obtain ⟨l, hl⟩ := oppositePanelDualRestrict_extension R p.val.1 p.val.2 p.property
      exact ⟨l, Subtype.ext hl⟩⟩

theorem oppositePanelDualEquiv_val (R : ℕ) (l : OppositePanelDual R) :
    (oppositePanelDualEquiv R l).val = oppositePanelDualRestrict R l :=
  rfl

/-- The restriction has exactly the pairs whose two evaluations agree at the physical key. -/
theorem mem_range_oppositePanelDualRestrict (R : ℕ)
    (p : LowerPanelDual R × UpperPanelDual R) :
    p ∈ LinearMap.range (oppositePanelDualRestrict R) ↔
      p.1 (lowerPanelKey R) = p.2 (upperPanelKey R) :=
  by
  constructor
  · rintro ⟨l, rfl⟩
    exact oppositePanelDualRestrict_keys_eq R l
  · exact oppositePanelDualRestrict_extension R p.1 p.2

end
end U1.Chi
