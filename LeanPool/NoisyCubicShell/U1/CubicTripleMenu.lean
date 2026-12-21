/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTripleCore

/-! # Cubic Triple Menu -/

@[expose] public section
namespace U1.Chi.Descent
open Finset Module
noncomputable section

/-- Primitive pairs are normalized at zero, before dyadic dilation and translation. -/
def primitivePairs : Set (Site × Site) :=
  {w | siteM w.1 + siteM w.2 + 1 = 0 ∧ siteResidue 1 w.1 ≠ siteResidue 1 w.2}

theorem finite_primitivePairs : primitivePairs.Finite :=
  by
  let cube : Finset Site :=
    (({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ))
  have low (p : Site) : siteResidue 1 p ∈ cube :=
    by
    simp only [cube, siteResidue, resolution, pow_one, Nat.cast_ofNat, mem_product,
      mem_insert, mem_singleton]
    exact ⟨by omega, by omega, by omega⟩
  apply
    Set.Finite.of_injOn (f := fun p : Site × Site => (siteResidue 1 p.1, siteResidue 1 p.2))
      (t := (↑(cube ×ˢ cube) : Set (Site × Site)))
  · exact fun p _ => Finset.mem_product.mpr ⟨low _, low _⟩
  · intro a ha b hb eq
    have hz : siteM (0 : Site) = 1 := by simp [siteM]
    obtain ⟨x, y⟩ :=
      primitive_triple_rigid (r := 0) (r' := 0) (hz ▸ ha.1) (hz ▸ hb.1) ha.2
        (congrArg Prod.fst eq).symm (congrArg Prod.snd eq).symm rfl
    exact Prod.ext (by simpa using x) (by simpa using y)
  · exact Finset.finite_toSet _

/-- All possible primitive displacements; fixed independently of the shell radius. -/
def primitiveMenu :=
  finite_primitivePairs.toFinset

/-- Each coordinate of a displacement between two points in the cube is at most 2R. -/
theorem shell_displacement_height {R : ℕ} {a b : Site} (ha : a ∈ sites R) (hb : b ∈ sites R) :
    siteHeight (a - b) ≤ 6 * R :=
  by
  have A := (mem_filter.mp ha).1
  have B := (mem_filter.mp hb).1
  simp only [Finset.mem_product, Finset.mem_Icc] at A B
  obtain ⟨ha₁, ha₂, ha₃⟩ := A
  obtain ⟨hb₁, hb₂, hb₃⟩ := B
  have H {x y : ℤ} (hx : -(R : ℤ) ≤ x ∧ x ≤ R) (hy : -(R : ℤ) ≤ y ∧ y ≤ R) :
    (x - y).natAbs ≤ 2 * R := by omega
  exact
    (show (a.1 - b.1).natAbs + (a.2.1 - b.2.1).natAbs + (a.2.2 - b.2.2).natAbs ≤ 6 * R
      by
      have := H ha₁ hb₁
      have := H ha₂ hb₂
      have := H ha₃ hb₃
      omega)

/-- Number of choices for the normalized ordered pair is at most a fixed finite
catalog times 1+log₂(6R). The anchor must be an actual point of the shell. -/
theorem shell_triple_code {R : ℕ} {a b c : Site} (ha : a ∈ sites R) (hc : c ∈ sites R)
    (he : siteM a + siteM b + siteM c = 0) (hac : a ≠ c) :
    ∃ n ∈ range (Nat.log 2 (6 * R) + 1),
      ∃ v ∈ primitiveMenu, a = (2 ^ n : ℕ) • v.1 + c ∧ b = (2 ^ n : ℕ) • v.2 + c :=
  by
  obtain ⟨n, x, y, e, hm, hx, hy, bd⟩ :=
    normalized_primitive_core (sub_ne_zero.mpr hac) (triple_normalize he)
  have le := bd.trans (shell_displacement_height ha hc)
  have nz : 6 * R ≠ 0 := (lt_of_lt_of_le (pow_pos (by decide : 0 < 2) n) le).ne'
  exact
    ⟨n,
      mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le (b := 2) (by decide) nz).mpr le)),
      (x, y), finite_primitivePairs.mem_toFinset.mpr ⟨e, hm⟩, sub_eq_iff_eq_add.mp hx,
      sub_eq_iff_eq_add.mp hy⟩

end
end U1.Chi.Descent
