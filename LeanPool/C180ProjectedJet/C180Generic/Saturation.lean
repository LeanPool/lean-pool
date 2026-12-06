/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180Anchor.Layering
public import LeanPool.C180ProjectedJet.C180Bank.Haar
public import Mathlib.GroupTheory.Archimedean

/-! The whole integer lattice on each nonzero reciprocal line is cyclic.
Projection to any nonvanishing coordinate embeds its saturated lattice
in ℤ, so the integer subgroup theorem applies without a primitive
assumption on the calibration target. -/

@[expose] public section

noncomputable section
open Submodule Finset
namespace C180.Generic
open C180.Anchor

/-- The lattice subgroup lying on the real line spanned by a target. -/
def integerLine {d : ℕ} (h : Lattice d) : AddSubgroup (Lattice d) where
  carrier := {k | physical k ∈ ray h}
  add_mem' hp hq := by
    change physical (_ + _) ∈ ray h
    rw [physical_add]
    exact (ray h).add_mem hp hq
  zero_mem' := by
    change physical (0 : Lattice d) ∈ ray h
    suffices physical (0 : Lattice d) = 0 by rw [this]; exact (ray h).zero_mem
    exact (physical_zero_iff _).mpr rfl
  neg_mem' hp := by
    change physical (-_) ∈ ray h
    have he (k : Lattice d) : physical (-k) = -physical k := by ext i; simp [physical]
    rw [he]
    exact (ray h).neg_mem hp

/-- Coordinate evaluation on the lattice subgroup of a line. -/
def evalLine {d : ℕ} (h : Lattice d) (j : Fin d) : integerLine h →+ ℤ where
  toFun k := k.val j
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalLine_injective {d : ℕ} {h : Lattice d} {j : Fin d} (hj : h j ≠ 0) :
    Function.Injective (evalLine h j) := by
  intro k l eq
  have hk : physical k.val ∈ ray h := k.property
  have hl : physical l.val ∈ ray h := l.property
  obtain ⟨u, hu⟩ := mem_span_singleton.mp hk
  obtain ⟨v, hv⟩ := mem_span_singleton.mp hl
  have huj := congrFun hu j
  have hvj := congrFun hv j
  change u * (h j : ℝ) = (k.val j : ℝ) at huj
  change v * (h j : ℝ) = (l.val j : ℝ) at hvj
  have hw : (k.val j : ℝ) = (l.val j : ℝ) := congrArg (fun x : ℤ => (x : ℝ)) eq
  have hn : (h j : ℝ) ≠ 0 := by exact_mod_cast hj
  have uv : u = v := mul_right_cancel₀ hn (huj.trans (hw.trans hvj.symm))
  apply Subtype.ext
  funext i
  have hkl : physical k.val = physical l.val := hu.symm.trans (uv ▸ hv)
  have q : (k.val i : ℝ) = (l.val i : ℝ) := congrFun hkl i
  exact_mod_cast q

theorem saturated_primitive_line {d : ℕ} {h : Lattice d} (h0 : h ≠ 0) :
    ∃ p : integerLine h, p.val ≠ 0 ∧
      ∀ k : integerLine h, ∃ n : ℤ, n • p = k := by
  have hj : ∃ j, h j ≠ 0 := by
    by_contra! H
    exact h0 (funext H)
  obtain ⟨j, hj⟩ := hj
  let f := evalLine h j
  have fi := evalLine_injective hj
  obtain ⟨m, sur⟩ := AddSubgroup.isAddCyclic f.range
  obtain ⟨p, hp⟩ := m.property
  have all (k : integerLine h) : ∃ n : ℤ, n • p = k := by
    obtain ⟨n, hn⟩ := sur ⟨f k, ⟨k, rfl⟩⟩
    have eq : n • (m : ℤ) = f k := congrArg Subtype.val hn
    exact ⟨n, fi (by rw [map_zsmul, hp]; exact eq)⟩
  refine ⟨p, ?_, all⟩
  intro p0
  obtain ⟨n, e'⟩ := all ⟨h, physical_on_ray h⟩
  exact h0 (by simpa [p0] using congrArg (fun x : integerLine h => x.val) e'.symm)

theorem physical_zsmul {d : ℕ} (m : ℤ) (k : Lattice d) :
    physical (m • k) = (m : ℝ) • physical k := by
  ext i
  change ((m * k i : ℤ) : ℝ) = (m : ℝ) * (k i : ℝ)
  push_cast
  rfl

theorem line_coords_injective {d : ℕ} {p a : Lattice d} (p0 : p ≠ 0)
    (aout : physical a ∉ ray p) : Function.Injective (C180.Bank.planeLattice p a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro k hk
  change k.1 • p + k.2 • a = 0 at hk
  have rel : (k.1 : ℝ) • physical p + (k.2 : ℝ) • physical a = 0 := by
    simpa only [physical_add, physical_zsmul, (physical_zero_iff _).mpr rfl]
      using congrArg (physical (d := d)) hk
  have a2 : (k.2 : ℝ) • physical a ∈ ray p := by
    rw [eq_neg_of_add_eq_zero_right rel]
    exact (ray p).neg_mem ((ray p).smul_mem _ (physical_on_ray p))
  have n2 : k.2 = 0 := by
    by_contra nz
    have nr : (k.2 : ℝ) ≠ 0 := by exact_mod_cast nz
    apply aout
    simpa [smul_smul, inv_mul_cancel₀ nr] using (ray p).smul_mem (k.2 : ℝ)⁻¹ a2
  have n1 : k.1 = 0 := by
    rw [n2, Int.cast_zero, zero_smul, add_zero, smul_eq_zero] at rel
    rcases rel with q|q
    · exact_mod_cast q
    · exact (p0 ((physical_zero_iff _).mp q)).elim
  exact Prod.ext n1 n2

theorem primitive_row_coordinates {d : ℕ} {h a : Lattice d} (h0 : h ≠ 0)
    (sep : physical a ∉ ray h) :
    ∃ (p : Lattice d) (m : integerLine h → ℤ),
      let n := m ⟨h, physical_on_ray h⟩
      n ≠ 0 ∧ h = n • p ∧ (∀ k, m k • p = k.val) ∧
      Function.Injective (C180.Bank.planeLattice p a) := by
  obtain ⟨p, p0, sat⟩ := saturated_primitive_line h0
  choose m hm using sat
  have he := congrArg (fun x : integerLine h => x.val) (hm ⟨h, physical_on_ray h⟩)
  change m ⟨h, physical_on_ray h⟩ • p.val = h at he
  refine ⟨p.val, m, ?_, he.symm, fun k => congrArg Subtype.val (hm k), ?_⟩
  · intro e
    exact h0 (by rwa [e, zero_zsmul, eq_comm] at he)
  · apply line_coords_injective p0
    exact fun a_in => sep ((ray_le_from_point p.property) a_in)

end C180.Generic
