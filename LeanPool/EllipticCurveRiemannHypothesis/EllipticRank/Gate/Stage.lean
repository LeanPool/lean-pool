/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Dial
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Region
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Mass
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gems.Shape

/-! # Parameters of a stage and their positivity -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems Housing Wind

open scoped Classical in
/-- A finite nonempty set indexing shards. -/
structure Shard where
  /-- The finite nonempty type of labels of the shard. -/
  label : Type
  [fintype : Fintype label]
  [nonempty : Nonempty label]
open scoped Classical in
attribute [instance] Shard.fintype Shard.nonempty

open scoped Classical in
/-- The shard with a single label. -/
def Shard.one : Shard := {label := Unit}

open scoped Classical in
/-- Stage inputs needed to declare the shape grid. -/
structure Stage extends Dial where
  /-- The stock in dimension `d`, fitting the environment by `fits`. -/
  stock : Stock d
  fits : Fits toEnv stock
  /-- The finite nonempty type `D`, of size at most `s⁻¹`. -/
  D : Type
  [fin : Finite D]
  [nonempty : Nonempty D]
  card : (Nat.card D : ℝ) ≤ s⁻¹
  /-- The real ratio of the stage, between `1` and `I.G`. -/
  ratio : ℝ
  ratio_ge : 1 ≤ ratio
  ratio_le : ratio ≤ I.G

open scoped Classical in
attribute [instance] Stage.fin Stage.nonempty

namespace Stage

variable (t : Stage)

open scoped Classical in
/-- The row index type `Fin (2 * t.N)`. -/
abbrev Row := Fin (2*t.N)

open scoped Classical in
instance : Nonempty t.stock.slot := t.fits.inhabited

open scoped Classical in
/-- Physical rows (also the repetitions of a shape). -/
abbrev RowLabel (r : Shard) := r.label × t.Row

open scoped Classical in
/-- Alternating tag shift in the two parities of a row pair. -/
def offset (i : t.Row) := if i.val % 2 = 0 then t.half else -t.half

open scoped Classical in
/-- Sector for a color at this row. -/
def site (i : t.Row) (c : t.stock.C) : Sector (Axis t.d) :=
  cellSector t.toEnv ((t.stock.cell c).withH (t.offset i))

open scoped Classical in
/-- Row-averaged angular mass. -/
def ω (c : t.stock.C) := (∑ i : t.Row, (t.site i c).mass) / (2*t.N : ℝ)

open scoped Classical in
/-- Mass normalization. -/
def W := (∑ᶠ a : t.stock.slot × t.D, t.ω (t.stock.color a.1)) / t.ratio

open scoped Classical in
theorem width_pos : 0 < t.width := zero_lt_one.trans_le t.width_ge

open scoped Classical in
theorem ratio_pos : 0 < t.ratio := zero_lt_one.trans_le t.ratio_ge

open scoped Classical in
theorem ω_pos (c) : 0 < t.ω c :=
  div_pos (Finset.sum_pos (fun i _ => Sector.mass_pos _) Finset.univ_nonempty) (by cash [t.N_large])

open scoped Classical in
theorem W_pos : 0 < t.W := by
  unfold W
  let := Fintype.ofFinite (t.stock.slot × t.D)
  rw [finsum_eq_sum_of_fintype]
  exact div_pos (Finset.sum_pos (fun _ _ => ω_pos ..) Finset.univ_nonempty) t.ratio_pos

open scoped Classical in
/-- Grid in which wire mass in the Gems sense corresponds to the total
sector capacity over physical rows (Gate entropy units). -/
abbrev g (r : Shard) : Grid where
  C := t.stock.C
  mass c := t.ω c * t.width / t.W
  mass_nonneg c := (div_pos (mul_pos (t.ω_pos c) t.width_pos) t.W_pos).le
  m := 2^t.k
  m_big := one_lt_pow₀ (by norm_num) (NeZero.ne _)
  Rep := t.RowLabel r

open scoped Classical in
/-- The integers modulo `2 ^ t.k`. -/
abbrev R := ZMod (2^t.k : ℕ)

open scoped Classical in
/-- Single register. -/
abbrev S (r : Shard) : Shape (t.g r) :=
  .of _ fun a : t.stock.slot × t.D => t.stock.color a.1

open scoped Classical in
@[simp] theorem vol (r : Shard) : (t.S r).vol = t.ratio * t.width := by
  let := Fintype.ofFinite (t.stock.slot × t.D)
  change (∑ᶠ a : t.stock.slot × t.D, t.ω (t.stock.color a.1)*t.width/t.W) = _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_div, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
    div_eq_iff t.W_pos.ne']
  unfold W
  field_simp [t.ratio_pos.ne']

open scoped Classical in
/-- Keep the same shape with different repetition count. -/
abbrev adjust {r : Shard} (s : Shard) (a : Shape (t.g r)) : Shape (t.g s) :=
  { slot := a.slot, cell := a.cell, Sig := a.Sig, coord := a.coord,
    mod := a.mod, coord_smul := a.coord_smul }

end Stage

end OAI.NumberTheory.EllipticRank.Gate
