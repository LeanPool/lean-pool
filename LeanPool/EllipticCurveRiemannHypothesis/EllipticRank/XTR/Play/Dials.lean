/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.FirstSpec
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Output
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Lab.Bay

/-! # Dial constants and bits -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab

/-- The condition on a scale `G` that `ledgerD ≤ G`. -/
class Deep (G : Scale) : Prop where
  high : ledgerD ≤ G

@[scoped trop_trigger Scale.v]
theorem tall {G : Scale} [Deep G] : Q 510000000 ≼ₐ[G.v] 1 := by
  trop [Deep.high (G:=G)]

/-- Main beam precision. `peak` within an HX. -/
abbrev polish := QS 509000000
variable (G : Scale)
/-- The element `G.res polish.v` of `G.R`. -/
abbrev peak := G.res polish.v
/-- Certificate accuracy (within an HX). -/
abbrev aim := G.res accuracy.v

/-- Signal cost scale. -/
abbrev price := G.res locPrice.v

/- Bank model, in increasing order -/

/-- Limit when seeking an empirical variance band. -/
abbrev catchMax := Q 502000000
/-- Temperature denominator and cutoff (also scale for choosing a variance band). -/
abbrev δ := Q 503500000
/-- The integer `QN 503500000`. -/
abbrev δz : ℤˢ := ↑(QN 503500000)
/-- Truncate here in empirical second moment. -/
abbrev clip := Q 504000000
/-- The integer `QN 504000000`. -/
abbrev clipZ : ℤˢ := ↑(QN 504000000)
/-- Replicas per bit. -/
abbrev J := QN 505000000
/-- Number of bits per bank. -/
abbrev N := QN 506000000
/-- Score units for base waves (`Deck.base` cooled by K⁻¹). -/
abbrev K := Q 507000000
/-- The integer `QN 507000000`. -/
abbrev Kz : ℤˢ := ↑(QN 507000000)

/-- The element `G.res (Q 505000000)` of `G.R`. -/
abbrev jGoal := G.res (Q 505000000)
/-- The element `G.res (Q 506000000)` of `G.R`. -/
abbrev nGoal := G.res (Q 506000000)
/-- The element `G.res δ` of `G.R`. -/
abbrev dGoal := G.res δ

/-- The integer `QN 507100000`, the raw radius. -/
abbrev rawRad : ℤˢ := ↑(QN 507100000)
/-- The integer `QN 507200000`, the atom radius. -/
abbrev atomRad : ℤˢ := ↑(QN 507200000)
/-- The integer `QN 507300000`, the path radius. -/
abbrev pathRad : ℤˢ := ↑(QN 507300000)
/-- The integer `QN 507400000`, the maximum radius. -/
abbrev maxRad : ℤˢ := ↑(QN 507400000)

attribute [scoped trop_unfold] accuracy certRadius locPrice locTier ledgerD rowCap
  polish peak aim price catchMax δ δz clip clipZ J N K Kz jGoal nGoal dGoal
  rawRad atomRad pathRad maxRad

/-- The finite type `HFin N` of bank positions. -/
abbrev Bank := HFin N
/-- Two banks, active (`live`) and reserve (`spare`). -/
abbrev Pairing := Bit ×ᵢ Bank
/-- The type `HFinset Pairing` of reads, finite sets of pairings. -/
abbrev Reads := HFinset Pairing

example [Deep G] : G.res N ≼ₐ[nGoal G] 1 := by rtrop

scoped instance [Deep G] : G.Small Bank := Scale.small_hFin (by trop)
scoped instance : Nonempty Bank := by
  have : 0 < N := by xtrop +cash
  standardize with this
  exact Fin.pos_iff_nonempty.mp this

/-- The internal bit `false`, marking a live pairing. -/
@[internal] def live : Bit := ★(false)
/-- The internal bit `true`, marking a spare pairing. -/
@[internal] def spare : Bit := ★(true)

/-- The internal bit `false`, the positive sign. -/
@[internal] def plus : Bit := ★(false)
/-- The internal bit `true`, the negative sign. -/
@[internal] def minus : Bit := ★(true)
/-- The internal negation of the bit `s`. -/
@[internal] def rev (s : Bit) : Bit := ★(!s)
@[simp] theorem rev_rev (s) : rev (rev s) = s := by standardize; simp
@[simp] theorem rev_plus : rev plus = minus := by standardize; rfl
@[simp] theorem rev_minus : rev minus = plus := by standardize; rfl
@[simp] theorem signs_ne : plus ≠ minus := by standardize; decide
@[simp] theorem minus_ne : minus ≠ plus := signs_ne.symm
theorem signs (s : Bit) : s = plus ∨ s = minus := by standardize; cases s <;> simp
@[simp] theorem sides_ne : live ≠ spare := by standardize; decide
@[simp] theorem spare_ne : spare ≠ live := sides_ne.symm
theorem sides (s : Bit) : s = live ∨ s = spare := by standardize; cases s <;> simp

end OAI.NumberTheory.RankCircuits.XTR.Player
