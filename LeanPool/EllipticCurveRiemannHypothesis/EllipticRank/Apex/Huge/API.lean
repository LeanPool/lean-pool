/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Dial
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Rect
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Cert

/-! # Basic parameters of the huge construction -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

open scoped Classical in
/-- The axis type `Axis e.d` of the environment `e`. -/
abbrev I := Axis e.d

open scoped Classical in
/-- The real number `e.s⁻¹ ^ 20`. -/
def U : ℝ := e.s⁻¹ ^ 20

open scoped Classical in
lemma U_pos : 0 < U e := pow_pos (inv_pos.mpr e.s_pos) _

open scoped Classical in
/-- Broad source sector: slope box of half-width U. -/
def source : Sector (I e) :=
  Sector.ofRect 0 (fun _ => 2 * U e) (fun _ => mul_pos zero_lt_two (U_pos _))

open scoped Classical in
/-- The natural number `⌈e.eps⁻¹ ^ 4000⌉₊`. -/
def l : ℕ := ⌈e.eps⁻¹ ^ 4000⌉₊
open scoped Classical in
/-- The natural number `⌈l e / Z.mass⌉₊` for the sector `Z`. -/
def m (Z : Sector (I e)) : ℕ := ⌈l e / Z.mass⌉₊
open scoped Classical in
/-- The real number `e.s ^ 20`. -/
def q : ℝ := e.s ^ 20
open scoped Classical in
/-- The real number `e.eps ^ 6`. -/
def δ : ℝ := e.eps ^ 6

open scoped Classical in
/-- Matrix-vector problem. `l` source entries; `m` outputs with total
angular mass almost `l`. All multiplier entries in a common sector `Y`. -/
def problem (Y Z : Sector (I e)) : Problem (I e) where
  X := Fin (l e)
  Y := Fin (m e Z) × Fin (l e)
  Z := Fin (m e Z)
  sx _ := source e
  sy _ := Y
  sz _ := Z
  edge x y z := y = (z,x)

open scoped Classical in
/-- Any specified rectangle far out. -/
structure Target (Z : Sector (I e)) where
  /-- The real coordinates `c` of the target rectangle. -/
  c : I e → ℝ
  /-- The widths `w` of the target rectangle, each lying between `e.eps` and `1`. -/
  w : I e → ℝ
  eq : (Z : Set (Slope (I e))) = rect c w
  far : ∃ i, e.s⁻¹ ^ 500 ≤ c i
  bounded (i) : |c i| ≤ e.eps⁻¹
  range (i) : w i ∈ Set.Icc e.eps 1

open scoped Classical in
/-- Activation supply. -/
structure Good (Y Z : Sector (I e)) : Prop where
  range : (problem e Y Z).Range ((1 - q e)*δ e) ((1 + q e)*δ e)
  act : ACT.Activates (problem e Y Z) (e.eps⁻¹ ^ 100)
    ((1 - e.s^10) * l e * (source e).mass * Real.log 2)

open scoped Classical in
theorem l_lower : e.eps⁻¹ ^ 4000 ≤ (l e : ℝ) := Nat.le_ceil _

open scoped Classical in
theorem m_lower (Z) : (l e : ℝ) ≤ m e Z * Z.mass :=
  (div_le_iff₀ Z.mass_pos).mp (Nat.le_ceil _)

open scoped Classical in
instance : NeZero (l e) := ⟨by
  have : (0:ℝ) < l e := (pow_pos (inv_pos.mpr e.eps_pos) _).trans_le (l_lower e)
  exact_mod_cast this.ne'⟩

open scoped Classical in
instance (Z) : NeZero (m e Z) := ⟨by
  intro h
  have := m_lower e Z
  rw [h, Nat.cast_zero, zero_mul] at this
  exact this.not_gt (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (l e)))⟩

open scoped Classical in
theorem eps_small : e.eps ≤ e.s ^ 1000000 ∧ 0 < e.eps ∧ e.eps ≤ 1/1000000 ∧
    e.s ≤ 1/1000000 ∧ 0 < e.s :=
  ⟨e.eps_s,e.eps_pos, by lcash [e.eps_s,e.s_pos,e.s_small],e.s_small,e.s_pos⟩

open scoped Classical in
theorem l_upper : (l e : ℝ) ≤ 2 * e.eps⁻¹ ^ 4000 := by
  lcash [eps_small e] unfold [l]

open scoped Classical in
theorem m_upper (Z) : m e Z * Z.mass ≤ (1 + e.s^10) * l e := by
  have : (1:ℝ) ≤ e.s^10 * l e := by lcash [eps_small e,l_lower e]
  cash [Z.mass_pos, Z.mass_le] unfold [m]

open scoped Classical in
theorem m_bdd (Z) (h : e.eps ^ 100 ≤ Z.mass) : (m e Z : ℝ) ≤ e.eps⁻¹ ^ 5000 := by
  lcash [eps_small e, l_upper e, m_upper e Z]

end Huge
end OAI.NumberTheory.EllipticRank.Apex
