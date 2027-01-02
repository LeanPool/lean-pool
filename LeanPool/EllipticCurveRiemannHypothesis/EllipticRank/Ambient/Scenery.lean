/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.Station
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Theater

/-! # Sceneries and their stages -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField

open scoped Classical in
/-- Ordinary data, before making the marker list and script. This
configuration fixes the stock lane type (including padding), arithmetic
pressure, retained places and reduction duration. -/
structure Scenery extends StationField where
  /-- The square kit over the field `K` of the scenery. -/
  kit : Square.Kit K
  /-- The finite nonempty type `L` indexing, with pads and arches, the lanes of the scenery. -/
  L : Type
  [finite : Finite L]
  [nonempty : Nonempty L]
  /-- The finite set of primes of the scenery, of size at most `dial.I.l`. -/
  primes : Finset Nat.Primes
  /-- The distinguished prime `q`, a member of `primes`. -/
  q : Nat.Primes
  q_mem : q ∈ primes
  /-- The nonzero natural number padding size, at most `dial.I.G`. -/
  pad : ℕ
  [pad_pos : NeZero pad]
  /-- The real parameter `bar`, nonnegative with `2 * bar` at most `dial.I.B`. -/
  bar : ℝ
  /-- The real parameter `K0` of the scenery. -/
  K0 : ℝ
  /-- The gate dial of parameters of the scenery. -/
  dial : Gate.Dial
  /-- The housing stock in dimension `dial.d`, fitting the dial by `fits`. -/
  stock : Housing.Stock dial.d
  fits : Housing.Fits dial.toEnv stock
  lane_fit : (Nat.card (Fin pad × (L × Arch K)) : ℝ) ≤ dial.s⁻¹
  pad_fit : pad ≤ dial.I.G
  prime_fit : primes.card ≤ dial.I.l
  depth_fit : 0 ≤ bar ∧ 2 * bar ≤ dial.I.B
  /-- The scene of the scenery. -/
  scene : Scene
  /-- The configuration costs for `scene` over `K`. -/
  costs : Config.Costs scene K
  /-- The desk kit built on the `costs` of the scenery. -/
  desk : DeskTheory.Proof.Kit costs
  /-- The chart of `scene` with axes `Housing.Axis dial.d`. -/
  chart : Wind.Chart scene (Housing.Axis dial.d)

open scoped Classical in
attribute [instance] Scenery.finite Scenery.nonempty Scenery.pad_pos

namespace Scenery
variable (s : Scenery)

open scoped Classical in
/-- The product type `s.L × Arch s.K` of rows. -/
abbrev Rows := s.L × Arch s.K
open scoped Classical in
/-- The finite type `Fin s.pad` of pads. -/
abbrev Pad := Fin s.pad

open scoped Classical in
/-- The stage extending the dial of `s`, with lane type `s.Pad × s.Rows` and pad ratio `s.pad`. -/
@[implicit_reducible] def stage : Gate.Stage where
  toDial := s.dial
  stock := s.stock
  fits := s.fits
  D := s.Pad × s.Rows
  card := s.lane_fit
  ratio := s.pad
  ratio_ge := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s.pad)
  ratio_le := by exact_mod_cast s.pad_fit

open scoped Classical in
/-- The finite set of places `s.primes.sigma fun _ => Finset.univ`. -/
def retain : Finset (FinPlace s.K) := s.primes.sigma fun _ => Finset.univ

open scoped Classical in
@[simp] theorem retain_card :
    s.retain.card = s.primes.card * Module.finrank ℚ s.K := by
  simp [retain, FinEmb, Embeddings.card]

open scoped Classical in
@[simp] theorem mem_retain (x : FinPlace s.K) :
    x ∈ s.retain ↔ x.1 ∈ s.primes := by simp [retain]

open scoped Classical in
/-- The theater extending `s.stage`, with field `s.K`, scene, costs, desk, chart and retained places
`s.retain`. -/
@[implicit_reducible] def theater : Gate.Theater where
  toStage := s.stage
  K := s.K
  scene := s.scene
  C := s.costs
  kit := s.desk
  frame := s.chart
  retain := s.retain
  wt_le := by
    simp only [retain_card, Nat.cast_mul, DeskTheory.wt]
    rw [mul_assoc, mul_inv_cancel₀, mul_one]
    · exact_mod_cast s.prime_fit
    · exact_mod_cast Module.finrank_pos (R := ℚ) (M := s.K) |>.ne'

open scoped Classical in
/-- The embedding of `FinEmb s.K p` into `s.retain` sending `v` to `⟨p, v⟩`, for a prime `p` in
`s.primes`. -/
def emb {p} (hp : p ∈ s.primes) :
    FinEmb s.K p ↪ s.retain where
  toFun v := ⟨⟨p, v⟩, (s.mem_retain _).mpr hp⟩
  inj' := fun _ _ h => sigma_mk_injective (congr_arg Subtype.val h)

open scoped Classical in
/-- The finite subset of `s.retain` equal to the image of `s.emb` if the prime `p` is in `s.primes`,
and empty otherwise. -/
def group (p : Nat.Primes) : Finset s.retain :=
  if hp : p ∈ s.primes then Finset.univ.map (s.emb hp) else ∅

open scoped Classical in
theorem group_eq {p} (hp : p ∈ s.primes) :
    s.group p = Finset.univ.map (s.emb hp) := dite_eq_left hp

open scoped Classical in
theorem group_mass {p} (hp : p ∈ s.primes) :
    ∑ _v ∈ s.group p, DeskTheory.wt s.K = 1 := by
  simp [group_eq _ hp, DeskTheory.wt, FinEmb, Embeddings.card, Module.finrank_pos.ne']

open scoped Classical in
theorem group_disjoint {p q} (hp : p ∈ s.primes) (hq : q ∈ s.primes) (h : p ≠ q) :
    Disjoint (s.group p) (s.group q) := by
  rw [s.group_eq hp, s.group_eq hq, Finset.disjoint_left]
  rintro v hp' hq'
  obtain ⟨x,_,e⟩ := Finset.mem_map.mp hp'
  obtain ⟨y,_,f⟩ := Finset.mem_map.mp hq'
  exact h (congrArg (fun z : s.retain => z.val.fst) (e.trans f.symm))

end Scenery
end OAI.NumberTheory.EllipticRank.Casting
