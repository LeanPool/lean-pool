/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Performance
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Arrow.Raw
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Wire

/-! # Pad and raw wires of a screen -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow

variable (z : Performance)

open Lean in
/-- Quote with shadow binder P mapped to capture z.p. -/
scoped macro:max "ℙᵖ(" t:term ")" : term => do
  let z := mkIdent `z
  `(★[$(mkIdent `P) := ($z).p]($t))

/-- The volume `(P.Stereo P.shard).vol` as a nonstandard real. -/
@[internal] def volume : ℝˢ := ℙᵖ((P.Stereo P.shard).vol)
/-- The dial width `P.dial.width` as a nonstandard real. -/
@[internal] def width : ℝˢ := ℙᵖ(P.dial.width)
/-- The number of pads `P.pad` as a nonstandard natural number. -/
@[internal] def pad : ℕˢ := ℙᵖ(P.pad)
/-- The dial parameter `P.dial.N` as a nonstandard real. -/
@[internal] def N : ℝˢ := ℙᵖ((P.dial.N : ℝ))
/-- The dial parameter `P.dial.s` as a nonstandard real. -/
@[internal] def s : ℝˢ := ℙᵖ(P.dial.s)

/-- Moderate padded volume; enables both registers. -/
class Airy : Prop where
  live : z.G.Mod z.volume

theorem volume_eq : z.volume = z.pad * z.width := by
  pstd; exact P.stage.vol _

@[trop_trigger N] theorem N_size :
    0 ≤ z.N ∧ (1 ≺ₐ[z.G.v] z.N) := by
  have : 0 ≤ z.N ∧ z.input.Gbig ^ 10000 ≤ z.N := by
    pstd
    exact ⟨by positivity,P.dial.G_N⟩
  trop

@[trop_trigger s] theorem s_size :
    0 ≤ z.s ∧ (z.s ≺ₐ[z.G.v] 1) := by
  have : 0 < z.s ∧ z.N ≤ z.s⁻¹ := by
    pstd
    exact ⟨P.dial.s_pos, by lcash [P.dial.N_large,P.dial.N_n,P.dial.n_H,P.dial.H_s]⟩
  trop

/-- The object of pads `P.Pad`. -/
@[internal] def Pad : NSA.Obj.{0} := ℙᵖ(P.Pad)
instance : Zero z.Pad := ⟨ℙᵖ(0)⟩

@[simp] theorem card_pad : hcard z.Pad = z.pad := by
  standardize; simp [Scenery.Pad]

instance : HFinite z.Pad := by standardize; exact inferInstance

variable [z.Airy]

@[trop_trigger volume, trop_trigger width, trop_trigger hnatCast]
theorem dimensions :
    1 ≤ (z.pad : ℝˢ) ∧ 1 ≤ z.width ∧ z.volume = z.pad * z.width ∧ z.G.Mod z.volume :=
  ⟨by pstd; exact P.stage.ratio_ge,
   by pstd; exact P.dial.width_ge, z.volume_eq, Airy.live⟩

instance : z.G.Small z.Pad :=
  .of_mod (by rw [card_pad]; trop)

/-- The register on the stereo shard `P.Stereo P.shard`, active by the dimension bound. -/
@[implicit_reducible] def padWire : z.input.Reg :=
  ⟨ℙᵖ(P.Stereo P.shard), by
    unfold FQ.Input.Active
    convert z.dimensions.2.2.2 using 1
    standardize; rfl⟩

/-- The register on the raw shard `P.Raw P.shard`, active since its volume has size `z.width`. -/
@[implicit_reducible] def rawWire : z.input.Reg :=
  ⟨ℙᵖ(P.Raw P.shard), by
    unfold FQ.Input.Active
    convert (show z.G.Mod z.width by trop) using 1
    pstd; exact P.raw_vol _⟩

attribute [local implicit_reducible] Pad FQ.Input.sz

theorem pad_sz : z.input.sz z.padWire = z.volume := by standardize; rfl

theorem raw_sz : z.input.sz z.rawWire = z.width := by pstd; exact P.raw_vol _

open HX

/-- The object of integer matrices `P.stage.D → P.stage.D → ℤ` of lanes. -/
@[internal] def Lane : NSA.Obj.{0} := ℙᵖ(P.stage.D → P.stage.D → ℤ)

/-- The object `P.Beam` of beams. -/
@[internal] def Beam : NSA.Obj.{0} := ℙᵖ(P.Beam)

/-- The arrow on the pad wire given by the lane multiplication `P.stage.laneMul P.shard a`. -/
@[internal] def lane (a : z.Lane) : z.input.sig.Arr z.padWire z.padWire :=
  ℙᵖ(P.stage.laneMul P.shard a)

/-- The arrow on the raw wire given by the strut `P.strut P.shard M` of the beam `M`. -/
@[internal] def strut (M : z.Beam) : z.input.sig.Arr z.rawWire z.rawWire :=
  ℙᵖ(P.strut P.shard M)

/-- The arrow from the pad wire to the raw wire given by picking the pad `j`. -/
@[internal] def pick (j : z.Pad) : z.input.sig.Arr z.padWire z.rawWire :=
  ℙᵖ(P.pick P.shard j)

/-- The arrow from the raw wire to the pad wire given by poking the pad `j`. -/
@[internal] def poke (j : z.Pad) : z.input.sig.Arr z.rawWire z.padWire :=
  ℙᵖ(P.poke P.shard j)

theorem pick_poke (j) :
    (z.pick j).comp (z.poke j) = Knobs.id _ := by
  pstd; exact P.pick_poke ..

theorem block_lane (j k M) :
    ∃ a, z.lane a = (z.poke j).comp ((z.strut M).comp (z.pick k)) := by
  pstd; exact ⟨_, P.block_eq ..⟩

theorem proj_lane (j k) :
    ∃ a, z.lane a = (z.poke j).comp (z.pick k) := by
  pstd; classical
  have h := P.block_eq P.shard j k 1
  rw [P.strut_one, LinearMap.id_comp] at h
  exact ⟨_,h⟩

end OAI.NumberTheory.EllipticRank.Casting.Performance
