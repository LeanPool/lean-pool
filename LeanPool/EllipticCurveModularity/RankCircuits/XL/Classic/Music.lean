/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Action
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Sect

/-! Adelic forms from Tones. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open Auto

/-- Adelic forms: smooth equivariant sections with values in `Tone`. -/
abbrev Music := Sect Tone

namespace Music
variable {f t : Music}

/-- The adelic form `f` takes cuspidal values at every adelic point. -/
def Cusp (f : Music) : Prop := ∀ k : GA, (f k).Cusp

namespace Cusp

theorem zero : Cusp 0 := fun _ => Tone.Cusp.zero
theorem add (hf : Cusp f) (ht : Cusp t) : Cusp (f+t) := fun k => (hf k).add (ht k)
theorem sub (hf : Cusp f) (ht : Cusp t) : Cusp (f-t) := fun k => (hf k).sub (ht k)
theorem smul (hf : Cusp f) (c : ℂ) : Cusp (c • f) := fun k => (hf k).smul c
theorem move (hf : Cusp f) (g : GA) : Cusp (g • f) := fun _ => hf _

end Cusp

/-- The complex subspace of cuspidal adelic forms. -/
def cuspSpace : Submodule ℂ Music where
  carrier := {f | Cusp f}
  zero_mem' := Cusp.zero
  add_mem' := Cusp.add
  smul_mem' c _ h := Cusp.smul h c

theorem Cusp.sum {ι : Type*} (s : Finset ι) {f : ι → Music} (hf : ∀ i ∈ s, Cusp (f i)) :
    Cusp (∑ i ∈ s, f i) :=
  cuspSpace.sum_mem hf

theorem cusp_iff_lim : Cusp f ↔ ∀ k, Tone.lim (f k) = 0 := by
  refine ⟨fun h k => Tone.zeroAt_iff.mp (h k).infty, fun h k => (Tone.cusp_iff_lim _).mpr ?_⟩
  intro g
  rw [← f.equiv, h]

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
