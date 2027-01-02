/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Raw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.VarianceDefs

/-! # Samples and their plane data -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Energy Filter
open scoped Topology

/-- One stage of B₀. -/
structure Sample (C : Sheet) [C.Tensor] (β : Beta) where
  /-- The object carrying the sample. -/
  W : C.Ob
  /-- The index type of the raw data and quaternionic columns. -/
  σ : Type
  [fintype : Fintype σ]
  [decidableEq : DecidableEq σ]
  /-- The raw data on `W`, indexed by `σ`. -/
  raw : Raw W σ
  /-- The linear map from pairs of reals to quaternionic columns. -/
  A : (Fin 2 → ℝ) →ₗ[ℝ] QCol σ
  /-- The filtration chain on the lattice of `W`. -/
  chain : FChain W.Lat
  /-- The `TBin` value attached to each index of the chain. -/
  t : chain.ι → TBin

attribute [instance] Sample.fintype Sample.decidableEq

namespace Sample

variable {C : Sheet} [C.Tensor] {β : Beta} (s : Sample C β)

/-- The substitution given by the real coordinates of the sample matrix `A`. -/
def subst : β.Subst (s.σ × Fin 4) (Fin 2) :=
  Subst.ofLinear β (QMat.coord.comp s.A)

/-- The realified letter chart pulled back to the plane. -/
def letter : Chart s.W.columnShell (β.Form (Fin 2)) :=
  (s.raw.realLetter β).map s.subst.pull

/-- The sample's Euler form pulled back to the plane. -/
def e : β.Euler (Fin 2) :=
  s.subst.euler (β.qe s.raw.e)

variable [C.Length] [C.Complete]

/-- The mean form of the letter chart on the `i`-th step of the sample chain. -/
def g (i : s.chain.ι) : β.Form (Fin 2) :=
  s.letter.single.means s.chain i

/-- The binary matrix of the form `g i` at zero phase. -/
def gMat (i : s.chain.ι) : GBin :=
  (s.g i ()).mat

/-- The grade value of step `i`: its matrix paired with `t i`. -/
def val (i : s.chain.ι) : GVal :=
  (s.gMat i, s.t i)

/-- The Euler form minus the mass-weighted quadratic correction from the step means. -/
def centeredE : β.Euler (Fin 2) :=
  s.e - ∑ i, s.chain.mass i • (s.g i).Q (s.g i)

/-- Vertical within-grades variance. -/
def withinV (x : Fin 2 → ℝ) : EReal :=
  (s.raw.words.letter (s.A x)).single.withinV s.chain

variable [C.Rectangle] [C.Linear KB]

/-- Validity of a sample: valid raw system, regular chain and finite values. -/
structure Valid : Prop where
  raw : s.raw.Valid β
  regular : s.raw.letter.single.ChainReg s.chain
  finite (x) : s.withinV x ≠ ⊤

/-- B₀. -/
structure ValidSeq (u : Ultrafilter ℕ) (S : Finset TBin) (s : ℕ → Sample C β) : Prop where
  valid (i) : (s i).Valid
  tendsto_withinV (x) : Tendsto (fun i => (s i).withinV x) u (𝓝 0)
  tendsto_centeredE_sq (x y) : Tendsto (fun i => (s i).centeredE (β.sq x) (β.sq y)) u (𝓝 0)
  labels : LabelBounds β u S (fun i => (s i).chain.mass) (fun i => (s i).gMat) (fun i => (s i).t)

end Sample
end OAI.NumberTheory.BSD.RADCOM.C11
