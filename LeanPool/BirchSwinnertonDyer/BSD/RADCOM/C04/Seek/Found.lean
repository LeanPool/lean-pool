/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Seek.Params
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Indices
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Seek.Prices
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Seek.Charts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Seek.Link
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Join.Trial

/-! # Seek trials and the finding interface -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
  OAI.NumberTheory.BSD.RADCOM.C04.Join

/-- Scales together with a natural number. -/
abbrev SeekIdx (g : ℕ) := (Axis g → ℕ) × ℕ
/-- The search filter given by `findUF (g + 1)`. -/
abbrev seekFilter (g : ℕ) : Filter (SeekIdx g) := (findUF (g + 1)).toFilter

/-- Data per n: embedding-indexed ambients, generators, Gaussian map. -/
structure Input (E : Curve) (g : ℕ) where
  /-- The number field of the input. -/
  field : NF
  /-- The first arithmetic ambient over the places of `field`. -/
  A : Arith.{1} (placeWeight field)
  /-- The second arithmetic ambient over the places of `field`. -/
  B : Arith.{1} (placeWeight field)
  /-- The tuner providing simplex and digit flags in `A.X`. -/
  S : Tuner E g A.X
  /-- The Gaussian map from `A.X` to `B.X`. -/
  G : A.X → B.X

variable {E : Curve} {g : ℕ}

/-- Input requirements for one component. -/
structure Input.Ok (p : Input E g) (R W C : ℝ) (k : ℕ) : Prop where
  sub : E.packetField k ≤ p.field
  prices : Prices p.A p.S R W C k sub
  charts : ∃ U, Charts p.S U R W k
  link : IsLink p.A p.B p.G

variable (p : ℕ → Input E g)

/-- The trial along the search filter with the lattices and lifted maps of the inputs and cuts `c`.
-/
def seekTrial (c : ∀ i : SeekIdx g, (p i.2).B.L) :
    Trial (seekFilter g) Prod.snd where
  L n := (p n).A.L
  R n := (p n).B.L
  G n := canonLift (p n).G
  C := c
  scale i := lam i.2 i.1

/-- Output specifications for the common cut. -/
structure Found (W : ℝ) (ε : SeekIdx g → ℝ) (c : ∀ i : SeekIdx g, (p i.2).B.L) : Prop where
  sound : (seekTrial p c).Sound
  sim (s : Sim E g) : s.Fixed W →
    (seekTrial p c).Good (fun n => canonical ((p n).S.sim s))
  digit (q) : E.PGood q →
    (seekTrial p c).Good (fun n => canonical ((p n).S.digit q))
  scale : ∀ᶠ i in seekFilter g, 1 ≤ lam i.2 i.1
  height : ∀ᶠ i in seekFilter g, (p i.2).B.ht (c i) ≤ ↑(ε i * lam i.2 i.1 * len (c i) : ℝ)

/-- For admissible inputs and positive errors there exist cuts `c` satisfying `Found`. -/
class FoundAPI : Prop where
  find {E : Curve} {g : ℕ} (p : ℕ → Input E g)
      (R W C : ℝ) (hR : 1 ≤ R) (hW : 1 ≤ W)
      (hp : ∀ᶠ n in hyperfilter ℕ, (p n).Ok R W C (torStage g n))
      (ε : SeekIdx g → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ c, Found p W ε c

end OAI.NumberTheory.BSD.RADCOM.Find
