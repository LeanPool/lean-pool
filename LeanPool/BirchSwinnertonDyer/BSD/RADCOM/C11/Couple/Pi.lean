/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.Match
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.PowerData
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Sample

/-! # Pi data: powers, points and gauges -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Filter Energy C11EC
open scoped Topology

variable {C : Sheet} [C.Tensor] [C.Linear KB]

/-- Data on `W`: an index type, power data, a pair of points for each index and a gauge. -/
structure PiData (W : C.Ob) where
  /-- The type indexing the points and the function algebra of the power data. -/
  Ω : Type
  /-- The compatible actions of functions on `Ω` on `W` and its word powers. -/
  power : PowerData W Ω
  /-- The pair of points of `Γ` attached to each index in `Ω`. -/
  y : Ω → Fin 2 → Γ
  /-- The gauge assigning a unit of `W.End` to each pair of elements of `Γ`. -/
  gauge : (Fin 2 → Γ) → W.Endˣ

namespace PiData

/-- The gauge operator built from the points, power action and gauge of the pi data. -/
def point {W : C.Ob} (P : PiData W) : GaugeOp W (Fin 2) :=
  piGaugeOp P.y P.power.act P.gauge

/-- Validity of pi data for words: functorial and integral power data, with gauges acting by
isomorphisms. -/
structure Valid {W : C.Ob} (P : PiData W) {U : Type} (w : Words W U) : Prop where
  functorial : P.power.Functorial
  integral : P.power.Integral w
  iso (p : U) (t) : (w.letter p).Isom W.oneCol W.oneCol (P.gauge t).val.arr

variable [C.Length] {β : Beta}

/-- Validity of a sample sequence with pi data: valid at each stage, with vanishing loss on large
twisted families. -/
structure ValidSeq (u : Ultrafilter ℕ) (S : Finset TBin) (s : ℕ → Sample C β)
    (P : (i : ℕ) → PiData (s i).W) : Prop where
  symm : ∀ T ∈ S, T.IsSymm
  valid (i) : (P i).Valid (s i).raw.words
  tendsto_loss (a w L d V) :
    IsCoprime (w 0) (w 1) → IsTwist L d → Large (fun t : S => t.val) w d V →
    ∀ R : TBin → Finset Γ,
      (∀ T ∈ S, R T ⊆ V) →
      (∀ T ∈ S, ((R T).card : ℤ) = d + qval T w) →
      Tendsto (fun i =>
        ∑ j, siteLoss (s i).W V ((P i).point.sec a w L d V) (R ((s i).t j))
          ((s i).chain.lo j) ((s i).chain.hi j)) u (𝓝 0)

end PiData
end OAI.NumberTheory.BSD.RADCOM.C11
