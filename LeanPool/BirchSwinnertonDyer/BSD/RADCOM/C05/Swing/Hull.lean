/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Swing.Path
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.LatticeDefs

/-!
# The lattice for the swing argument

We formulate our constructions relative to a given `Path.Hull`: a rank-complete lattice
receiving the named terms of the path. Later we can plug in the rank completion. In
fact we don't need density: regularity in our final degree will mean admitting a
*limiting degree*, and so regular cuts are limits of names anyway.

Also, `Charge`s on terms and `Prize`s, charges on limiting degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy OAI.NumberTheory.HeckeWeil.AR
universe uI uL

variable {B : Blocks} {v : Dims B}

namespace Path

/-- A complete rank lattice in which the path is represented. -/
structure Hull {O : Orchard.{uI, uL} v} (P : O.Path) where
  /-- The complete rank lattice receiving the path. -/
  L : Type uL
  [rankLat : RankLat L]
  /-- The map sending orchard terms to cuts of the lattice. -/
  cut : O.Term → L
  bot : cut ⊥ = ⊥
  top : cut ⊤ = ⊤
  inf {U V} : P.Named U → P.Named V → cut (U ⊓ V) = cut U ⊓ cut V
  sup {U V} : P.Named U → P.Named V → cut (U ⊔ V) = cut U ⊔ cut V
  len_cut {U} : P.Named U → len (cut U) = P.r U

attribute [instance] Hull.rankLat

namespace Hull

variable {O : Orchard v} {P : O.Path} (H : P.Hull)

/-- The pairs (cut of named term, degree). -/
def graph : Set (H.L × Form v) :=
  (fun U => (H.cut U, P.d U)) '' {U | P.Named U}

/-- `(x, d)` lies in the closure of the hull's graph. -/
def Limits (x : H.L) (d : Form v) : Prop :=
  (x, d) ∈ closure H.graph

end Hull
end Path

/-- Coefficients for a charge. A (free) multiple of the mass and any finite
nonnegative sum of cut-charges. -/
structure Weights where
  /-- The finite type indexing the cut-charges. -/
  ι : Type
  [finite : Fintype ι]
  /-- The nonnegative coefficient of each cut-charge. -/
  c : ι → ℝ
  /-- The coefficient of the mass in the charge. -/
  b : ℝ
  nonneg (i) : 0 ≤ c i

attribute [instance] Weights.finite

/-- The sum of the weights. -/
def Weights.size (w : Weights) : ℝ := ∑ i, w.c i

/-- A charge on presentations. -/
structure Charge (O : Orchard v) extends Weights where
  /-- The orchard term used as each cut of the charge. -/
  cut : ι → O.Term

namespace Charge

variable {O : Orchard v} (Q : Charge O)

/-- The weighted sum of `r (U ⊓ cut i)` plus `b * r U`. -/
def pay (r : O.Term → ℝ) (U : O.Term) : ℝ :=
  (∑ i, Q.c i * r (U ⊓ Q.cut i)) + Q.b * r U

/-- All cuts of the charge are fresh at stage `i`. -/
def Fresh (i : O.Stage) : Prop := ∀ j, O.Fresh i (Q.cut j)

/-- All cuts of the charge are named by the path. -/
def Named (P : O.Path) : Prop := ∀ j, P.Named (Q.cut j)

end Charge

namespace Path.Hull

variable {O : Orchard v} {P : O.Path}

/-- A charge on limiting degrees. -/
structure Prize (H : P.Hull) extends Weights where
  /-- The lattice cut used by each summand of the prize. -/
  cut : ι → H.L
  /-- The limiting form attached to each cut. -/
  award : ι → Form v
  limits (i) : H.Limits (cut i) (award i)

namespace Prize

variable {H : P.Hull} (Q : H.Prize)

/-- The weighted sum of lengths of `x ⊓ cut i` plus `b` times the length of `x`. -/
def pay (x : H.L) : ℝ :=
  (∑ i, Q.c i * len (x ⊓ Q.cut i)) + Q.b * len x

/-- The weighted sum of the awards plus `b` times the degree of the top. -/
def degree : Form v :=
  (∑ i, Q.c i • Q.award i) + Q.b • P.d ⊤

/-- The pairing of `D` with the degree, plus the payment, minus `t` times the length. -/
def score (D : Form v) (t : ℝ) (x : H.L × Form v) : ℝ :=
  D.dot x.2 + Q.pay x.1 - t * len x.1

end Prize

lemma limits_cut (H : P.Hull) {U} (hU : P.Named U) : H.Limits (H.cut U) (P.d U) :=
  subset_closure (s := H.graph) ⟨U, hU, rfl⟩

/-- The prize on the hull obtained from a named charge. -/
def lift (H : P.Hull) (Q : Charge O) (hQ : Q.Named P) : H.Prize where
  toWeights := Q.toWeights
  cut i := H.cut (Q.cut i)
  award i := P.d (Q.cut i)
  limits i := H.limits_cut (hQ i)

end Path.Hull
end OAI.NumberTheory.BSD.RADCOM.Orchard
