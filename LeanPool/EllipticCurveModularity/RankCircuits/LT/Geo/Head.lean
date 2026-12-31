/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Geo.FiberRow
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Geo.Gallery
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Product

/-! # Local components and maps at a finite set of rows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo

open MeasureTheory Filter Topology Set
open scoped CompactlySupported

open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

variable {K : Type} [Field K] [NumberField K]

variable {t : Flight F E}

/-- The product of the local groups `GL2 (B K r)` over the rows `r` in `S`. -/
abbrev Hall (K : Type) [Field K] [NumberField K] (S : Finset Row) :=
  ∀ r : S, GL2 (B K r)

/-- The product over `r ∈ S` of pairs in `B K r`, the parameter space for local trace and
determinant data. -/
abbrev Param (K : Type) [Field K] [NumberField K] (S : Finset Row) :=
  ∀ r : S, B K r × B K r

/-- The homomorphism sending an adelic `GL2` matrix to its local components at the rows in `S`. -/
def head (K : Type) [Field K] [NumberField K] (S : Finset Row) : GL2 (Ade K) →* Hall K S :=
  MonoidHom.pi (fun r => Ade.getG r)

/-- The product over `r ∈ S` of the local tori `(q.loc r).torus` of a token `q`. -/
abbrev Deck (q : Token t) (S : Finset Row) :=
  ∀ r : S, (q.loc r).torus

/-- The componentwise product of the maps `q.radial r`, from the local tori at `S` to the parameter
space. -/
def radial (q : Token t) (S : Finset Row) : Deck q S → Param E S :=
  Pi.map (fun r => q.radial r)

namespace Side

variable (s : Side t K) (S : Finset Row)

/-- The componentwise product of the maps `s.castB r`, from local `GL2` points to the parameter
space. -/
def castH : Hall K S → Param E S := Pi.map (fun r => s.castB r)

/-- The componentwise `whirl` action on the local groups at `S` by the diagonal image of `δ`,
twisted by `s.σ`. -/
def orbitH (δ : GL2 K) : Hall K S → Hall K S :=
  Pi.map (fun r => whirl (B.map r s.σ) (B.diagG r δ))

/-- The product of the local torus inclusions into `GL2` along `s.i`, over the rows in `S`. -/
def inc (q : Token t) : Deck q S →* Hall K S :=
  MonoidHom.piMap (fun r => (q.loc r).inc (B.map _ s.i))

theorem ribbon {q δ} (h : s.Solves q δ) :
    ∀ᶠ A in atTop, ∀ (μ : Measure (Hall K A)) [μ.IsHaarMeasure],
      Ribbon μ (s.castH A) (s.orbitH A δ) (s.inc A q) (radial q A) 1 := by
  obtain ⟨D,hd,r⟩ := s.fiber_row h
  filter_upwards [Ade.rational_pf hd] with A hA μ _
  have e : ∏ a : A, ‖(D : Ground a)‖ = 1 :=
    (Finset.prod_attach A _).trans hA
  rw [← e]
  exact Ribbon.pi μ (fun a : A => r a)

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
