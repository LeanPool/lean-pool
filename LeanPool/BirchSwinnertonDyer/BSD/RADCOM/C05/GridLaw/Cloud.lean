/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Law.Deck
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Gauss.Defs

/-! # Clouds of ultrafilter points -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05
open Filter MeasureTheory Gauss Topology

/-- A scalar observation on a sequence of decks. -/
abbrev View (D : ℕ → Deck) := (i : ℕ) → (D i).α → ℝ

/-- A point in the cloud is equipped with an ultrafilter on draws.
All laws are stated for `Good` observations, forming a solid subspace
containing every L¹-infinitesimal. In particular these infinitesimals
converge to zero at **every** point. -/
structure Cloud (l : Ultrafilter ℕ) (D : ℕ → Deck) where
  /-- The sample space of the cloud. -/
  Ω : Type
  [meas : MeasurableSpace Ω]
  /-- The probability measure on the sample space. -/
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- Choose draw number k, from stage `index k`. -/
  index : ℕ → ℕ
  /-- The draw chosen from the deck at stage `index k`. -/
  draw : (k : ℕ) → (D (index k)).α
  /-- The ultrafilter on draw numbers attached to each point of `Ω`. -/
  u : Ω → Ultrafilter ℕ
  index_tendsto (x) : Tendsto index (u x) (l : Filter ℕ)
  /-- The predicate selecting the good observables on the decks. -/
  Good : View D → Prop
  /-- The limit of an observable as a function on the sample space. -/
  lim : View D → Ω → ℝ
  good_const (c : ℝ) : Good (fun _ _ ↦ c)
  good_add {f g} : Good f → Good g → Good (fun i a ↦ f i a + g i a)
  good_mono {f g} :
    Good g → (∀ᶠ i in (l : Filter ℕ), ∀ a, |f i a| ≤ |g i a|) → Good f

  tends {f} : Good f → ∀ x,
    Tendsto (fun k ↦ f (index k) (draw k)) (u x) (𝓝 (lim f x))
  measurable {f} : Good f → Measurable (lim f)
  integrable {f} : Good f → Integrable (lim f) μ
  tends_avg {f} : Good f →
    Tendsto (fun i ↦ (D i).avg (f i)) l (𝓝 (avg μ (lim f)))
  infinitesimal (f : View D) :
    Tendsto (fun i ↦ (D i).avg (fun a ↦ |f i a|)) l (𝓝 0) →
    Good f ∧ ∀ x, lim f x = 0

attribute [instance] Cloud.meas Cloud.prob

end OAI.NumberTheory.BSD.RADCOM.C05
