/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Axes
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Branch
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Shell

/-! # Box copy bill -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory NumberField
open scoped RealInnerProductSpace

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
variable (p : Nat.Primes) (K : Type) [Field K] [NumberField K]

/-- Record-only weight. -/
def gamma (M q : ℕ) :=
  Module.finrank ℚ K * Real.log M / Real.log p.val - q

/-- The integral over `Ω` of the weighted positive gaps between `⟪v,u⟫` and the heights `g` and `max
g b`. -/
def bill (M q : ℕ) (Ω : Set E) (v : E) (g b : E → ℝ) :=
  ∫ u in Ω, gamma p K M q * (⟪v,u⟫ - (g u)⁺)⁺ +
    q * (⟪v,u⟫ - (max (g u) (b u))⁺)⁺ ∂Λ _

lemma gamma_nonneg {M q : ℕ} (pos : 0 < M) (dvd : p.val ^ q ∣ M) :
    0 ≤ gamma p K M q := by
  have one : (1:ℝ) ≤ Module.finrank ℚ K :=
    by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  have hm := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast pos)
  rw [gamma, sub_nonneg, le_div_iff₀ (W.log_pos _), ← Real.log_pow]
  apply le_trans _ (le_mul_of_one_le_left hm one)
  apply Real.log_le_log
  · exact pow_pos (by exact_mod_cast p.property.pos) _
  · exact_mod_cast Nat.le_of_dvd pos dvd

end

/-- Interface for the box-copy price inequality over sufficiently many independent copies. -/
class BoxCopyAPI : Prop where
  boxCopy {S : Scene} (F : Frame S) {p : Nat.Primes}
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (σ : K →+* Cp p) {M q : ℕ} (dvd : p.val ^ q ∣ M)
      {Ω} (sh : Shell p Ω) (x y : F.M) {g b} (ig : Licit g) (ib : Licit b)
      {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ {α : Type} [Finite α] [Nonempty α]
        (f : α → 𝓞 K) (_fit : Fits M f),
      stamp S p (F.site y) f ≤ axes F p x f k g + branch F σ x f q b +
        cash (bill p K M q Ω (y-x) g b + ε)

export BoxCopyAPI (boxCopy)

end OAI.NumberTheory.BSD.RADCOM.Dusk
