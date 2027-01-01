/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Sharp.Batch

/-! # Truth of SKU data on desks -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits
open DeskTheory Spectrum
open scoped NumberField

/-- One law of a SKU: the specified linear form has a power tag. -/
structure Stripe (K A : Type) [Field K] where
  /-- The additive homomorphism from integer vectors on `A` to the ring of integers of `K`. -/
  form : (A → ℤ) →+ 𝓞 K
  /-- The ring endomorphism of `K` attached to this stripe. -/
  emb : K →+* K
  /-- The band attached to this stripe. -/
  band : Band
  /-- The natural number parameter `m` of this stripe. -/
  m : ℕ

/-- Width (raw log absolute bound) and arbitrary set of spectral law commitments. -/
structure SKU (K A : Type) [Field K] where
  /-- The real width assigned to each index in `A`, a raw logarithmic absolute bound. -/
  width : A → ℝ
  /-- The set of stripes, that is, the spectral law commitments of the SKU. -/
  stripes : Set (Stripe K A)

namespace SKU

variable {K A α : Type} [Field K]

/-- Which frequencies are tagged after a logarithmic trim from below. -/
def In (c : Stripe K A) (trim : ℝ) (j : Band) : Prop :=
  c.band.a * Real.exp trim < j.a ∧ j.b < c.band.b

/-- Letter array within given range (extra log side length w). -/
def Short (T : SKU K A) (w : ℝ) (x : A → ℤ) : Prop :=
  ∀ a, |(x a : ℝ)| ≤ Real.exp (T.width a + w)

variable [NumberField K] {S : Scene} {P : Setup K S}

/-- World tag. -/
def TrueAt (T : SKU K A) (trim : ℝ) (v : FinPlace K)
    (w : World S v.1 α) (x : α → A → ℤ) : Prop :=
  ∀ c ∈ T.stripes, ∀ (G : Frame S) (j : Band), In c trim j →
    w.Tag G (G.slab j) (v.2.comp c.emb) c.m (c.form ∘ x)

/-- The predicate that `T.TrueAt trim v (d.world v) x` holds for every `v`. -/
def TrueOn (T : SKU K A) (trim : ℝ) (d : Desk P α) (x : α → A → ℤ) : Prop :=
  ∀ v, T.TrueAt trim v (d.world v) x

/-- A single SKU signal on a desk. -/
def Fit (T : SKU K A) (w trim : ℝ) (d : Desk P α) (x : α → A → ℤ) : Prop :=
  (∀ y, T.Short w (x y)) ∧ T.TrueOn trim d x

/-- Global SKU capability: some sharded desk, height and entropy
bounds in raw units **per shard**. -/
def Supply (T : SKU K A) (P : Setup K S) (h e : ℝ) : Prop :=
  ∃ (I α : Type) (_ : Fintype I) (_ : Nonempty I) (d : Desk P α) (x : α → I → A → ℤ),
    d.ht ≤ h * Nat.card I ∧
    e * Nat.card I ≤ d.e ∧
    Function.Injective x ∧
    ∀ i, T.Fit 0 0 d (fun y => x y i)

lemma trueOn_zero (T : SKU K A) (d : Desk P α) (x : α → A → ℤ) :
    T.TrueOn 0 d x ↔
      ∀ c ∈ T.stripes, Sharp.PowerTag c.emb c.band c.m d (c.form ∘ x) := by
  simp only [TrueOn, TrueAt, In, Real.exp_zero, mul_one, Sharp.PowerTag, Band.Inside]
  exact ⟨fun h c hc v => h v c hc, fun h v c hc => h c hc v⟩

end SKU
end OAI.NumberTheory.EllipticRank.ANG
