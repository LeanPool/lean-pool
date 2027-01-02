/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.TPM.Polar

/-!
# Capacity task

Tile is great for manufacturing a high-price sparse-control tensor.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Tile

variable {I K C D S : Type} [Field K] [Fintype I]

/-- The layout with a `C` atom at `o` and a shared `D`-valued family placed by `f`. -/
abbrev loom (o : S) (f : I → S) (C D : Type) : Layout S (C × (I → D)) :=
  (Layout.atom o C).prod (.shared f D)

/-- The tensor `∏ i, v i x.1 (x.2 i)`. -/
def fabric (v : I → C → D → K) : C × (I → D) → K :=
  fun x => ∏ i, v i x.1 (x.2 i)

/-- A price ceiling for a bits of control, b bits of payload per leaf. -/
def Cap (p : Ice S K) (o : S) (f : I → S) (a b : ℕ) (c : ℝ) : Prop :=
  ∀ (C D : Type) [Fintype C] [Fintype D] [Nonempty C] [Nonempty D],
    Nat.card C = 2 ^ a → Nat.card D = 2 ^ b →
    ∀ v : I → C → D → K, p.real (loom o f C D) (fabric v) ≤ c

/-- The capacity statement: capacity bounds with constant `c` for large `l` force `m * |Sign m| *
log 2 ≤ c`. -/
def Capacity : Prop :=
  ∀ (K S : Type) [Field K] [CharZero K] (m : ℕ), 0 < m →
    ∀ (p : Ice S K) (f : Box m → S), (∀ x y, p.dist (f x) (f y) = dist x y) →
    ∀ (c : ℝ) L, (∀ l : ℕ, L ≤ l → Cap p (f 0) (f ∘ dir) (l * Nat.card (Sign m)) (l*m) (l*c)) →
      m * (Nat.card (Sign m) : ℝ) * Real.log 2 ≤ c

omit [Fintype I] in
lemma loom_map {T : Type} (o : S) (f : I → S) (C D : Type) (g : S → T) :
    (loom o f C D).map g = loom (g o) (g ∘ f) C D := by simp [loom,Layout.shared]

lemma cap_pull {T : Type} (p : Ice T K) (g : S → T)
    (o : S) (f : I → S) (a b : ℕ) (c : ℝ) :
    Cap (p.pull g) o f a b c ↔ Cap p (g o) (g ∘ f) a b c := by
  simp only [Cap, OAI.NumberTheory.RankCircuits.QPrice.pull_real, loom_map]

end OAI.NumberTheory.BSD.RADCOM.TPM.Tile
