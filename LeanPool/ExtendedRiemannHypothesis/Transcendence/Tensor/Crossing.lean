/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Price.Basic
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Shared.SpectralBooks.Extraction
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Shared.SpectralBooks.Energy

/-! # Shifted decompositions of wire tensors

The integral crossing factors yield a direct and a reversed cut over any field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Crossing

open Filter Topology

variable (K : Type) [Field K]

/-- The two endpoints of each of two wires. -/
abbrev Quad (X Y : Type) := (X × X) × (Y × Y)

/-- Swap the endpoints of the second wire. -/
def rev {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

variable {X Y R R' : Type}

/-- Factorization through a channel with index type `R`. -/
structure Cut (X Y R : Type) where
  /-- Factor on the first pair of endpoints. -/
  left : X → Y → R → K
  /-- Factor on the second pair of endpoints. -/
  right : X → Y → R → K

variable {K}

/-- Contract the two factors along their channel. -/
def Cut.eval [Fintype R] (f : Cut K X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

/-- The product of equality tensors splits into a direct and a reversed cut. -/
def Works [Fintype R] [Fintype R'] (f : Cut K X Y R) (g : Cut K X Y R') :=
  tmul (wire X K) (wire Y K) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

variable (K)
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut K X Y R) (g : Cut K X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

/-- Decompose two wires with shifted asymptotic channel rates. -/
theorem shifted (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t ^ 2 + u ^ 2) < δ) (hr : δ < t ^ 2 + u ^ 2) :
    ∃ x y r r' : ℕ → ℝ,
      Tendsto x atTop (𝓝 t) ∧ Tendsto y atTop (𝓝 u) ∧
      Tendsto r atTop (𝓝 (Real.sqrt (t^2 + u^2 + δ))) ∧
      Tendsto r' atTop (𝓝 (Real.sqrt (t^2 + u^2 - δ))) ∧
      ∀ᶠ n in atTop, CutSizes K (x n) (y n) (r n) (r' n) n := by
  obtain ⟨H,E,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  refine ⟨_,_,_,_, hx,hy,hp,hm, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨B,hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F,hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine ⟨_,_,_,_, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k⟩,
    ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [bits_eq, div_mul_cancel₀ _ (by positivity)]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · funext ⟨⟨i,j⟩,a,b⟩
    by_cases he : a = b <;> by_cases he' : i = j <;>
      simpa [wire, Cut.eval, rev, Factors.entry, he,
        he'] using congrArg (Int.cast : ℤ → K) (hF i j a b).symm

/-- A wire with positive bit rate at positive scale has a nonempty index type. -/
theorem nonempty_of_bits_eq {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x)
    (he : bits X = x * n) : Nonempty X := by
  by_contra! he'
  rw [bits_subsingleton] at he
  exact (mul_pos hx (by exact_mod_cast hn)).ne he

variable {K}

/-- Restrict the first wire of a cut along a map on its indices. -/
def Cut.sub {X' : Type} (f : Cut K X Y R) (i : X' → X) : Cut K X' Y R :=
  ⟨f.left ∘ i, f.right ∘ i⟩

/-- Restrict both cuts along an injective map on the first wire. -/
theorem Works.sub {X' : Type} [Fintype R] [Fintype R'] {f : Cut K X Y R} {g : Cut K X Y R'}
    (h : Works f g) {i : X' → X} (hi : Function.Injective i) :
    Works (f.sub i) (g.sub i) := by
  funext ⟨⟨a,b⟩,q⟩
  classical
  have he : wire X' K (a,b) = wire X K (i a, i b) := if_congr hi.eq_iff.symm rfl rfl
  rw [tmul_apply, he]
  exact congrFun h ((i a, i b), q)

end OAI.NumberTheory.Transcendence.Tensor.Crossing
