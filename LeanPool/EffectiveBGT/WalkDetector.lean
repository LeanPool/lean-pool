/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkSeparation
public import LeanPool.EffectiveBGT.WalkExistence
public import LeanPool.EffectiveBGT.WalkColor

/-! A group-theoretic interface to the entropy argument. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {L u m : ℕ} {S : Finset G}

/-- A conjugate of the commutator built from the two indicated elements. -/
def twist (x y z : G) := z⁻¹ * ((y * x)⁻¹ * (x * y) * z)

/-- The quantitative conclusions used in descending through commutator
subgroups. The near predicate is a rotation bound, quiet means a small
translation. -/
structure Detector (S : Finset G) (L u : ℕ) where
  /-- The predicate controlling the action on directions in the projected subspace. -/
  near : G → ℝ → Prop
  /-- The predicate for translations below the displacement cutoff. -/
  quiet : G → Prop
  paint : ∃ (β : Type) (_ : Fintype β) (f : G → β), Fintype.card β ≤ 2 ^ (u ^ 50) ∧
    ∀ x ∈ S ^ L, ∀ y ∈ S ^ L, f x = f y → near (x⁻¹ * y) (1 / 100)
  mono : ∀ {x a b}, near x a → a ≤ b → near x b
  shrink : ∀ x ∈ S ^ L, ∀ y ∈ S ^ L, ∀ z ∈ S ^ L, ∀ a, 0 ≤ a →
    near x a → near y a → near (twist x y z) (2 * a ^ 2 + ((L : ℝ) ^ 150)⁻¹)
  kill : ∀ x ∈ S ^ L, ∀ y ∈ S ^ L, ∀ z ∈ S ^ L, near x (((L : ℝ) ^ 120)⁻¹) →
    near y (((L : ℝ) ^ 120)⁻¹) → quiet (twist x y z)
  sep : Separates S L quiet


theorem twist_mem (inv : ∀ s ∈ S, s⁻¹ ∈ S) {x y z : G} {n k : ℕ}
    (hx : x ∈ S ^ n) (hy : y ∈ S ^ n) (hz : z ∈ S ^ k) :
    twist x y z ∈ S ^ (2 * k + 4 * n) := by
  rw [show 2 * k + 4 * n = k + (((n + n) + (n + n)) + k) by omega]
  exact mem_power (inv_power inv hz)
    (mem_power (mem_power (inv_power inv (mem_power hy hx)) (mem_power hx hy)) hz)

namespace Slice
variable {O : Orbit P ι (L ^ entropyEndpointExponent) L (((L : ℝ) ^ 5000)⁻¹)}
  (Z : Slice O (u ^ 6) (((L : ℝ) ^ 200)⁻¹))

include Z in
theorem detector (hu : 1048576 ≤ u) (ul : u ≤ L) :
    Nonempty (Detector P.dom L u) := by
  have lp : 0 < L := by omega
  have up : 0 < u := by omega
  have lo : 1048576 ≤ (L : ℝ) := by exact_mod_cast hu.trans ul
  have l4 : 4 ≤ (L : ℝ) := by linarith
  have le : 6 * L ≤ L ^ 32 := (Nat.mul_le_mul_right L (by omega : 6 ≤ L)).trans
    ((sq L).symm.le.trans (Nat.pow_le_pow_right lp (by decide)))
  have cap : L ^ 32 ≤ L ^ entropyEndpointExponent := Nat.pow_le_pow_right lp (by decide)
  have size := le.trans cap
  refine ⟨⟨Z.Near, Z.Quiet,?_, fun h ab => Z.near_mono h ab,?_,?_, Z.separated_path hu ul⟩⟩
  · have horizon : L ≤ L ^ entropyEndpointExponent :=
      Nat.le_self_pow (by decide : entropyEndpointExponent ≠ 0) L
    obtain ⟨β, j, f, t, h⟩ := Z.coloring (by positivity) horizon
    exact ⟨β, j, f, t.trans (palette_cost hu), fun x hx y hy eq =>
      Z.near_mono (h _ hx _ hy eq) (rotation_cost lo)⟩
  · intro x hx y hy z hz a ap ax ay
    have e := Z.near_bracket (by omega) hx hy ax ay ap
    have b := mem_power (inv_power O.inv (mem_power hy hx)) (mem_power hx hy)
    have t := Z.near_conj (by omega) (O.pad b (by omega)) hz
      (O.pad (mem_power b hz) (by omega)) e (by positivity)
    exact Z.near_mono t (by linarith only [bracket_cost lo])
  · intro x hx y hy z hz ax ay
    have b := mem_power (inv_power O.inv (mem_power hy hx)) (mem_power hx hy)
    have e := Z.near_bracket (by omega) hx hy ax ay (by positivity)
    have h := Z.d_bracket cap (O.pad hx (by omega)) (O.pad hy (by omega))
      (O.pad (mem_power hy hx) (by omega)) (O.pad b (by omega)) ax ay (by positivity)
    have t := Z.d_conj cap (O.pad b (by omega)) (O.pad hz (by omega))
      (O.pad (twist_mem O.inv hx hy hz) (by omega)) e (by positivity)
    rw [distortion_cost l4] at h t
    unfold Quiet twist
    linarith only [t, h, final_cost lo]

end Slice

theorem detector_exists (hm : 0 < m) (eL : L = 2 ^ m) (hu : 1048576 ≤ u) (ul : u ≤ L)
    (unit : 1 ∈ S) (inv : ∀ s ∈ S, s⁻¹ ∈ S)
    (inf : Infinite (Subgroup.closure (S : Set G))) (small : S.card ≤ L)
    (vol : (S ^ (L ^ walkVolumeExponent)).card ≤ L ^ u) :
    Nonempty (Detector S L u) := by
  obtain ⟨ι, f, d, O, Z⟩ := uniform_slice hm eL hu ul unit inv inf small vol
  exact Z.some.detector hu ul

end BGT.Walks
