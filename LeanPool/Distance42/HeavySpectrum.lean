/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.Distance42.HeavyUpper
public import LeanPool.Distance42.HeavyLower
public import LeanPool.Distance42.Heavy35
public import LeanPool.Distance42.HeavyWitness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finiteness

/-! Joint spectrum for length 42 with positive frequency at weight 28. -/
@[expose] public section
open Finset FlatMoments
noncomputable section
namespace HeavySpectrum

open scoped Classical in
private theorem necessary (k t h : ℕ) (ht : 0 < t) (hh : 32 ≤ h)
    (occ : Occurs k t h) : Allowed k t h := by
  obtain ⟨i, hw, ⟨u, hu⟩, he⟩ := occ
  have hp : 0 < count i 28 := he.symm ▸ ht
  have hu' : 32 ≤ weight i u := hu.symm ▸ hh
  have rank : Module.finrank (ZMod 2) (Fin k → ZMod 2) = k := by
    simp only [Module.finrank_pi, Fintype.card_fin]
  have cap := HeavyUpper.weight_cap i hw hp u
  have tmax := FlatGap.high_weight_four i hw u hu'
  have lo := Residual42.heavy_lower i hw u hu'
  have hi := HeavyUpper.positive_finrank i hw u hu' hp
  have twice : 2 ≤ t → h = 32 := by
    intro g
    have many : 1 < (univ.filter (fun x => weight i x = 28)).card := by
      change 1 < count i 28
      omega
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp many
    exact hu.symm.trans (FlatGap.HighSupport.pair i hw u hu' a b
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 ne).1
  have mid : 33 ≤ h → h ≤ 35 → k ≤ 5 := by
    intro a b
    rw [← rank]
    exact HeavyUpper.middle_finrank i hw u (by omega) (by omega)
  have edge : h = 35 → k ≤ 4 := by
    intro g
    obtain ⟨y, hy⟩ := card_pos.mp hp
    rw [← rank]
    exact Heavy35.finrank_le_four i hw u (hu.trans g) y (mem_filter.mp hy).2
  unfold Allowed
  omega

open scoped Classical in
/-- Exact joint spectrum. The frequency must be positive and the specified
weight must be at least 32. Zero and repeated coordinate forms are allowed. -/
theorem spectrum (k t h : ℕ) (ht : 0 < t) (hh : 32 ≤ h) :
    (∃ i : Fin 42 → ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, weight i u = h) ∧ count i 28 = t) ↔
    (h = 32 ∧ 1 ≤ t ∧ t ≤ 4 ∧ t + 1 ≤ k ∧ k ≤ 6) ∨
    ((h = 33 ∨ h = 34) ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 5) ∨
    (h = 35 ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 4) ∨
    (h = 36 ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 6) :=
  ⟨necessary k t h ht hh, realizable⟩

open scoped Classical in
/-- Projection onto dimension and positive frequency. -/
theorem projected (k t : ℕ) (ht : 0 < t) :
    (∃ i : Fin 42 → ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ weight i x) ∧ (∃ u, 32 ≤ weight i u) ∧ count i 28 = t) ↔
    t ≤ 4 ∧ t + 1 ≤ k ∧ k ≤ 6 := by
  constructor
  · rintro ⟨i, hw, ⟨u, hu⟩, he⟩
    have r := (spectrum k t (weight i u) ht hu).mp ⟨i, hw, ⟨u, rfl⟩, he⟩
    omega
  · rintro ⟨a,b,c⟩
    obtain ⟨i, hw, ⟨u, hu⟩, he⟩ :=
      (spectrum k t 32 ht le_rfl).mpr (.inl ⟨rfl, ht, a, b, c⟩)
    exact ⟨i, hw, ⟨u, hu.ge⟩, he⟩

open scoped Classical in
theorem unique {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (ht : 0 < count i 28) (u v : V) (hu : 32 ≤ weight i u) (hv : 32 ≤ weight i v) :
    u = v := HeavyUpper.unique_high i hw ht u v hu hv

end HeavySpectrum
end
