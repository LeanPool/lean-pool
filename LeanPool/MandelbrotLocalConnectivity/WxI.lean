/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WxG

/-!
# The order of three marks

For the Wave Lemma (C2): if the mark `x` of a ray `θ` lies strictly between the marks `u < v < u +
1` of the rays `θ₂` and `θ₁`, `θ₁ < θ₂ < θ₁ + 1`, then
`θ` is in `[θ₁, θ₂]` up to an integer.

* `order_of`: this follows from any relation `L` between angles and marks that contains a shift of
  each mark, is invariant under the deck group, is decreasing,
  and gives one mark to each angle (`Wr5.marks` gives such a relation in the setting `Wy.Dsk`).
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.Wv

/-- **the order of three marks**, from a decreasing relation of angles and marks -/
theorem order_of {c : ℂ} {r Q : ℂ → ℂ} {h : ℝ} (L : ℝ → ℝ → Prop)
    (L1 : ∀ θ x, Rm c r Q h θ x → ∃ k : ℤ, L (θ + k) x)
    (L2 : ∀ θ x, ∀ k : ℤ, L θ x → L (θ + k) (x - k))
    (L3 : ∀ θ θ' x x', L θ x → L θ' x' → θ < θ' → x' ≤ x) {θ₁ θ₂ θ u v x : ℝ} (h1 : θ₁ < θ₂)
    (h2 : θ₂ < θ₁ + 1) (hu : Rm c r Q h θ₂ u) (hv : Rm c r Q h θ₁ v) (_huv : u < v)
    (hvu : v < u + 1) (hx : Rm c r Q h θ x) (hxu : u < x) (hxv : x < v) :
    ∃ k : ℤ, θ + k ∈ Icc θ₁ θ₂ :=
  by
  have norm : ∀ φ y, Rm c r Q h φ y → ∃ a : ℤ, L φ (y + a) := fun φ y H =>
    by
    obtain ⟨a, ha⟩ := L1 φ y H
    have := L2 _ _ (-a) ha
    exact ⟨a, by simpa using this⟩
  obtain ⟨a, ha⟩ := norm _ _ hu
  obtain ⟨b, hb⟩ := norm _ _ hv
  obtain ⟨e, he⟩ := norm _ _ hx
  have k1 := L3 _ _ _ _ hb ha h1
  have k2 := L3 _ _ _ _ ha (by simpa using L2 _ _ 1 hb) h2
  have hab : a = b := by
    have i1 : ((a : ℝ) - b) < 1 := by linarith
    have i2 : ((b : ℝ) - a) < 1 := by linarith
    have j1 : a - b < 1 := by exact_mod_cast i1
    have j2 : b - a < 1 := by exact_mod_cast i2
    omega
  subst hab
  by_contra hno
  push Not at hno
  set k := ⌈θ₁ - θ⌉ with hk
  have m1 : θ₁ ≤ θ + k := by have := Int.le_ceil (θ₁ - θ); linarith
  have m2 : θ + k < θ₁ + 1 := by have := Int.ceil_lt_add_one (θ₁ - θ); linarith
  have m3 : θ₂ < θ + k := by by_contra! hc; exact hno k ⟨m1, hc⟩
  have hk' := L2 _ _ k he
  have k3 := L3 _ _ _ _ ha hk' m3
  have k4 := L3 _ _ _ _ hk' (by simpa using L2 _ _ 1 hb) m2
  have n1 : ((e - k - a : ℤ) : ℝ) < 0 := by push_cast at k3 ⊢; linarith
  have n2 : (-1 : ℝ) < ((e - k - a : ℤ) : ℝ) := by push_cast at k4 ⊢; linarith
  have n3 : e - k - a < 0 := by exact_mod_cast n1
  have n4 : -1 < e - k - a := by exact_mod_cast n2
  omega

end MLC.Wv
