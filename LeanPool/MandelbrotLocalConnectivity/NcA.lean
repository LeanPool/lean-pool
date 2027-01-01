/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcN

/-! # Words of curves without homotopies: definitions

`notes-review/AL-blueprint-B.md`, 0 and 1. `Rdr G s W`: **a reader** `W` of the map `G` on `s`;
`Wd`: the word of a curve; `Cl`: classes; `Vrt`: vertical arcs; `NC v σ`: some curve of the class
`σ` avoids `v`; `Okay`: aligned classes.
`readerU`: two readers differ by a constant. -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim

noncomputable section
section
variable {p q : ℕ} [NeZero p] [NeZero q] (c : ℂ) (r : ℝ → ℝ → ℂ) (K : Pt p q → Set ℂ)
  (a : ZMod p → ℂ) (θ : Pt p q → ℝ) (Z : Set ℂ)

/-- all angles in play -/
def Th : Set ℝ := {x | (∃ j, Ld r x (a j)) ∨ ∃ z ∈ Z, Ld r x z}
/-- all rays in play -/
def Rays : Set ℂ := {w | ∃ x ∈ Th r a Z, ∃ t, 0 < t ∧ w = r x t}

/-- The free group on the points of the cycle. -/
abbrev FL (p q : ℕ) := FreeGroup (Pt p q)
/-- Membership in the ray at the labeled point. -/
def On (l : Pt p q) (z : ℂ) : Prop := ∃ t, 0 < t ∧ z = r (θ l) t
/-- Membership in the open ray sector starting at the labeled angle. -/
def Pl (l : Pt p q) (z : ℂ) : Prop := ∃ x t, 0 < t ∧ x ∈ Ioo (θ l) (θ l + 1 / 2) ∧ z = r x t

open Classical in
/--
**A reader** of the map `G` on `s`: constant off the rays, and changed by the letter `l` on the
right where `G` passes to the positive side of the ray `l`
-/
def Rdr {X : Type*} [TopologicalSpace X] (G : X → ℂ) (s : Set X) (W : X → FL p q) : Prop :=
  ∀ x ∈ s,
    ∃ g,
      ∀ᶠ y in 𝓝[s] x,
        (∀ l, On r θ l (G x) → W y = if Pl r θ l (G y) then g * FreeGroup.of l else g) ∧
          ((∀ l, ¬On r θ l (G x)) → W y = g)

/-- the curve `γ` has the word `w` -/
def Wd (γ : ℝ → ℂ) (w : FL p q) : Prop := ∃ W, Rdr r θ γ (Icc 0 1) W ∧ W 0 = 1 ∧ W 1 = w

/-- a curve from the petal `k` to the petal `k'`, not through cusps, off the petals inside -/
structure Crv (k k' : Pt p q) (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  start : γ 0 ∈ K k
  stop : γ 1 ∈ K k'
  cusp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, γ t ≠ a j
  off : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, γ t ∉ K i

/-- **a class**: two petals and a word -/
structure Cl (p q : ℕ) where
  /-- The index at the initial endpoint of the class. -/
  k : Pt p q
  /-- The free-group word of the class. -/
  w : FL p q
  /-- The index at the terminal endpoint of the class. -/
  k' : Pt p q
/-- The condition that a curve has the endpoints and word of the specified class. -/
def InC (γ : ℝ → ℂ) (σ : Cl p q) : Prop := Crv K a σ.k σ.k' γ ∧ Wd r θ γ σ.w
/-- The class with equal endpoint indices and the identity word. -/
def Cl.Triv (σ : Cl p q) : Prop := σ.k = σ.k' ∧ σ.w = 1

/--
a vertical arc: from the petal `k`, not at the cusp, off the petals, and from some time on it is
the ray `x`, not one of the rays in play
-/
structure Vrt (k : Pt p q) (x : ℝ) (v : ℝ → ℂ) : Prop where
  ang : x ∉ Th r a Z
  cont : ContinuousOn v (Ici 0)
  start : v 0 ∈ K k
  cusp : ∀ j, v 0 ≠ a j
  off : ∀ t, 0 < t → ∀ i, v t ∉ K i
  far : ∃ T > 0, ∀ t ≥ T, v t = r x t
/-- `v` does not cross the class `σ`: SOME curve of the class avoids the GIVEN curve `v` -/
def NC (v : ℝ → ℂ) (σ : Cl p q) : Prop :=
  ∃ γ, InC r K a θ γ σ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, 0 ≤ s → γ t ≠ v s
/-- number of points on the rays -/
def cr (v : ℝ → ℂ) : ℕ∞ := {t | 0 < t ∧ v t ∈ Rays r a Z}.encard

/-- one ray for each flower; the other letters are deleted -/
def proj (s : ZMod p → Pt p q) : FL p q →* FreeGroup (ZMod p) :=
  FreeGroup.lift fun l => if s (fl l) = l then FreeGroup.of (fl l) else 1
/--
**aligned**, in words: whatever ray is chosen at each flower, the curve crosses only rays of its
own two flowers, at the ends
-/
def Okay (σ : Cl p q) : Prop :=
  ∀ s : ZMod p → Pt p q,
    (∀ j, fl (s j) = j) →
      ∃ m n : ℤ, proj s σ.w = FreeGroup.of (fl σ.k) ^ m * FreeGroup.of (fl σ.k') ^ n
end

/-- **Two readers differ by a constant on the left.** -/
theorem readerU {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {θ : Pt p q → ℝ} {X : Type*}
    [TopologicalSpace X] {G : X → ℂ} {s : Set X} {W W' : X → FL p q} (hs : IsPreconnected s)
    (h : Rdr r θ G s W) (h' : Rdr r θ G s W') : ∃ h, ∀ x ∈ s, W' x = h * W x :=
  by
  have key : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, W' x * (W x)⁻¹ = W' y * (W y)⁻¹ := fun x hx =>
    by
    obtain ⟨g, hg⟩ := h x hx
    obtain ⟨g', hg'⟩ := h' x hx
    have e : ∀ᶠ y in 𝓝[s] x, W' y * (W y)⁻¹ = g' * g⁻¹ :=
      by
      filter_upwards [hg, hg'] with y h1 h2
      by_cases ho : ∃ l, On r θ l (G x)
      · obtain ⟨l, hl⟩ := ho
        rw [h1.1 l hl, h2.1 l hl]; split_ifs <;> group
      · push Not at ho; rw [h1.2 ho, h2.2 ho]
    filter_upwards [e] with y hy
    rw [hy, e.self_of_nhdsWithin hx]
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, h0⟩
  · exact ⟨1, by simp⟩
  refine ⟨W' x₀ * (W x₀)⁻¹, fun x hx => ?_⟩
  have :=
    hs.induction₂ (fun x y => W' x * (W x)⁻¹ = W' y * (W y)⁻¹) key
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) h0 hx
  rw [this]; group
end
end MLC.Nc
