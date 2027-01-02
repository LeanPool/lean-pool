/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Choice

/-! # The finite affine chart and arbitrarily small isolating discs -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Filter Topology

/-- Common real zeros of `f` and `g` in the affine chart `Z = 1`. -/
abbrev AffineZero (f g : Form) := {p : Point // onChart f p = 0 ∧ onChart g p = 0}

variable {n : ℕ} {f g : Form}

theorem finite_affine (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    [Finite (SphereZero f g)] : Finite (AffineZero f g) := by
  let e (p : AffineZero f g) : SphereZero f g := ⟨liftPoint p.val true, by
    rw [lift_value hf, lift_value hg, p.property.1, p.property.2, mul_zero]
    exact ⟨rfl, rfl⟩⟩
  apply Finite.of_injective e
  intro p q hpq
  have he := congrArg (fun z : SphereZero f g => pointOf z.val) hpq
  exact Subtype.ext (by simpa only [e, pointOf_lift] using he)

/-- The squared Euclidean distance between two affine points. -/
def distanceSq (p q : Point) : ℝ := (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

theorem distanceSq_pos {p q : Point} (h : p ≠ q) : 0 < distanceSq p q := by
  by_contra! hh
  unfold distanceSq at hh
  exact h (Prod.ext (by nlinarith [sq_nonneg (q.2 - p.2)])
    (by nlinarith [sq_nonneg (q.1 - p.1)]))

/-- The factor 4 also separates the closed discs from one another. -/
def Isolating (f g : Form) (r : ℝ) : Prop :=
  0 < r ∧ ∀ i j : AffineZero f g, i ≠ j → 4 * r ^ 2 < distanceSq i.val j.val

theorem eventually_isolating [Finite (AffineZero f g)] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Isolating f g r := by
  apply Filter.Eventually.and (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  have hpos := distanceSq_pos (mt Subtype.ext hij)
  have he : Tendsto (fun r : ℝ => 4 * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => 4 * r ^ 2) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  exact (he.eventually (eventually_lt_nhds hpos)).mono fun _ h _ => h

/-- The chart indexed by the affine zeros, with common isolating radius `r` and rows from `A` and
`B`. -/
def chart (A : Row n f) (B : Row n g) {r : ℝ} (hr : Isolating f g r) :
    Chart (AffineZero f g) n f g where
  center := Subtype.val
  distinct := Subtype.val_injective
  roots q := ⟨fun h => ⟨⟨q, h⟩, rfl⟩, fun ⟨i, h⟩ => h.symm ▸ i.property⟩
  radius _ := r
  positive _ := hr.1
  separated i j h := lt_of_le_of_lt (by nlinarith [sq_nonneg r]) (hr.2 i j h)
  rows p := A.matrix B p.property.1 p.property.2

theorem chart_exists (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    [Finite (SphereZero f g)] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ D : Chart (AffineZero f g) n f g,
      D.center = Subtype.val ∧ D.radius = (fun _ => r) ∧
      ∀ p, (D.rows p).det = (row hf).det (row hg) p.val := by
  let : Finite (AffineZero f g) := finite_affine hf hg
  exact eventually_isolating.mono fun _ hr =>
    ⟨chart (row hf) (row hg) hr, rfl, rfl, fun _ => rfl⟩

end ForgetDB.Harmonics.Signed
