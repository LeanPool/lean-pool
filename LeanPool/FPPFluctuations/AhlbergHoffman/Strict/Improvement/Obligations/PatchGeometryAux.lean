/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessGePotentialAuxBasic
import Mathlib.Tactic

/-!
# Helper lemmas for `patch_geometry`

Source: Part V, Sections 3.2 and 3.3 (Proposition 3.4).

* `norm_frame_le`: `‖g.frame x‖ ≤ K_lat (|x₀| + |x₁|)` for the lattice constant `K_lat` of `g`.
* `exists_patch_count`: an integer `m ≥ 1` with `1000 K_lat (K₀ + 1) (|A|₁ + |B|₁) ≤ m s`.
* `tracking_bound`: if `z` is a lattice point with `z = (n/m) d` then every lattice point `v` with
  `|v|₁ ≤ K₀ |z|₁` lies, after scaling by `1/n`, within `s/1000` in the frame norm of every `θ z`,
  `θ ∈ [0, 1]`, once `m` is as in `exists_patch_count`.
* `main`: the statement of `patch_geometry`; the denominator of `exists_den` is multiplied by `m`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.PatchGeometryAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### The frame norm of a plane vector -/

theorem latticeConstant_nonneg (g : RoadGeometry f) : 0 ≤ latticeConstant g :=
  le_max_of_le_left (norm_nonneg _)

/-- The frame norm is bounded by the lattice constant times the `ℓ¹` norm of the coordinates. -/
theorem norm_frame_le (g : RoadGeometry f) (x : Plane) :
    ‖g.frame x‖ ≤ latticeConstant g * (|x 0| + |x 1|) := by
  have hx : x = (x 0) • toPlane (1, 0) + (x 1) • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  have h1 : ‖g.frame (toPlane (1, 0))‖ ≤ latticeConstant g := le_max_left _ _
  have h2 : ‖g.frame (toPlane (0, 1))‖ ≤ latticeConstant g := le_max_right _ _
  have h3 : g.frame x = x 0 • g.frame (toPlane (1, 0)) + x 1 • g.frame (toPlane (0, 1)) := by
    rw [← map_smul, ← map_smul, ← map_add, ← hx]
  calc ‖g.frame x‖
      = ‖x 0 • g.frame (toPlane (1, 0)) + x 1 • g.frame (toPlane (0, 1))‖ := by rw [h3]
    _ ≤ ‖x 0 • g.frame (toPlane (1, 0))‖ + ‖x 1 • g.frame (toPlane (0, 1))‖ := norm_add_le _ _
    _ = |x 0| * ‖g.frame (toPlane (1, 0))‖ + |x 1| * ‖g.frame (toPlane (0, 1))‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |x 0| * latticeConstant g + |x 1| * latticeConstant g := by
        gcongr
    _ = latticeConstant g * (|x 0| + |x 1|) := by ring

/-! ### The directions `A` and `B` are nonzero -/

theorem directionA_ne_zero (g : RoadGeometry f) : directionA g ≠ 0 := by
  intro h
  have h1 : g.frame (directionA g) 0 = 1 := by
    simp [directionA, frameV, frameW]
  rw [h] at h1
  simp at h1

theorem directionB_ne_zero (g : RoadGeometry f) : directionB g ≠ 0 := by
  intro h
  have h1 : g.frame (directionB g) 1 = 1 := by
    simp [directionB, frameV, frameW]
  rw [h] at h1
  simp at h1

/-! ### Lattice points -/

theorem exists_lattice_of_den (d : Plane) (c : ℝ) (h : ∀ k : Fin 2, ∃ a : ℤ, c * d k = a) :
    ∃ z : ℤ × ℤ, toPlane z = c • d := by
  obtain ⟨a0, h0⟩ := h 0
  obtain ⟨a1, h1⟩ := h 1
  refine ⟨(a0, a1), ?_⟩
  ext i
  fin_cases i
  · simpa [toPlane] using h0.symm
  · simpa [toPlane] using h1.symm

theorem ne_zero_of_toPlane_eq {z : ℤ × ℤ} {c : ℝ} {d : Plane} (hc : c ≠ 0) (hd : d ≠ 0)
    (hz : toPlane z = c • d) : z ≠ 0 := by
  rintro rfl
  have h0 : toPlane ((0 : ℤ × ℤ)) = 0 := by
    ext i
    fin_cases i <;> simp [toPlane]
  rw [h0] at hz
  rcases smul_eq_zero.mp hz.symm with h | h
  · exact hc h
  · exact hd h

/-! ### The number of patches -/

/-- A number `m ≥ 1` of patches per period making the patch displacement small. -/
theorem exists_patch_count (g : RoadGeometry f) (K₀ : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ 1000 * latticeConstant g * ((K₀ : ℝ) + 1) *
      (|directionA g 0| + |directionA g 1| + (|directionB g 0| + |directionB g 1|)) ≤
        (m : ℝ) * (g.s : ℝ) := by
  have hs : (0 : ℝ) < (g.s : ℝ) := by exact_mod_cast g.s_pos
  set X : ℝ := 1000 * latticeConstant g * ((K₀ : ℝ) + 1) *
      (|directionA g 0| + |directionA g 1| + (|directionB g 0| + |directionB g 1|)) with hX
  refine ⟨⌈X / (g.s : ℝ)⌉₊ + 1, Nat.le_add_left _ _, ?_⟩
  have h1 : X / (g.s : ℝ) ≤ ((⌈X / (g.s : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (X / (g.s : ℝ))]
  rw [div_le_iff₀ hs] at h1
  exact h1

/-! ### The tracking bound -/

/-- Every lattice point `v` with `|v|₁ ≤ K₀ |z|₁` is within `s / 1000` of every nominal point of the
patch.
-/
theorem tracking_bound (g : RoadGeometry f) (K₀ : ℕ) (d : Plane) (n : ℕ+) (m : ℕ) (hm : 1 ≤ m)
    (hbig : 1000 * latticeConstant g * ((K₀ : ℝ) + 1) * (|d 0| + |d 1|) ≤ (m : ℝ) * (g.s : ℝ))
    (z : ℤ × ℤ) (hz : toPlane z = ((n : ℝ) / m) • d) :
    ∀ v : ℤ × ℤ, v.1.natAbs + v.2.natAbs ≤ K₀ * (z.1.natAbs + z.2.natAbs) →
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ‖g.frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane z))‖ ≤ (g.s : ℝ) / 1000 := by
  intro v hv θ hθ
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hK := latticeConstant_nonneg g
  have hs : (0 : ℝ) < (g.s : ℝ) := by exact_mod_cast g.s_pos
  -- coordinates of the lattice point `z`
  have hz0 : (z.1 : ℝ) = ((n : ℝ) / m) * d 0 := by
    have := congrArg (fun p : Plane => p 0) hz
    simpa [toPlane] using this
  have hz1 : (z.2 : ℝ) = ((n : ℝ) / m) * d 1 := by
    have := congrArg (fun p : Plane => p 1) hz
    simpa [toPlane] using this
  set a : ℝ := |d 0| + |d 1| with ha
  have ha0 : 0 ≤ a := by positivity
  have hzsum : |(z.1 : ℝ)| + |(z.2 : ℝ)| = ((n : ℝ) / m) * a := by
    rw [hz0, hz1, abs_mul, abs_mul, abs_of_pos (div_pos hn hm'), ha]
    ring
  have hvz : |(v.1 : ℝ)| + |(v.2 : ℝ)| ≤ K₀ * (|(z.1 : ℝ)| + |(z.2 : ℝ)|) := by
    have : ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) ≤ ((K₀ * (z.1.natAbs + z.2.natAbs) : ℕ) : ℝ) := by
      exact_mod_cast hv
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  -- the coordinates of the scaled difference
  have hx0 : ((1 / (n : ℝ)) • (toPlane v - θ • toPlane z)) 0 = (1 / (n : ℝ)) * ((v.1 : ℝ) - θ *
    z.1) := by
    simp [toPlane]
  have hx1 : ((1 / (n : ℝ)) • (toPlane v - θ • toPlane z)) 1 = (1 / (n : ℝ)) * ((v.2 : ℝ) - θ *
    z.2) := by
    simp [toPlane]
  have hθ0 := hθ.1
  have hθ1 := hθ.2
  have hb0 : |(v.1 : ℝ) - θ * z.1| ≤ |(v.1 : ℝ)| + |(z.1 : ℝ)| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hθ0]
    nlinarith [abs_nonneg (z.1 : ℝ)]
  have hb1 : |(v.2 : ℝ) - θ * z.2| ≤ |(v.2 : ℝ)| + |(z.2 : ℝ)| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hθ0]
    nlinarith [abs_nonneg (z.2 : ℝ)]
  have hsum : |((1 / (n : ℝ)) • (toPlane v - θ • toPlane z)) 0| +
      |((1 / (n : ℝ)) • (toPlane v - θ • toPlane z)) 1| ≤ ((K₀ : ℝ) + 1) * a / m := by
    rw [hx0, hx1, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    have h1 : 1 / (n : ℝ) * |(v.1 : ℝ) - θ * z.1| + 1 / (n : ℝ) * |(v.2 : ℝ) - θ * z.2| ≤
        1 / (n : ℝ) * ((K₀ + 1) * (|(z.1 : ℝ)| + |(z.2 : ℝ)|)) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    refine h1.trans (le_of_eq ?_)
    rw [hzsum]
    field_simp
  calc ‖g.frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane z))‖
      ≤ latticeConstant g * (|((1 / (n : ℝ)) • (toPlane v - θ • toPlane z)) 0| +
          |((1 / (n : ℝ)) • (toPlane v - θ • toPlane z)) 1|) := norm_frame_le g _
    _ ≤ latticeConstant g * (((K₀ : ℝ) + 1) * a / m) := mul_le_mul_of_nonneg_left hsum hK
    _ = 1000 * latticeConstant g * ((K₀ : ℝ) + 1) * a / (1000 * m) := by
        field_simp
    _ ≤ (m : ℝ) * (g.s : ℝ) / (1000 * m) := by
        gcongr
    _ = (g.s : ℝ) / 1000 := by
        field_simp

/-! ### The statement -/

theorem main (g : RoadGeometry f) (K₀ : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ q : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) →
      ∃ zA zB : ℤ × ℤ, zA ≠ 0 ∧ zB ≠ 0 ∧
        toPlane zA = ((n : ℝ) / m) • directionA g ∧ toPlane zB = ((n : ℝ) / m) • directionB g ∧
        (∀ v : ℤ × ℤ, v.1.natAbs + v.2.natAbs ≤ K₀ * (zA.1.natAbs + zA.2.natAbs) →
          ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            ‖g.frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane zA))‖ ≤ (g.s : ℝ) / 1000) ∧
        (∀ v : ℤ × ℤ, v.1.natAbs + v.2.natAbs ≤ K₀ * (zB.1.natAbs + zB.2.natAbs) →
          ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            ‖g.frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane zB))‖ ≤ (g.s : ℝ) / 1000) := by
  obtain ⟨q₀, hq₀⟩ := BoxExcessGePotentialAux.exists_den g
  obtain ⟨m, hm1, hm⟩ := exists_patch_count g K₀
  have hK := latticeConstant_nonneg g
  refine ⟨m, hm1, ⟨m * (q₀ : ℕ), Nat.mul_pos hm1 q₀.pos⟩, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := hn
  have hk' : (n : ℕ) = m * ((q₀ : ℕ) * k) := by
    rw [hk]
    simp [mul_assoc]
  have hkpos : 0 < (q₀ : ℕ) * k := by
    rcases Nat.eq_zero_or_pos ((q₀ : ℕ) * k) with h | h
    · have := n.pos
      rw [hk', h] at this
      simp at this
    · exact h
  set n' : ℕ+ := ⟨(q₀ : ℕ) * k, hkpos⟩ with hn'
  have hnn : (n : ℝ) / m = (n' : ℝ) := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm1)
    have h1 : ((n' : ℕ) : ℝ) = ((q₀ : ℕ) : ℝ) * (k : ℝ) := by
      have : (n' : ℕ) = (q₀ : ℕ) * k := rfl
      rw [this]
      push_cast
      ring
    rw [hk', h1]
    push_cast
    field_simp
  have hdvd : (q₀ : ℕ) ∣ (n' : ℕ) := ⟨k, rfl⟩
  have hden := fun k => hq₀ n' hdvd 1 k
  obtain ⟨zA, hzA⟩ := exists_lattice_of_den (directionA g) (n' : ℝ) (fun k => by
    obtain ⟨a, ha⟩ := (hden k).1
    exact ⟨a, by simpa using ha⟩)
  obtain ⟨zB, hzB⟩ := exists_lattice_of_den (directionB g) (n' : ℝ) (fun k => by
    obtain ⟨b, hb⟩ := (hden k).2
    exact ⟨b, by simpa using hb⟩)
  rw [← hnn] at hzA hzB
  have hnz : (n : ℝ) / m ≠ 0 := by
    rw [hnn]
    exact_mod_cast n'.pos.ne'
  refine ⟨zA, zB, ne_zero_of_toPlane_eq hnz (directionA_ne_zero g) hzA,
    ne_zero_of_toPlane_eq hnz (directionB_ne_zero g) hzB, hzA, hzB, ?_, ?_⟩
  · refine tracking_bound g K₀ (directionA g) n m hm1 ?_ zA hzA
    have : 0 ≤ 1000 * latticeConstant g * ((K₀ : ℝ) + 1) := by positivity
    have h2 : 0 ≤ |directionB g 0| + |directionB g 1| := by positivity
    nlinarith
  · refine tracking_bound g K₀ (directionB g) n m hm1 ?_ zB hzB
    have : 0 ≤ 1000 * latticeConstant g * ((K₀ : ℝ) + 1) := by positivity
    have h2 : 0 ≤ |directionA g 0| + |directionA g 1| := by positivity
    nlinarith

end AhlbergHoffman.Strict.Improvement.PatchGeometryAux
