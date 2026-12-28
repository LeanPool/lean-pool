/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.PlaneNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.ToPlane
public import Mathlib.Analysis.Subadditive
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Floor means of a subadditive function with linear growth (auxiliary file for `floorMean_tendsto`)

Pure analysis, no probability. A function `G : ℤ² → ℝ` with `G ≥ 0`, `G (z + w) ≤ G z + G w` and
`G z ≤ m |z|₁` is `m`-Lipschitz for the `ℓ¹` distance. Fix `x` in the plane. The sequence
`G ⌊n x⌋ + 2 m` is subadditive (the coordinatewise floors are additive up to `1`), so Fekete's
lemma gives a limit `ℓ` of `G ⌊n x⌋ / n`. Along the subsequence `n = j N` the points `⌊j N x⌋` lie
within `j` of `j ⌊N x⌋` in each coordinate, so `ℓ` is within `2 m / N` of `μ (⌊N x⌋) / N` whenever
`G (j z) / j → μ z` for every lattice point `z`. Since `‖⌊N x⌋ / N - x‖ ≤ 2 / N`, `ℓ = μ x`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement.FloorMeanAux

/-- The `ℓ¹` length of a lattice vector. -/
noncomputable def l1 (z : ℤ × ℤ) : ℝ := |(z.1 : ℝ)| + |(z.2 : ℝ)|

lemma l1_sub_comm (z w : ℤ × ℤ) : l1 (w - z) = l1 (z - w) := by
  simp only [l1, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  rw [abs_sub_comm (w.1 : ℝ), abs_sub_comm (w.2 : ℝ)]

lemma l1_le_two_mul (z : ℤ × ℤ) (k : ℕ) (h1 : |z.1| ≤ (k : ℤ)) (h2 : |z.2| ≤ (k : ℤ)) :
    l1 z ≤ 2 * k := by
  have e1 : |(z.1 : ℝ)| ≤ k := by exact_mod_cast h1
  have e2 : |(z.2 : ℝ)| ≤ k := by exact_mod_cast h2
  unfold l1
  linarith

/-! ### Lipschitz bound -/

section Lipschitz

variable {G : ℤ × ℤ → ℝ} {m : ℝ}

lemma le_add_mul_l1 (hsub : ∀ z w, G (z + w) ≤ G z + G w) (hbd : ∀ z, G z ≤ m * l1 z)
    (z w : ℤ × ℤ) : G z ≤ G w + m * l1 (z - w) := by
  have h := hsub w (z - w)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add_right (hbd _) _)

lemma abs_sub_le_mul_l1 (hsub : ∀ z w, G (z + w) ≤ G z + G w) (hbd : ∀ z, G z ≤ m * l1 z)
    (z w : ℤ × ℤ) : |G z - G w| ≤ m * l1 (z - w) := by
  rw [abs_le]
  constructor
  · have h := le_add_mul_l1 hsub hbd w z
    rw [l1_sub_comm z w] at h
    linarith
  · have h := le_add_mul_l1 hsub hbd z w
    linarith

end Lipschitz

/-! ### Floors -/

lemma latticeFloor_nat_smul (n : ℕ) (x : Plane) :
    latticeFloor ((n : ℝ) • x) = (⌊(n : ℝ) * x 0⌋, ⌊(n : ℝ) * x 1⌋) := by
  simp [latticeFloor]

lemma floor_add_bounds (a b : ℕ) (t : ℝ) :
    0 ≤ ⌊((a + b : ℕ) : ℝ) * t⌋ - (⌊(a : ℝ) * t⌋ + ⌊(b : ℝ) * t⌋) ∧
    ⌊((a + b : ℕ) : ℝ) * t⌋ - (⌊(a : ℝ) * t⌋ + ⌊(b : ℝ) * t⌋) ≤ 1 := by
  have e : ((a + b : ℕ) : ℝ) * t = (a : ℝ) * t + (b : ℝ) * t := by push_cast; ring
  rw [e]
  have h1 := Int.le_floor_add ((a : ℝ) * t) ((b : ℝ) * t)
  have h2 := Int.le_floor_add_floor ((a : ℝ) * t) ((b : ℝ) * t)
  constructor <;> omega

lemma floor_mul_bounds (j : ℕ) (t : ℝ) :
    (j : ℤ) * ⌊t⌋ ≤ ⌊(j : ℝ) * t⌋ ∧ ⌊(j : ℝ) * t⌋ ≤ (j : ℤ) * ⌊t⌋ + j := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · rw [Int.le_floor]
    push_cast
    exact mul_le_mul_of_nonneg_left (Int.floor_le t) hj
  · have h : (j : ℝ) * t < (((j : ℤ) * ⌊t⌋ + j + 1 : ℤ) : ℝ) := by
      push_cast
      have h1 := Int.lt_floor_add_one t
      linarith [mul_le_mul_of_nonneg_left h1.le hj]
    have h2 := Int.floor_lt.2 h
    omega

lemma abs_floor_sub_le (N : ℕ) (hN : 0 < N) (t : ℝ) :
    |(N : ℝ)⁻¹ * ⌊(N : ℝ) * t⌋ - t| ≤ (N : ℝ)⁻¹ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (N : ℝ)⁻¹ * ⌊(N : ℝ) * t⌋ - t = (N : ℝ)⁻¹ * (⌊(N : ℝ) * t⌋ - (N : ℝ) * t) := by
    field_simp
  have h1 := Int.floor_le ((N : ℝ) * t)
  have h2 := Int.lt_floor_add_one ((N : ℝ) * t)
  have h3 : |(⌊(N : ℝ) * t⌋ : ℝ) - (N : ℝ) * t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hNr)]
  calc (N : ℝ)⁻¹ * |(⌊(N : ℝ) * t⌋ : ℝ) - (N : ℝ) * t| ≤ (N : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h3 (inv_pos.2 hNr).le
    _ = (N : ℝ)⁻¹ := mul_one _

lemma norm_le_two_mul_of_coord (v : Plane) {c : ℝ} (hc : 0 ≤ c) (h0 : |v 0| ≤ c) (h1 : |v 1| ≤ c) :
    ‖v‖ ≤ 2 * c := by
  have a0 : v 0 ^ 2 ≤ c ^ 2 := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
  have a1 : v 1 ^ 2 ≤ c ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  refine (sq_le_sq₀ (norm_nonneg v) (by positivity)).1 ?_
  rw [Convex.norm_sq_eq]
  nlinarith [sq_nonneg c]

/-! ### The limit of the floor means -/

section Floor

variable {G : ℤ × ℤ → ℝ} {m : ℝ}

lemma subadditive_floor (hsub : ∀ z w, G (z + w) ≤ G z + G w) (hbd : ∀ z, G z ≤ m * l1 z)
    (hm : 0 ≤ m) (x : Plane) :
    Subadditive fun n : ℕ => G (latticeFloor ((n : ℝ) • x)) + 2 * m := by
  intro a b
  dsimp only
  set u := latticeFloor (((a + b : ℕ) : ℝ) • x) with hu
  set v := latticeFloor ((a : ℝ) • x) + latticeFloor ((b : ℝ) • x) with hv
  have hb0 := floor_add_bounds a b (x 0)
  have hb1 := floor_add_bounds a b (x 1)
  have h1 : (u - v).1 = ⌊((a + b : ℕ) : ℝ) * x 0⌋ - (⌊(a : ℝ) * x 0⌋ + ⌊(b : ℝ) * x 0⌋) := by
    simp only [hu, hv, Prod.fst_sub, Prod.fst_add, latticeFloor_nat_smul]
  have h2 : (u - v).2 = ⌊((a + b : ℕ) : ℝ) * x 1⌋ - (⌊(a : ℝ) * x 1⌋ + ⌊(b : ℝ) * x 1⌋) := by
    simp only [hu, hv, Prod.snd_sub, Prod.snd_add, latticeFloor_nat_smul]
  have hl : l1 (u - v) ≤ 2 * ((1 : ℕ) : ℝ) :=
    l1_le_two_mul _ 1 (by rw [h1, abs_le]; omega) (by rw [h2, abs_le]; omega)
  have h3 := le_add_mul_l1 hsub hbd u v
  have h4 := hsub (latticeFloor ((a : ℝ) • x)) (latticeFloor ((b : ℝ) • x))
  have h5 := mul_le_mul_of_nonneg_left hl hm
  push_cast at h5
  linarith

lemma exists_tendsto_floor (hG0 : ∀ z, 0 ≤ G z) (hsub : ∀ z w, G (z + w) ≤ G z + G w)
    (hbd : ∀ z, G z ≤ m * l1 z) (hm : 0 ≤ m) (x : Plane) :
    ∃ ℓ : ℝ, Tendsto (fun n : ℕ => G (latticeFloor ((n : ℝ) • x)) / n) atTop (𝓝 ℓ) := by
  have hs := subadditive_floor hsub hbd hm x
  have hb : BddBelow (Set.range fun n : ℕ =>
      (G (latticeFloor ((n : ℝ) • x)) + 2 * m) / n) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (by linarith [hG0 (latticeFloor ((n : ℝ) • x))]) n.cast_nonneg⟩
  have h := hs.tendsto_lim hb
  have h2 : Tendsto (fun n : ℕ => 2 * m / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine ⟨hs.lim, ?_⟩
  have h3 := h.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun n => ?_
  ring

lemma abs_sub_le_two_mul (hsub : ∀ z w, G (z + w) ≤ G z + G w) (hbd : ∀ z, G z ≤ m * l1 z)
    (hm : 0 ≤ m) (x : Plane) (N j : ℕ) :
    |G (latticeFloor (((j * N : ℕ) : ℝ) • x)) - G (j • latticeFloor ((N : ℝ) • x))| ≤
      m * (2 * j) := by
  refine (abs_sub_le_mul_l1 hsub hbd _ _).trans ?_
  have hb0 := floor_mul_bounds j ((N : ℝ) * x 0)
  have hb1 := floor_mul_bounds j ((N : ℝ) * x 1)
  have e : ∀ t : ℝ, ((j * N : ℕ) : ℝ) * t = (j : ℝ) * ((N : ℝ) * t) := fun t => by
    push_cast; ring
  have n1 : ∀ z : ℤ × ℤ, (j • z).1 = (j : ℤ) * z.1 := fun z => by simp
  have n2 : ∀ z : ℤ × ℤ, (j • z).2 = (j : ℤ) * z.2 := fun z => by simp
  have h1 : (latticeFloor (((j * N : ℕ) : ℝ) • x) - j • latticeFloor ((N : ℝ) • x)).1 =
      ⌊(j : ℝ) * ((N : ℝ) * x 0)⌋ - (j : ℤ) * ⌊(N : ℝ) * x 0⌋ := by
    simp only [Prod.fst_sub, n1, latticeFloor_nat_smul, e]
  have h2 : (latticeFloor (((j * N : ℕ) : ℝ) • x) - j • latticeFloor ((N : ℝ) • x)).2 =
      ⌊(j : ℝ) * ((N : ℝ) * x 1)⌋ - (j : ℤ) * ⌊(N : ℝ) * x 1⌋ := by
    simp only [Prod.snd_sub, n2, latticeFloor_nat_smul, e]
  have hl : l1 (latticeFloor (((j * N : ℕ) : ℝ) • x) - j • latticeFloor ((N : ℝ) • x)) ≤
      2 * (j : ℝ) :=
    l1_le_two_mul _ j (by rw [h1, abs_le]; omega) (by rw [h2, abs_le]; omega)
  exact mul_le_mul_of_nonneg_left hl hm

lemma abs_limit_sub_le (hsub : ∀ z w, G (z + w) ≤ G z + G w)
    (hbd : ∀ z, G z ≤ m * l1 z) (hm : 0 ≤ m) (μ : PlaneNorm)
    (hlim : ∀ z : ℤ × ℤ,
      Tendsto (fun n : ℕ => G (n • z) / n) atTop (𝓝 (μ.val (toPlane z))))
    (x : Plane) {ℓ : ℝ}
    (hℓ : Tendsto (fun n : ℕ => G (latticeFloor ((n : ℝ) • x)) / n) atTop (𝓝 ℓ))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, μ.val y ≤ C * ‖y‖) (N : ℕ) (hN : 0 < N) :
    |ℓ - μ.val x| ≤ (2 * m + 2 * C) / N := by
  set zN := latticeFloor ((N : ℝ) • x) with hzN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmul : Tendsto (fun j : ℕ => j * N) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hN) tendsto_id
  have h1 := hℓ.comp hmul
  have h2 : Tendsto (fun j : ℕ => G (j • zN) / ((j * N : ℕ) : ℝ)) atTop
      (𝓝 (μ.val (toPlane zN) / N)) := by
    refine ((hlim zN).div_const (N : ℝ)).congr fun j => ?_
    push_cast
    rw [div_div]
  have h3 := (h1.sub h2).abs
  have h4 : |ℓ - μ.val (toPlane zN) / N| ≤ 2 * m / N := by
    refine le_of_tendsto h3 ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hjN : (0 : ℝ) < ((j * N : ℕ) : ℝ) := by positivity
    simp only [Function.comp_apply]
    rw [← sub_div, abs_div, abs_of_pos hjN, div_le_iff₀ hjN]
    calc _ ≤ m * (2 * j) := abs_sub_le_two_mul hsub hbd hm x N j
      _ = 2 * m / N * ((j * N : ℕ) : ℝ) := by
        push_cast
        field_simp
  have h5 : |μ.val (toPlane zN) / N - μ.val x| ≤ 2 * C / N := by
    set u : Plane := (N : ℝ)⁻¹ • toPlane zN with hu
    have hμu : μ.val u = μ.val (toPlane zN) / N := by
      rw [hu, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNr), inv_mul_eq_div]
    rw [← hμu]
    refine (abs_sub_map_le_sub μ.val u x).trans ((hC _).trans ?_)
    have hc : (0 : ℝ) ≤ (N : ℝ)⁻¹ := (inv_pos.2 hNr).le
    have hnorm : ‖u - x‖ ≤ 2 * (N : ℝ)⁻¹ := by
      refine norm_le_two_mul_of_coord _ hc ?_ ?_
      · have := abs_floor_sub_le N hN (x 0)
        simpa [hu, hzN, latticeFloor, toPlane] using this
      · have := abs_floor_sub_le N hN (x 1)
        simpa [hu, hzN, latticeFloor, toPlane] using this
    calc C * ‖u - x‖ ≤ C * (2 * (N : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hnorm hC0
      _ = 2 * C / N := by ring
  calc |ℓ - μ.val x| =
      |(ℓ - μ.val (toPlane zN) / N) + (μ.val (toPlane zN) / N - μ.val x)| := by ring_nf
    _ ≤ |ℓ - μ.val (toPlane zN) / N| + |μ.val (toPlane zN) / N - μ.val x| := abs_add_le _ _
    _ ≤ 2 * m / N + 2 * C / N := add_le_add h4 h5
    _ = (2 * m + 2 * C) / N := by ring

theorem tendsto_floor_div_eq (hG0 : ∀ z, 0 ≤ G z) (hsub : ∀ z w, G (z + w) ≤ G z + G w)
    (hbd : ∀ z, G z ≤ m * l1 z) (hm : 0 ≤ m) (μ : PlaneNorm)
    (hlim : ∀ z : ℤ × ℤ,
      Tendsto (fun n : ℕ => G (n • z) / n) atTop (𝓝 (μ.val (toPlane z))))
    (x : Plane) :
    Tendsto (fun n : ℕ => G (latticeFloor ((n : ℝ) • x)) / n) atTop (𝓝 (μ.val x)) := by
  obtain ⟨ℓ, hℓ⟩ := exists_tendsto_floor hG0 hsub hbd hm x
  obtain ⟨C, hC0, hC⟩ := Convex.exists_le_mul_norm μ.val
  have hK : 0 ≤ 2 * m + 2 * C := by positivity
  have hℓx : ℓ = μ.val x := by
    by_contra hne
    have hd : 0 < |ℓ - μ.val x| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * m + 2 * C) / |ℓ - μ.val x|)
    have hNpos : 0 < N := by
      have : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hK hd.le) hN
      exact_mod_cast this
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have h := abs_limit_sub_le hsub hbd hm μ hlim x hℓ hC0 hC N hNpos
    rw [div_lt_iff₀ hd] at hN
    rw [le_div_iff₀ hNr] at h
    linarith
  rwa [← hℓx]

theorem floorMean_tendsto_pnat (hG0 : ∀ z, 0 ≤ G z) (hsub : ∀ z w, G (z + w) ≤ G z + G w)
    (hbd : ∀ z, G z ≤ m * l1 z) (hm : 0 ≤ m) (μ : PlaneNorm)
    (hlim : ∀ z : ℤ × ℤ,
      Tendsto (fun n : ℕ => G (n • z) / n) atTop (𝓝 (μ.val (toPlane z))))
    (x : Plane) :
    Tendsto (fun k : ℕ+ => ((k : ℕ) : ℝ)⁻¹ * G (latticeFloor (((k : ℕ) : ℝ) • x)))
      atTop (𝓝 (μ.val x)) :=
  ((tendsto_floor_div_eq hG0 hsub hbd hm μ hlim x).comp tendsto_PNat_val_atTop_atTop).congr
    fun _ => (inv_mul_eq_div _ _).symm

end Floor

end AhlbergHoffman.Strict.Improvement.FloorMeanAux
