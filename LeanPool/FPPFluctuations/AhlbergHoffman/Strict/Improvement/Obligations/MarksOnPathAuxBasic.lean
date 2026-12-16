/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks

/-!
# Geometry of the scaled `(A,B)` coordinates for `marksOnPath`

* `abPos_sub`, `abDist_step_le`: the scaled `(A,B)` position is additive, and a lattice step moves
it by at most
  `stepConst g / n` in the maximum norm.
* `card_le_of_same_cell`: a set of lattice vertices all in one unit cell of the `(A,B)` coordinates
has at most
  `cellConst g * n ^ 2` elements.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.MarksOnPathAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### Linearity of the coordinates -/

theorem toPlane_sub (u v : ℤ × ℤ) : toPlane (u - v) = toPlane u - toPlane v := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem abCoord_sub (g : RoadGeometry f) (x y : Plane) (i : Fin 2) :
    abCoord g (x - y) i = abCoord g x i - abCoord g y i := by
  fin_cases i <;> simp [abCoord] <;> ring

theorem abCoord_smul (g : RoadGeometry f) (c : ℝ) (x : Plane) (i : Fin 2) :
    abCoord g (c • x) i = c * abCoord g x i := by
  fin_cases i <;> simp [abCoord] <;> ring

theorem abPos_sub (g : RoadGeometry f) (n : ℕ+) (u v : ℤ × ℤ) (i : Fin 2) :
    abPos g n (u - v) i = abPos g n u i - abPos g n v i := by
  simp only [abPos, toPlane_sub, smul_sub, abCoord_sub]

theorem toPlane_zero : toPlane (0 : ℤ × ℤ) = 0 := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem abPos_zero (g : RoadGeometry f) (n : ℕ+) : abPos g n 0 = 0 := by
  ext i
  fin_cases i <;> simp [abPos, abCoord, toPlane_zero]

theorem abPos_eq_mul (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) (i : Fin 2) :
    abPos g n v i = (1 / (n : ℝ)) * abCoord g (toPlane v) i := by
  simp only [abPos, abCoord_smul]

/-! ### Steps of the lattice -/

/-- The bound `M` on the `(A,B)` displacement of one lattice step (at scale `n = 1`). -/
noncomputable def stepConst (g : RoadGeometry f) : ℝ :=
  ‖abCoord g (toPlane (1, 0))‖ + ‖abCoord g (toPlane (0, 1))‖ + 1

theorem stepConst_pos (g : RoadGeometry f) : 0 < stepConst g := by
  unfold stepConst
  positivity

theorem abDist_add_unit_le (g : RoadGeometry f) (n : ℕ+) (u e : ℤ × ℤ) (he : e = (1, 0) ∨ e = (0,
  1)) :
    abDist g n u (u + e) ≤ stepConst g / (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hM := stepConst_pos g
  have hsub : abPos g n (u + e) - abPos g n u = abPos g n e := by
    ext i
    have := abPos_sub g n (u + e) u i
    rw [add_sub_cancel_left] at this
    simp only [Pi.sub_apply]
    exact this.symm
  have hcomp : ‖abPos g n e‖ ≤ stepConst g / n := by
    have hb : ‖abCoord g (toPlane e)‖ ≤ stepConst g := by
      unfold stepConst
      rcases he with rfl | rfl <;> linarith [norm_nonneg (abCoord g (toPlane (1, 0))),
        norm_nonneg (abCoord g (toPlane (0, 1)))]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [abPos_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
    have hi : |abCoord g (toPlane e) i| ≤ stepConst g :=
      (norm_le_pi_norm (abCoord g (toPlane e)) i).trans hb
    calc 1 / (n : ℝ) * |abCoord g (toPlane e) i| = |abCoord g (toPlane e) i| / n := by ring
      _ ≤ stepConst g / n := by gcongr
  unfold abDist
  rw [hsub]
  exact hcomp

/-- A lattice step moves the scaled `(A,B)` position by at most `M / n` in the maximum norm. -/
theorem abDist_step_le (g : RoadGeometry f) (n : ℕ+) {u v : ℤ × ℤ} (h : grid.Adj u v) :
    abDist g n u v ≤ stepConst g / (n : ℝ) := by
  rw [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · rcases h with rfl | rfl
    · exact abDist_add_unit_le g n u _ (Or.inl rfl)
    · exact abDist_add_unit_le g n u _ (Or.inr rfl)
  · rw [abDist_comm]
    rcases h with rfl | rfl
    · exact abDist_add_unit_le g n v _ (Or.inl rfl)
    · exact abDist_add_unit_le g n v _ (Or.inr rfl)

theorem abDist_triangle (g : RoadGeometry f) (n : ℕ+) (u v w : ℤ × ℤ) :
    abDist g n u w ≤ abDist g n u v + abDist g n v w := by
  unfold abDist
  calc ‖abPos g n w - abPos g n u‖ = ‖(abPos g n w - abPos g n v) + (abPos g n v - abPos g n u)‖ :=
    by
        congr 1; abel
    _ ≤ ‖abPos g n w - abPos g n v‖ + ‖abPos g n v - abPos g n u‖ := norm_add_le _ _
    _ = _ := add_comm _ _

/-! ### Vertices of one unit cell -/

theorem s_lt' (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
  push_cast at h
  exact h

theorem one_sub_sq_ne (g : RoadGeometry f) : (1 - (g.s : ℝ) ^ 2) ≠ 0 := by
  have h0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have h1 : (g.s : ℝ) < 1 / 4 := s_lt' g
  nlinarith

theorem frame_apply (g : RoadGeometry f) (x : Plane) (j : Fin 2) :
    g.frame x j = abCoord g x j + (g.s : ℝ) * abCoord g x (1 - j) := by
  have hd := one_sub_sq_ne g
  fin_cases j
  · simp [abCoord]
    field_simp
    ring
  · simp [abCoord]
    field_simp
    ring

/-- The operator norm of the inverse frame. -/
noncomputable def frameInvNorm (g : RoadGeometry f) : ℝ :=
  ‖(g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖

/-- The constant bounding the number of lattice vertices in a unit cell by `cellConst g * n ^ 2`. -/
noncomputable def cellConst (g : RoadGeometry f) : ℝ := (4 * frameInvNorm g + 1) ^ 2

theorem cellConst_pos (g : RoadGeometry f) : 0 < cellConst g := by
  unfold cellConst frameInvNorm
  positivity

/-- Two vertices in the same unit cell differ by a vector whose coordinates are at most `2 Λ n`. -/
theorem coord_le_of_same_cell (g : RoadGeometry f) (n : ℕ+) {z₀ : ℤ × ℤ} {u v : ℤ × ℤ}
    (hu : cellOf g n u = z₀) (hv : cellOf g n v = z₀) (i : Fin 2) :
    |toPlane (u - v) i| ≤ 2 * frameInvNorm g * (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have h0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have h1 : (g.s : ℝ) < 1 / 4 := s_lt' g
  set x : Plane := (1 / (n : ℝ)) • toPlane (u - v) with hx
  have hξ : ∀ j : Fin 2, |abCoord g x j| ≤ 1 := by
    intro j
    have e : abCoord g x j = abPos g n u j - abPos g n v j := by
      rw [← abPos_sub]
      rfl
    rw [e]
    have hu' := cellOf_spec g n u j
    have hv' := cellOf_spec g n v j
    have hz : cellCoord (cellOf g n u) j = cellCoord (cellOf g n v) j := by rw [hu, hv]
    rw [abs_le]
    constructor <;> linarith [hu'.1, hu'.2, hv'.1, hv'.2]
  have hF : ‖g.frame x‖ ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    rw [Real.norm_eq_abs, frame_apply]
    have a1 := hξ j
    have a2 := hξ (1 - j)
    calc |abCoord g x j + (g.s : ℝ) * abCoord g x (1 - j)|
        ≤ |abCoord g x j| + |(g.s : ℝ) * abCoord g x (1 - j)| := abs_add_le _ _
      _ ≤ 1 + 1 / 4 * 1 := by
        rw [abs_mul, abs_of_pos h0]
        gcongr
      _ ≤ 2 := by norm_num
  have hx_norm : ‖x‖ ≤ frameInvNorm g * 2 := by
    have : x = (g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane) (g.frame x) := by simp
    rw [this]
    calc _ ≤ ‖(g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ‖g.frame x‖ :=
      ContinuousLinearMap.le_opNorm _ _
      _ ≤ frameInvNorm g * 2 := by
        unfold frameInvNorm
        exact mul_le_mul_of_nonneg_left hF (norm_nonneg _)
  have hxi : |x i| ≤ frameInvNorm g * 2 := by
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    exact this.trans hx_norm
  have hxi' : x i = (1 / (n : ℝ)) * toPlane (u - v) i := by simp [hx]
  rw [hxi', abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))] at hxi
  have := mul_le_mul_of_nonneg_left hxi hn.le
  have e2 : (n : ℝ) * (1 / (n : ℝ) * |toPlane (u - v) i|) = |toPlane (u - v) i| := by
    field_simp
  rw [e2] at this
  linarith

/-- A finite set of lattice vertices in one unit cell of the `(A,B)` coordinates has at most `C n ^
2` elements.
-/
theorem card_le_of_same_cell (g : RoadGeometry f) (n : ℕ+) (z₀ : ℤ × ℤ) (S : Finset (ℤ × ℤ))
    (hS : ∀ v ∈ S, cellOf g n v = z₀) : (S.card : ℝ) ≤ cellConst g * (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hΛ : 0 ≤ frameInvNorm g := norm_nonneg _
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (cellConst_pos g).le (by positivity)
  set R : ℝ := 2 * frameInvNorm g * (n : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  set K : ℤ := ⌊R⌋ with hK
  have hKR : (K : ℝ) ≤ R := Int.floor_le R
  have hK0 : 0 ≤ K := Int.floor_nonneg.mpr hR0
  have hsub : S ⊆ Finset.Icc (v₀.1 - K) (v₀.1 + K) ×ˢ Finset.Icc (v₀.2 - K) (v₀.2 + K) := by
    intro v hv
    have h0 := coord_le_of_same_cell g n (hS v hv) (hS v₀ hv₀) 0
    have h1 := coord_le_of_same_cell g n (hS v hv) (hS v₀ hv₀) 1
    have e0 : toPlane (v - v₀) 0 = ((v.1 - v₀.1 : ℤ) : ℝ) := by simp [toPlane]
    have e1 : toPlane (v - v₀) 1 = ((v.2 - v₀.2 : ℤ) : ℝ) := by simp [toPlane]
    rw [e0] at h0
    rw [e1] at h1
    have a0 : |v.1 - v₀.1| ≤ K := by
      apply Int.le_floor.mpr
      push_cast
      simpa using h0
    have a1 : |v.2 - v₀.2| ≤ K := by
      apply Int.le_floor.mpr
      push_cast
      simpa using h1
    rw [abs_le] at a0 a1
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hcard
  have e : (v₀.1 + K + 1 - (v₀.1 - K)).toNat = (2 * K + 1).toNat := by congr 1; ring
  have e' : (v₀.2 + K + 1 - (v₀.2 - K)).toNat = (2 * K + 1).toNat := by congr 1; ring
  rw [e, e'] at hcard
  have hnn : (((2 * K + 1).toNat : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by
    have : (((2 * K + 1).toNat : ℕ) : ℤ) = 2 * K + 1 := Int.toNat_of_nonneg (by omega)
    have h2 : ((((2 * K + 1).toNat : ℕ) : ℤ) : ℝ) = ((2 * K + 1 : ℤ) : ℝ) := by rw [this]
    rw [Int.cast_natCast] at h2
    rw [h2]
    push_cast
    ring
  calc (S.card : ℝ) ≤ (((2 * K + 1).toNat * (2 * K + 1).toNat : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (2 * (K : ℝ) + 1) ^ 2 := by push_cast; rw [hnn]; ring
    _ ≤ ((4 * frameInvNorm g + 1) * (n : ℝ)) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith [(by exact_mod_cast hK0 : (0 : ℝ) ≤ K)])
      nlinarith
    _ = cellConst g * (n : ℝ) ^ 2 := by unfold cellConst; ring

end AhlbergHoffman.Strict.Improvement.MarksOnPathAux
