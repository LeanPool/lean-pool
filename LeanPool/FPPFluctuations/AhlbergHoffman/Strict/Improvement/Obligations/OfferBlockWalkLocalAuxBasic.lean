/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocalityAuxBasic

/-!
# Helpers for `offerBlockWalk_local`: the regions read by the alternative lie in a tube

Source: Part V, (9.5) and Sections 9.3 and 9.5 ("the rows lie within `(3/4)(b + a₁) s + O(s)` of the
nominal line, so the tube
radius `L_b` is `b`-dependent").

For the cut pair `(t, u')` the alternative reads the walls `W_j`, `t ≤ j ≤ u'`, over the levels
`[winLo L - 1, 4]`, their
gauge windows, `G` over the levels `[e - 2, e + 3]` at the two ends `e ∈ {t, u'}`, and the squares
of radius `100` of the links
of the columns `t + 1 ≤ i ≤ u' - 2` at the rows `offerRowIndex t i`. The rows `y_i = f_t(i)` lie at
the heights
`(i + c_i) s` with `c_i = 1 - (3/4)(i - t)`, so the levels of the rows on the walls are in `[winLo L
+ 1, 1]`.
All these regions lie in the tube of radius `64 L + 130` about a point `τ A` of the nominal line of
`G` once `t, u'` are within
`36 L` of `τ` and `u' - t ≤ 36 L` (`offerRegion_of_ball`).
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}

/-- The lower end of the window of levels of the walls read by the alternative. -/
noncomputable def winLo (L : ℕ) : ℝ := -(7 * (L : ℝ) + 7)

/-- The square of radius `100` of a link whose row is at height `(j + c) s` with `|c| ≤ C` lies in
the tube of radius
`127 + |j - τ| + C` about `τ A`. -/
theorem square_subset_ball' (j k : ℤ) (τ c C : ℝ) (hc : |c| ≤ C)
    (hk : rowHeight g k = ((j : ℝ) + c) * (g.s : ℝ)) :
    LinkLocalityAux.square g n 100 j k ⊆ tubeBall g n τ (127 + |(j : ℝ) - τ| + C) := by
  have hs := WallStripAux.s_pos_real g
  have hs' := WallStripAux.s_lt_real g
  intro z ⟨h1, h2⟩
  have hu0 : uyCoord g ((1 / (n : ℝ)) • z) 0 =
      g.frame ((1 / (n : ℝ)) • z) 0 - (g.s : ℝ) * g.frame ((1 / (n : ℝ)) • z) 1 :=
    CrossingMinimizerSpecAux.uyCoord_zero_eq g _
  have hu1 : uyCoord g ((1 / (n : ℝ)) • z) 1 = g.frame ((1 / (n : ℝ)) • z) 1 :=
    CrossingMinimizerSpecAux.uyCoord_one_eq g _
  set F0 := g.frame ((1 / (n : ℝ)) • z) 0
  set F1 := g.frame ((1 / (n : ℝ)) • z) 1
  rw [hu0] at h1
  rw [hu1, hk] at h2
  have hfr : g.frame ((1 / (n : ℝ)) • z - τ • directionA g) = ![F0 - τ, F1 - (g.s : ℝ) * τ] := by
    rw [map_sub g.frame, map_smul g.frame τ, WallStripAux.frame_directionA]
    ext i
    fin_cases i
    · simp [F0, F1]
    · simp [F0, F1]; ring
  change ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ 127 + |(j : ℝ) - τ| + C
  rw [hfr]
  have hj := abs_nonneg ((j : ℝ) - τ)
  have hC0 : 0 ≤ C := (abs_nonneg c).trans hc
  have hs2 : (g.s : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hA := h1
  have hB := h2
  have hc0 := abs_nonneg c
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs]
    have key : F0 - τ = (F0 - (g.s : ℝ) * F1 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2)) +
        (g.s : ℝ) * (F1 - ((j : ℝ) + c) * (g.s : ℝ)) + ((j : ℝ) - τ) + c * (g.s : ℝ) ^ 2 := by ring
    rw [key]
    have e1 : |(g.s : ℝ) * (F1 - ((j : ℝ) + c) * (g.s : ℝ))| ≤ 25 := by
      rw [abs_mul, abs_of_pos hs]
      nlinarith [abs_nonneg (F1 - ((j : ℝ) + c) * (g.s : ℝ))]
    have e2 : |c * (g.s : ℝ) ^ 2| ≤ C := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (g.s : ℝ) ^ 2)]
      nlinarith
    have t1 := abs_add_le (F0 - (g.s : ℝ) * F1 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2) +
      (g.s : ℝ) * (F1 - ((j : ℝ) + c) * (g.s : ℝ)) + ((j : ℝ) - τ)) (c * (g.s : ℝ) ^ 2)
    have t2 := abs_add_le (F0 - (g.s : ℝ) * F1 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2) +
      (g.s : ℝ) * (F1 - ((j : ℝ) + c) * (g.s : ℝ))) ((j : ℝ) - τ)
    have t3 := abs_add_le (F0 - (g.s : ℝ) * F1 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2))
      ((g.s : ℝ) * (F1 - ((j : ℝ) + c) * (g.s : ℝ)))
    linarith
  · simp only [Fin.mk_one, Matrix.cons_val_one, Real.norm_eq_abs]
    have key : F1 - (g.s : ℝ) * τ = (F1 - ((j : ℝ) + c) * (g.s : ℝ)) + (g.s : ℝ) * (((j : ℝ) - τ) +
    c) := by ring
    rw [key]
    have e1 : |(g.s : ℝ) * (((j : ℝ) - τ) + c)| ≤ 1 / 4 * (|(j : ℝ) - τ| + C) := by
      rw [abs_mul, abs_of_pos hs]
      have : |((j : ℝ) - τ) + c| ≤ |(j : ℝ) - τ| + C := (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg (((j : ℝ) - τ) + c)]
    calc _ ≤ |F1 - ((j : ℝ) + c) * (g.s : ℝ)| + |(g.s : ℝ) * (((j : ℝ) - τ) + c)| := abs_add_le _ _
      _ ≤ 127 + |(j : ℝ) - τ| + C := by linarith

/-! ### The rows of the alternative -/

/-- The row `y_i = f_t(i)` is at the height `(i + c_i) s` with `c_i = 1 - (3/4)(i - t)`. -/
theorem rowHeight_offer (g : RoadGeometry f) (t i : ℤ) :
    rowHeight g (offerRowIndex t i) = ((i : ℝ) + (1 - 3 / 4 * ((i : ℝ) - t))) * (g.s : ℝ) := by
  rw [rowHeight_offerRowIndex]
  unfold offerRow
  ring

/-- The offsets `c_i` of the rows of the columns `t + 1 ≤ i ≤ u' - 2` are at most `27 L` in absolute
value.
-/
theorem abs_offer_c (L : ℕ) (t u i : ℤ) (hL : 1 ≤ L) (hu : (u : ℝ) - t ≤ 36 * L) (h1 : t + 1 ≤ i)
    (h2 : i + 2 ≤ u) : |1 - 3 / 4 * ((i : ℝ) - t)| ≤ 27 * (L : ℝ) := by
  have a1 : (t : ℝ) + 1 ≤ i := by exact_mod_cast h1
  have a2 : (i : ℝ) + 2 ≤ u := by exact_mod_cast h2
  have a3 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [abs_le]
  constructor <;> linarith

/-- The levels of the rows `y_i` of the column `i` on the walls `W_i` and `W_{i+1}` lie in `[winLo L
+ 1, 1]`.
-/
theorem offer_levels (g : RoadGeometry f) (φ : ℝ) (L : ℕ) (t u i : ℤ) (hL : 1 ≤ L) (hφ0 : 0 ≤ φ)
(hφ1 : φ < 1)
    (hu : (u : ℝ) - t ≤ 36 * L) (h1 : t + 1 ≤ i) (h2 : i + 2 ≤ u) :
    (winLo L + 1 ≤ LinkLocalityAux.wallLevel g φ i (offerRowIndex t i) ∧
      LinkLocalityAux.wallLevel g φ i (offerRowIndex t i) ≤ 1) ∧
    (winLo L + 1 ≤ LinkLocalityAux.wallLevel g φ (i + 1) (offerRowIndex t i) ∧
      LinkLocalityAux.wallLevel g φ (i + 1) (offerRowIndex t i) ≤ 1) := by
  have hs := WallStripAux.s_pos_real g
  have hs' := WallStripAux.s_lt_real g
  have a1 : (t : ℝ) + 1 ≤ i := by exact_mod_cast h1
  have a2 : (i : ℝ) + 2 ≤ u := by exact_mod_cast h2
  have a3 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold LinkLocalityAux.wallLevel winLo
  rw [rowHeight_offer]
  push_cast
  set c : ℝ := 1 - 3 / 4 * ((i : ℝ) - t) with hc
  have e1 : ((i : ℝ) + c) * (g.s : ℝ) - (i : ℝ) * (g.s : ℝ) - φ = c * (g.s : ℝ) - φ := by ring
  have e2 : ((i : ℝ) + c) * (g.s : ℝ) - ((i : ℝ) + 1) * (g.s : ℝ) - φ = (c - 1) * (g.s : ℝ) - φ :=
  by ring
  rw [e1, e2]
  have hc1 : c ≤ 1 / 4 := by rw [hc]; linarith
  have hc2 : 5 / 2 - 27 * (L : ℝ) ≤ c := by rw [hc]; linarith
  have hc3 : c - 1 ≤ 0 := by linarith
  have hlow1 : -(27 / 4 * (L : ℝ)) ≤ c * (g.s : ℝ) := by
    by_cases hc0 : 0 ≤ c
    · nlinarith [mul_nonneg hc0 hs.le]
    · push Not at hc0
      nlinarith [mul_nonneg (sub_nonneg.2 hs'.le) (neg_nonneg.2 hc0.le)]
  have hlow2 : -(27 / 4 * (L : ℝ)) ≤ (c - 1) * (g.s : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs'.le) (neg_nonneg.2 hc3)]
  have hup1 : c * (g.s : ℝ) ≤ 1 / 16 := by
    by_cases hc0 : 0 ≤ c
    · nlinarith [mul_nonneg (sub_nonneg.2 hc1) hs.le]
    · push Not at hc0
      nlinarith [mul_pos (neg_pos.2 hc0) hs]
  have hup2 : (c - 1) * (g.s : ℝ) ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.2 hc3) hs.le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-! ### The regions read by the alternative -/

/-- The regions read by the alternative of the cut pair `(t, u')` lie in `I`: the tubes of `G` over
the levels
`[e - 2, e + 3]` at the two ends, the tubes of the walls `W_j`, `t - 1 ≤ j ≤ u' + 1`,
  over the levels `[winLo L - 1, 4]`, the
gauge windows of the walls `W_j`, `t ≤ j ≤ u'`, at the integer levels `⌊winLo L⌋, …, 3`,
  and the squares of radius `100` of the links of the columns
`t + 1 ≤ i ≤ u' - 2` at the rows `offerRowIndex t i`. -/
structure OfferRegion (g : RoadGeometry f) (n : ℕ+) (L : ℕ) (φ : ℝ) (t u : ℤ) (I : Set Plane) : Prop
where
  tubeG_t : copyTube g n (longRoad g n) ((t : ℝ) - 2) ((t : ℝ) + 3) ⊆ I
  tubeG_u : copyTube g n (longRoad g n) ((u : ℝ) - 2) ((u : ℝ) + 3) ⊆ I
  tubeW : ∀ j : ℤ, t - 1 ≤ j → j ≤ u + 1 → copyTube g n (wall g n φ j) (winLo L - 1) (2 + 1 + 1) ⊆ I
  gaugeW : ∀ j : ℤ, t ≤ j → j ≤ u → ∀ k : ℤ, ⌊winLo L⌋ ≤ k → k ≤ ⌊(2 : ℝ)⌋ + 1 →
    gaugeWindow g n (wall g n φ j) k ⊆ I
  squareL : ∀ i : ℤ, t + 1 ≤ i → i + 2 ≤ u → LinkLocalityAux.square g n 100 i (offerRowIndex t i) ⊆
  I

/-- The regions read by the alternative lie in the tube of radius `64 L + 130` about `τ A`, when the
two ends are within
`36 L` of `τ` and `u' - t ≤ 36 L`. -/
theorem offerRegion_of_ball (L : ℕ) (φ : ℝ) (t u : ℤ) (τ : ℝ) (I : Set Plane) (hL : 1 ≤ L) (hφ0 : 0
≤ φ)
    (hφ1 : φ < 1)
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g)) i
    = z)
    (ht : |(t : ℝ) - τ| ≤ 36 * (L : ℝ)) (hu : |(u : ℝ) - τ| ≤ 36 * (L : ℝ)) (hut : (u : ℝ) - t ≤ 36
    * (L : ℝ))
    (hI : tubeBall g n τ (64 * (L : ℝ) + 130) ⊆ I) : OfferRegion g n L φ t u I := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hj : ∀ j : ℤ, t ≤ j → j ≤ u → |(j : ℝ) - τ| ≤ 36 * (L : ℝ) := by
    intro j h1 h2
    have a1 : (t : ℝ) ≤ j := by exact_mod_cast h1
    have a2 : (j : ℝ) ≤ u := by exact_mod_cast h2
    have := abs_le.mp ht
    have := abs_le.mp hu
    rw [abs_le]; constructor <;> linarith
  have hj1 : ∀ j : ℤ, t - 1 ≤ j → j ≤ u + 1 → |(j : ℝ) - τ| ≤ 36 * (L : ℝ) + 1 := by
    intro j h1 h2
    have a1 : (t : ℝ) - 1 ≤ j := by exact_mod_cast h1
    have a2 : (j : ℝ) ≤ u + 1 := by exact_mod_cast h2
    have := abs_le.mp ht
    have := abs_le.mp hu
    rw [abs_le]; constructor <;> linarith
  have hlong : ∀ e : ℤ, |(e : ℝ) - τ| ≤ 36 * (L : ℝ) →
      copyTube g n (longRoad g n) ((e : ℝ) - 2) ((e : ℝ) + 3) ⊆ I := by
    intro e he
    refine (copyTube_subset_ball _ (τ := τ) (M := 64 * (L : ℝ) + 130) ?_).trans hI
    intro t' ht'
    refine ⟨t', 0, copyNominal_long t', ?_⟩
    have h1 : |t' - τ| ≤ |(e : ℝ) - τ| + 3 := by
      calc |t' - τ| = |((e : ℝ) - τ) + (t' - e)| := by ring_nf
        _ ≤ |(e : ℝ) - τ| + |t' - e| := abs_add_le _ _
        _ ≤ |(e : ℝ) - τ| + 3 := by
          have : |t' - e| ≤ 3 := by rw [abs_le]; constructor <;> linarith [ht'.1, ht'.2]
          linarith
    simp only [abs_zero]
    linarith
  have f2 : ⌊(2 : ℝ)⌋ = 2 := by
    rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num]; exact Int.floor_intCast _
  refine ⟨hlong t ht, hlong u hu, fun j h1 h2 => ?_, fun j h1 h2 k hk1 hk2 => ?_, fun i h1 h2 => ?_⟩
  · refine (copyTube_subset_ball _ (τ := τ) (M := 64 * (L : ℝ) + 130) ?_).trans hI
    intro t' ht'
    refine ⟨(j : ℝ), t' + φ, copyNominal_wall φ j (hex j) t', ?_⟩
    have h5 : |t' + φ| ≤ 7 * (L : ℝ) + 8 := by
      have a1 := ht'.1
      have a2 := ht'.2
      unfold winLo at a1
      rw [abs_le]; constructor <;> linarith
    have := hj1 j h1 h2
    linarith
  · refine (gaugeWindow_subset_ball _ k (τ := τ) (M := 64 * (L : ℝ) + 130) (a := (j : ℝ)) (b := (k :
  ℝ) + φ)
      (copyNominal_wall φ j (hex j) k) ?_).trans hI
    have hk1' : winLo L - 1 ≤ (k : ℝ) := by
      have : (⌊winLo L⌋ : ℝ) ≤ k := by exact_mod_cast hk1
      have := Int.sub_one_lt_floor (winLo L)
      linarith
    have hk2' : (k : ℝ) ≤ 3 := by
      have : k ≤ 3 := by rw [f2] at hk2; omega
      exact_mod_cast this
    have h5 : |(k : ℝ) + φ| ≤ 7 * (L : ℝ) + 8 := by
      unfold winLo at hk1'
      rw [abs_le]; constructor <;> linarith
    have := hj j h1 h2
    linarith
  · have ha1 : (t : ℝ) + 1 ≤ i := by exact_mod_cast h1
    have ha2 : (i : ℝ) + 2 ≤ u := by exact_mod_cast h2
    have hi' : |(i : ℝ) - τ| ≤ 36 * (L : ℝ) := hj i (by omega) (by omega)
    refine (square_subset_ball' (g := g) (n := n) i (offerRowIndex t i) τ (1 - 3 / 4 * ((i : ℝ) -
    t))
      (27 * (L : ℝ)) (abs_offer_c L t u i hL hut h1 h2) (rowHeight_offer g t i)).trans ?_
    intro z hz
    have hz' : ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ 127 + |(i : ℝ) - τ| + 27 * (L : ℝ)
    := hz
    exact hI (show ‖g.frame ((1 / (n : ℝ)) • z - τ • directionA g)‖ ≤ 64 * (L : ℝ) + 130 from
      le_trans hz' (by linarith))

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux
