/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStepAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallCrossing

/-!
# Helpers for `wallStep`

The deterministic core of the induction step of the wall split.

* `strip_walkPoint`: a coordinate of the polyline of a parametrized walk stays in an interval that
contains the
  coordinate at every vertex.
* `meets_wall`: a slice of a lattice walk that stays in a slab, starts to the left of the strip of a
tracked wall and
  ends to its right, has a vertex that is a vertex occurrence of the wall (planar separation,
  `wall_crossing`).
* `core`: given the tracking strips of all `B`-walls, the first meeting `j₁` with the next wall
gives a slice with the
  conditions of an admissible crossing.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement.WallStepAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### The polyline of a walk -/

/-- A coordinate of the polyline of a parametrized walk stays in an interval containing it at every
vertex.
-/
theorem strip_walkPoint (T : Plane ≃L[ℝ] (Fin 2 → ℝ)) (p : ParametrizedWalk) (t : Fin 2) (w ρ : ℝ)
    (h : ∀ i : ℤ, |T (toPlane (p.val.1 i)) t - w| ≤ ρ) (u : ℝ) :
    |T (walkPoint p u) t - w| ≤ ρ := by
  have h1 := h ⌊u⌋
  have h2 := h (⌊u⌋ + 1)
  have hθ0 : 0 ≤ u - ⌊u⌋ := sub_nonneg.2 (Int.floor_le u)
  have hθ1 : u - ⌊u⌋ ≤ 1 := by linarith [Int.lt_floor_add_one u]
  simp only [walkPoint, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hθ1), h1.1, h1.2, h2.1, h2.2]

theorem walkPoint_intCast (p : ParametrizedWalk) (i : ℤ) :
    walkPoint p (i : ℝ) = toPlane (p.val.1 i) := by
  simp [walkPoint]

/-! ### Planar separation for a tracked wall -/

theorem uy_zero (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) :
    uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 = (1 - (g.s : ℝ) ^ 2) * abPos g n v 0 := by
  simp [uyCoord, abPos]

theorem uy_one (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) :
    uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 = abPos g n v 1 + (g.s : ℝ) * abPos g n v 0 := by
  simp [uyCoord, abPos]

/-- A slice of a lattice walk in a slab that starts to the left of the strip of a tracked wall and
ends to its right
has a vertex on the wall. -/
theorem meets_wall (g : RoadGeometry f) (n : ℕ+) (ρ : ℝ) (p : ParametrizedWalk) (j : ℤ)
    (hs : ∀ u : ℤ, |abPos g n (p.val.1 u) 0 - (j : ℝ)| ≤ ρ ∧
      |abPos g n (p.val.1 u) 1 - p.val.2 (u : ℝ)| ≤ ρ)
    {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) {i k : ℕ} (hik : i ≤ k) (hk : k < γ.support.length)
    (yc b : ℝ) (hb : 0 < b)
    (hband : ∀ m, i ≤ m → m ≤ k →
      |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD m 0)) 1 - yc| ≤ b / 2)
    (hleft : abPos g n (γ.support.getD i 0) 0 < (j : ℝ) - ρ)
    (hright : (j : ℝ) + ρ < abPos g n (γ.support.getD k 0) 0) :
    ∃ m, i ≤ m ∧ m ≤ k ∧ ∃ u : ℤ, p.val.1 u = γ.support.getD m 0 := by
  obtain ⟨γ', hγ'⟩ := exists_slice γ hik hk
  have hT0 : ∀ v : ℤ × ℤ, tEquiv g n (toPlane v) 0 = abPos g n v 0 := fun v =>
    tEquiv_apply_zero g n _
  have hT1 : ∀ v : ℤ × ℤ, tEquiv g n (toPlane v) 1 = uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 :=
    fun v => tEquiv_apply_one g n _
  have hstrip : ∀ u : ℝ, |tEquiv g n (walkPoint p u) 0 - (j : ℝ)| ≤ ρ :=
    strip_walkPoint _ _ _ _ _ (fun i => by rw [hT0]; exact (hs i).1)
  have hs0 := s_pos' g
  have hspan : ∃ uLo uHi : ℝ, tEquiv g n (walkPoint p uLo) 1 ≤ yc - b ∧
      yc + b ≤ tEquiv g n (walkPoint p uHi) 1 := by
    obtain ⟨-, -, hbot, htop, -⟩ := p.property
    have hup : Tendsto (fun i : ℤ => p.val.2 (i : ℝ)) atTop atTop :=
      htop.comp tendsto_intCast_atTop_atTop
    have hdown : Tendsto (fun i : ℤ => p.val.2 (i : ℝ)) atBot atBot :=
      hbot.comp (tendsto_intCast_atBot_iff.2 tendsto_id)
    obtain ⟨iHi, hiHi⟩ := (hup.eventually_ge_atTop
      (yc + b + ρ - (g.s : ℝ) * ((j : ℝ) - ρ))).exists
    obtain ⟨iLo, hiLo⟩ := (hdown.eventually_le_atBot
      (yc - b - ρ - (g.s : ℝ) * ((j : ℝ) + ρ))).exists
    refine ⟨(iLo : ℝ), (iHi : ℝ), ?_, ?_⟩
    · rw [walkPoint_intCast, hT1, uy_one]
      have h1 := abs_le.1 (hs iLo).1
      have h2 := abs_le.1 (hs iLo).2
      nlinarith [mul_le_mul_of_nonneg_left h1.2 hs0.le]
    · rw [walkPoint_intCast, hT1, uy_one]
      have h1 := abs_le.1 (hs iHi).1
      have h2 := abs_le.1 (hs iHi).2
      nlinarith [mul_le_mul_of_nonneg_left h1.1 hs0.le]
  have hbox : ∀ y ∈ γ'.support, yc - b < tEquiv g n (toPlane y) 1 ∧
      tEquiv g n (toPlane y) 1 < yc + b := by
    intro y hy
    obtain ⟨m, hm1, hm2, rfl⟩ := hγ' y hy
    have := abs_le.1 (hband m hm1 hm2)
    rw [hT1]
    constructor <;> linarith [this.1, this.2]
  obtain ⟨y, hy, u, hu⟩ := wall_crossing (tEquiv g n) 0 1 (by decide) (j : ℝ) ρ (yc - b) (yc + b) p
    hstrip hspan γ' hbox (by rw [hT0]; exact hleft) (by rw [hT0]; exact hright)
  obtain ⟨m, hm1, hm2, rfl⟩ := hγ' y hy
  exact ⟨m, hm1, hm2, u, hu⟩

/-! ### The first meeting with the next wall -/

/-- The first meeting with the next `B`-wall ends a slice with the conditions of an admissible
crossing, given the
tracking strips `ρ = 2r + ε` of all walls, where `ρ + 4 d ϱ < b_back`. -/
theorem core (g : RoadGeometry f) (n : ℕ+) (ϱ ε : ℝ) (hϱ : 0 < ϱ) (hε : 0 < ε)
    (hback : 2 * ((g.s : ℝ) / 1000) + ε + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g)
    (W : ℤ → ParametrizedWalk)
    (hs : ∀ j u : ℤ, |abPos g n ((W j).val.1 u) 0 - (j : ℝ)| ≤ 2 * ((g.s : ℝ) / 1000) + ε ∧
      |abPos g n ((W j).val.1 u) 1 - (W j).val.2 (u : ℝ)| ≤ 2 * ((g.s : ℝ) / 1000) + ε)
    {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (i₀ c' : ℕ) (w w' a₀ a' kk : ℤ) (hic : i₀ < c')
    (hc : c' < γ.support.length)
    (ha₀ : (W w).val.1 a₀ = γ.support.getD i₀ 0) (ha' : (W w').val.1 a' = γ.support.getD c' 0)
    (hw : w + 2 ≤ w')
    (hband : ∀ k, i₀ ≤ k → k ≤ c' →
      |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤
        bandWidth g / 2)
    (hdraw : ∀ k k', i₀ ≤ k → k ≤ k' → k' ≤ c' →
      abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) :
    ∃ (j₁ : ℕ) (b : ℤ), i₀ < j₁ ∧ j₁ < c' ∧ (W (w + 1)).val.1 b = γ.support.getD j₁ 0 ∧
      (∀ k, i₀ ≤ k → k ≤ j₁ →
        |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤
            bandWidth g ∧
          ((w : ℤ) : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤
            uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ∧
          uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ≤
            (((w : ℤ) : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance g) ∧
      (∀ k k', i₀ ≤ k → k ≤ k' → k' ≤ j₁ →
        uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 - backAllowance g ≤
          uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k' 0)) 0) := by
  classical
  have hs0 := s_pos' g
  have hs1 := s_lt' g
  have hd0 := d_pos g
  have hbb : backAllowance g = (g.s : ℝ) / 20 := rfl
  have hbw : bandWidth g = (g.s : ℝ) / 50 := rfl
  set ρ : ℝ := 2 * ((g.s : ℝ) / 1000) + ε with hρ
  set d : ℝ := 1 - (g.s : ℝ) ^ 2 with hd
  have hd1 : d ≤ 1 := by rw [hd]; nlinarith
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hdϱ : 0 < d * ϱ := mul_pos hd0 hϱ
  have hρb : ρ + 4 * d * ϱ < backAllowance g := by rw [hρ]; linarith
  have hρ2 : ρ < 1 / 2 := by nlinarith
  have hbandpos : 0 < bandWidth g := by rw [hbw]; positivity
  -- the coordinates of the vertices of the walks
  have hξ₀ : ∀ j : ℤ, ∀ u : ℤ, (j : ℝ) - ρ ≤ abPos g n ((W j).val.1 u) 0 ∧
      abPos g n ((W j).val.1 u) 0 ≤ (j : ℝ) + ρ := fun j u => by
    have := abs_le.1 (hs j u).1
    constructor <;> linarith [this.1, this.2]
  have hi₀ := hξ₀ w a₀
  have hc₀ := hξ₀ w' a'
  rw [ha₀] at hi₀
  rw [ha'] at hc₀
  have hw' : ((w : ℝ) + 2) ≤ (w' : ℝ) := by exact_mod_cast hw
  -- the first meeting
  have hexists : ∃ k, i₀ ≤ k ∧ k ≤ c' ∧ ∃ b : ℤ, (W (w + 1)).val.1 b = γ.support.getD k 0 := by
    have := meets_wall g n ρ (W (w + 1)) (w + 1) (hs (w + 1)) γ hic.le hc
      (rowHeight g kk) (bandWidth g) hbandpos (fun m hm1 hm2 => hband m hm1 hm2)
      (by push_cast; linarith [hi₀.2]) (by push_cast; linarith [hc₀.1])
    exact this
  obtain ⟨j₁, ⟨hj1, hj2, b, hb⟩, hmin⟩ : ∃ j₁ : ℕ,
      (i₀ ≤ j₁ ∧ j₁ ≤ c' ∧ ∃ b : ℤ, (W (w + 1)).val.1 b = γ.support.getD j₁ 0) ∧
      ∀ m, m < j₁ → ¬ (i₀ ≤ m ∧ m ≤ c' ∧ ∃ b : ℤ, (W (w + 1)).val.1 b = γ.support.getD m 0) :=
    ⟨Nat.find hexists, Nat.find_spec hexists, fun m hm => Nat.find_min hexists hm⟩
  have hb₀ := hξ₀ (w + 1) b
  rw [hb] at hb₀
  push_cast at hb₀
  have hij : i₀ < j₁ := by
    refine lt_of_le_of_ne hj1 fun h => ?_
    rw [← h] at hb₀
    linarith [hb₀.1, hi₀.2]
  have hjc : j₁ < c' := by
    refine lt_of_le_of_ne hj2 fun h => ?_
    rw [h] at hb₀
    linarith [hb₀.2, hc₀.1]
  -- the right bound before the first meeting
  have hright : ∀ k, i₀ ≤ k → k ≤ j₁ →
      abPos g n (γ.support.getD k 0) 0 ≤ (w : ℝ) + 1 + ρ := by
    intro k hk1 hk2
    rcases hk2.lt_or_eq with hlt | rfl
    · by_contra hcon
      rw [not_le] at hcon
      obtain ⟨m, hm1, hm2, u, hu⟩ := meets_wall g n ρ (W (w + 1)) (w + 1) (hs (w + 1)) γ hk1
        (by omega) (rowHeight g kk) (bandWidth g) hbandpos
        (fun m hm1 hm2 => hband m hm1 (by omega))
        (by push_cast; linarith [hi₀.2]) (by push_cast; linarith)
      exact hmin m (by omega) ⟨hm1, by omega, u, hu⟩
    · exact hb₀.2
  have hleft : ∀ k, i₀ ≤ k → k ≤ c' →
      (w : ℝ) - ρ - 4 * ϱ ≤ abPos g n (γ.support.getD k 0) 0 := fun k hk1 hk2 => by
    linarith [hdraw i₀ k le_rfl hk1 hk2, hi₀.1]
  refine ⟨j₁, b, hij, hjc, hb, ?_, ?_⟩
  · intro k hk1 hk2
    have hk3 : k ≤ c' := by omega
    have h1 := hleft k hk1 hk3
    have h2 := hright k hk1 hk2
    have hbk := hband k hk1 hk3
    rw [uy_zero]
    refine ⟨hbk.trans (by linarith), ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h1 hd0.le, mul_le_of_le_one_left hρpos.le hd1]
    · nlinarith [mul_le_mul_of_nonneg_left h2 hd0.le, mul_le_of_le_one_left hρpos.le hd1]
  · intro k k' hk1 hk2 hk3
    have h := hdraw k k' hk1 hk2 (by omega)
    rw [uy_zero, uy_zero]
    nlinarith [mul_le_mul_of_nonneg_left h hd0.le]

end AhlbergHoffman.Strict.Improvement.WallStepAux
