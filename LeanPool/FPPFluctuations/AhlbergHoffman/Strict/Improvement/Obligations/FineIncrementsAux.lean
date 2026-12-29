/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FineIncrementsAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPath
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.UnmarkedPieceCost

/-!
# The fine increments of the comparison path

The pieces of the fine exit partition of the comparison path lie in the enlargement of their
starting cells. Summing the
lower bounds of the cost of the pieces (`unmarkedPieceCost`) gives the upper bound on `∑ μ(z_i)`;
the number of pieces
starting in marked cells is controlled by `marksOnPath`.

* `mark_facts`: the structure of the fine marks.
* `piece_bound`: the lower bound of the cost of a piece in terms of its displacement.
-/

@[expose] public section

open AhlbergHoffman SimpleGraph

namespace AhlbergHoffman.Strict.Improvement.FineIncrementsAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### Telescoping -/

/-- The costs of consecutive pieces add up. -/
theorem sum_segmentCost_range (ω : Config) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (p : ℕ → ℕ) (k : ℕ)
    (hp : ∀ i, i < k → p i ≤ p (i + 1)) :
    ∑ i ∈ Finset.range k, segmentCost ω γ (p i) (p (i + 1)) = segmentCost ω γ (p 0) (p k) := by
  induction k with
  | zero => simp [segmentCost_self]
  | succ k ih =>
    have h0 : p 0 ≤ p k := by
      have : ∀ j, j ≤ k → p 0 ≤ p j := by
        intro j hj
        induction j with
        | zero => exact le_rfl
        | succ j ihj => exact (ihj (by omega)).trans (hp j (by omega))
      exact this k le_rfl
    rw [Finset.sum_range_succ, ih (fun i hi => hp i (by omega)),
      AdmissibleSubwalkAux.segmentCost_add ω γ (p 0) (p k) (p (k + 1)) h0 (hp k (by omega))]

/-- The cost of the whole walk is the cost of its slice from `0` to its length. -/
theorem segmentCost_full (ω : Config) {z : ℤ × ℤ} (γ : grid.Walk 0 z) :
    segmentCost ω γ 0 γ.length = (walkCost ω γ : ℝ) := by
  unfold segmentCost walkCost
  rw [← γ.length_darts, Nat.sub_zero, List.drop_zero, List.take_length]
  simp [NNReal.coe_list_sum, List.map_map, Function.comp_def]

/-! ### The fine marks -/

/-- The structure of the fine marks of a walk from `0`: the first mark is `0`, the marks increase,
consecutive marks are at
distance `≥ ρ`, the vertices between two consecutive marks are at distance `< ρ` from the first of
  them, and so are the vertices
after the last mark. -/
theorem mark_facts (g : RoadGeometry f) (n : ℕ+) (ρ : ℝ) {y : ℤ × ℤ} (γ : grid.Walk 0 y) {r : ℕ} {m
: ℕ → ℕ}
    (hm : ∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) (hnone : exitMark g n ρ γ (r + 1) = none) :
    m 0 = 0 ∧ (∀ i, i ≤ r → m i < γ.support.length) ∧ (∀ i, i < r → m i < m (i + 1)) ∧
    (∀ i, i < r →
      ρ ≤ abDist g n (γ.support.getD (m i) 0) (γ.support.getD (m (i + 1)) 0)) ∧
    (∀ i, i < r → ∀ k, m i < k → k < m (i + 1) →
      abDist g n (γ.support.getD (m i) 0) (γ.support.getD k 0) < ρ) ∧
    (∀ k, m r < k → k < γ.support.length →
      abDist g n (γ.support.getD (m r) 0) (γ.support.getD k 0) < ρ) := by
  have step : ∀ i, i < r → m i < m (i + 1) ∧ m (i + 1) < γ.support.length ∧
      ρ ≤ abDist g n (γ.support.getD (m i) 0) (γ.support.getD (m (i + 1)) 0) ∧
      ∀ k, m i < k → k < m (i + 1) →
        abDist g n (γ.support.getD (m i) 0) (γ.support.getD k 0) < ρ := by
    intro i hi
    obtain ⟨t, ht, h1, h2, h3, h4⟩ := exitMark_succ_spec g n ρ γ (hm (i + 1) (by omega))
    have htm : t = m i := by
      have := hm i (by omega)
      rw [ht] at this
      exact Option.some.inj this
    subst htm
    exact ⟨h1, h2, h3, h4⟩
  have hm0 : m 0 = 0 := by
    have := hm 0 (Nat.zero_le _)
    rw [exitMark_zero] at this
    exact (Option.some.inj this).symm
  refine ⟨hm0, ?_, fun i hi => (step i hi).1, fun i hi => (step i hi).2.2.1,
    fun i hi => (step i hi).2.2.2, ?_⟩
  · intro i hi
    cases i with
    | zero => rw [hm0]; simp
    | succ j => exact (step j (by omega)).2.1
  · intro k hk1 hk2
    by_contra hcon
    push Not at hcon
    have hex : ∃ s, m r < s ∧ s < γ.support.length ∧
        ρ ≤ abDist g n (γ.support.getD (m r) 0) (γ.support.getD s 0) := ⟨k, hk1, hk2, hcon⟩
    simp only [exitMark, hm r le_rfl, Option.bind_some, hex, ↓reduceDIte] at hnone
    cases hnone

/-! ### Pieces and windows -/

/-- Every vertex of a piece, up to its end, is within `ρ + M / n` of its start, when every vertex
before the end is within
`ρ`. -/
theorem abDist_le_of_forall_le (g : RoadGeometry f) (n : ℕ+) {y : ℤ × ℤ} (γ : grid.Walk 0 y) {t s :
ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hts : t ≤ s) (hs : s < γ.support.length)
    (h : ∀ k, t ≤ k → k < s → abDist g n (γ.support.getD t 0) (γ.support.getD k 0) ≤ ρ) :
    ∀ k, t ≤ k → k ≤ s →
      abDist g n (γ.support.getD t 0) (γ.support.getD k 0) ≤ ρ + MarksOnPathAux.stepConst g / (n :
      ℝ) := by
  intro k htk hks
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hstep : 0 ≤ MarksOnPathAux.stepConst g / (n : ℝ) := by
    have := MarksOnPathAux.stepConst_pos g
    positivity
  rcases lt_or_eq_of_le hks with hlt | rfl
  · linarith [h k htk hlt]
  · rcases lt_or_eq_of_le hts with hts' | rfl
    · have h1 := h (k - 1) (by omega) (by omega)
      have h2 := MarksOnPathAux.abDist_step_le g n (MarksOnPathAux.adj_getD γ (i := k - 1) (by
      omega))
      have e : k - 1 + 1 = k := by omega
      rw [e] at h2
      have h3 := MarksOnPathAux.abDist_triangle g n (γ.support.getD t 0) (γ.support.getD (k - 1) 0)
        (γ.support.getD k 0)
      linarith
    · rw [abDist_self]
      linarith

/-- A vertex within `CK` of a vertex `u` lies in the enlargement of the cell of `u`. -/
theorem inWindow_of_abDist_le (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (u v : ℤ × ℤ)
    (h : abDist g n u v ≤ (CK : ℝ)) : inWindow g n CK (cellOf g n u) v := by
  intro i
  have h1 := cellOf_spec g n u i
  have h2 : |abPos g n v i - abPos g n u i| ≤ (CK : ℝ) := by
    have := norm_le_pi_norm (abPos g n v - abPos g n u) i
    rw [Real.norm_eq_abs] at this
    exact this.trans h
  rw [abs_le] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The `(A,B)` coordinates of a scaled displacement are the difference of the scaled positions. -/
theorem abCoord_displacement (g : RoadGeometry f) (n : ℕ+) (u v : ℤ × ℤ) :
    abCoord g ((1 / (n : ℝ)) • (toPlane v - toPlane u)) = abPos g n v - abPos g n u := by
  ext i
  simp only [abPos, smul_sub, MarksOnPathAux.abCoord_sub, Pi.sub_apply]

/-- A seminorm of a positive multiple. -/
theorem mu_smul_inv (μ : PlaneNorm) (n : ℕ+) (x : Plane) :
    (n : ℝ) * μ.val ((1 / (n : ℝ)) • x) = μ.val x := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

open Classical in
/-- The lower bound of the cost of a piece of a walk, whose vertices all lie within `CK` of its
starting vertex, in terms of the
`μ`-length of its displacement. -/
theorem piece_bound (μ : PlaneNorm) (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (ω :
Config)
    {Cμ : ℝ} (hCμ0 : 0 ≤ Cμ) (hCμ : ∀ x : Plane, μ.val x ≤ Cμ * ‖abCoord g x‖) {y : ℤ × ℤ} (γ :
    grid.Walk 0 y)
    {t s : ℕ} (hts : t ≤ s) (hs : s < γ.support.length)
    (hwin : ∀ k, t ≤ k → k ≤ s → abDist g n (γ.support.getD t 0) (γ.support.getD k 0) ≤ (CK : ℝ)) :
    μ.val (toPlane (γ.support.getD s 0) - toPlane (γ.support.getD t 0)) ≤
      segmentCost ω γ t s + (n : ℝ) ^ (9 / 10 : ℝ) +
        (if IsMarkedCell g n CK (cellOf g n (γ.support.getD t 0)) ω then (n : ℝ) * (Cμ * (CK : ℝ))
        else 0) := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hpow : 0 ≤ (n : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_nonneg hn.le _
  by_cases hmk : IsMarkedCell g n CK (cellOf g n (γ.support.getD t 0)) ω
  · simp only [hmk, ↓reduceIte]
    have h1 : μ.val ((1 / (n : ℝ)) • (toPlane (γ.support.getD s 0) - toPlane (γ.support.getD t 0)))
        ≤
        Cμ * (CK : ℝ) := by
      refine (hCμ _).trans ?_
      rw [abCoord_displacement]
      exact mul_le_mul_of_nonneg_left (hwin s hts le_rfl) hCμ0
    have h2 := mu_smul_inv μ n (toPlane (γ.support.getD s 0) - toPlane (γ.support.getD t 0))
    have h3 := segmentCost_nonneg ω γ t s
    nlinarith
  · simp only [hmk, ↓reduceIte]
    have := unmarkedPieceCost μ f g n CK (cellOf g n (γ.support.getD t 0)) ω γ t s hts hs hmk
      (fun k hk1 hk2 => inWindow_of_abDist_le g n CK _ _ (hwin k hk1 hk2))
    linarith

end AhlbergHoffman.Strict.Improvement.FineIncrementsAux
