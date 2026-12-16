/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Fast.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.Fast.Net
import LeanPool.FPPFluctuations.Fast.RouteCost
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean

/-! # The fast-ball event (growth.tex l.447–459)

The routes join a finite net in the unit disk. Small parallel shifts separate their
supporting lines. Partition each shifted route into equal cells, trim their ends,
and discard cells meeting another supporting line. At large dilation the retained
cells have disjoint fixed-width tubes, with independent favorable events.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set Metric
open FPPFluctuations.Strip FPPFluctuations.Record FPPFluctuations.Slab
open scoped ENNReal

namespace FPPFluctuations.Fast

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem fast_routes_event_eventually {ι : Type} [Fintype ι] (X : Setting.{u} 1)
    {M s b k : ℝ} (hM : X.IsUpperBound M) (hM0 : 0 ≤ M) (hs : 0 < s) (hk : k ≤ 1)
    {G : Set X.Ω} (hG : MeasurableSet[X.info (rectE1 s b)] G) (hp : 0 < X.P G)
    (hc : ∀ᵐ ω ∂X.P, ω ∈ G → X.passTime ω 0 (s • e₁) ≤ (1 - k) * s)
    (a d : ι → Pt 1) (had : ∀ i, a i ≠ d i)
    (hline : Function.Injective fun i => line[ℝ, a i, d i])
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (ha : ∀ i, ‖a i‖ ≤ 1 - ε / 2) (hd : ∀ i, ‖d i‖ ≤ 1 - ε / 2)
    {N : ℕ} (hN : 0 < N) (hcard : (Fintype.card ι : ℝ) / N ≤ ε) :
    ∀ᶠ r : ℝ in atTop, ∃ E : Set X.Ω, MeasurableSet[X.info (closedBall 0 r)] E ∧
      0 < X.P E ∧ ∀ᵐ ω ∂X.P, ω ∈ E → ∀ i,
        X.passTime ω (r • a i) (r • d i) ≤
          (1 - k) * (r * dist (a i) (d i)) + 6 * ε * M * r + (N : ℝ) * M * s := by
  classical
  let J := {ij : ι × Fin N // FastCellClear a d N ε ij.1 ij.2}
  let u (j : J) := AffineMap.lineMap (a j.val.1) (d j.val.1) (fastCellLeft N j.val.2 ε)
  let v (j : J) := AffineMap.lineMap (a j.val.1) (d j.val.1) (fastCellRight N j.val.2 ε)
  have heq (j : J) : segment ℝ (u j) (v j) = fastCell (a j.val.1) (d j.val.1) N j.val.2 ε :=
    (fast_cell_eq_segment _ _ hε').symm
  have hdisj : Pairwise (Function.onFun Disjoint fun j => segment ℝ (u j) (v j)) := by
    intro i j hij
    change Disjoint (segment ℝ (u i) (v i)) (segment ℝ (u j) (v j))
    rw [heq, heq]
    exact fast_clear_cells_disjoint a d had hN hε hij
  have hmargin (j : J) : ‖u j‖ ≤ 1 - ε / 2 ∧ ‖v j‖ ≤ 1 - ε / 2 := by
    have hsub := fast_cell_subset_segment j.val.2.isLt hε.le (a := a j.val.1) (d := d j.val.1)
    have hseg : segment ℝ (u j) (v j) ⊆ closedBall 0 (1 - ε / 2) := by
      rw [heq]
      exact hsub.trans ((convex_closedBall _ _).segment_subset
        (mem_closedBall_zero_iff.mpr (ha j.val.1)) (mem_closedBall_zero_iff.mpr (hd j.val.1)))
    exact ⟨mem_closedBall_zero_iff.mp (hseg (left_mem_segment ℝ _ _)),
      mem_closedBall_zero_iff.mp (hseg (right_mem_segment ℝ _ _))⟩
  filter_upwards [fast_tubes_disjoint_eventually u v hdisj b,
    eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (b / (ε / 2))]
    with r hdis hr hbr
  let T (j : J) := fastSegmentTube (r • u j) (r • v j) b
  have hT (j : J) : T j ⊆ closedBall 0 r :=
    fast_tube_subset_ball hr (hmargin j).1 (hmargin j).2
      ((div_le_iff₀ (by positivity)).mp hbr)
  choose A hA hpos hcost using fun j : J =>
    exists_fast_segment_event X hM hM0 hs hk hG hp hc (r • u j) (r • v j)
  refine ⟨⋂ j, A j, MeasurableSet.iInter (fun j => X.info_mono (hT j) _ (hA j)),
    fast_intersection_pos X T (fun j => (fast_isCompact_segmentTube _ _ _).isClosed)
      (fun j => fast_convex_segmentTube _ _ _)
      (fun i j hij => (hdis hij).mono interior_subset interior_subset) A hA hpos, ?_⟩
  filter_upwards [ae_all_iff.mpr hcost] with ω hω hmem i
  have h := fast_route_cost X hM hM0 hs.le hk a d had hline hN hε hε' hcard hr ω i
    (fun j hj => hω ⟨(i, j), hj⟩ (mem_iInter.mp hmem _))
  have hdist : dist (a i) (d i) ≤ 2 := by
    have htri := dist_triangle (a i) 0 (d i)
    rw [dist_zero_right, dist_zero_left] at htri
    linarith only [htri, ha i, hd i, hε]
  have hlarge := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hr)
    (show 0 ≤ 3 * ε * M by positivity)
  linarith only [h, hlarge]

private theorem fast_attach_endpoints (X : Setting.{u} 1) {M k D E : ℝ}
    (hM : X.IsUpperBound M) (hM0 : 0 ≤ M) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (ω : X.Ω) (x y u v : Pt 1) (hD : dist x u + dist v y ≤ D)
    (hE : X.passTime ω u v ≤ (1 - k) * dist u v + E) :
    X.passTime ω x y ≤ (1 - k) * dist x y + (M + 1) * D + E := by
  have h₁ := Infra.TimeConstant.setting_passTime_triangle X ω x u y
  have h₂ := Infra.TimeConstant.setting_passTime_triangle X ω u v y
  have hx := fast_passTime_le_dist X hM ω x u
  have hy := fast_passTime_le_dist X hM ω v y
  have hd := dist_triangle4 u x y v
  rw [dist_comm u x, dist_comm y v] at hd
  have hd' := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hk1)
  have hD0 := (add_nonneg dist_nonneg dist_nonneg).trans hD
  have hDM := mul_le_mul_of_nonneg_left hD (by linarith only [hM0, hk1] : 0 ≤ M + (1 - k))
  have hDk := mul_nonneg hk0 hD0
  linarith only [h₁, h₂, hx, hy, hE, hd', hDM, hDk]

/-- **Lemma `fast`** (l.248–253), at the origin. -/
theorem exists_fastEvent_of_condS (m M : ℝ) (X : Setting.{u} 1) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ δ : ℝ, 0 < δ → ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r →
      ∃ G : Set X.Ω, IsFastEvent X κ δ r 0 G ∧ 0 < X.P G := by
  classical
  have hM : X.IsUpperBound M := fun ω x => (hX ω x).2
  obtain ⟨ω₀, -⟩ := (Eventually.of_forall (fun _ : X.Ω => True.intro) :
    ∀ᵐ _ω ∂X.P, True).exists
  have hM0 : 0 ≤ M := hm.le.trans ((hX ω₀ 0).1.trans (hM ω₀ 0))
  obtain ⟨s, b, k₀, hs, _, hk₀, G, hG, hp, hc₀⟩ := exists_fast_rectangle_event X hM hS
  let k := min k₀ (1 / 2)
  have hk : 0 < k := lt_min hk₀ (by norm_num)
  have hk1 : k ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hc : ∀ᵐ ω ∂X.P, ω ∈ G → X.passTime ω 0 (s • e₁) ≤ (1 - k) * s :=
    hc₀.mono fun _ hω hmem => (hω hmem).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) hs.le)
  refine ⟨k, hk, ?_⟩
  intro δ hδ
  let ε := min (1 / 4) (δ / (40 * (M + 1)))
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he' : ε ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have heδ : ε * (40 * (M + 1)) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨S, hSball, hSnet⟩ := exists_fast_net ε he (he'.trans_lt (by norm_num))
  let I := {p : S × S // p.1 ≠ p.2}
  let x (i : I) := (i.val.1 : Pt 1)
  let y (i : I) := (i.val.2 : Pt 1)
  obtain ⟨w, hw, hline⟩ := exists_fast_route_offsets x y (ε / 2) (by positivity)
  let a (i : I) := x i + w i
  let d (i : I) := y i + w i
  have had (i : I) : a i ≠ d i :=
    fun h => i.property (Subtype.ext (add_right_cancel h))
  have ha (i : I) : ‖a i‖ ≤ 1 - ε / 2 :=
    (norm_add_le _ _).trans (by linarith only [hSball _ i.val.1.property, hw i])
  have hd (i : I) : ‖d i‖ ≤ 1 - ε / 2 :=
    (norm_add_le _ _).trans (by linarith only [hSball _ i.val.2.property, hw i])
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card I : ℝ) / ε)
  have hN0 : (0 : ℝ) < N := (div_nonneg (Nat.cast_nonneg _) he.le).trans_lt hN
  have hN' : 0 < N := by exact_mod_cast hN0
  have hcard : (Fintype.card I : ℝ) / N ≤ ε := (div_le_iff₀ hN0).mpr
    (mul_comm (N : ℝ) ε ▸ ((div_lt_iff₀ he).mp hN).le)
  have hlarge := fast_routes_event_eventually X hM hM0 hs hk1 hG hp hc
    a d had hline he he' ha hd hN' hcard
  let C := 4 * (M + 1) + (N : ℝ) * M * s
  have hevent : ∀ᶠ r : ℝ in atTop, ∃ E : Set X.Ω, IsFastEvent X k δ r 0 E ∧ 0 < X.P E := by
    filter_upwards [hlarge, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (C / (δ / 2))]
      with r hroute hr hCr
    have hεr := mul_le_mul_of_nonneg_right heδ hr.le
    have hCr' := (div_le_iff₀ (by positivity : 0 < δ / 2)).mp hCr
    obtain ⟨E, hE, hEp, hEcost⟩ := hroute
    refine ⟨E, ⟨hE, ?_⟩, hEp⟩
    filter_upwards [hEcost] with ω hω hmem
    have hnetCost (p q : S) :
        X.passTime ω (r • (p : Pt 1)) (r • (q : Pt 1)) ≤
          (1 - k) * dist (r • (p : Pt 1)) (r • (q : Pt 1)) +
            (M + 1) * (ε * r) + (6 * ε * M * r + (N : ℝ) * M * s) := by
      by_cases hpq : p = q
      · subst q
        have hdiag := fast_passTime_le_dist X hM ω (r • (p : Pt 1)) (r • (p : Pt 1))
        rw [dist_self, mul_zero] at hdiag
        exact hdiag.trans (by positivity)
      · let i : I := ⟨(p, q), hpq⟩
        have hdist₁ : dist (r • (p : Pt 1)) (r • a i) ≤ ε / 2 * r := by
          rw [fast_dist_smul hr.le, dist_eq_norm, show (p : Pt 1) - a i = -w i by
            dsimp [a, x, i]; abel, norm_neg, mul_comm (ε / 2) r]
          exact mul_le_mul_of_nonneg_left (hw i).le hr.le
        have hdist₂ : dist (r • d i) (r • (q : Pt 1)) ≤ ε / 2 * r := by
          rw [fast_dist_smul hr.le, dist_eq_norm, show d i - (q : Pt 1) = w i by
            dsimp [d, y, i]; abel, mul_comm (ε / 2) r]
          exact mul_le_mul_of_nonneg_left (hw i).le hr.le
        have hi := hω hmem i
        rw [← fast_dist_smul hr.le] at hi
        exact fast_attach_endpoints X hM hM0 hk.le hk1 ω _ _ (r • a i) (r • d i)
          (by linarith only [hdist₁, hdist₂]) (by linarith only [hi])
    intro u hu v hv
    obtain ⟨p, hpu⟩ := hSnet r hr u (mem_closedBall_zero_iff.mp hu)
    obtain ⟨q, hqv⟩ := hSnet r hr v (mem_closedBall_zero_iff.mp hv)
    have hD : dist u (r • (p : Pt 1)) + dist (r • (q : Pt 1)) v ≤ 4 * ε * r + 4 := by
      rw [dist_comm _ v]
      linarith only [hpu, hqv]
    have ht := fast_attach_endpoints X hM hM0 hk.le hk1 ω u v _ _ hD
      (by linarith only [hnetCost p q] :
        X.passTime ω (r • (p : Pt 1)) (r • (q : Pt 1)) ≤
          (1 - k) * dist (r • (p : Pt 1)) (r • (q : Pt 1)) +
            ((M + 1) * (ε * r) + (6 * ε * M * r + (N : ℝ) * M * s)))
    have hεMr : 0 ≤ ε * M * r := by positivity
    have hε0r : 0 ≤ ε * r := by positivity
    dsimp only [C] at hCr'
    linarith only [ht, hεr, hCr', hεMr, hε0r]
  exact eventually_atTop.mp hevent

end FPPFluctuations.Fast
