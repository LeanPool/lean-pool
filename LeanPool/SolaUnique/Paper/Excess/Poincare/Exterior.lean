/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Charts
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Density

/-! # Poincare: Exterior -/

public section

open MeasureTheory
open scoped NNReal

namespace PLaplace.Paper

private theorem finite_radius {ι : Type*} (F : Finset ι) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ i ∈ F, d ≤ r i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert i F hi ih =>
      obtain ⟨d, hd, hd₁, hF⟩ := ih
      refine ⟨min d (r i), lt_min hd (hr i), (min_le_left ..).trans hd₁, ?_⟩
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact min_le_right ..
      · exact (min_le_left ..).trans (hF j hj)

/-- Shrinking the chart neighborhoods along a compact boundary gives a uniform radius
for balls centered at the preimages of its points. -/
private theorem uniform_chart_radius {n : ℕ} {ι : Type*} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K)
    (Ψ : ι → OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))
    (hcover : K ⊆ ⋃ j, (Ψ j).target) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ x ∈ K, ∃ j, x ∈ (Ψ j).target ∧
        (euclidBall ((Ψ j).symm x) d : Set (Fin n → ℝ)) ⊆ (Ψ j).source := by
  classical
  have hlocal (x : K) : ∃ j y r, 0 < r ∧ Ψ j y = x.val ∧ y ∈ (Ψ j).source ∧
      (euclidBall y (r + r) : Set (Fin n → ℝ)) ⊆ (Ψ j).source := by
    obtain ⟨j, hx⟩ := Set.mem_iUnion.1 (hcover x.property)
    obtain ⟨t, ht, htB⟩ :=
      exists_euclidBall_sub (Ψ j).open_source ((Ψ j).map_target hx)
    exact ⟨j, (Ψ j).symm x, t / 2, by positivity, (Ψ j).right_inv hx,
      (Ψ j).map_target hx, (euclidBall_mono _ (by linarith)).trans htB⟩
  choose j y r hr heq _hy hball using hlocal
  let U (x : K) := (Ψ (j x)) '' (euclidBall (y x) (r x) : Set (Fin n → ℝ))
  have hsmall (x : K) : (euclidBall (y x) (r x) : Set (Fin n → ℝ)) ⊆ (Ψ (j x)).source :=
    (euclidBall_mono _ (by linarith [hr x])).trans (hball x)
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U
    (fun x => (Ψ (j x)).isOpen_image_of_subset_source (euclidBall _ _).isOpen (hsmall x))
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, ⟨_, mem_euclidBall_self _ (hr _), heq _⟩⟩)
  obtain ⟨d, hd, hd₁, hFd⟩ := finite_radius F r hr
  refine ⟨d, hd, hd₁, fun x hx => ?_⟩
  rcases Set.mem_iUnion.1 (hF hx) with ⟨z, hz⟩
  rcases Set.mem_iUnion.1 hz with ⟨hzF, u, hu, rfl⟩
  have huS := hsmall z hu
  refine ⟨j z, (Ψ (j z)).map_source huS, ?_⟩
  rw [(Ψ (j z)).left_inv huS]
  exact (euclidBall_sub hu (by linarith [hFd z hzF])).trans (hball z)

private theorem halfBall_volume {k : ℕ} (y : Fin (k + 1) → ℝ)
    (hy : y (Fin.last k) = 0) {r t : ℝ} (hr : 0 < r) (hrt : (↑(k + 1) : ℝ) * r < t) :
    ENNReal.ofReal (r ^ (k + 1)) ≤
      volume ((euclidBall y t : Set (Fin (k + 1) → ℝ)) ∩ {z | z (Fin.last k) < 0}) := by
  let a (i : Fin (k + 1)) := if i = Fin.last k then y i - r else y i
  have ha (i : Fin (k + 1)) : y i - r ≤ a i ∧ a i ≤ y i := by
    dsimp [a]
    split_ifs <;> constructor <;> linarith
  rw [← X7_volume_box a hr.le]
  refine measure_mono fun z hz => ⟨?_, ?_⟩
  · rw [mem_euclidBall_iff]
    exact (X7_len_le_box hr.le ha hz).trans_lt hrt
  · have hlast := (hz (Fin.last k) (Set.mem_univ _)).2
    simpa [a, hy] using hlast

/-- `lem:poincare#exterior`. A single positive radius and a single
density constant from the boundary charts work at every boundary point. -/
theorem lem_poincare.exterior {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) :
    ∃ C s₀ : ℝ, 1 ≤ C ∧ 0 < s₀ ∧ s₀ ≤ 1 ∧
      ∀ (s : ℝ), 0 < s → s ≤ s₀ → ∀ x ∈ frontier (Ω : Set (Fin n → ℝ)),
        ENNReal.ofReal (C⁻¹ * s ^ n) ≤
          volume ((euclidBall x s : Set (Fin n → ℝ)) \ closure (Ω : Set (Fin n → ℝ))) := by
  classical
  rcases n with _ | k
  · refine ⟨1, 1, le_rfl, one_pos, le_rfl, fun _ _ _ x hx => ?_⟩
    exact False.elim (by
      rcases (Ω : Set (Fin 0 → ℝ)).eq_empty_or_nonempty with h | h
      · simp [h] at hx
      · simp [Subsingleton.eq_univ_of_nonempty h] at hx)
  obtain ⟨m, Ψ, hcover, hchart⟩ := eq_charts Ω hΩb hΩc hΩL
  choose hsrc lip _hplus hzero hminus using hchart
  choose L₁ L₂ hL using lip
  let A : ℝ≥0 := 1 + ∑ j : Fin m, (L₁ j + L₂ j)
  have hA₁ : (1 : ℝ) ≤ A := by exact_mod_cast (le_add_of_nonneg_right (show 0 ≤ ∑ j : Fin m,
    (L₁ j + L₂ j) from zero_le) : (1 : ℝ≥0) ≤ A)
  have hA : 0 < (A : ℝ) := by linarith
  have hLip (j : Fin m) : LipPair (Ψ j) A A := by
    have hsum : L₁ j + L₂ j ≤ ∑ i : Fin m, (L₁ i + L₂ i) :=
      Finset.single_le_sum (f := fun i => L₁ i + L₂ i) (fun _ _ => zero_le) (Finset.mem_univ j)
    have hsumA : L₁ j + L₂ j ≤ A := hsum.trans (le_add_of_nonneg_left (zero_le))
    exact ⟨fun x hx y hy => ((hL j).1 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_self_add.trans hsumA)) (len_nonneg _)),
      fun x hx y hy => ((hL j).2 x hx y hy).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_add_self.trans hsumA)) (len_nonneg _))⟩
  have hK : IsCompact (frontier (Ω : Set (Fin (k + 1) → ℝ))) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨d, hd, hd₁, hdChart⟩ := uniform_chart_radius hK Ψ hcover
  let M : ℝ := A * ↑(k + 1) + 1
  have hM₁ : 1 ≤ M := by dsimp [M]; exact le_add_of_nonneg_left (by positivity)
  have hM : 0 < M := by linarith
  have hBase : 1 ≤ 2 * M ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM₁)
  refine ⟨(2 * M ^ 2) ^ (k + 1), d, one_le_pow₀ hBase, hd, hd₁, fun s hs hsd x hx => ?_⟩
  obtain ⟨j, hj, hjB⟩ := hdChart x hx
  let y := (Ψ j).symm x
  have hy : y ∈ (Ψ j).source := (Ψ j).map_target hj
  have hyx : Ψ j y = x := (Ψ j).right_inv hj
  have hy₀ : y (Fin.last k) = 0 := by
    have hx' : x ∈ (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) := ⟨hj, hx⟩
    rw [← hzero j] at hx'
    obtain ⟨z, hz, hzx⟩ := hx'
    have hzS : z ∈ (Ψ j).source := (hsrc j).symm ▸ hz.1
    change (Ψ j).symm x (Fin.last k) = 0
    rw [← hzx, (Ψ j).left_inv hzS]
    exact hz.2
  let H : Set (Fin (k + 1) → ℝ) :=
    (euclidBall y (s / A) : Set (Fin (k + 1) → ℝ)) ∩ {z | z (Fin.last k) < 0}
  have hHS : H ⊆ (Ψ j).source :=
    Set.inter_subset_left.trans ((euclidBall_mono _
      ((div_le_self hs.le hA₁).trans hsd)).trans hjB)
  let E := (euclidBall x s : Set (Fin (k + 1) → ℝ)) \ closure (Ω : Set (Fin (k + 1) → ℝ))
  have hHE : Ψ j '' H ⊆ E := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · change len (Ψ j z - x) < s
      rw [← hyx]
      exact ((hLip j).1 z (hHS hz) y hy).trans_lt
        ((mul_lt_mul_of_pos_left hz.1 hA).trans_eq (mul_div_cancel₀ _ hA.ne'))
    · have hmem : Ψ j z ∈ (Ψ j).target \ closure (Ω : Set (Fin (k + 1) → ℝ)) := by
        rw [← hminus j]
        exact ⟨z, ⟨hsrc j ▸ hHS hz, hz.2⟩, rfl⟩
      exact hmem.2
  have hrs : (↑(k + 1) : ℝ) * (s / 2 / M) < s / A := by
    rw [lt_div_iff₀ hA]
    have hlt : (A : ℝ) * ↑(k + 1) < M := by dsimp [M]; linarith
    calc (↑(k + 1) : ℝ) * (s / 2 / M) * A = ((A : ℝ) * ↑(k + 1)) * (s / 2 / M) := by ring
      _ < M * (s / 2 / M) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = s / 2 := by field_simp
      _ < s := by linarith
  have hbound : ENNReal.ofReal ((s / 2 / M) ^ (k + 1)) ≤
      ((A * ↑(k + 1) : ℝ≥0) : ENNReal) ^ (k + 1) * volume E :=
    (halfBall_volume y hy₀ (by positivity) hrs).trans
    ((X7_volume_le_image (hLip j) hHS).trans
      (by gcongr))
  have hreal := X7_final_alg hM₁ hs (le_refl (s / 2))
    (X7_toReal_bound (show (A : ℝ) * ↑(k + 1) ≤ M by dsimp [M]; linarith)
      (by positivity) (X7_volume_ne_top x s Set.sdiff_subset) hbound)
  exact (ENNReal.ofReal_le_iff_le_toReal (X7_volume_ne_top x s Set.sdiff_subset)).2 hreal

end PLaplace.Paper

end
