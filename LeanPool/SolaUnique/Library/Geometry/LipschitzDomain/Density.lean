/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Defs
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Charts
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls

/-!
# Uniform volume density of a bounded Lipschitz domain

`exists_density_radius`: a bounded open `Ω ⊆ ℝⁿ` with Lipschitz boundary (the frozen
`IsLipschitzDomain`) has uniform interior and exterior volume density for Euclidean balls:
`|B(x, s) ∩ Ω| ≥ c sⁿ` for `x ∈ closure Ω` and `|B(x, s) \ closure Ω| ≥ c sⁿ` for
`x ∈ frontier Ω`, for all `0 < s ≤ 1`.

At a frontier point `z = Ψ y₀` of a chart `Ψ` of `exists_boundary_charts` (`y₀` on the face
`{y_last = 0}` of the cube), a coordinate box of side `r` inside the cube, in the upper (lower)
half and within sup-distance `r` of `y₀` (`X7_exists_corner`) is mapped by `Ψ` into
`B(z, t) ∩ Ω` (`B(z, t) \ closure Ω`) once `A n r < t`. Its image has volume at least
`(A n)⁻ⁿ rⁿ`, since `Ψ.symm` is `A n`-Lipschitz for the sup metric on the image and
`μH[n] = volume` on `Fin n → ℝ` (`X7_volume_le_image`). For `n = 0` the frontier is empty. A
point of `closure Ω` either has a frontier point within `s / 2`, whose ball of radius `s / 2`
lies in `B(x, s)`, or its ball of radius `s / 2` lies in `Ω` by connectedness and contains a
box of side `s / (2M)`. No Lebesgue number is needed: the box is chosen inside the cube
directly.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ContDiff

namespace PLaplace

section X7_helpers

open Set
open scoped ENNReal

theorem X7_len_le_of_abs_le {n : ℕ} (v : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |v i| ≤ r) : len v ≤ n * r := by
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  have hsum : dot v v ≤ (n * r) ^ 2 := by
    unfold dot
    calc ∑ i, v i * v i ≤ ∑ _i : Fin n, r * r :=
          Finset.sum_le_sum fun i _ => by
            rw [← abs_mul_abs_self (v i)]
            exact mul_self_le_mul_self (abs_nonneg _) (h i)
      _ = n * (r * r) := by simp
      _ ≤ (n * r) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hn) (mul_self_nonneg r)]
  unfold len
  calc Real.sqrt (dot v v) ≤ Real.sqrt ((n * r) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = n * r := Real.sqrt_sq (by positivity)

theorem X7_isPreconnected_euclidBall {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    IsPreconnected (euclidBall x r : Set (Fin n → ℝ)) := by
  have hlin : IsLinearMap ℝ
      (fun y : Fin n → ℝ => (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))) :=
    ⟨fun y z => WithLp.toLp_add 2 y z, fun c y => WithLp.toLp_smul 2 c y⟩
  have hset : (euclidBall x r : Set (Fin n → ℝ)) =
      (fun y : Fin n → ℝ => (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))) ⁻¹'
        Metric.ball (WithLp.toLp 2 x) r := by
    ext y
    rw [PLaplace.mem_euclidBall_iff, Set.mem_preimage, Metric.mem_ball, dist_eq_norm,
      ← WithLp.toLp_sub, PLaplace.len_eq_euclideanNorm]
  rw [hset]
  exact ((convex_ball _ _).is_linear_preimage hlin).isPreconnected

theorem X7_volume_ne_top {n : ℕ} (x : Fin n → ℝ) (t : ℝ) {T : Set (Fin n → ℝ)}
    (hT : T ⊆ (euclidBall x t : Set (Fin n → ℝ))) : volume T ≠ ⊤ := by
  have hsub : (euclidBall x t : Set (Fin n → ℝ)) ⊆ Metric.closedBall x t := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((norm_le_len _).trans_lt (PLaplace.mem_euclidBall_iff.1 hy)).le
  exact ((measure_mono (hT.trans hsub)).trans_lt
    Metric.isBounded_closedBall.measure_lt_top).ne

theorem X7_volume_box {n : ℕ} (a : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Set.univ.pi fun i => Set.Ioo (a i) (a i + r)) = ENNReal.ofReal (r ^ n) := by
  rw [Real.volume_pi_Ioo, ENNReal.ofReal_pow hr]
  simp

theorem X7_len_le_box {n : ℕ} {a y₀ y : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i, y₀ i - r ≤ a i ∧ a i ≤ y₀ i)
    (hy : y ∈ Set.univ.pi fun i => Set.Ioo (a i) (a i + r)) : len (y - y₀) ≤ n * r :=
  X7_len_le_of_abs_le _ hr fun i => by
    have h1 := hy i (Set.mem_univ i)
    have h2 := ha i
    rw [Pi.sub_apply, abs_le]
    constructor
    · linarith [h1.1, h2.1]
    · linarith [h1.2, h2.2]

theorem X7_box_subset_cube {n : ℕ} {a : Fin n → ℝ} {r : ℝ}
    (ha : ∀ i, -1 ≤ a i ∧ a i + r ≤ 1) :
    (Set.univ.pi fun i => Set.Ioo (a i) (a i + r)) ⊆
      (openBox (n := n) (fun _ => -1) (fun _ => 1) : Set (Fin n → ℝ)) := by
  intro y hy
  change y ∈ Set.univ.pi fun _ => Set.Ioo (-1 : ℝ) 1
  intro i _
  have h1 := hy i (Set.mem_univ i)
  exact ⟨by linarith [h1.1, (ha i).1], by linarith [h1.2, (ha i).2]⟩

theorem X7_exists_corner {n : ℕ} {y₀ : Fin n → ℝ} (hy₀ : ∀ i, -1 < y₀ i ∧ y₀ i < 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (j : Fin n) (hj : y₀ j = 0) :
    (∃ a : Fin n → ℝ, (∀ i, -1 ≤ a i ∧ a i + r ≤ 1) ∧ (∀ i, y₀ i - r ≤ a i ∧ a i ≤ y₀ i) ∧
        a j = 0) ∧
      ∃ a : Fin n → ℝ, (∀ i, -1 ≤ a i ∧ a i + r ≤ 1) ∧ (∀ i, y₀ i - r ≤ a i ∧ a i ≤ y₀ i) ∧
        a j = -r := by
  refine ⟨⟨fun i => if y₀ i ≤ 0 then y₀ i else y₀ i - r, fun i => ?_, fun i => ?_,
      by simp [hj]⟩,
    ⟨fun i => if y₀ i < 0 then y₀ i else y₀ i - r, fun i => ?_, fun i => ?_, by simp [hj]⟩⟩ <;>
  · have := hy₀ i
    dsimp only
    split_ifs <;> constructor <;> linarith

theorem X7_volume_le_image {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {A : ℝ≥0} (h : LipPair Ψ A A) {S : Set (Fin n → ℝ)} (hS : S ⊆ Ψ.source) :
    volume S ≤ ((A * n : ℝ≥0) : ℝ≥0∞) ^ n * volume (Ψ '' S) := by
  have hlip : LipschitzOnWith (A * n) Ψ.symm (Ψ '' S) := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨y', hy', rfl⟩ := hw'
    have hwt := Ψ.map_source (hS hy)
    have hwt' := Ψ.map_source (hS hy')
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖Ψ.symm (Ψ y) - Ψ.symm (Ψ y')‖ ≤ len (Ψ.symm (Ψ y) - Ψ.symm (Ψ y')) :=
          norm_le_len _
      _ ≤ A * len (Ψ y - Ψ y') := h.2 _ hwt _ hwt'
      _ ≤ A * (n * ‖Ψ y - Ψ y'‖) := by
          gcongr
          exact X7_len_le_of_abs_le _ (norm_nonneg _) fun i => by
            rw [← Real.norm_eq_abs]
            exact norm_le_pi_norm (Ψ y - Ψ y') i
      _ = ((A * n : ℝ≥0) : ℝ) * ‖Ψ y - Ψ y'‖ := by push_cast; ring
  have hSS : Ψ.symm '' (Ψ '' S) = S := by
    ext y
    constructor
    · rintro ⟨w, ⟨y', hy', rfl⟩, rfl⟩
      rw [Ψ.left_inv (hS hy')]
      exact hy'
    · intro hy
      exact ⟨Ψ y, ⟨y, hy, rfl⟩, Ψ.left_inv (hS hy)⟩
  have hH := hlip.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n)
  have hμ : (Measure.hausdorffMeasure (n : ℝ) : Measure (Fin n → ℝ)) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin n))
  rw [hSS, hμ, ENNReal.rpow_natCast] at hH
  exact hH

theorem X7_chart_bound {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {A : ℝ≥0} (h : LipPair Ψ A A) {y₀ a : Fin n → ℝ} {U : Set (Fin n → ℝ)} {r t : ℝ}
    (hr : 0 ≤ r) (hrt : (A : ℝ) * n * r < t) (hy₀ : y₀ ∈ Ψ.source)
    (ha : ∀ i, y₀ i - r ≤ a i ∧ a i ≤ y₀ i)
    (hBU : (Set.univ.pi fun i => Set.Ioo (a i) (a i + r)) ⊆ U) (hU : U ⊆ Ψ.source) :
    ENNReal.ofReal (r ^ n) ≤ ((A * n : ℝ≥0) : ℝ≥0∞) ^ n *
      volume ((euclidBall (Ψ y₀) t : Set (Fin n → ℝ)) ∩ Ψ '' U) := by
  rw [← X7_volume_box a hr]
  refine (X7_volume_le_image h (hBU.trans hU)).trans ?_
  gcongr
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨?_, Set.mem_image_of_mem _ (hBU hy)⟩
  rw [PLaplace.mem_euclidBall_iff]
  calc len (Ψ y - Ψ y₀) ≤ A * len (y - y₀) := h.1 y (hU (hBU hy)) y₀ hy₀
    _ ≤ A * (n * r) := by
        gcongr
        exact X7_len_le_box hr ha hy
    _ < t := by rw [← mul_assoc]; exact hrt

theorem X7_frontier_bound {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) :
    ∃ A : ℝ≥0, ∀ z ∈ frontier (Ω : Set (Fin n → ℝ)), ∀ r t : ℝ, 0 < r → r ≤ 1 →
      (A : ℝ) * n * r < t →
      ENNReal.ofReal (r ^ n) ≤ ((A * n : ℝ≥0) : ℝ≥0∞) ^ n *
          volume ((euclidBall z t : Set (Fin n → ℝ)) ∩ Ω) ∧
      ENNReal.ofReal (r ^ n) ≤ ((A * n : ℝ≥0) : ℝ≥0∞) ^ n *
          volume ((euclidBall z t : Set (Fin n → ℝ)) \ closure Ω) := by
  rcases n with _ | k
  · refine ⟨0, fun z hz => ?_⟩
    exfalso
    rcases (Ω : Set (Fin 0 → ℝ)).eq_empty_or_nonempty with he | hne
    · rw [he, frontier_empty] at hz
      exact hz
    · rw [Subsingleton.eq_univ_of_nonempty hne, frontier_univ] at hz
      exact hz
  · obtain ⟨m, Ψ, A, hcov, hΨ⟩ := exists_boundary_charts Ω hb hΩ
    refine ⟨A, fun z hz r t hr hr1 hrt => ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov hz)
    obtain ⟨hsrc, hlip, hup, hface, hdown⟩ := hΨ j
    have hz' : z ∈ (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) := ⟨hj, hz⟩
    rw [← hface] at hz'
    obtain ⟨y₀, ⟨hy₀c, hy₀l⟩, rfl⟩ := hz'
    have hy₀c' : y₀ ∈ Set.univ.pi fun _ : Fin (k + 1) => Set.Ioo (-1 : ℝ) 1 := hy₀c
    have hy₀ : ∀ i, -1 < y₀ i ∧ y₀ i < 1 := fun i => hy₀c' i (Set.mem_univ i)
    have hy₀s : y₀ ∈ (Ψ j).source := by rw [hsrc]; exact hy₀c
    have hU : ∀ V : Set (Fin (k + 1) → ℝ),
        (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩ V ⊆
          (Ψ j).source := fun V => by rw [hsrc]; exact Set.inter_subset_left
    obtain ⟨⟨a, ha1, ha2, ha3⟩, ⟨b, hb1, hb2, hb3⟩⟩ :=
      X7_exists_corner hy₀ hr hr1 (Fin.last k) hy₀l
    constructor
    · have key := X7_chart_bound hlip hr.le hrt hy₀s ha2
        (U := (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
          {y | 0 < y (Fin.last k)}) ?_ (hU _)
      · rw [hup] at key
        refine key.trans ?_
        gcongr
        exact Set.inter_subset_right
      · intro y hy
        refine ⟨X7_box_subset_cube ha1 hy, ?_⟩
        have h1 : y (Fin.last k) ∈ Set.Ioo (a (Fin.last k)) (a (Fin.last k) + r) :=
          hy (Fin.last k) (Set.mem_univ _)
        rw [ha3] at h1
        exact h1.1
    · have key := X7_chart_bound hlip hr.le hrt hy₀s hb2
        (U := (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
          {y | y (Fin.last k) < 0}) ?_ (hU _)
      · rw [hdown] at key
        refine key.trans ?_
        gcongr
        exact fun y hy => ⟨hy.1, hy.2.2⟩
      · intro y hy
        refine ⟨X7_box_subset_cube hb1 hy, ?_⟩
        have h1 : y (Fin.last k) ∈ Set.Ioo (b (Fin.last k)) (b (Fin.last k) + r) :=
          hy (Fin.last k) (Set.mem_univ _)
        rw [hb3] at h1
        change y (Fin.last k) < 0
        linarith [h1.2]

theorem X7_toReal_bound {n : ℕ} {A : ℝ≥0} {M r : ℝ} (hAM : (A : ℝ) * n ≤ M) (hr : 0 ≤ r)
    {V : ℝ≥0∞} (hV : V ≠ ⊤)
    (h : ENNReal.ofReal (r ^ n) ≤ ((A * n : ℝ≥0) : ℝ≥0∞) ^ n * V) :
    r ^ n ≤ M ^ n * V.toReal := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hV) h
  rw [ENNReal.toReal_ofReal (pow_nonneg hr _), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal] at h1
  push_cast at h1
  calc r ^ n ≤ ((A : ℝ) * n) ^ n * V.toReal := h1
    _ ≤ M ^ n * V.toReal := by gcongr

theorem X7_final_alg {n : ℕ} {M s u V : ℝ} (hM : 1 ≤ M) (hs : 0 < s) (hu : s / 2 ≤ u)
    (h : (u / M) ^ n ≤ M ^ n * V) : ((2 * M ^ 2) ^ n)⁻¹ * s ^ n ≤ V := by
  have hM0 : 0 < M := by linarith
  have hMn : 0 < M ^ n := pow_pos hM0 n
  rw [inv_mul_eq_div, ← div_pow]
  have hle : s / (2 * M ^ 2) ≤ u / M / M := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu (le_of_lt (mul_pos hM0 hM0))]
  calc (s / (2 * M ^ 2)) ^ n ≤ (u / M / M) ^ n := pow_le_pow_left₀ (by positivity) hle n
    _ = (u / M) ^ n / M ^ n := by rw [div_pow]
    _ ≤ V := by
        rw [div_le_iff₀ hMn]
        linarith [mul_comm (M ^ n) V]

end X7_helpers

/-- Uniform volume density of a bounded Lipschitz open set: for some `c, ρ > 0` and all
`0 < s ≤ ρ`, `|B(x, s) ∩ Ω| ≥ c sⁿ` at every `x ∈ closure Ω` and `|B(x, s) \ closure Ω| ≥ c sⁿ`
at every frontier point. -/
theorem exists_density_radius {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ s : ℝ, 0 < s → s ≤ ρ →
      (∀ x ∈ closure (Ω : Set (Fin n → ℝ)),
        c * s ^ n ≤ volume.real ((euclidBall x s : Set (Fin n → ℝ)) ∩ Ω)) ∧
      ∀ x ∈ frontier (Ω : Set (Fin n → ℝ)),
        c * s ^ n ≤ volume.real ((euclidBall x s : Set (Fin n → ℝ)) \ closure Ω) := by
  obtain ⟨A, hA⟩ := X7_frontier_bound Ω hb hΩ
  set M : ℝ := ((A : ℝ) + 1) * n + 1 with hM
  have hA0 : (0 : ℝ) ≤ A := A.coe_nonneg
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM1 : 1 ≤ M := by nlinarith
  have hM0 : 0 < M := by linarith
  have hnM : (n : ℝ) < M := by nlinarith
  have hAM : (A : ℝ) * n < M := by nlinarith
  have hfr : ∀ z ∈ frontier (Ω : Set (Fin n → ℝ)), ∀ t : ℝ, 0 < t → t ≤ 1 →
      (t / M) ^ n ≤ M ^ n * volume.real ((euclidBall z t : Set (Fin n → ℝ)) ∩ Ω) ∧
      (t / M) ^ n ≤ M ^ n * volume.real ((euclidBall z t : Set (Fin n → ℝ)) \ closure Ω) := by
    intro z hz t ht ht1
    have hr : 0 < t / M := div_pos ht hM0
    have hr1 : t / M ≤ 1 := (div_le_one hM0).2 (by linarith)
    have hrt : (A : ℝ) * n * (t / M) < t := by
      rw [mul_div_assoc', div_lt_iff₀ hM0]
      nlinarith [mul_lt_mul_of_pos_left hAM ht]
    obtain ⟨h1, h2⟩ := hA z hz (t / M) t hr hr1 hrt
    exact ⟨X7_toReal_bound hAM.le hr.le (X7_volume_ne_top z t Set.inter_subset_left) h1,
      X7_toReal_bound hAM.le hr.le (X7_volume_ne_top z t Set.sdiff_subset) h2⟩
  refine ⟨((2 * M ^ 2) ^ n)⁻¹, 1, by positivity, one_pos, fun s hs hs1 => ⟨fun x hx => ?_,
    fun x hx => X7_final_alg hM1 hs (by linarith) (hfr x hx s hs hs1).2⟩⟩
  by_cases hfz : ∃ z ∈ frontier (Ω : Set (Fin n → ℝ)),
      z ∈ (euclidBall x (s / 2) : Set (Fin n → ℝ))
  · obtain ⟨z, hz, hzx⟩ := hfz
    have hsub : (euclidBall z (s / 2) : Set (Fin n → ℝ)) ∩ Ω ⊆
        (euclidBall x s : Set (Fin n → ℝ)) ∩ Ω := by
      refine Set.inter_subset_inter_left _ fun y hy => ?_
      rw [PLaplace.mem_euclidBall_iff] at hy hzx ⊢
      have := len_add_le (y - z) (z - x)
      rw [sub_add_sub_cancel] at this
      linarith
    have h1 := (hfr z hz (s / 2) (by linarith) (by linarith)).1
    refine X7_final_alg hM1 hs le_rfl (h1.trans ?_)
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono hsub (X7_volume_ne_top x s Set.inter_subset_left)) (by positivity)
  · have hxB : x ∈ (euclidBall x (s / 2) : Set (Fin n → ℝ)) := by
      rw [PLaplace.mem_euclidBall_iff, sub_self, PLaplace.len_zero]
      linarith
    have hB : (euclidBall x (s / 2) : Set (Fin n → ℝ)) ⊆ Ω := by
      refine (X7_isPreconnected_euclidBall x (s / 2)).subset_left_of_subset_union Ω.isOpen
        isClosed_closure.isOpen_compl (Set.disjoint_compl_right_iff_subset.2 subset_closure)
        ?_ (mem_closure_iff.1 hx _ (euclidBall x (s / 2)).isOpen hxB)
      intro y hy
      by_cases hyΩ : y ∈ (Ω : Set (Fin n → ℝ))
      · exact Or.inl hyΩ
      · refine Or.inr fun hyc => hfz ⟨y, ⟨hyc, ?_⟩, hy⟩
        rwa [Ω.isOpen.interior_eq]
    have hr : 0 < s / 2 / M := by positivity
    have hbox : (Set.univ.pi fun i => Set.Ioo (x i) (x i + s / 2 / M)) ⊆
        (euclidBall x s : Set (Fin n → ℝ)) ∩ Ω := by
      intro y hy
      have hlen := X7_len_le_box hr.le (fun i => ⟨by linarith, le_rfl⟩) hy
      have hlt : (n : ℝ) * (s / 2 / M) < s / 2 := by
        rw [mul_div_assoc', div_lt_iff₀ hM0]
        nlinarith [mul_lt_mul_of_pos_left hnM (by linarith : (0 : ℝ) < s / 2)]
      have hyB : y ∈ (euclidBall x (s / 2) : Set (Fin n → ℝ)) := by
        rw [PLaplace.mem_euclidBall_iff]
        linarith
      refine ⟨?_, hB hyB⟩
      rw [PLaplace.mem_euclidBall_iff]
      linarith
    have hvol : (s / 2 / M) ^ n ≤ volume.real ((euclidBall x s : Set (Fin n → ℝ)) ∩ Ω) := by
      have h1 := measureReal_mono hbox (X7_volume_ne_top x s Set.inter_subset_left)
      rw [Measure.real, X7_volume_box x hr.le, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    refine X7_final_alg hM1 hs le_rfl ?_
    have hMn : 1 ≤ M ^ n := one_le_pow₀ hM1
    have hV : 0 ≤ volume.real ((euclidBall x s : Set (Fin n → ℝ)) ∩ Ω) := measureReal_nonneg
    nlinarith

end PLaplace

end
