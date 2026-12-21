/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Cost

/-! # Supremum convolution estimates on a coordinate patch -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {φ : X → G}
  {ψ : G → X} {v w : G}
open LiYau.Envelope
variable {y : X} {K T : Set X} {L r : ℝ} {n : ℕ}
variable {A}

theorem scaled_bound (c : CMDiff ∞ φ)
    (l : ∀ u : G, √(A.coordForm φ x u u) ≤
      √(A.coordForm φ y u u) + L * ‖u‖ * ‖φ x-φ y‖)
    (p : A.Contact f) (m : IsMaxOn (branch f (cost φ) n x) K y)
    (hy : y ∈ interior K) (pr : 0 < r)
    (b : 2*L*(n*cost φ x y) < r) :
    A.pair (scaled φ f n (1+r) y) (scaled φ f n (1+r) y) x < 1 := by
  let g := (n:ℝ) • fun z => cost φ z x
  have d : CMDiff ∞ g := contMDiff_const.mul (cost_smooth c x)
  have e : IsLocalMax (f-g) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    simpa only [branch,cost_comm φ x,g,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using
      (show branch f (cost φ) n x z ≤ branch f (cost φ) n x y from m hz)
  let u := φ x - φ y
  have h : (2*n:ℝ)^2 * A.coordForm φ y u u ≤ 1 :=
    (A.energy_touch c x y n).symm.trans_le (p y g d e)
  have j := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),Real.sqrt_one] at j
  have k : 2*n * √(A.coordForm φ x u u) < 1 + r := by
    have a := mul_le_mul_of_nonneg_left (l u) (show (0:ℝ) ≤ 2*n by positivity)
    change 2*L*(n*‖u‖^2) < r at b
    change 2*n * √(A.coordForm φ x u u) ≤ 2*n * (√(A.coordForm φ y u u) + L * ‖u‖ * ‖u‖) at a
    linarith
  rw [A.energy_scaled c]
  have z := (div_lt_one (by positivity : 0 < 1+r)).mpr k
  rw [← div_mul_eq_mul_div] at z
  have v := pow_lt_one₀ (by positivity) z (by norm_num : (2:ℕ) ≠ 0)
  rw [mul_pow,sq_sqrt (A.coord_nonneg _ _ _)] at v
  exact v

variable [FiniteDimensional ℝ G]

private theorem continuous_coord_difference (A : DiffusionSymbol I X) (c : CMDiff ∞ φ) :
    Continuous (fun z : X × X => A.coordForm φ z.1 (φ z.1 - φ z.2) (φ z.1 - φ z.2)) := by
  have difference : Continuous (fun z : X × X => φ z.1 - φ z.2) :=
    (c.continuous.comp continuous_fst).sub (c.continuous.comp continuous_snd)
  let basis := Module.finBasis ℝ G
  have coordinate (i) : Continuous (fun z : X × X => basis.coord i (φ z.1 - φ z.2)) :=
    (basis.coord i).toContinuousLinearMap.continuous.comp difference
  have coefficient (i j) : Continuous (fun z : X × X => A.coordForm φ z.1 (basis i) (basis j)) :=
    (A.coord_smooth c (basis i) (basis j)).continuous.comp continuous_fst
  simp_rw [A.coord_expand]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (coordinate i).mul ((coordinate j).mul (coefficient i j))

theorem scaled_continuous (A : DiffusionSymbol I X) (c : CMDiff ∞ φ)
    (f : X → ℝ) (n : ℕ) (r : ℝ) :
    Continuous (fun z : X × X =>
      A.pair (scaled φ f n r z.2) (scaled φ f n r z.2) z.1) := by
  simp_rw [A.energy_scaled c]
  exact continuous_const.mul (A.continuous_coord_difference c)

omit [FiniteDimensional ℝ G] in
theorem branch_approx (c : CMDiff ∞ φ) (k : IsCompact K) (m : K.Nonempty)
    (t : IsCompact T) (s : T ⊆ interior K) (i : InjOn φ K)
    (l : ∀ x ∈ K, ∀ y ∈ K, ∀ u : G, √(A.coordForm φ x u u) ≤
      √(A.coordForm φ y u u) + L * ‖u‖ * ‖φ x-φ y‖)
    (b : Continuous f) (p : A.Contact f) (pr : 0 < r) :
    ∃ (n : ℕ) (a : X → X), (∀ x, a x ∈ K) ∧ (∀ x, IsMaxOn (branch f (cost φ) n x) K (a x)) ∧
      (∀ x ∈ T, |branch f (cost φ) n x (a x) - f x| ≤ r) ∧
      ∀ x ∈ T, ∀ y ∈ K, IsMaxOn (branch f (cost φ) n x) K y →
        A.pair (scaled φ f n (1+r) y) (scaled φ f n (1+r) y) x < 1 := by
  let C := 2 * L
  have B := cost_cont c.continuous
  obtain ⟨a,u⟩ := selectors k m b B
  have z (x) (_ : x ∈ K) : cost φ x x = 0 := by simp [cost]
  have pos (x) (hx : x ∈ K) (y) (hy : y ∈ K) (d : x ≠ y) : 0 < cost φ x y :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => d (i hx hy e)))) _
  obtain ⟨n,h⟩ := (concentration_bound k t s b B z pos
    (show 0 < min r (r / (|C| + 1)) by positivity)).exists
  refine ⟨n,a n,fun x => (u n x).1,fun x => (u n x).2,?_,?_⟩
  · intro x hx
    exact ((h x hx _ (u n x).1 (u n x).2).2.2.trans_le (min_le_left _ _)).le
  intro x hx y hy d
  obtain ⟨e,j,_⟩ := h x hx y hy d
  apply scaled_bound c (l x (interior_subset (s hx)) y hy) p d e pr
  have g := (lt_div_iff₀ (by positivity : 0 < |C| + 1)).mp (j.trans_le (min_le_right _ _))
  rw [mul_comm] at g
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show C ≤ |C| + 1 by linarith [le_abs_self C]) (by unfold cost; positivity)) g


end DiffusionSymbol
end
end LiYau
