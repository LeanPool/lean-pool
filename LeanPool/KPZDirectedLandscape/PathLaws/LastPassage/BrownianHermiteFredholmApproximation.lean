/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFredholmFinite
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianExtendedResolvent
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFredholmConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Brownian hermite fredholm approximation -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PathLaws

/-- The cell determinant coefficient retains the original bounded multiplier,
by `Measure.restrict_pi_pi` and `integral_fintype_prod_eq_prod`. -/
theorem integral_weighted_cell_determinant {X J : Type*} [MeasurableSpace X]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) [IsFiniteMeasure μ] (p : X → J) (hp : Measurable p)
    (w : X → ℝ) (hw : Measurable w)
    (C : ℝ) (hwC : ∀ x, |w x| ≤ C) (K : Matrix J J ℝ) (m : ℕ) :
    (∀ j, IntegrableOn w (p ⁻¹' {j}) μ) ∧
    Integrable (fun x : Fin m → X => (∏ i, w (x i)) *
      (Matrix.of fun i j => K (p (x i)) (p (x j))).det) (Measure.pi fun _ => μ) ∧
    (∫ x : Fin m → X, (∏ i, w (x i)) *
      (Matrix.of fun i j => K (p (x i)) (p (x j))).det ∂(Measure.pi fun _ => μ)) =
      ∑ x : Fin m → J, (Matrix.of fun i j => K (x i) (x j)).det *
        ∏ i, ∫ z in p ⁻¹' {x i}, w z ∂μ := by
  classical
  have hwi : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hwC x)
  let W (x : Fin m → X) := ∏ i, w (x i)
  let D (a : Fin m → J) := (Matrix.of fun i j => K (a i) (a j)).det
  let S (a : Fin m → J) := Set.pi univ (fun i => p ⁻¹' {a i})
  have hS (a) : MeasurableSet (S a) :=
    MeasurableSet.univ_pi fun i => hp (MeasurableSet.singleton _)
  have hW : Integrable W (Measure.pi fun _ : Fin m => μ) :=
    Integrable.fintype_prod (fun _ => hwi)
  -- Split the integrand into the product cells indexed by the sampled tuple.
  have hsplit : (fun x : Fin m → X => W x * D (fun i => p (x i))) =
      fun x => ∑ a, (S a).indicator (fun y => W y * D a) x := by
    funext x
    rw [Finset.sum_eq_single (fun i => p (x i))]
    · simp [S, Set.indicator_of_mem]
    · intro a _ ha
      refine Set.indicator_of_notMem ?_ _
      intro h
      have hpi : ∀ i, p (x i) = a i := fun i =>
        (Set.mem_univ_pi.mp (show x ∈ univ.pi (fun i => p ⁻¹' {a i}) from h)) i
      exact ha (funext fun i => (hpi i).symm)
    · simp
  refine ⟨fun _ => hwi.restrict, ?_⟩
  change Integrable (fun x => W x * D (fun i => p (x i))) _ ∧ _
  have hi (a) : Integrable ((S a).indicator (fun y => W y * D a))
      (Measure.pi fun _ : Fin m => μ) := (hW.mul_const _).indicator (hS a)
  refine ⟨hsplit ▸ integrable_finsetSum _ (fun a _ => hi a), ?_⟩
  change (∫ x, W x * D (fun i => p (x i)) ∂_) = _
  rw [hsplit, integral_finsetSum _ (fun a _ => hi a)]
  -- Over a product cell the signed coordinate integrals factor independently.
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_indicator (hS a), integral_mul_const, mul_comm]
  change D a * (∫ x, W x ∂((Measure.pi fun _ : Fin m => μ).restrict (S a))) = _
  dsimp only [S, W]
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

/-- Half-open intervals give measurable grids on a compact interval, with representatives
at the left endpoints. The right endpoint forms the final singleton cell. The bounds
come from `Nat.floor_le` and `Nat.lt_floor_add_one`. -/
theorem exists_compact_interval_cells (a b : ℝ) (hab : a < b) :
    ∃ (p : (n : ℕ) → Icc a b → Fin (n + 2))
      (r : (n : ℕ) → Fin (n + 2) → Icc a b),
      (∀ n, Measurable (p n)) ∧
      (∀ n i, (r n i : ℝ) = a + (i.val : ℝ) * ((b - a) / (n + 1))) ∧
      (∀ n x i, p n x = i ↔
        (r n i : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (r n i : ℝ) + (b - a) / (n + 1)) ∧
      (∀ x, Filter.Tendsto (fun n => r n (p n x)) Filter.atTop (nhds x)) := by
  let δ (n : ℕ) : ℝ := (b - a) / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := div_pos (sub_pos.mpr hab) (by positivity)
  have hwidth (n : ℕ) : ((n : ℝ) + 1) * δ n = b - a := by
    dsimp [δ]
    field_simp
  let u (n : ℕ) (x : Icc a b) := ((x : ℝ) - a) / δ n
  have hu (n : ℕ) (x : Icc a b) : 0 ≤ u n x :=
    div_nonneg (sub_nonneg.mpr x.property.1) (hδ n).le
  have hu' (n : ℕ) (x : Icc a b) : u n x ≤ (n : ℝ) + 1 := by
    apply (div_le_iff₀ (hδ n)).2
    rw [hwidth]
    exact sub_le_sub_right x.property.2 a
  -- The floor assigns each point to one interval, including the right endpoint.
  let p (n : ℕ) (x : Icc a b) : Fin (n + 2) :=
    ⟨⌊u n x⌋₊, (Nat.floor_lt (hu n x)).2 (by push_cast; linarith [hu' n x])⟩
  let r (n : ℕ) (i : Fin (n + 2)) : Icc a b :=
    ⟨a + (i.val : ℝ) * δ n, by
      have hi : (i.val : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (show i.val ≤ n + 1 by omega)
      have him := mul_le_mul_of_nonneg_right hi (hδ n).le
      rw [hwidth] at him
      exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩⟩
  refine ⟨p, r, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro n
    have hmu : Measurable (u n) := (measurable_subtype_coe.sub_const a).div_const _
    let f (j : ℕ) : Fin (n + 2) := ⟨j % (n + 2), Nat.mod_lt _ (by omega)⟩
    have he : p n = f ∘ fun x => ⌊u n x⌋₊ := by
      funext x
      apply Fin.ext
      exact (Nat.mod_eq_of_lt (p n x).isLt).symm
    rw [he]
    exact (measurable_of_countable f).comp (Nat.measurable_floor.comp hmu)
  · intro n x i
    change p n x = i ↔ a + (i.val : ℝ) * δ n ≤ (x : ℝ) ∧
      (x : ℝ) < a + (i.val : ℝ) * δ n + δ n
    rw [Fin.ext_iff]
    change ⌊u n x⌋₊ = i.val ↔ _
    have hlo : (i.val : ℝ) * δ n ≤ (x : ℝ) - a ↔ i.val ≤ ⌊u n x⌋₊ :=
      (le_div_iff₀ (hδ n)).symm.trans (Nat.le_floor_iff (hu n x)).symm
    have hhi : (x : ℝ) - a < ((i.val : ℝ) + 1) * δ n ↔ ⌊u n x⌋₊ < i.val + 1 := by
      rw [← div_lt_iff₀ (hδ n), Nat.floor_lt (hu n x), Nat.cast_add, Nat.cast_one]
    constructor
    · intro he
      have h₁ := hlo.mpr he.ge
      have h₂ := hhi.mpr (by omega)
      constructor
      · linarith
      · rw [add_mul, one_mul] at h₂
        linarith
    · rintro ⟨hl, hr⟩
      have h₁ := hlo.mp (by linarith)
      have h₂ := hhi.mp (by rw [add_mul, one_mul]; linarith)
      omega
  · -- The distance to the representative is bounded by the mesh, which tends to zero.
    intro x
    have hmesh : Filter.Tendsto δ Filter.atTop (nhds 0) := by
      simpa only [δ, mul_one, mul_zero, div_eq_mul_inv, one_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a)
    apply tendsto_subtype_rng.2
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ => dist_nonneg) _ hmesh
    intro n
    rw [Real.dist_eq]
    change |a + (⌊u n x⌋₊ : ℝ) * δ n - (x : ℝ)| ≤ δ n
    have h₁ := (le_div_iff₀ (hδ n)).1 (Nat.floor_le (hu n x))
    have h₂ := (div_lt_iff₀ (hδ n)).1 (Nat.lt_floor_add_one (u n x))
    rw [add_mul, one_mul] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith [hδ n]⟩

/-- The grid determinant with integrated cell weights has the Fredholm series
with the original pointwise column weight, by `integral_weighted_cell_determinant`
and `fredholm_inner_sum_eq_zero_of_card_lt`. -/
theorem det_weighted_cell_fredholm_expansion {X J : Type*} [MeasurableSpace X]
    [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) [IsFiniteMeasure μ] (p : X → J) (hp : Measurable p)
    (w : X → ℝ) (hw : Measurable w)
    (C : ℝ) (hwC : ∀ x, |w x| ≤ C) (K : Matrix J J ℝ) :
    (∀ j, IntegrableOn w (p ⁻¹' {j}) μ) ∧
    (∀ m, Integrable (fun x : Fin m → X => (∏ i, w (x i)) *
      (Matrix.of fun i j => K (p (x i)) (p (x j))).det) (Measure.pi fun _ => μ)) ∧
    (1 - K * Matrix.diagonal (fun j => ∫ z in p ⁻¹' {j}, w z ∂μ)).det =
      ∑' m : ℕ, ((-1 : ℝ)^m / (m.factorial : ℝ)) *
        ∫ x : Fin m → X, (∏ i, w (x i)) *
          (Matrix.of fun i j => K (p (x i)) (p (x j))).det ∂(Measure.pi fun _ => μ) := by
  classical
  -- Identify the coefficients with the exact finite sums under the integrated masses.
  have hcoeff := integral_weighted_cell_determinant μ p hp w hw C hwC K
  refine ⟨(hcoeff 0).1, fun m => (hcoeff m).2.1, ?_⟩
  simp_rw [(fun m => (hcoeff m).2.2)]
  rw [det_one_sub_mul_diagonal_fredholm_expansion]
  -- Repeated cell indices make the higher coefficients vanish.
  symm
  apply tsum_eq_sum
  intro m hm
  have hcard : Fintype.card J < m := by simpa using hm
  rw [fredholm_inner_sum_eq_zero_of_card_lt K (fun j => ∫ z in p ⁻¹' {j}, w z ∂μ) m hcard, mul_zero]

/-- A convolution on a finite measure space preserves pointwise convergence
of bounded factors with a fixed bounded measurable multiplier, by
`tendsto_integral_of_dominated_convergence`. -/
theorem tendsto_integral_mul_weight_mul_of_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (w f g : X → ℝ) (fn gn : ℕ → X → ℝ)
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ n, Measurable (fn n)) (hgn : ∀ n, Measurable (gn n))
    (A B W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hwB : ∀ x, |w x| ≤ W)
    (hfA : ∀ n x, |fn n x| ≤ A) (hgB : ∀ n x, |gn n x| ≤ B)
    (hflim : ∀ x, Filter.Tendsto (fun n => fn n x) Filter.atTop (nhds (f x)))
    (hglim : ∀ x, Filter.Tendsto (fun n => gn n x) Filter.atTop (nhds (g x))) :
    Integrable (fun x => f x * w x * g x) μ ∧
    (∀ n, Integrable (fun x => fn n x * w x * gn n x) μ) ∧
    Filter.Tendsto (fun n => ∫ x, fn n x * w x * gn n x ∂μ) Filter.atTop
      (nhds (∫ x, f x * w x * g x ∂μ)) := by
  -- The bound on each convolution integrand comes from the two kernel bounds.
  have hbound {u v : X → ℝ} (hu : ∀ x, |u x| ≤ A) (hv : ∀ x, |v x| ≤ B) (x : X) :
      ‖u x * w x * v x‖ ≤ A * W * B := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hu x) (hwB x) (abs_nonneg _) hA)
      (hv x) (abs_nonneg _) (mul_nonneg hA hW)
  have hlim (x : X) : Filter.Tendsto (fun n => fn n x * w x * gn n x)
      Filter.atTop (nhds (f x * w x * g x)) :=
    ((hflim x).mul tendsto_const_nhds).mul (hglim x)
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x => fn n x * w x * gn n x) μ :=
    (((hfn n).mul hw).mul (hgn n)).aestronglyMeasurable
  have hbn (n : ℕ) (x : X) := hbound (hfA n) (hgB n) x
  -- The same bound passes to the limit and supplies all integrability guards.
  refine ⟨Integrable.of_bound ((hf.mul hw).mul hg).aestronglyMeasurable (A * W * B) ?_,
    fun n => Integrable.of_bound (hmeas n) (A * W * B) (ae_of_all _ (hbn n)), ?_⟩
  · exact ae_of_all _ fun x => le_of_tendsto (hlim x).norm
      (Filter.Eventually.of_forall fun n => hbn n x)
  · exact tendsto_integral_of_dominated_convergence _ hmeas (integrable_const (A * W * B))
      (fun n => ae_of_all _ (hbn n)) (ae_of_all _ hlim)

/-- Integrating a finite step function against an integrable weight gives the
cell masses used in matrix multiplication, by `integral_finsetSum` and
`integral_indicator`. -/
theorem integral_step_mul_weight {X J : Type*} [MeasurableSpace X]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) (p : X → J) (hp : Measurable p)
    (w : X → ℝ) (hw : Integrable w μ) (F : J → ℝ) :
    Integrable (fun x => F (p x) * w x) μ ∧
    (∫ x, F (p x) * w x ∂μ) = ∑ j, F j * ∫ x in p ⁻¹' {j}, w x ∂μ := by
  classical
  -- Split the integrand into the indicators of the disjoint cells.
  have hs (j : J) : MeasurableSet (p ⁻¹' {j}) := hp (MeasurableSet.singleton _)
  have hi (j : J) : Integrable ((p ⁻¹' {j}).indicator (fun x => F j * w x)) μ :=
    (hw.const_mul _).indicator (hs j)
  have he (x : X) : F (p x) * w x =
      ∑ j, (p ⁻¹' {j}).indicator (fun y => F j * w y) x := by
    symm
    rw [Finset.sum_eq_single_of_mem (p x) (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      exact Set.indicator_of_notMem (by simpa using Ne.symm hj) _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  -- Each cell contribution is its weighted mass times the step value.
  rw [integral_finsetSum _ (fun j _ => hi j)]
  exact Finset.sum_congr rfl (fun j _ => by rw [integral_indicator (hs j), integral_const_mul])

/-- Products of adjacent quadrature matrices carry the final cell mass on
the right, by `adjacentPropagation`. The inner cell masses remain inside the
matrix product. -/
theorem adjacentPropagation_mul_cell_volume {J : Type*} [Fintype J] [DecidableEq J]
    (P : ℕ → Matrix J J ℝ) (v : J → ℝ) (i h : ℕ) :
    adjacentPropagation (fun j => P j * Matrix.diagonal v) i (h + 1) =
      (adjacentPropagation (fun j => P j * Matrix.diagonal v) i h * P (i + h)) *
        Matrix.diagonal v := by
  -- Peel the first adjacent step off both expressions.
  induction h generalizing i with
  | zero => simp [adjacentPropagation]
  | succ h ih =>
    rw [adjacentPropagation, ih (i + 1)]
    have he : i + 1 + h = i + (h + 1) := by omega
    simp only [adjacentPropagation, Matrix.mul_assoc, he]

/-- The resolvent determinant on a quadrature grid, with the column masses
removed from the kernel entries. This is `det_extendedKernel_masked` with
`adjacentPropagation_mul_cell_volume` applied to each free block. -/
theorem det_weighted_extendedKernel_grid {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] (k : ℕ) (P : ℕ → Matrix J J ℝ)
    (v : J → ℝ) (d : ℕ → J → ℝ) (Ak : Matrix J V ℝ) (B₀ : Matrix V J ℝ) :
    let E := Matrix.diagonal v
    let Q j := P j * E
    let D j := Matrix.diagonal (d j)
    let L i j := adjacentPropagation Q i (j - i)
    let R i j := adjacentPropagation Q i (j - i - 1) * P (i + (j - i - 1))
    let A (i : Fin (k + 1)) := L i.val k * Ak
    let B (j : Fin (k + 1)) := if j.val = 0 then B₀ else B₀ * E * R 0 j.val
    let W (i j : Fin (k + 1)) := if i < j then R i.val j.val else 0
    (1 - (timeColumn A * timeRow B - timeMatrix W) *
      Matrix.diagonal (fun j : Fin (k + 1) × J => v j.2 * d j.1.val j.2)).det =
      (1 - B₀ * E * L 0 k * Ak +
        B₀ * E * (1 - D 0) * maskedPropagation Q D 0 k * Ak).det := by
  classical
  intro E Q D L R A B W
  -- Each strictly later block has exactly one terminal cell volume.
  have hR (i j : ℕ) (h : i < j) : L i j = R i j * E := by
    have hh : j - i = (j - i - 1) + 1 := by omega
    change adjacentPropagation Q i (j - i) = _
    nth_rw 1 [hh]
    exact adjacentPropagation_mul_cell_volume P v i (j - i - 1)
  have hB (j : Fin (k + 1)) : B₀ * E * L 0 j.val = B j * E := by
    by_cases hj : j.val = 0
    · simp only [B, ite_eq_left hj, L, hj, Nat.sub_zero, adjacentPropagation, Matrix.mul_one]
    · rw [hR 0 j.val (by omega)]
      simp only [B, ite_eq_right hj, Matrix.mul_assoc]
  let F : Matrix (Fin (k + 1) × J) (Fin (k + 1) × J) ℝ :=
    Matrix.diagonal (fun j => v j.2)
  have hr : timeRow (fun j : Fin (k + 1) => B₀ * E * L 0 j.val) = timeRow B * F := by
    ext i j
    simp only [timeRow, hB, F, E, Matrix.mul_diagonal]
  have hf : timeMatrix (fun i j : Fin (k + 1) => if i < j then L i.val j.val else 0) =
      timeMatrix W * F := by
    ext i j
    by_cases hij : i.1 < j.1
    · have hij' : i.1.val < j.1.val := hij
      simp [timeMatrix, W, hij, hR _ _ hij', F, E, Matrix.mul_diagonal]
    · simp [timeMatrix, W, hij, F, Matrix.mul_diagonal]
  have hm : F * timeDiagonal (fun j : Fin (k + 1) => D j.val) =
      Matrix.diagonal (fun j : Fin (k + 1) × J => v j.2 * d j.1.val j.2) := by
    ext i j
    rcases i with ⟨i, u⟩
    rcases j with ⟨j, z⟩
    by_cases ht : i = j <;> by_cases hx : u = z <;>
      simp [F, D, timeDiagonal, timeMatrix, Matrix.diagonal_mul,
        Prod.mk.injEq, ht, hx]
  -- Apply the finite resolvent identity and combine the two diagonal column weights.
  have h := det_extendedKernel_masked k Q D Ak (B₀ * E)
  change (1 - (timeColumn A * timeRow (fun j : Fin (k + 1) => B₀ * E * L 0 j.val) -
      timeMatrix (fun i j : Fin (k + 1) => if i < j then L i.val j.val else 0)) *
      timeDiagonal (fun j : Fin (k + 1) => D j.val)).det = _ at h
  rwa [hr, hf, ← Matrix.mul_assoc, ← sub_mul, Matrix.mul_assoc, hm] at h

/-- A single weighted quadrature contraction converges to its compact
convolution, by `integral_step_mul_weight` and
`tendsto_integral_mul_weight_mul_of_bound`. -/
theorem tendsto_sum_cell_convolution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (D : ℕ → ℕ)
    (p : (n : ℕ) → X → Fin (D n)) (hp : ∀ n, Measurable (p n))
    (w f g : X → ℝ) (fn gn : (n : ℕ) → Fin (D n) → ℝ)
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g)
    (A B W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hwB : ∀ x, |w x| ≤ W)
    (hfA : ∀ n j, |fn n j| ≤ A) (hgB : ∀ n j, |gn n j| ≤ B)
    (hflim : ∀ x, Filter.Tendsto (fun n => fn n (p n x)) Filter.atTop (nhds (f x)))
    (hglim : ∀ x, Filter.Tendsto (fun n => gn n (p n x)) Filter.atTop (nhds (g x))) :
    (∀ n j, IntegrableOn w (p n ⁻¹' {j}) μ) ∧
    Integrable (fun x => f x * w x * g x) μ ∧
    Filter.Tendsto (fun n => ∑ j, (fn n j * gn n j) * ∫ x in p n ⁻¹' {j}, w x ∂μ)
      Filter.atTop (nhds (∫ x, f x * w x * g x ∂μ)) := by
  -- Replace the finite contractions by integrals of the two step factors.
  have hwi : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable W (ae_of_all _ hwB)
  have he (n : ℕ) : (∫ x, fn n (p n x) * w x * gn n (p n x) ∂μ) =
      ∑ j, (fn n j * gn n j) * ∫ x in p n ⁻¹' {j}, w x ∂μ := by
    simp_rw [mul_right_comm (fn n (p n _)) (w _) (gn n (p n _))]
    exact (integral_step_mul_weight μ (p n) (hp n) w hwi (fun j => fn n j * gn n j)).2
  -- Keep the measurable weight fixed and pass to the limit in the two factors.
  have h := tendsto_integral_mul_weight_mul_of_bound μ w f g
    (fun n x => fn n (p n x)) (fun n x => gn n (p n x)) hw hf hg
    (fun n => (measurable_of_countable (fn n)).comp (hp n))
    (fun n => (measurable_of_countable (gn n)).comp (hp n))
    A B W hA hW hwB (fun n x => hfA n (p n x)) (fun n x => hgB n (p n x)) hflim hglim
  exact ⟨fun _ _ => hwi.restrict, h.1, by simpa only [he] using h.2.2⟩

end PathLaws
