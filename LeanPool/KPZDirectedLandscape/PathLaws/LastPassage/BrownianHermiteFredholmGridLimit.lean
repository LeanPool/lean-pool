/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHermiteFredholmLaw

/-! # Brownian hermite fredholm grid limit -/

@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
namespace PathLaws
/-- Iterated cell contractions converge by `tendsto_sum_cell_convolution`. Each
step contributes a box mass; the terminal index selects a cell or Hermite mode. -/
theorem tendsto_adjacent_cell_propagation {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [IsFiniteMeasure μ]
    (d : ℕ → ℕ) (p : (n : ℕ) → X → Fin (d n)) (hp : ∀ n, Measurable (p n))
    (J : ℕ → Type*) (j : (n : ℕ) → Y → J n)
    (P : ℕ → X → X → ℝ) (F : ℕ → X → Y → ℝ)
    (Pn : (n : ℕ) → ℕ → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (Fn : (n : ℕ) → ℕ → Matrix (Fin (d n)) (J n) ℝ)
    (w : ℕ → X → ℝ) (hw : ∀ i, Measurable (w i))
    (W : ℝ) (hW : 0 ≤ W) (hwW : ∀ i x, |w i x| ≤ W)
    (hP : ∀ i, Measurable (fun z : X × X => P i z.1 z.2))
    (hF : ∀ i, Measurable (fun z : X × Y => F i z.1 z.2))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hPn : ∀ n i a b, |Pn n i a b| ≤ A) (hFn : ∀ n i a b, |Fn n i a b| ≤ B)
    (hPl : ∀ i x y, Tendsto (fun n => Pn n i (p n x) (p n y)) atTop (nhds (P i x y)))
    (hFl : ∀ i x y, Tendsto (fun n => Fn n i (p n x) (j n y)) atTop (nhds (F i x y))) :
    let v (n i : ℕ) (a : Fin (d n)) := ∫ x in p n ⁻¹' {a}, w i x ∂μ
    let Q (n i : ℕ) := Pn n i * Matrix.diagonal (v n (i + 1))
    let L (n i h : ℕ) := adjacentPropagation (Q n) i h * Fn n (i + h)
    let C (h : ℕ) := (A * W * μ.real univ) ^ h * B
    (∀ n i a, IntegrableOn (w i) (p n ⁻¹' {a}) μ) ∧
    (∀ n i h a b, |L n i h a b| ≤ C h) ∧
    ∃ G : ℕ → ℕ → X → Y → ℝ,
      G 0 = F ∧
      (∀ h i x y, Integrable (fun z => P i x z * w (i + 1) z * G h (i + 1) z y) μ ∧
        G (h + 1) i x y = ∫ z, P i x z * w (i + 1) z * G h (i + 1) z y ∂μ) ∧
      (∀ h i, Measurable (fun z : X × Y => G h i z.1 z.2)) ∧
      (∀ h i x y, |G h i x y| ≤ C h) ∧
      ∀ h i x y, Tendsto (fun n => L n i h (p n x) (j n y)) atTop (nhds (G h i x y)) := by
  classical
  intro v Q L C
  -- Each step uses the original integral of the multiplier on the cell.
  have hwInt (i : ℕ) : Integrable (fun x => |w i x|) μ := Integrable.of_bound
    (continuous_abs.measurable.comp (hw i)).aestronglyMeasurable W (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_abs] using hwW i x)
  have hv (n i) : ∑ a, |v n i a| ≤ W * μ.real univ := by
    have he := (integral_step_mul_weight μ (p n) (hp n) _ (hwInt i) (fun _ => 1)).2
    simp only [one_mul] at he
    calc
      _ ≤ ∑ a, ∫ x in p n ⁻¹' {a}, |w i x| ∂μ :=
        Finset.sum_le_sum fun a _ => abs_integral_le_integral_abs
      _ ≤ W * μ.real univ := he.symm.trans_le (by
        simpa [mul_comm] using
          integral_mono (hwInt i) (integrable_const W) (hwW i))
  have hL (n i h a b) : L n i (h + 1) a b =
      ∑ z, (Pn n i a z * L n (i + 1) h z b) * v n (i + 1) z := by
    have hi : i + (h + 1) = (i + 1) + h := by omega
    simp only [L, adjacentPropagation, hi, Matrix.mul_assoc, Q]
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [Matrix.diagonal_mul]
    ring
  -- Bound the discrete products at every cell index, including zero-mass cells.
  have hbound (h : ℕ) : ∀ n i a b, |L n i h a b| ≤ C h := by
    induction h with
    | zero =>
      simpa only [L, C, adjacentPropagation, Nat.add_zero, Matrix.one_mul, pow_zero, one_mul]
        using hFn
    | succ h ih =>
      intro n i a b
      rw [hL]
      calc
        |∑ z, Pn n i a z * L n (i + 1) h z b * v n (i + 1) z| ≤
            ∑ z, |Pn n i a z * L n (i + 1) h z b * v n (i + 1) z| := Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ z, A * C h * |v n (i + 1) z| := by
          apply Finset.sum_le_sum
          intro z _
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hPn n i a z) (ih n (i + 1) z b) (abs_nonneg _) hA) (abs_nonneg _)
        _ ≤ A * C h * (W * μ.real univ) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hv n (i + 1)) (by dsimp [C]; positivity)
        _ = C (h + 1) := by simp only [C, pow_succ]; ring
  refine ⟨fun _ i _ => (Integrable.of_bound (hw i).aestronglyMeasurable W
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hwW i x)).restrict,
    fun n i h a b => hbound h n i a b, ?_⟩
  let G : ℕ → ℕ → X → Y → ℝ := Nat.rec F
    (fun _ H i x y => ∫ z, P i x z * w (i + 1) z * H (i + 1) z y ∂μ)
  -- A single contraction takes a measurable tail to its compact integral.
  have hc (h' i : ℕ) (x : X) (y : Y)
      (hm' : Measurable (fun z : X × Y => G h' (i + 1) z.1 z.2))
      (hl' : ∀ z, Tendsto (fun n => L n (i + 1) h' (p n z) (j n y)) atTop
        (nhds (G h' (i + 1) z y))) :=
    tendsto_sum_cell_convolution μ d p hp (w (i + 1)) (P i x) (G h' (i + 1) · y)
      (fun n z => Pn n i (p n x) z) (fun n z => L n (i + 1) h' z (j n y))
      (hw _) ((hP i).comp (measurable_const.prodMk measurable_id))
      (hm'.comp (measurable_id.prodMk measurable_const)) A (C h') W hA hW
      (hwW _)
      (fun n z => hPn n i (p n x) z) (fun n z => hbound h' n (i + 1) z (j n y))
      (hPl i x) hl'
  have hG (h : ℕ) : (∀ i, Measurable (fun z : X × Y => G h i z.1 z.2)) ∧
      ∀ i x y, Tendsto (fun n => L n i h (p n x) (j n y)) atTop (nhds (G h i x y)) := by
    induction h with
    | zero =>
      refine ⟨hF, ?_⟩
      intro i x y
      change Tendsto (fun n => ((1 : Matrix (Fin (d n)) (Fin (d n)) ℝ) * Fn n i) (p n x) (j n y))
        atTop (nhds (F i x y))
      simpa only [Matrix.one_mul] using hFl i x y
    | succ h ih =>
      -- Integrate a jointly measurable function in the contracted coordinate.
      have hm (i : ℕ) : Measurable (fun z : X × Y => G (h + 1) i z.1 z.2) := by
        apply StronglyMeasurable.measurable
        apply StronglyMeasurable.integral_prod_right
        apply Measurable.stronglyMeasurable
        exact (((hP i).comp (measurable_fst.fst.prodMk measurable_snd)).mul
          ((hw (i + 1)).comp measurable_snd)).mul
          ((ih.1 (i + 1)).comp (measurable_snd.prodMk measurable_fst.snd))
      have hl (i x y) : Tendsto (fun n => L n i (h + 1) (p n x) (j n y)) atTop
          (nhds (G (h + 1) i x y)) := by
        simp only [hL]
        exact (hc h i x y (ih.1 _) (fun z => ih.2 _ z y)).2.2
      exact ⟨hm, hl⟩
  -- The pointwise limit inherits the bound at all endpoints.
  exact ⟨G, rfl, fun h i x y =>
    ⟨(hc h i x y ((hG h).1 _) (fun z => (hG h).2 _ z y)).2.1, rfl⟩, fun h => (hG h).1,
    fun h i x y => le_of_tendsto ((hG h).2 i x y).abs
      (Eventually.of_forall fun n => hbound h n i (p n x) (j n y)), fun h => (hG h).2⟩
private theorem adjacentPropagation_append {J : Type*} [Fintype J] [DecidableEq J]
    (P : ℕ → Matrix J J ℝ) (i h : ℕ) :
    adjacentPropagation P i (h + 1) = adjacentPropagation P i h * P (i + h) := by
  -- Peel the first factor until only the appended step remains.
  induction h generalizing i with
  | zero => simp [adjacentPropagation]
  | succ h ih =>
    have hi : i + 1 + h = i + (h + 1) := by omega
    rw [adjacentPropagation, ih (i + 1)]
    simp only [adjacentPropagation, hi, Matrix.mul_assoc]
private theorem reverse_adjacent_cell_propagation {J V : Type*} [Fintype J] [DecidableEq J]
    [Finite V] (P E : ℕ → Matrix J J ℝ) (hE : ∀ i, (E i).transpose = E i)
    (B₀ : Matrix V J ℝ) (k j : ℕ) (hj : j ≤ k) :
    (adjacentPropagation (fun i => (P (k - (i + 1))).transpose * E (k - (i + 1)))
        (k - j) j * B₀.transpose).transpose =
      B₀ * adjacentPropagation (fun i => E i * P i) 0 j := by
  let _ := Fintype.ofFinite V
  -- Transpose the Gaussian step and attach the multiplier on the preceding time.
  induction j with
  | zero => simp [adjacentPropagation]
  | succ j ih =>
    have h₁ : k - (k - (j + 1) + 1) = j := by omega
    have h₂ : k - (j + 1) + 1 = k - j := by omega
    rw [adjacentPropagation, h₁, h₂, Matrix.mul_assoc, Matrix.transpose_mul, ih (by omega),
      Matrix.transpose_mul, hE, Matrix.transpose_transpose, adjacentPropagation_append]
    simp only [Nat.zero_add, Matrix.mul_assoc]
private theorem adjacentPropagation_left_diagonal {J : Type*} [Fintype J] [DecidableEq J]
    (P E : ℕ → Matrix J J ℝ) (i h : ℕ) :
    adjacentPropagation (fun j => E j * P j) i h * E (i + h) =
      E i * adjacentPropagation (fun j => P j * E (j + 1)) i h := by
  -- Move the endpoint diagonal through each adjacent factor by associativity.
  induction h generalizing i with
  | zero => simp [adjacentPropagation]
  | succ h ih =>
    have he : i + (h + 1) = i + 1 + h := by omega
    rw [adjacentPropagation, Matrix.mul_assoc, he, ih (i + 1), adjacentPropagation]
    simp only [Matrix.mul_assoc]
private theorem maskedPropagation_cell_weights {J : Type*} [Fintype J] [DecidableEq J]
    (P : ℕ → Matrix J J ℝ) (E : Matrix J J ℝ) (D : ℕ → Matrix J J ℝ) (i h : ℕ) :
    maskedPropagation (fun j => P j * E) D i h =
      adjacentPropagation (fun j => P j * (E * (1 - D (j + 1)))) i h := by
  -- Group each destination cell volume with its averaged multiplier.
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    rw [maskedPropagation, adjacentPropagation, ih (i + 1)]
    simp only [Matrix.mul_assoc]
private theorem adjacentPropagation_left_diagonal_free {J : Type*} [Fintype J] [DecidableEq J]
    (P : ℕ → Matrix J J ℝ) (E : Matrix J J ℝ) (i h : ℕ) :
    adjacentPropagation (fun j => E * P j) i (h + 1) =
      E * (adjacentPropagation (fun j => P j * E) i h * P (i + h)) := by
  -- The initial cell volume is outside the free propagation block.
  rw [adjacentPropagation_append, ← Matrix.mul_assoc,
    adjacentPropagation_left_diagonal P (fun _ => E)]
  rw [Matrix.mul_assoc]
/-- Exact cell determinants converge by `det_weighted_cell_fredholm_expansion` and
`tendsto_fredholm_expansion`, including repeated cells and equal times. -/
theorem tendsto_cell_fredholm_expansion {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (J : ℕ → Type*)
    [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    [∀ n, MeasurableSpace (J n)] [∀ n, MeasurableSingletonClass (J n)]
    (p : (n : ℕ) → X → J n) (hp : ∀ n, Measurable (p n))
    (w : X → ℝ) (hw : Measurable w) (T : ℝ) (hwL : ∀ x, |w x| ≤ T)
    (K : X → X → ℝ) (Kn : (n : ℕ) → Matrix (J n) (J n) ℝ)
    (hK : Measurable (fun z : X × X => K z.1 z.2))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n a b, |Kn n a b| ≤ C)
    (hl : ∀ x y, Tendsto (fun n => Kn n (p n x) (p n y)) atTop (nhds (K x y))) :
    let F (m : ℕ) (z : Fin m → X) :=
      (Matrix.of fun i j => K (z i) (z j) * w (z j)).det
    (∀ n a, IntegrableOn w (p n ⁻¹' {a}) μ) ∧
    (∀ m, Integrable (F m) (Measure.pi fun _ => μ)) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ z, F m z ∂(Measure.pi fun _ => μ)|) ∧
    Tendsto (fun n => (1 - Kn n * Matrix.diagonal (fun a => ∫ x in p n ⁻¹' {a}, w x ∂μ)).det)
      atTop (nhds (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ z, F m z ∂(Measure.pi fun _ => μ))) := by
  classical
  intro F
  let L (n : ℕ) (x y : X) := Kn n (p n x) (p n y) * w y
  let Klimit (x y : X) := K x y * w y
  -- Reinsert the fixed measurable weight on the column after sampling the kernel.
  have hm (n : ℕ) : Measurable (fun z : X × X => L n z.1 z.2) :=
    ((measurable_of_countable fun a : J n × J n => Kn n a.1 a.2).comp
      (((hp n).comp measurable_fst).prodMk ((hp n).comp measurable_snd))).mul
      (hw.comp measurable_snd)
  have hbL (n : ℕ) (x y : X) : |L n x y| ≤ (C * max 0 T) * (1 : ℝ) * 1 := by
    rw [abs_mul, mul_one, mul_one]
    exact mul_le_mul (hb n _ _) ((hwL y).trans (le_max_right _ _)) (abs_nonneg _) hC
  have h := tendsto_fredholm_expansion μ L Klimit hm (hK.mul (hw.comp measurable_snd))
    (fun _ => 1) (fun _ => zero_lt_one) measurable_const (by simp) (C * max 0 T) (mul_nonneg hC
      (le_max_left _ _))
    (Eventually.of_forall hbL) (fun x y => (hl x y).mul_const (w y))
  refine ⟨fun n => (det_weighted_cell_fredholm_expansion μ (p n) (hp n) w hw T hwL (Kn n)).1,
    h.1, h.2.2.1, ?_⟩
  -- Apply the finite identity to each coefficient, including repeated indices.
  apply h.2.2.2.2.congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [(det_weighted_cell_fredholm_expansion μ (p n) (hp n) w hw T hwL (Kn n)).2.2]
    congr with m
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only
      rw [show (Matrix.of fun i j => L n (z i) (z j)) =
        (Matrix.of fun i j => Kn n (p n (z i)) (p n (z j))) *
          Matrix.diagonal (fun j => w (z j)) by ext i j; simp [L, Matrix.mul_diagonal]]
      rw [Matrix.det_mul, Matrix.det_diagonal, mul_comm]
private theorem det_cell_propagation_overlap {X J V : Type*} [MeasurableSpace X]
    [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (μ : Measure X) [IsFiniteMeasure μ] (p : X → J) (k : ℕ)
    (P : ℕ → Matrix J J ℝ) (U : Matrix V J ℝ) (V₁ : Matrix J V ℝ)
    (q : ℕ → X → ℝ) (hq : ∀ i, Measurable (q i))
    (L : ℝ) (hqL : ∀ i x, |q i x| ≤ L) :
    let ν : Measure (Fin (k + 1) × X) := Measure.count.prod μ
    let w (b : Bool) (i : ℕ) (x : X) := if b then q i x else 1
    let E (b : Bool) (i : ℕ) := Matrix.diagonal (fun a => ∫ x in p ⁻¹' {a}, w b i x ∂μ)
    let Q i := P i * E false (i + 1)
    let A (i : Fin (k + 1)) := adjacentPropagation Q i.val (k - i.val) * V₁
    let B (b : Bool) (j : ℕ) := U * adjacentPropagation (fun i => E b i * P i) 0 j
    let W (i j : Fin (k + 1)) := if i < j then
      adjacentPropagation Q i.val (j.val - i.val - 1) * P (i.val + (j.val - i.val - 1)) else 0
    let K := timeColumn A * timeRow (fun j : Fin (k + 1) => B false j.val) - timeMatrix W
    let M b := B b k * E b k * V₁
    let p' (x : Fin (k + 1) × X) := (x.1, p x.2)
    (∀ b i a, IntegrableOn (w b i) (p ⁻¹' {a}) μ) ∧
    (∀ a, IntegrableOn (fun x => 1 - q x.1.val x.2) (p' ⁻¹' {a}) ν) ∧
    (1 - K * Matrix.diagonal (fun a => ∫ x in p' ⁻¹' {a}, 1 - q x.1.val x.2 ∂ν)).det =
      (1 - M false + M true).det := by
  classical
  intro ν w E Q A B W K M p'
  have hq' : Measurable (fun x : Fin (k + 1) × X => q x.1.val x.2) :=
    measurable_from_prod_countable_right fun i => hq i.val
  refine ⟨?_, ?_, ?_⟩
  · intro b i a
    cases b
    · exact (integrable_const 1).restrict
    · exact (Integrable.of_bound (hq i).aestronglyMeasurable L
        (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hqL i x)).restrict
  · intro a
    exact (Integrable.of_bound (hq'.const_sub 1).aestronglyMeasurable (1 + L)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hqL _ _) 1))).restrict
  -- Compute the precise cell masses from the time counting measure and the box measure.
  let v (a : J) := μ.real (p ⁻¹' {a})
  let δ (i : ℕ) (a : J) := (∫ x in p ⁻¹' {a}, 1 - q i x ∂μ) / v a
  let Δ (i : ℕ) := Matrix.diagonal (δ i)
  have hE (i : ℕ) : E false i = Matrix.diagonal v := by
    simp [E, w, v]
  have hEq (i : ℕ) : Matrix.diagonal v * (1 - Δ i) = E true i := by
    rw [show (1 - Δ i) = Matrix.diagonal (fun a => 1 - δ i a) by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub], Matrix.diagonal_mul_diagonal]
    congr with a
    exact (cell_average_signed_defect_masses μ (p ⁻¹' {a}) (q i) (hq i) L (hqL i)).2.2.2.1
  have hcell (a : Fin (k + 1) × J) :
      (∫ x in p' ⁻¹' {a}, 1 - q x.1.val x.2 ∂ν) = v a.2 * δ a.1.val a.2 := by
    have hmass : v a.2 * δ a.1.val a.2 = ∫ x in p ⁻¹' {a.2}, 1 - q a.1.val x ∂μ :=
      (cell_average_signed_defect_masses μ (p ⁻¹' {a.2}) (q a.1.val) (hq _) L (hqL _)).2.2.1
    rw [hmass]
    have hpre : p' ⁻¹' {a} = {a.1} ×ˢ (p ⁻¹' {a.2}) := by
      obtain ⟨i, j⟩ := a
      ext x
      simp [p']
    rw [hpre, show ν = Measure.count.prod μ from rfl, ← Measure.prod_restrict]
    rw [Measure.restrict_singleton, Measure.count_singleton, one_smul, integral_prod]
    · rw [integral_dirac]
    · apply Integrable.of_bound (hq'.const_sub 1).aestronglyMeasurable (1 + L)
      exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using
        (abs_sub (1 : ℝ) (q x.1.val x.2)).trans (by
          rw [abs_one]
          exact add_le_add_right (hqL _ _) 1)
  have hBgrid (j : Fin (k + 1)) : B false j.val =
      if j.val = 0 then U else
        U * Matrix.diagonal v *
          (adjacentPropagation (fun i => P i * Matrix.diagonal v) 0 (j.val - 1) *
            P (j.val - 1)) := by
    split_ifs with hj
    · simp [B, hj, adjacentPropagation]
    · have hj' : j.val = (j.val - 1) + 1 := by omega
      simp only [B, hE]
      nth_rw 1 [hj']
      rw [adjacentPropagation_left_diagonal_free, Nat.zero_add, Matrix.mul_assoc]
  have hgrid := det_weighted_extendedKernel_grid k (P) v δ (V₁) (U)
  simp only [← hcell, Nat.sub_zero, Nat.zero_add, ← hBgrid] at hgrid
  simp only [K, A, W, Q, hE]
  rw [hgrid]
  -- Both small matrices use the same chronological ordering.
  have hsmall (b : Bool) : M b =
      U * E b 0 *
        adjacentPropagation (fun i => P i * E b (i + 1)) 0 k * V₁ := by
    simp only [M, B, Matrix.mul_assoc]
    have he := adjacentPropagation_left_diagonal P (E b) 0 k
    simp only [Nat.zero_add] at he
    rw [← Matrix.mul_assoc (adjacentPropagation _ _ _), he, Matrix.mul_assoc]
  rw [hsmall false, hsmall true, maskedPropagation_cell_weights]
  simp only [hE, ← hEq, Δ, Matrix.mul_assoc]
private theorem compact_time_kernel_series_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (N k : ℕ)
    (d : ℕ → ℕ) (p : (n : ℕ) → X → Fin (d n)) (hp : ∀ n, Measurable (p n))
    (R : ℕ → ℕ → X → X → ℝ) (A : ℕ → ℕ → X → Fin N → ℝ)
    (B : ℕ → X → Fin N → ℝ) (q : ℕ → X → ℝ)
    (hRm : ∀ h i, Measurable (fun z : X × X => R h i z.1 z.2))
    (hAm : ∀ h i m, Measurable (fun x => A h i x m))
    (hBm : ∀ i m, Measurable (fun x => B i x m))
    (hq : ∀ i, Measurable (q i)) (L : ℝ) (hqL : ∀ i x, |q i x| ≤ L)
    (Kn : (n : ℕ) → Matrix (Fin (k + 1) × Fin (d n)) (Fin (k + 1) × Fin (d n)) ℝ)
    (D : ℝ) (hD : 0 ≤ D) (hKb : ∀ n x y, |Kn n x y| ≤ D) :
    let S := Fin (k + 1) × X
    let ν : Measure S := Measure.count.prod μ
    let pn (n : ℕ) (x : S) := (x.1, p n x.2)
    let K (x y : S) :=
      (∑ m : Fin N, A (k - x.1.val) x.1.val x.2 m * B y.1.val y.2 m) -
        if x.1 < y.1 then R (y.1.val - x.1.val - 1) x.1.val x.2 y.2 else 0
    let F (m : ℕ) (x : Fin m → S) :=
      (Matrix.of fun i j => K (x i) (x j) * (1 - q (x j).1.val (x j).2)).det
    (∀ x y, Tendsto (fun n => Kn n (pn n x) (pn n y)) atTop (nhds (K x y))) →
    (∀ n a, IntegrableOn (fun x => 1 - q x.1.val x.2) (pn n ⁻¹' {a}) ν) ∧
    (∀ m, Integrable (F m) (Measure.pi fun _ => ν)) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial * ∫ x, F m x ∂(Measure.pi fun _ => ν)|) ∧
    Tendsto (fun n => (1 - Kn n * Matrix.diagonal (fun a => ∫ x in pn n ⁻¹' {a},
      1 - q x.1.val x.2 ∂ν)).det) atTop
      (nhds (∑' m : ℕ, (-1 : ℝ)^m / m.factorial * ∫ x, F m x ∂(Measure.pi fun _ => ν))) := by
  classical
  intro S ν pn K F hKl
  have hpn (n : ℕ) : Measurable (pn n) := measurable_fst.prodMk ((hp n).comp measurable_snd)
  -- Time indices are discrete, so measurability holds also in the equal-time blocks.
  have hq' : Measurable (fun x : S => q x.1.val x.2) :=
    measurable_from_prod_countable_right fun i => hq i.val
  have hKm : Measurable (fun z : S × S => K z.1 z.2) := by
    have hm : Measurable (fun z : (Fin (k + 1) × Fin (k + 1)) × (X × X) =>
        K (z.1.1, z.2.1) (z.1.2, z.2.2)) := by
      apply measurable_from_prod_countable_right
      intro ij
      change Measurable (fun z : X × X =>
        (∑ m : Fin N, A (k - ij.1.val) ij.1.val z.1 m * B ij.2.val z.2 m) -
          if ij.1 < ij.2 then R (ij.2.val - ij.1.val - 1) ij.1.val z.1 z.2 else 0)
      apply Measurable.sub
      · exact Finset.measurable_sum Finset.univ fun (m : Fin N) _ =>
          ((hAm (k - ij.1.val) ij.1.val m).comp measurable_fst).mul
            ((hBm ij.2.val m).comp measurable_snd)
      · split_ifs
        · exact hRm _ _
        · exact measurable_const
    have hpair : Measurable (fun z : S × S => ((z.1.1, z.2.1), (z.1.2, z.2.2))) :=
      (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd)
    change Measurable ((fun z : (Fin (k + 1) × Fin (k + 1)) × (X × X) =>
      K (z.1.1, z.2.1) (z.1.2, z.2.2)) ∘ (fun z : S × S => ((z.1.1, z.2.1), (z.1.2, z.2.2))))
    exact hm.comp hpair
  have hseries := tendsto_cell_fredholm_expansion ν (fun n => Fin (k + 1) × Fin (d n))
    pn hpn (fun x => 1 - q x.1.val x.2) (hq'.const_sub 1)
    (1 + L) (fun x => (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hqL _ _) 1))
    K Kn hKm D hD hKb hKl
  exact hseries
/-- The compact determinant identity follows from `det_weighted_extendedKernel_grid`,
`tendsto_adjacent_cell_propagation` and `tendsto_cell_fredholm_expansion`. -/
theorem compact_propagation_fredholm_expansion {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (N k : ℕ)
    (d : ℕ → ℕ) (p : (n : ℕ) → X → Fin (d n)) (hp : ∀ n, Measurable (p n))
    (r : (n : ℕ) → Fin (d n) → X) (c : X → X)
    (hr : ∀ x, Tendsto (fun n => r n (p n x)) atTop (nhds (c x)))
    (P : ℕ → X → X → ℝ) (U V : Fin N → X → ℝ) (q : ℕ → X → ℝ)
    (hP : ∀ i, Continuous (fun z : X × X => P i z.1 z.2))
    (hU : ∀ m, Continuous (U m)) (hV : ∀ m, Continuous (V m)) (hq : ∀ i, Measurable (q i))
    (hPc : ∀ i x y, P i (c x) (c y) = P i x y)
    (hUc : ∀ m x, U m (c x) = U m x) (hVc : ∀ m x, V m (c x) = V m x)
    (L : ℝ) (hqL : ∀ i x, |q i x| ≤ L)
    (C : ℝ) (hC : 0 ≤ C) (hPb : ∀ i x y, |P i x y| ≤ C)
    (hUb : ∀ m x, |U m x| ≤ C) (hVb : ∀ m x, |V m x| ≤ C) :
    let w (b : Bool) (i : ℕ) (x : X) := if b then q i x else 1
    ∃ (R : ℕ → ℕ → X → X → ℝ) (A : ℕ → ℕ → X → Fin N → ℝ)
      (B : Bool → ℕ → X → Fin N → ℝ),
      R 0 = P ∧ (∀ i x m, A 0 i x m = V m x) ∧ (∀ b x m, B b 0 x m = U m x) ∧
      (∀ h i x y, Integrable (fun z => P i x z * R h (i + 1) z y) μ ∧
        R (h + 1) i x y = ∫ z, P i x z * R h (i + 1) z y ∂μ) ∧
      (∀ h i x m, Integrable (fun z => P i x z * A h (i + 1) z m) μ ∧
        A (h + 1) i x m = ∫ z, P i x z * A h (i + 1) z m ∂μ) ∧
      (∀ b j, j < k → ∀ x m, Integrable (fun z => P j z x * w b j z * B b j z m) μ ∧
        B b (j + 1) x m = ∫ z, P j z x * w b j z * B b j z m ∂μ) ∧
      (∀ h i, Measurable (fun z : X × X => R h i z.1 z.2)) ∧
      (∀ h i m, Measurable (fun x => A h i x m)) ∧ (∀ b i m, Measurable (fun x => B b i x m)) ∧
      let E (b : Bool) (i j : Fin N) (x : X) := B b k x i * w b k x * V j x
      let M (b : Bool) : Matrix (Fin N) (Fin N) ℝ := fun i j => ∫ x, E b i j x ∂μ
      let S := Fin (k + 1) × X
      let ν : Measure S := Measure.count.prod μ
      let K (x y : S) :=
        (∑ m : Fin N, A (k - x.1.val) x.1.val x.2 m * B false y.1.val y.2 m) -
          if x.1 < y.1 then R (y.1.val - x.1.val - 1) x.1.val x.2 y.2 else 0
      let F (m : ℕ) (x : Fin m → S) :=
        (Matrix.of fun i j => K (x i) (x j) * (1 - q (x j).1.val (x j).2)).det
      (∀ b i j, Integrable (E b i j) μ) ∧ (∀ m, Integrable (F m) (Measure.pi fun _ => ν)) ∧
      Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial * ∫ x, F m x ∂(Measure.pi fun _ => ν)|) ∧
      (1 - M false + M true).det =
        ∑' m : ℕ, (-1 : ℝ)^m / m.factorial * ∫ x, F m x ∂(Measure.pi fun _ => ν) := by
  classical
  intro w
  let Pn (n i : ℕ) : Matrix (Fin (d n)) (Fin (d n)) ℝ := fun a b => P i (r n a) (r n b)
  let Un (n : ℕ) : Matrix (Fin N) (Fin (d n)) ℝ := fun m a => U m (r n a)
  let Vn (n : ℕ) : Matrix (Fin (d n)) (Fin N) ℝ := fun a m => V m (r n a)
  let e (b : Bool) (n i : ℕ) (a : Fin (d n)) := ∫ x in p n ⁻¹' {a}, w b i x ∂μ
  let En (b : Bool) (n i : ℕ) := Matrix.diagonal (e b n i)
  let Qn (n i : ℕ) := Pn n i * En false n (i + 1)
  let Rn (n h i : ℕ) := adjacentPropagation (Qn n) i h * Pn n (i + h)
  let An (n h i : ℕ) := adjacentPropagation (Qn n) i h * Vn n
  let Bn (b : Bool) (n j : ℕ) :=
    Un n * adjacentPropagation (fun i => En b n i * Pn n i) 0 j
  let W := max 1 L
  let c (h : ℕ) := (C * W * μ.real univ) ^ h * C
  have hw (b : Bool) (i : ℕ) : Measurable (w b i) := by cases b <;> simp [w, hq]
  have hW : 0 ≤ W := zero_le_one.trans (le_max_left _ _)
  have hwW (b : Bool) (i : ℕ) (x : X) : |w b i x| ≤ W := by
    cases b
    · exact abs_one.trans_le (le_max_left _ _)
    · exact (hqL i x).trans (le_max_right _ _)
  have hPl (i : ℕ) (x y : X) : Tendsto (fun n => Pn n i (p n x) (p n y)) atTop
      (nhds (P i x y)) := by
    rw [← hPc i x y]
    exact (hP i).continuousAt.tendsto.comp ((hr x).prodMk_nhds (hr y))
  have hUl (m x) := (hU m).continuousAt.tendsto.comp (hr x)
  have hVl (m x) := (hV m).continuousAt.tendsto.comp (hr x)
  simp only [hUc] at hUl
  simp only [hVc] at hVl
  -- Take the compact limit of the free blocks and the terminal columns.
  obtain ⟨_, hRnb, R, hR₀, hRstep, hRm, _, hRlim⟩ :=
    tendsto_adjacent_cell_propagation μ d p hp (fun n => Fin (d n)) p P P Pn Pn (w false)
      (hw false) W hW (hwW false) (fun i => (hP i).measurable)
      (fun i => (hP i).measurable) C C hC hC (fun _ i _ _ => hPb i _ _)
      (fun _ i _ _ => hPb i _ _) hPl hPl
  obtain ⟨_, hAnb, A, hA₀, hAstep, hAm, _, hAlim⟩ :=
    tendsto_adjacent_cell_propagation μ d p hp (fun _ => Fin N) (fun _ m => m) P
      (fun _ x m => V m x) Pn (fun n _ => Vn n) (w false)
      (hw false) W hW (hwW false) (fun i => (hP i).measurable)
      (fun _ => measurable_from_prod_countable_left fun m => (hV m).measurable)
      C C hC hC (fun _ i _ _ => hPb i _ _) (fun _ _ _ _ => hVb _ _)
      hPl (fun _ x m => hVl m x)
  -- Reverse the starting index and transpose the steps to propagate the initial rows.
  have hrev (b : Bool) := tendsto_adjacent_cell_propagation μ d p hp (fun _ => Fin N)
    (fun _ m => m) (fun i x y => P (k - (i + 1)) y x) (fun _ x m => U m x)
    (fun n i => (Pn n (k - (i + 1))).transpose) (fun n _ => (Un n).transpose)
    (fun i => w b (k - i)) (fun _ => hw b _) W hW (fun _ => hwW b _)
    (fun i => (hP (k - (i + 1))).measurable.comp measurable_swap)
    (fun _ => measurable_from_prod_countable_left fun m => (hU m).measurable)
    C C hC hC (fun _ _ _ _ => hPb _ _ _) (fun _ _ _ _ => hUb _ _)
    (fun i x y => hPl (k - (i + 1)) y x) (fun _ x m => hUl m x)
  choose H hH₀ hHstep hHm _ hHlim using fun b => (hrev b).2.2
  let B (b : Bool) (j : ℕ) (x : X) (m : Fin N) := H b j (k - j) x m
  have hBn_eq (b n j) (hj : j ≤ k) :
      Bn b n j =
        (adjacentPropagation
          (fun i => (Pn n (k - (i + 1))).transpose * En b n (k - (i + 1)))
          (k - j) j * (Un n).transpose).transpose :=
    (reverse_adjacent_cell_propagation (Pn n) (En b n) (fun _ => Matrix.diagonal_transpose _)
      (Un n) k j hj).symm
  have hBnb (b n j m a) (hj : j ≤ k) : |Bn b n j m a| ≤ c j := by
    rw [hBn_eq b n j hj]
    exact (hrev b).2.1 n (k - j) j a m
  have hBlim (b j) (hj : j ≤ k) (x : X) (m : Fin N) :
      Tendsto (fun n => Bn b n j m (p n x)) atTop (nhds (B b j x m)) := by
    simp only [hBn_eq b _ j hj, Matrix.transpose_apply]
    exact hHlim b j (k - j) x m
  have hBm (b j m) : Measurable (fun x => B b j x m) :=
    (hHm b j (k - j)).comp (measurable_id.prodMk measurable_const)
  have hAm' (h i m) : Measurable (fun x => A h i x m) :=
    (hAm h i).comp (measurable_id.prodMk measurable_const)
  refine ⟨R, A, B, hR₀, fun i x m => congrFun (congrFun (congrFun hA₀ i) x) m,
    fun b x m => congrFun (congrFun (congrFun (hH₀ b) (k - 0)) x) m, ?_, ?_, ?_, hRm, hAm', hBm, ?_⟩
  · simpa only [w, Bool.false_eq_true, ite_false, mul_one] using hRstep
  · simpa only [w, Bool.false_eq_true, ite_false, mul_one] using hAstep
  · intro b j hj x m
    have hj₁ : k - (k - (j + 1) + 1) = j := by omega
    have hj₂ : k - (j + 1) + 1 = k - j := by omega
    simpa only [B, hj₁, hj₂, Nat.sub_sub_self (Nat.le_of_lt hj)] using hHstep b j (k - (j + 1)) x m
  intro E M S ν K F
  let Mn (b : Bool) (n : ℕ) := Bn b n k * En b n k * Vn n
  have hM (b : Bool) (i j : Fin N) := tendsto_sum_cell_convolution μ d p hp (w b k)
    (B b k · i) (V j) (fun n a => Bn b n k i a) (fun n a => Vn n a j)
    (hw b k) (hBm b k i) (hV j).measurable (c k) C W (by
      exact mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg hC hW) ENNReal.toReal_nonneg) _) hC) hW
    (hwW b k)
    (fun n a => hBnb b n k i a le_rfl) (fun _ _ => hVb _ _)
    (fun x => hBlim b k le_rfl x i) (hVl j)
  have hMlim (b : Bool) : Tendsto (Mn b) atTop (nhds (M b)) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    -- The last contraction is the overlap of two mode factors.
    have hentry (n : ℕ) : Mn b n i j =
        ∑ a, (Bn b n k i a * Vn n a j) * e b n k a := by
      simp only [Mn, En]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, mul_right_comm]
    simpa only [hentry] using (hM b i j).2.2
  let Kn (n : ℕ) : Matrix (Fin (k + 1) × Fin (d n)) (Fin (k + 1) × Fin (d n)) ℝ :=
    timeColumn (fun i : Fin (k + 1) => An n (k - i.val) i.val) *
      timeRow (fun j : Fin (k + 1) => Bn false n j.val) -
      timeMatrix (fun i j : Fin (k + 1) =>
        if i < j then Rn n (j.val - i.val - 1) i.val else 0)
  have hKn (n) (x y : Fin (k + 1) × Fin (d n)) : Kn n x y =
      (∑ m, An n (k - x.1.val) x.1.val x.2 m * Bn false n y.1.val m y.2) -
        if x.1 < y.1 then Rn n (y.1.val - x.1.val - 1) x.1.val x.2 y.2 else 0 := by
    by_cases h : x.1 < y.1 <;> simp [Kn, timeColumn, timeRow, timeMatrix, Matrix.mul_apply, h]
  let D := ∑ h ∈ Finset.range (k + 1), c h
  have hc (h : ℕ) : 0 ≤ c h := by
    exact mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg hC hW) ENNReal.toReal_nonneg) _) hC
  have hD (h : ℕ) (hh : h ≤ k) : c h ≤ D :=
    Finset.single_le_sum (fun j _ => hc j) (Finset.mem_range.mpr (by omega))
  have hD₀ : 0 ≤ D := Finset.sum_nonneg (fun h _ => hc h)
  have hKb (n) (x y : Fin (k + 1) × Fin (d n)) : |Kn n x y| ≤ N * (D * D) + D := by
    rw [hKn]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ _ : Fin N, D * D := by
          apply Finset.sum_le_sum
          intro m _
          rw [abs_mul]
          exact mul_le_mul ((hAnb n x.1.val _ _ _).trans (hD _ (by omega)))
            ((hBnb false n y.1.val m y.2 (by omega)).trans (hD _ (by omega)))
            (abs_nonneg _) hD₀
        _ = _ := by simp
    · split_ifs
      · exact (hRnb n x.1.val _ _ _).trans (hD _ (by omega))
      · simpa only [abs_zero] using hD₀
  let pn (n : ℕ) (x : S) := (x.1, p n x.2)
  have hKl (x y : S) : Tendsto (fun n => Kn n (pn n x) (pn n y)) atTop (nhds (K x y)) := by
    simp only [hKn, pn, K]
    apply Tendsto.sub
    · exact tendsto_finsetSum _ fun m _ => (hAlim _ _ x.2 m).mul
        (hBlim false y.1.val (by omega) y.2 m)
    · split_ifs
      · exact hRlim _ _ x.2 y.2
      · exact tendsto_const_nhds
  obtain ⟨_, hFi, hFs, hFl⟩ := compact_time_kernel_series_limit μ N k d p hp R A (B false) q
    hRm hAm' (hBm false) hq L hqL Kn (N * (D * D) + D) (by positivity) hKb hKl
  refine ⟨fun b i j => (hM b i j).2.1, hFi, hFs, ?_⟩
  -- Use the finite resolvent at every mesh, then take the two limits of its determinant.
  have hdet (n : ℕ) :
      (1 - Kn n * Matrix.diagonal (fun a => ∫ x in pn n ⁻¹' {a}, 1 - q x.1.val x.2 ∂ν)).det =
        (1 - Mn false n + Mn true n).det := by
    exact (det_cell_propagation_overlap μ (p n) k (Pn n) (Un n) (Vn n) q hq L hqL).2.2
  exact tendsto_nhds_unique ((continuous_id.matrix_det).continuousAt.tendsto.comp
    ((tendsto_const_nhds.sub (hMlim false)).add (hMlim true)))
    (hFl.congr' (Eventually.of_forall hdet))
/-- Box restriction equals zero extension by `Measure.restrict_pi_pi` and
`Matrix.det_eq_zero_of_column_eq_zero`. -/
theorem integral_box_fredholm_coefficient {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (S : Set X) (hS : MeasurableSet S)
    (K : X → X → ℝ) (m : ℕ)
    (hI : Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi fun _ => μ.restrict S)) :
    let L (x y : X) := S.indicator (fun y => S.indicator (fun x => K x y) x) y
    Integrable (fun x : Fin m → X => (Matrix.of fun i j => L (x i) (x j)).det)
        (Measure.pi fun _ => μ) ∧
    (∫ x : Fin m → X, (Matrix.of fun i j => L (x i) (x j)).det ∂(Measure.pi fun _ => μ)) =
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det
        ∂(Measure.pi fun _ => μ.restrict S) := by
  classical
  intro L
  let T : Set (Fin m → X) := Set.pi Set.univ (fun _ => S)
  have hT : MeasurableSet T := MeasurableSet.univ_pi (fun _ => hS)
  rw [← Measure.restrict_pi_pi] at hI ⊢
  -- A tuple with an endpoint outside the box has a zero column.
  have he (x : Fin m → X) : (Matrix.of fun i j => L (x i) (x j)).det =
      T.indicator (fun y => (Matrix.of fun i j => K (y i) (y j)).det) x := by
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      congr 1
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply]
      exact (indicator_of_mem (hx j (Set.mem_univ _)) _).trans (indicator_of_mem (hx i (Set.mem_univ
        _)) _)
    · rw [indicator_of_notMem hx]
      have hn : ¬ ∀ i, x i ∈ S := fun h => hx (fun i _ => h i)
      obtain ⟨j, hj⟩ := not_forall.mp hn
      exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => by
        change S.indicator (fun y => S.indicator (fun z => K z y) (x i)) (x j) = 0
        exact indicator_of_notMem hj _)
  simp_rw [he]
  exact ⟨(integrable_indicator_iff hT).mpr hI, integral_indicator hT⟩
end PathLaws
