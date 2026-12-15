/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

/- Adapted for Lean Pool from roos-j/lean-trilinearht at
7b4209609e6a7fb9d9935973ee8541495f943660. Imports, names, proof organization and
Mathlib interfaces have been updated; original authorship is retained above. -/

meta import LeanPool.TrilinearHilbertTransform.Auto.ProofTools -- shake: keep

public import LeanPool.TrilinearHilbertTransform.Auto.Sec143PowerCostsFrozenComplements

/-!
# Sparse pattern bounds

Stopping-cell estimates and integrated bounds for patterns with three side factors.
-/

@[expose] public section

section

namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

/-- Blueprint `eq:min-power` (line 2445): `min(η, x) ≤ η^{1-p} x^p` for `x ≥ 0`, `0 ≤ p ≤ 1`. -/
theorem min_le_rpow_mul {η x p : ℝ} (hη : 0 ≤ η) (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min η x ≤ η ^ (1 - p) * x ^ p := by
  rcases le_total η x with h | h
  · rw [min_eq_left h]
    calc η = η ^ (1 - p) * η ^ p := by
          rcases hη.eq_or_lt with h0 | h0
          · rw [← h0]
            rcases hp0.eq_or_lt with hp | hp
            · rw [← hp]; simp
            · rw [Real.zero_rpow hp.ne', mul_zero]
          · rw [← Real.rpow_add h0]; simp
      _ ≤ η ^ (1 - p) * x ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hη h hp0) (Real.rpow_nonneg hη _)
  · rw [min_eq_right h]
    calc x = x ^ (1 - p) * x ^ p := by
          rcases hx.eq_or_lt with h0 | h0
          · rw [← h0]
            rcases hp0.eq_or_lt with hp | hp
            · rw [← hp]; simp
            · rw [Real.zero_rpow hp.ne', mul_zero]
          · rw [← Real.rpow_add h0]; simp
      _ ≤ η ^ (1 - p) * x ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx h (by linarith))
            (Real.rpow_nonneg hx _)

/-- Blueprint lines 2433-2436: on each remainder the stopping cell gives
`a_Q b_Q ≤ √(m_a m_b)`, and pointwise Cauchy–Schwarz over the indices `ν` gives
`Σ_ν √(m_{a,ν} m_{b,ν}) ≤ √(Σ_ν m_{a,ν}) √(Σ_ν m_{b,ν})`. -/
theorem hull_maxima_cauchy_schwarz {ι : Type*} (s : Finset ι) (ma mb : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ ma i) (hb : ∀ i ∈ s, 0 ≤ mb i) :
    ∑ i ∈ s, Real.sqrt (ma i * mb i) ≤
      Real.sqrt (∑ i ∈ s, ma i) * Real.sqrt (∑ i ∈ s, mb i) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (ma i)) (fun i => Real.sqrt (mb i))
  calc ∑ i ∈ s, Real.sqrt (ma i * mb i) = ∑ i ∈ s, Real.sqrt (ma i) * Real.sqrt (mb i) :=
        Finset.sum_congr rfl fun i hi => Real.sqrt_mul (ha i hi) _
    _ ≤ _ := this
    _ = _ := by
        congr 2
        · exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
        · exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)

/-! ### Sparse decomposition and summation for the side estimate (blueprint lines 2425-2456) -/

/-- Blueprint lines 2430-2431: in a finite family of cells inside a root, the cells whose
average of a fixed energy `g` exceeds `λ` cover total length at most `(∫_root g) / λ`; the bound
is realized by the disjoint maximal stopping cells. -/
theorem stopping_cells_volume_le (G : RealDyadicGrid) (S : Finset (ℤ × ℤ)) (root : ℤ × ℤ)
    (hS : ∀ c ∈ S, dyadicGridCell G c.1 c.2 ⊆ dyadicGridCell G root.1 root.2)
    (g : ℝ → ℝ≥0∞) {lam : ℝ≥0∞} (hlam : lam ≠ 0) :
    volume (⋃ c ∈ S.filter (fun c => lam < dyadicEnergyAverage G g c),
      dyadicGridCell G c.1 c.2) ≤ (∫⁻ x in dyadicGridCell G root.1 root.2, g x) / lam := by
  classical
  set F := S.filter (fun c => lam < dyadicEnergyAverage G g c)
  set M := maximalDyadicCells G F
  have hdis := maximalDyadicCells_pairwiseDisjoint G F
  have hmeas : ∀ c ∈ M, MeasurableSet (dyadicGridCell G c.1 c.2) :=
    fun c _ => dyadicGridCell_measurable G c.1 c.2
  rw [← maximalDyadicCells_union G F, measure_biUnion_finset hdis hmeas]
  have hcell : ∀ c ∈ M, volume (dyadicGridCell G c.1 c.2) ≤
      (∫⁻ x in dyadicGridCell G c.1 c.2, g x) / lam := by
    intro c hc
    have hlt := (Finset.mem_filter.mp (maximalDyadicCells_subset G F hc)).2
    unfold dyadicEnergyAverage at hlt
    have hpos : ENNReal.ofReal (dyadicGridLength G c.1) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (dyadicGridLength_pos G c.1)
    have h1 : lam * ENNReal.ofReal (dyadicGridLength G c.1) ≤
        ∫⁻ x in dyadicGridCell G c.1 c.2, g x :=
      ((ENNReal.lt_div_iff_mul_lt (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).mp hlt).le
    rw [dyadicGridCell_volume]
    rw [ENNReal.le_div_iff_mul_le (Or.inl hlam) (Or.inl (ne_top_of_lt hlt)), mul_comm]
    exact h1
  calc ∑ c ∈ M, volume (dyadicGridCell G c.1 c.2)
      ≤ ∑ c ∈ M, (∫⁻ x in dyadicGridCell G c.1 c.2, g x) / lam := Finset.sum_le_sum hcell
    _ = (∫⁻ x in ⋃ c ∈ M, dyadicGridCell G c.1 c.2, g x) / lam := by
        rw [lintegral_biUnion_finset hdis hmeas, ENNReal.sum_div]
    _ ≤ _ := by
        gcongr
        exact Set.iUnion₂_subset fun c hc =>
          hS c (Finset.mem_filter.mp (maximalDyadicCells_subset G F hc)).1

/-- Blueprint line 2436 ("a child's squared average is at most twice its parent's"):
`∫_L g ≤ 2 |L| ⨍_p g` for a child `L` of `p`. -/
theorem child_lintegral_le (G : RealDyadicGrid) {p L : ℤ × ℤ} (hL : L ∈ dyadicChildren G p)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in dyadicGridCell G L.1 L.2, g x ≤
      2 * ENNReal.ofReal (dyadicGridLength G L.1) * dyadicEnergyAverage G g p := by
  have hd := dyadicChildren_depth G p L hL
  have hlen : dyadicGridLength G p.1 = 2 * dyadicGridLength G L.1 := by
    rw [hd, ← dyadicGridLength_half G p.1]; ring
  have hp := dyadicGridLength_pos G p.1
  have hpne : ENNReal.ofReal (dyadicGridLength G p.1) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  calc ∫⁻ x in dyadicGridCell G L.1 L.2, g x ≤ ∫⁻ x in dyadicGridCell G p.1 p.2, g x :=
        lintegral_mono_set (dyadicChildren_subset G p L hL)
    _ = ENNReal.ofReal (dyadicGridLength G p.1) * dyadicEnergyAverage G g p := by
        unfold dyadicEnergyAverage
        rw [ENNReal.mul_div_cancel hpne ENNReal.ofReal_ne_top]
    _ = 2 * ENNReal.ofReal (dyadicGridLength G L.1) * dyadicEnergyAverage G g p := by
        rw [hlen, ENNReal.ofReal_mul (by norm_num)]
        norm_num

section PatternEstimates3
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

open Classical in
/-- Blueprint `eq:min-power` with `eq:three-sides` integrated over paths: cell quantities bounded by
`K u_I √u_I`, where the weights `u_I` have path sums at most `T`, contribute to the active
minimum at most `η^{1-p} K^p T^{3p/2} |R|`. -/
theorem power_min_sum_le (Gd : RealDyadicGrid) (S : Finset (ℤ × ℤ)) (root : ℤ × ℤ)
    (hroot : ∀ I ∈ S, dyadicGridCell Gd I.1 I.2 ⊆ dyadicGridCell Gd root.1 root.2)
    (x u : ℤ × ℤ → ℝ) (hx : ∀ I ∈ S, 0 ≤ x I) (hu : ∀ I, 0 ≤ u I) {K T : ℝ} (hK : 0 ≤ K)
    (hxu : ∀ I ∈ S, x I ≤ K * (u I * Real.sqrt (u I)))
    (hT : ∀ y : ℝ, ∑ I ∈ S.filter (fun I => y ∈ dyadicGridCell Gd I.1 I.2), u I ≤ T)
    {η p : ℝ} (hη : 0 ≤ η) (hp : 2 / 3 < p) (hp1 : p ≤ 1) :
    ∑ I ∈ S, dyadicGridLength Gd I.1 * min η (x I) ≤
      η ^ (1 - p) * K ^ p * (T ^ (p / 2) * T ^ (p / 2) * T ^ (p / 2) *
        dyadicGridLength Gd root.1) := by
  have hp0 : 0 < p := by linarith
  have hcell : ∀ I ∈ S, dyadicGridLength Gd I.1 * min η (x I) ≤
      η ^ (1 - p) * K ^ p * (dyadicGridLength Gd I.1 *
        (Real.sqrt (u I) * Real.sqrt (u I) * Real.sqrt (u I)) ^ p) := by
    intro I hI
    have hr := dyadicGridLength_pos Gd I.1
    have hm := min_le_rpow_mul hη (hx I hI) hp0.le hp1
    have hpow : x I ^ p ≤ K ^ p * (Real.sqrt (u I) * Real.sqrt (u I) * Real.sqrt (u I)) ^ p := by
      rw [← Real.mul_rpow hK (by positivity)]
      refine Real.rpow_le_rpow (hx I hI) ((hxu I hI).trans (le_of_eq ?_)) hp0.le
      rw [Real.mul_self_sqrt (hu I)]
    calc dyadicGridLength Gd I.1 * min η (x I)
        ≤ dyadicGridLength Gd I.1 * (η ^ (1 - p) * (K ^ p *
            (Real.sqrt (u I) * Real.sqrt (u I) * Real.sqrt (u I)) ^ p)) :=
          mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hpow
            (Real.rpow_nonneg hη _))) hr.le
      _ = _ := by ring
  have hpc := power_cost_bound Gd S (fun I => Real.sqrt (u I)) (fun I => Real.sqrt (u I))
    (fun I => Real.sqrt (u I)) (fun I _ => Real.sqrt_nonneg _) (fun I _ => Real.sqrt_nonneg _)
    (fun I _ => Real.sqrt_nonneg _) root hroot (Ca := T) (Cb := T) (Cc := T)
    (fun y => by simp_rw [Real.sq_sqrt (hu _)]; exact hT y)
    (fun y => by simp_rw [Real.sq_sqrt (hu _)]; exact hT y)
    (fun y => by simp_rw [Real.sq_sqrt (hu _)]; exact hT y) hp
  calc _ ≤ ∑ I ∈ S, η ^ (1 - p) * K ^ p * (dyadicGridLength Gd I.1 *
        (Real.sqrt (u I) * Real.sqrt (u I) * Real.sqrt (u I)) ^ p) := Finset.sum_le_sum hcell
    _ = η ^ (1 - p) * K ^ p * ∑ I ∈ S, dyadicGridLength Gd I.1 *
        (Real.sqrt (u I) * Real.sqrt (u I) * Real.sqrt (u I)) ^ p := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpc (by positivity)

end PatternEstimates3

section ExportedSide
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

open Classical in
/-- Blueprint `eq:three-sides` with `eq:min-power`, for the sum of the norms of the error-free
patterns with at least three sides: their contribution to the active minimum is at most
`η^{1-p} (81 C B)^p T^{3p/2} |R|`. -/
theorem three_side_patterns_sum_le (Gd : RealDyadicGrid) {γ : Type*} (S : Finset (ℤ × ℤ))
    (root : ℤ × ℤ) (hroot : ∀ I ∈ S, dyadicGridCell Gd I.1 I.2 ⊆ dyadicGridCell Gd root.1 root.2)
    (Gs : ℤ × ℤ → Finset γ)
    (Λ : ℤ × ℤ → MultilinearMap (RingHom.id ℂ) (fun _ : Fin 4 => W) ℂ) {C Bs : ℝ}
    (hC : 0 ≤ C) (hBs : 0 ≤ Bs)
    (hΛ : ∀ I ∈ S, ∀ x : Fin 4 → W, ‖Λ I x‖ ≤
      C * ∏ l, (‖x l‖ / Real.sqrt (dyadicGridLength Gd I.1)))
    (a s e : ℤ × ℤ → γ → Fin 4 → W)
    (hsize : ∀ I ∈ S, ∀ G ∈ Gs I, ∀ l, ‖a I G l‖ ≤ Bs * Real.sqrt (dyadicGridLength Gd I.1) ∧
      ‖s I G l‖ ≤ Bs * Real.sqrt (dyadicGridLength Gd I.1))
    {T : ℝ} (hT : ∀ x : ℝ, ∑ I ∈ S.filter (fun I => x ∈ dyadicGridCell Gd I.1 I.2),
      ∑ G ∈ Gs I, ∑ l, ‖s I G l‖ ^ 2 / dyadicGridLength Gd I.1 ≤ T)
    {η p : ℝ} (hη : 0 ≤ η) (hp : 2 / 3 < p) (hp1 : p ≤ 1) :
    ∑ I ∈ S, dyadicGridLength Gd I.1 * min η (∑ σ ∈ Finset.univ.filter
        (fun σ : Fin 4 → Fin 3 => (∀ l, σ l ≠ 2) ∧ 3 ≤ patternCount σ 1),
          ‖∑ G ∈ Gs I, Λ I (patternPiece (a I G) (s I G) (e I G) σ)‖) ≤
      η ^ (1 - p) * (81 * C * Bs) ^ p *
        (T ^ (p / 2) * T ^ (p / 2) * T ^ (p / 2) * dyadicGridLength Gd root.1) := by
  set u : ℤ × ℤ → ℝ := fun I => ∑ G ∈ Gs I, ∑ l, ‖s I G l‖ ^ 2 / dyadicGridLength Gd I.1
  have hu0 : ∀ I, 0 ≤ u I := fun I => Finset.sum_nonneg fun G _ =>
    Finset.sum_nonneg fun l _ => div_nonneg (sq_nonneg _) (dyadicGridLength_pos Gd I.1).le
  have hcard : (Finset.univ.filter (fun σ : Fin 4 → Fin 3 =>
      (∀ l, σ l ≠ 2) ∧ 3 ≤ patternCount σ 1)).card ≤ 81 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  refine power_min_sum_le Gd S root hroot _ u (fun I _ => Finset.sum_nonneg fun _ _ =>
    norm_nonneg _) hu0 (by positivity) (fun I hI => ?_) hT hη hp hp1
  calc ∑ σ ∈ Finset.univ.filter (fun σ : Fin 4 → Fin 3 =>
        (∀ l, σ l ≠ 2) ∧ 3 ≤ patternCount σ 1),
        ‖∑ G ∈ Gs I, Λ I (patternPiece (a I G) (s I G) (e I G) σ)‖
      ≤ ∑ _σ ∈ Finset.univ.filter (fun σ : Fin 4 → Fin 3 =>
          (∀ l, σ l ≠ 2) ∧ 3 ≤ patternCount σ 1), C * Bs * (u I * Real.sqrt (u I)) :=
        Finset.sum_le_sum fun σ hσ => three_side_pattern_cell Gd I (Gs I) (Λ I) hC (hΛ I hI)
          (a I) (s I) (e I) (hsize I hI) (Finset.mem_filter.mp hσ).2
    _ ≤ 81 * (C * Bs * (u I * Real.sqrt (u I))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (by have := hu0 I; positivity)
    _ = 81 * C * Bs * (u I * Real.sqrt (u I)) := by ring

end ExportedSide

theorem norm_list_map_sum_le {α E : Type*} [SeminormedAddCommGroup E] (L : List α) (f : α → E) :
    ‖(L.map f).sum‖ ≤ (L.map fun x => ‖f x‖).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem list_map_sum_le {α : Type*} (L : List α) {f g : α → ℝ} (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

open Classical in
/-- Blueprint lines 2372-2384 and 2447-2449 (`eq:three-sides`, `eq:min-power`): if the cell
values `h_I` are bounded by sums over terms `o` and groups `G ∈ gs I` of products of three
    nonnegative
strong factors, whose group-summed squares have path caps `C_a o, C_b o, C_c o`, then
`Σ_I |I| min(η, ‖h_I‖) ≤ η^{1-p} Σ_o (C_a C_b C_c)^{p/2} |R|` for `2/3 < p ≤ 1`. -/
theorem min_three_strong (Gd : RealDyadicGrid) (S : Finset (ℤ × ℤ)) (root : ℤ × ℤ)
    (hroot : ∀ I ∈ S, dyadicGridCell Gd I.1 I.2 ⊆ dyadicGridCell Gd root.1 root.2)
    {ω γ : Type*} (Os : Finset ω) (gs : ℤ × ℤ → Finset γ) (fa fb fc : ω → ℤ × ℤ → γ → ℝ)
    (ha : ∀ o I G, 0 ≤ fa o I G) (hb : ∀ o I G, 0 ≤ fb o I G)
    (Ca Cb Cc : ω → ℝ)
    (hCa : ∀ o ∈ Os, ∀ x, ∑ I ∈ S.filter (fun I => x ∈ dyadicGridCell Gd I.1 I.2),
      ∑ G ∈ gs I, fa o I G ^ 2 ≤ Ca o)
    (hCb : ∀ o ∈ Os, ∀ x, ∑ I ∈ S.filter (fun I => x ∈ dyadicGridCell Gd I.1 I.2),
      ∑ G ∈ gs I, fb o I G ^ 2 ≤ Cb o)
    (hCc : ∀ o ∈ Os, ∀ x, ∑ I ∈ S.filter (fun I => x ∈ dyadicGridCell Gd I.1 I.2),
      ∑ G ∈ gs I, fc o I G ^ 2 ≤ Cc o)
    (hval : ℤ × ℤ → ℝ)
    (hh : ∀ I ∈ S, hval I ≤ ∑ o ∈ Os, ∑ G ∈ gs I, fa o I G * fb o I G * fc o I G)
    {η p : ℝ} (hη : 0 ≤ η) (hp : 2 / 3 < p) (hp1 : p ≤ 1) :
    ∑ I ∈ S, dyadicGridLength Gd I.1 * min η (hval I) ≤
      η ^ (1 - p) * ∑ o ∈ Os, Ca o ^ (p / 2) * Cb o ^ (p / 2) * Cc o ^ (p / 2) *
        dyadicGridLength Gd root.1 := by
  have! hp0 : 0 < p := by linarith
  set! A : ω → ℤ × ℤ → ℝ := fun o I => Real.sqrt (∑ G ∈ gs I, fa o I G ^ 2)
  set! B : ω → ℤ × ℤ → ℝ := fun o I => Real.sqrt (∑ G ∈ gs I, fb o I G ^ 2)
  set! C : ω → ℤ × ℤ → ℝ := fun o I => Real.sqrt (∑ G ∈ gs I, fc o I G ^ 2)
  -- per cell: the group sum is at most the product of the three group norms
  have! hcell : ∀ o I, ∑ G ∈ gs I, fa o I G * fb o I G * fc o I G ≤
      A o I * B o I * C o I := by
    intro o I
    have! hcmax : ∀ G ∈ gs I, fc o I G ≤ C o I := fun G hG =>
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun G => fc o I G ^ 2)
        (fun _ _ => sq_nonneg _) hG)
    calc ∑ G ∈ gs I, fa o I G * fb o I G * fc o I G
        ≤ ∑ G ∈ gs I, fa o I G * fb o I G * C o I :=
          Finset.sum_le_sum fun G hG => mul_le_mul_of_nonneg_left (hcmax G hG)
            (mul_nonneg (ha o I G) (hb o I G))
      _ = (∑ G ∈ gs I, fa o I G * fb o I G) * C o I := by rw [Finset.sum_mul]
      _ ≤ A o I * B o I * C o I := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact sum_mul_le_sqrt_mul_sqrt _ _ _
  have! hAB : ∀ o I, 0 ≤ A o I * B o I * C o I := fun o I => by positivity
  calc ∑ I ∈ S, dyadicGridLength Gd I.1 * min η (hval I)
      ≤ ∑ I ∈ S, dyadicGridLength Gd I.1 * (η ^ (1 - p) *
          ∑ o ∈ Os, (A o I * B o I * C o I) ^ p) := by
        refine Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_left ?_
          (dyadicGridLength_pos Gd I.1).le
        have! h1 : hval I ≤ ∑ o ∈ Os, A o I * B o I * C o I :=
          (hh I hI).trans (Finset.sum_le_sum fun o _ => hcell o I)
        refine (min_le_min_left η h1).trans ((min_le_rpow_mul hη
          (Finset.sum_nonneg fun o _ => hAB o I) hp0.le hp1).trans ?_)
        exact mul_le_mul_of_nonneg_left (rpow_finsetSum_le _ _ (fun o _ => hAB o I) hp0 hp1)
          (by positivity)
    _ = η ^ (1 - p) * ∑ o ∈ Os, ∑ I ∈ S, dyadicGridLength Gd I.1 *
          (A o I * B o I * C o I) ^ p := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun I _ => by ring
    _ ≤ η ^ (1 - p) * ∑ o ∈ Os, Ca o ^ (p / 2) * Cb o ^ (p / 2) * Cc o ^ (p / 2) *
          dyadicGridLength Gd root.1 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o ho => ?_) (by positivity)
        refine power_cost_bound Gd S (A o) (B o) (C o) (fun I _ => Real.sqrt_nonneg _)
          (fun I _ => Real.sqrt_nonneg _) (fun I _ => Real.sqrt_nonneg _) root hroot
          (fun x => ?_) (fun x => ?_) (fun x => ?_) hp
        · refine le_trans (le_of_eq (Finset.sum_congr rfl fun I _ => ?_)) (hCa o ho x)
          exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · refine le_trans (le_of_eq (Finset.sum_congr rfl fun I _ => ?_)) (hCb o ho x)
          exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · refine le_trans (le_of_eq (Finset.sum_congr rfl fun I _ => ?_)) (hCc o ho x)
          exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The `2+2` patterns: two cores and two sides, no error. -/
theorem two_two_tuple : ∀ σ : Fin 4 → Fin 3, ((∀ l, σ l ≠ 2) ∧
    (Finset.univ.filter fun l => σ l = 0).card = 2 ∧
    (Finset.univ.filter fun l => σ l = 1).card = 2) → ∀ u : Fin 4,
    ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ σ c = 0 ∧ σ d = 0 ∧
      σ a = 1 ∧ σ b = 1 ∧ a ≠ u := by
  intro σ h u
  obtain ⟨a, b, hab, hsides⟩ := Finset.card_eq_two.mp h.2.2
  obtain ⟨c, d, hcd, hcores⟩ := Finset.card_eq_two.mp h.2.1
  have ha : σ a = 1 :=
    (Finset.mem_filter.mp (show a ∈ Finset.univ.filter (fun l => σ l = 1) by rw [hsides]; simp)).2
  have hb : σ b = 1 :=
    (Finset.mem_filter.mp (show b ∈ Finset.univ.filter (fun l => σ l = 1) by rw [hsides]; simp)).2
  have hc : σ c = 0 :=
    (Finset.mem_filter.mp (show c ∈ Finset.univ.filter (fun l => σ l = 0) by rw [hcores]; simp)).2
  have hd : σ d = 0 :=
    (Finset.mem_filter.mp (show d ∈ Finset.univ.filter (fun l => σ l = 0) by rw [hcores]; simp)).2
  have side_ne_core {i j : Fin 4} (hi : σ i = 1) (hj : σ j = 0) : i ≠ j := by
    rintro rfl
    rw [hj] at hi
    exact Fin.zero_ne_one hi
  by_cases hau : a = u
  · exact ⟨b, a, c, d, hab.symm, side_ne_core hb hc, side_ne_core hb hd, side_ne_core ha hc,
      side_ne_core ha hd, hcd, hc, hd, hb, ha, hau ▸ hab.symm⟩
  · exact ⟨a, b, c, d, hab, side_ne_core ha hc, side_ne_core ha hd, side_ne_core hb hc,
      side_ne_core hb hd, hcd, hc, hd, ha, hb, hau⟩

theorem card_two_two : (Finset.univ.filter fun σ : Fin 4 → Fin 3 => (∀ l, σ l ≠ 2) ∧
    (Finset.univ.filter fun l => σ l = 0).card = 2 ∧
    (Finset.univ.filter fun l => σ l = 1).card = 2).card = 6 := by
  classical
  let sides (σ : Fin 4 → Fin 3) := Finset.univ.filter fun l => σ l = 1
  let labels (s : Finset (Fin 4)) (l : Fin 4) : Fin 3 := if l ∈ s then 1 else 0
  have sides_labels (s : Finset (Fin 4)) : sides (labels s) = s := by
    ext l
    by_cases hl : l ∈ s <;> simp [sides, labels, hl]
  have cores_labels (s : Finset (Fin 4)) :
      (Finset.univ.filter fun l => labels s l = 0) = Finset.univ \ s := by
    ext l
    by_cases hl : l ∈ s <;> simp [labels, hl]
  calc
    _ = ((Finset.univ : Finset (Fin 4)).powersetCard 2).card := by
      refine Finset.card_nbij' sides labels ?_ ?_ ?_ (fun s _ => sides_labels s)
      · intro σ hσ
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2.2.2⟩
      · intro s hs
        have hcard := (Finset.mem_powersetCard.mp hs).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => ?_, ?_, ?_⟩
        · by_cases hl : l ∈ s <;> simp [labels, hl]
        · rw [cores_labels, Finset.card_sdiff_of_subset (Finset.subset_univ s), hcard,
            Finset.card_univ, Fintype.card_fin]
        · exact (congrArg Finset.card (sides_labels s)).trans hcard
      · intro σ hσ
        have binary : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1 := by decide
        funext l
        rcases binary (σ l) ((Finset.mem_filter.mp hσ).2.1 l) with hl | hl <;>
          simp [sides, labels, hl]
    _ = 6 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

/-- Blueprint lines 2839-2840 ("choose their thresholds so the union of exceptional roots has
length at most `|R|/4`") with path-packing line 429 ("for several rules take maximal cells in
their union and add their length bounds"): finitely many cut families of lengths at most
`ρ_i |R|` with `Σ ρ_i ≤ ρ` have maximal union cells of total length at most `ρ |R|`. -/
theorem exceptional_roots_le (G : RealDyadicGrid) {ι : Type*} (T : Finset ι)
    (F : ι → Finset (ℤ × ℤ)) (ρs : ι → ℝ) (root : ℤ × ℤ)
    (hF : ∀ i ∈ T, dyadicRootLength G (F i) ≤ ρs i * dyadicGridLength G root.1) {ρ : ℝ}
    (hρ : ∑ i ∈ T, ρs i ≤ ρ) :
    dyadicRootLength G (maximalDyadicCells G (T.biUnion F)) ≤ ρ * dyadicGridLength G root.1 := by
  classical
  have hw : ∀ c : ℤ × ℤ, 0 ≤ dyadicGridLength G c.1 := fun c => (dyadicGridLength_pos G c.1).le
  calc dyadicRootLength G (maximalDyadicCells G (T.biUnion F)) ≤
      dyadicRootLength G (T.biUnion F) :=
        Finset.sum_le_sum_of_subset_of_nonneg (maximalDyadicCells_subset G _) fun c _ _ => hw c
    _ ≤ ∑ i ∈ T, dyadicRootLength G (F i) := finite_union_weight_le T F _ hw
    _ ≤ ∑ i ∈ T, ρs i * dyadicGridLength G root.1 := Finset.sum_le_sum hF
    _ = (∑ i ∈ T, ρs i) * dyadicGridLength G root.1 := by rw [Finset.sum_mul]
    _ ≤ ρ * dyadicGridLength G root.1 :=
        mul_le_mul_of_nonneg_right hρ (dyadicGridLength_pos G root.1).le

end TrilinearHT.Auto

end
