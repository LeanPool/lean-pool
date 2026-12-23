/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Potential.ObstacleCutoff
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Mean
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Assembly

/-!
# Interior and boundary oscillation decay of obstacle solutions
-/

public section

open MeasureTheory Filter Topology Metric PLaplace.Positive
open scoped ENNReal NNReal

namespace PLaplace

/-- Weak Harnack controls a positive supersolution from a lower bound on a fixed measure fraction of
a ball. -/
theorem wh_fraction (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        IsSupersolution (euclidBall x (2 * r)) p b u G →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ u y) →
        ∀ A : ℝ, 0 ≤ A →
        volume.real (euclidBall x r : Set (Fin n → ℝ)) ≤
          2 * volume.real ({y | A ≤ u y} ∩ (euclidBall x r : Set (Fin n → ℝ))) →
        ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), c * A ≤ u y := by
  have hn0 : (0 : ℝ) < n - p := by linarith [hp.2]
  have hq : (0 : ℝ) < 1 ∧ (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - p) :=
    ⟨one_pos, by rw [lt_div_iff₀ hn0]; nlinarith [hp.1, hp.2]⟩
  obtain ⟨C, hC1, hWH⟩ := weakHarnack n p κ 1 hp hκ hq
  have hC0 : 0 < C := by linarith
  refine ⟨1 / (2 * C), by positivity, by rw [div_le_one (by positivity)]; linarith, ?_⟩
  intro Q b ν hν hS x r hr hQ u G hsup hu0 A hA hfrac
  obtain ⟨hint, m, hm0, hess, havg⟩ := hWH Q b ν hν hS x r hr hQ u G hsup hu0
  set E : Set (Fin n → ℝ) := (euclidBall x r : Set (Fin n → ℝ)) with hE
  have hEm : MeasurableSet E := (euclidBall x r).isOpen.measurableSet
  have hEfin : volume E ≠ ⊤ := by
    refine ((measure_mono fun y hy => ?_).trans_lt
      (measure_closedBall_lt_top (x := x) (r := r))).ne
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((PLaplace.norm_le_len _).trans (le_of_lt hy))
  have hEpos : 0 < volume.real E := by
    refine ENNReal.toReal_pos ((euclidBall x r).isOpen.measure_pos volume ⟨x, ?_⟩).ne' hEfin
    change len (x - x) < r
    rw [sub_self, PLaplace.len_zero]
    exact hr
  simp only [Real.rpow_one, div_one] at hint havg
  rw [setAverage_eq, smul_eq_mul] at havg
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict E)
    (ae_of_all _ fun y => le_max_right (u y) 0) hint A
  have hS1 : (volume.restrict E).real {y | A ≤ max (u y) 0} =
      volume.real ({y | A ≤ max (u y) 0} ∩ E) := by
    rw [measureReal_def, measureReal_def, Measure.restrict_apply' hEm]
  have hmono : volume.real ({y | A ≤ u y} ∩ E) ≤ volume.real ({y | A ≤ max (u y) 0} ∩ E) :=
    measureReal_mono (fun y hy => ⟨show A ≤ max (u y) 0 from le_max_of_le_left hy.1, hy.2⟩)
      (measure_ne_top_of_subset Set.inter_subset_right hEfin)
  rw [hS1] at hmarkov
  have hint0 : 0 ≤ ∫ y in E, max (u y) 0 := integral_nonneg fun y => le_max_right _ _
  have hkey : A * volume.real E ≤ 2 * ∫ y in E, max (u y) 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hfrac hA, mul_le_mul_of_nonneg_left hmono hA]
  have havg2 : A ≤ 2 * ((volume.real E)⁻¹ * ∫ y in E, max (u y) 0) := by
    rw [← mul_assoc, mul_comm 2, mul_assoc, le_inv_mul_iff₀ hEpos]
    linarith
  have hAm : 1 / (2 * C) * A ≤ m := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hae := ae_essInf_le (μ := volume.restrict E) (f := fun y => (u y : EReal))
  rw [hess] at hae
  filter_upwards [hae] with y hy
  exact hAm.trans (EReal.coe_le_coe_iff.1 hy)

/-- The weak Harnack estimate yields a decay step for a bounded subsolution with a zero set of fixed
relative measure. -/
theorem sub_decay {n : ℕ} {p κ c : ℝ}
    (hc : ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        IsSupersolution (euclidBall x (2 * r)) p b u G →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ u y) →
        ∀ A : ℝ, 0 ≤ A →
        volume.real (euclidBall x r : Set (Fin n → ℝ)) ≤
          2 * volume.real ({y | A ≤ u y} ∩ (euclidBall x r : Set (Fin n → ℝ))) →
        ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), c * A ≤ u y)
    {Q : TopologicalSpace.Opens (Fin n → ℝ)} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {ν : ℝ} (hν : 0 < ν) (hS : StructureOn Q p ν (κ * ν) b)
    {v : (Fin n → ℝ) → ℝ} {V : (Fin n → ℝ) → (Fin n → ℝ)} (hsub : IsSubsolution Q p b v V)
    {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hQ : euclidBall x (2 * r) ≤ Q) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), v y ≤ M)
    (hfrac : volume.real (euclidBall x r : Set (Fin n → ℝ)) ≤
      2 * volume.real ({y | v y ≤ 0} ∩ (euclidBall x r : Set (Fin n → ℝ)))) :
    ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), v y ≤ (1 - c) * M := by
  have hsup := PLaplace.isSupersolution_const_add
    (PLaplace.isSupersolution_mono (PLaplace.isSupersolution_reflect hsub) hQ) M
  have hset : {y | M ≤ M + -v y} = {y | v y ≤ 0} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have h := hc Q (fun x ξ => -b x (-ξ)) ν hν (PLaplace.structureOn_reflect hS) x r hr hQ _ _ hsup
    (by filter_upwards [hM] with y hy; linarith) M hM0 (by rw [hset]; exact hfrac)
  filter_upwards [h] with y hy
  linarith

/-- The oscillation of an obstacle solution above its obstacle decays near the boundary. -/
theorem boundary_decay {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    [Fact (1 ≤ p)] (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn Q p ν Λ b)
    {c : Fin n → ℝ} {R : ℝ} (hR : 0 < R) (hcQ : Metric.closedBall c R ⊆ (Q : Set (Fin n → ℝ)))
    {B : TopologicalSpace.Opens (Fin n → ℝ)} (hBc : (B : Set (Fin n → ℝ)) = Metric.ball c R)
    {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    {w : zeroTraceSubspace B p}
    (hw0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value)
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ Metric.sphere c R) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᵐ y ∂(volume.restrict (euclidBall x0 ρ : Set (Fin n → ℝ))),
      y ∈ (B : Set (Fin n → ℝ)) → ψ y + (w : SobolevSpace B p).value y ≤ ψ x0 + ε := by
  have hBQ : (B : Set (Fin n → ℝ)) ⊆ Q := by
    rw [hBc]
    exact Metric.ball_subset_closedBall.trans hcQ
  have : IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ))) := by
    rw [hBc]
    exact isFiniteMeasure_restrict.2 Metric.isBounded_ball.measure_lt_top.ne
  have hp2 : 2 ≤ p := hp.1.le
  set κ : ℝ := Λ / ν with hκdef
  have hκ : 1 ≤ κ := (one_le_div hνΛ.1).2 hνΛ.2
  have hS : StructureOn Q p ν (κ * ν) b := by
    rw [hκdef, div_mul_cancel₀ _ hνΛ.1.ne']
    exact hb
  obtain ⟨cc, hcc0, hcc1, hcc⟩ := wh_fraction n p κ hp hκ
  obtain ⟨C5, hC5, hU5⟩ := essSup_posPart_le_mean n p κ hp hκ
  -- a small Euclidean ball around `x0` in `Q` where `ψ < ψ(x0) + ε/2`
  have hx0Q : x0 ∈ (Q : Set (Fin n → ℝ)) := hcQ (Metric.sphere_subset_closedBall hx0)
  obtain ⟨δ, hδ, hδQ⟩ := Metric.isOpen_iff.1 Q.isOpen x0 hx0Q
  set r0 : ℝ := min (δ / 8) (ε / (16 * ((K : ℝ) + 1))) with hr0
  have hr0pos : 0 < r0 := lt_min (by positivity) (by positivity)
  set k : ℝ := ψ x0 + ε / 2 with hk
  have hlenQ : ∀ s : ℝ, s ≤ 4 * r0 → {y | len (y - x0) ≤ s} ⊆ (Q : Set (Fin n → ℝ)) := by
    intro s hs y hy
    refine hδQ ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := (PLaplace.norm_le_len (y - x0)).trans hy
    have h2 : r0 ≤ δ / 8 := min_le_left _ _
    linarith
  set D : TopologicalSpace.Opens (Fin n → ℝ) := euclidBall x0 (4 * r0) with hDdef
  have hDQ : (D : Set (Fin n → ℝ)) ⊆ Q := fun y hy =>
    hlenQ (4 * r0) le_rfl (show len (y - x0) ≤ 4 * r0 from le_of_lt hy)
  have hψk : ∀ y ∈ (D : Set (Fin n → ℝ)), ψ y < k := by
    intro y hy
    have h1 : |ψ y - ψ x0| ≤ K * dist y x0 := by
      rw [← Real.dist_eq]
      exact hψ.dist_le_mul y x0
    have h2 : dist y x0 < 4 * r0 := by
      rw [dist_eq_norm]
      exact (PLaplace.norm_le_len _).trans_lt hy
    have h3 : r0 ≤ ε / (16 * ((K : ℝ) + 1)) := min_le_right _ _
    have h4 : (K : ℝ) * dist y x0 ≤ ((K : ℝ) + 1) * (4 * r0) :=
      mul_le_mul (by linarith) h2.le dist_nonneg (by positivity)
    have h5 : ((K : ℝ) + 1) * (4 * r0) ≤ ε / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 16 * ((K : ℝ) + 1))
      rw [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith
    have := (abs_lt.1 (lt_of_le_of_lt h1 (by linarith : (K : ℝ) * dist y x0 < ε / 2))).2
    rw [hk]
    linarith
  have hsub := PLaplace.isSubsolution_cut (Q := Q) (B := B) (D := D) hp2 hνΛ.1 (by linarith [hνΛ.1])
    hb hBQ hDQ hψ hw0 hvi hψk
  set v : (Fin n → ℝ) → ℝ := (B : Set (Fin n → ℝ)).indicator
    fun x => max ((w : SobolevSpace B p).value x - max (k - ψ x) 0) 0 with hvdef
  have hSD : StructureOn D p ν (κ * ν) b := PLaplace.structureOn_mono hS hDQ
  -- the local subsolution estimate
  obtain ⟨hI5, hE5⟩ := hU5 D b ν hνΛ.1 hSD v _ hsub x0 r0 hr0pos (fun y hy =>
    show len (y - x0) < 4 * r0 from lt_of_le_of_lt hy (by linarith))
  set M0 : ℝ := C5 * ⨍ y in (euclidBall x0 (2 * r0) : Set (Fin n → ℝ)), max (v y) 0 with hM0
  have hM00 : 0 ≤ M0 := by
    rw [hM0, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => le_max_right _ _))
  have hbd0 : ∀ᵐ y ∂(volume.restrict (euclidBall x0 r0 : Set (Fin n → ℝ))), v y ≤ M0 := by
    have hae := ae_le_essSup (μ := volume.restrict (euclidBall x0 r0 : Set (Fin n → ℝ)))
      (f := fun y => ((max (v y) 0 : ℝ) : EReal))
    filter_upwards [hae] with y hy
    exact (le_max_left _ _).trans (EReal.coe_le_coe_iff.1 (hy.trans hE5))
  -- iteration
  have hiter : ∀ j : ℕ, ∀ᵐ y ∂(volume.restrict (euclidBall x0 (r0 / 2 ^ j) :
      Set (Fin n → ℝ))), v y ≤ (1 - cc) ^ j * M0 := by
    intro j
    induction j with
    | zero => simpa using hbd0
    | succ j ih =>
      have hρ : 0 < r0 / 2 ^ (j + 1) := by positivity
      have e : 2 * (r0 / 2 ^ (j + 1)) = r0 / 2 ^ j := by
        rw [pow_succ]
        field_simp
      have hle : r0 / 2 ^ j ≤ r0 := div_le_self hr0pos.le (one_le_pow₀ (by norm_num))
      have hQ' : euclidBall x0 (2 * (r0 / 2 ^ (j + 1))) ≤ D := fun y hy => by
        change len (y - x0) < 4 * r0
        have : len (y - x0) < 2 * (r0 / 2 ^ (j + 1)) := hy
        linarith
      have hM : ∀ᵐ y ∂(volume.restrict (euclidBall x0 (2 * (r0 / 2 ^ (j + 1))) :
          Set (Fin n → ℝ))), v y ≤ (1 - cc) ^ j * M0 := by
        rw [e]
        exact ih
      have hfrac : volume.real (euclidBall x0 (r0 / 2 ^ (j + 1)) : Set (Fin n → ℝ)) ≤
          2 * volume.real ({y | v y ≤ 0} ∩
            (euclidBall x0 (r0 / 2 ^ (j + 1)) : Set (Fin n → ℝ))) := by
        refine (PLaplace.half_outside hR hx0 _).trans (mul_le_mul_of_nonneg_left
          (measureReal_mono (fun y hy => ⟨?_, hy.1⟩) ?_) (by norm_num))
        · change v y ≤ 0
          have hyB : y ∉ (B : Set (Fin n → ℝ)) := by
            rw [hBc]
            exact hy.2
          rw [hvdef, Set.indicator_of_notMem hyB]
        · refine measure_ne_top_of_subset Set.inter_subset_right ?_
          refine ((measure_mono fun z hz => ?_).trans_lt
            (measure_closedBall_lt_top (x := x0) (r := r0 / 2 ^ (j + 1)))).ne
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (PLaplace.norm_le_len _).trans (le_of_lt hz)
      have h := sub_decay hcc hνΛ.1 hSD hsub hρ hQ'
        (mul_nonneg (pow_nonneg (by linarith) j) hM00) hM hfrac
      filter_upwards [h] with y hy
      rw [pow_succ]
      linarith
  -- choose the scale
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (1 - cc) ^ j * M0 < ε / 2 := by
    have ht : Tendsto (fun j : ℕ => (1 - cc) ^ j * M0) atTop (𝓝 (0 * M0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const M0
    rw [zero_mul] at ht
    exact (ht.eventually (gt_mem_nhds (by linarith))).exists
  refine ⟨r0 / 2 ^ j, by positivity, ?_⟩
  filter_upwards [hiter j, ae_restrict_mem (euclidBall x0 (r0 / 2 ^ j)).isOpen.measurableSet]
    with y hy hyE hyB
  have hyD : y ∈ (D : Set (Fin n → ℝ)) := by
    change len (y - x0) < 4 * r0
    have h1 : len (y - x0) < r0 / 2 ^ j := hyE
    have h2 : r0 / 2 ^ j ≤ r0 := div_le_self hr0pos.le (one_le_pow₀ (by norm_num))
    linarith
  have hvy : v y = max ((w : SobolevSpace B p).value y - (k - ψ y)) 0 := by
    have hm : max (k - ψ y) 0 = k - ψ y := max_eq_left (by linarith [hψk y hyD])
    rw [hvdef, Set.indicator_of_mem hyB, hm]
  have := le_max_left ((w : SobolevSpace B p).value y - (k - ψ y)) 0
  rw [← hvy] at this
  rw [hk] at this
  linarith

/-- A weak Harnack step reduces interior oscillation unless the obstacle already controls it. -/
theorem interior_step {n : ℕ} {p κ c : ℝ}
    (hc : ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        IsSupersolution (euclidBall x (2 * r)) p b u G →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ u y) →
        ∀ A : ℝ, 0 ≤ A →
        volume.real (euclidBall x r : Set (Fin n → ℝ)) ≤
          2 * volume.real ({y | A ≤ u y} ∩ (euclidBall x r : Set (Fin n → ℝ))) →
        ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), c * A ≤ u y)
    (hc0 : 0 ≤ c)
    {D : TopologicalSpace.Opens (Fin n → ℝ)} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {ν : ℝ} (hν : 0 < ν) (hS : StructureOn D p ν (κ * ν) b)
    {h : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} (hsup : IsSupersolution D p b h H)
    {kψ : ℝ} (hsubk : ∀ k, kψ ≤ k → ∃ (v : (Fin n → ℝ) → ℝ) (V : (Fin n → ℝ) → (Fin n → ℝ)),
      IsSubsolution D p b v V ∧ ∀ y ∈ (D : Set (Fin n → ℝ)), v y = max (h y - k) 0)
    {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hD : euclidBall x (2 * r) ≤ D) {m M : ℝ}
    (hmM : m ≤ M) (hk : kψ ≤ (M + m) / 2)
    (hbd : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), m ≤ h y ∧ h y ≤ M) :
    ∃ m' M' : ℝ, m ≤ m' ∧ M' - m' ≤ (1 - c / 2) * (M - m) ∧
      ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), m' ≤ h y ∧ h y ≤ M' := by
  set k' : ℝ := (M + m) / 2 with hk'
  set E : Set (Fin n → ℝ) := (euclidBall x r : Set (Fin n → ℝ)) with hE
  have hEm : MeasurableSet E := (euclidBall x r).isOpen.measurableSet
  have hEfin : volume E ≠ ⊤ := by
    refine ((measure_mono fun y hy => ?_).trans_lt
      (measure_closedBall_lt_top (x := x) (r := r))).ne
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((PLaplace.norm_le_len _).trans (le_of_lt hy))
  have hE2 : (euclidBall x r : Set (Fin n → ℝ)) ⊆ (euclidBall x (2 * r) : Set (Fin n → ℝ)) :=
    fun y hy => show len (y - x) < 2 * r from lt_of_lt_of_le hy (by linarith)
  have hbdE : ∀ᵐ y ∂(volume.restrict E), m ≤ h y ∧ h y ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hE2 hbd
  have hcover : volume.real E ≤ volume.real ({y | h y ≤ k'} ∩ E) +
      volume.real ({y | k' ≤ h y} ∩ E) := by
    have h1 : E ⊆ ({y | h y ≤ k'} ∩ E) ∪ ({y | k' ≤ h y} ∩ E) := fun y hy => by
      rcases le_total (h y) k' with h2 | h2
      · exact Or.inl ⟨h2, hy⟩
      · exact Or.inr ⟨h2, hy⟩
    exact (measureReal_mono h1 (measure_ne_top_of_subset (Set.union_subset
      Set.inter_subset_right Set.inter_subset_right) hEfin)).trans
      (measureReal_union_le _ _)
  by_cases hcase : volume.real E ≤ 2 * volume.real ({y | h y ≤ k'} ∩ E)
  · obtain ⟨v, V, hsub, hvD⟩ := hsubk k' hk
    have hvD2 : ∀ y ∈ (euclidBall x (2 * r) : Set (Fin n → ℝ)), v y = max (h y - k') 0 :=
      fun y hy => hvD y (hD hy)
    have hM : ∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), v y ≤ M - k' := by
      filter_upwards [hbd, ae_restrict_mem (euclidBall x (2 * r)).isOpen.measurableSet]
        with y hy hyE
      rw [hvD2 y hyE]
      exact max_le (by linarith [hy.2]) (by linarith)
    have hfrac : volume.real E ≤ 2 * volume.real ({y | v y ≤ 0} ∩ E) := by
      refine hcase.trans (mul_le_mul_of_nonneg_left (measureReal_mono (fun y hy => ⟨?_, hy.2⟩)
        (measure_ne_top_of_subset Set.inter_subset_right hEfin)) (by norm_num))
      change v y ≤ 0
      rw [hvD2 y (hE2 hy.2)]
      exact max_le (by linarith [show h y ≤ k' from hy.1]) le_rfl
    have hdec := sub_decay hc hν hS hsub hr hD (by linarith) hM hfrac
    refine ⟨m, k' + (1 - c) * (M - k'), le_rfl, by rw [hk']; ring_nf; linarith, ?_⟩
    filter_upwards [hdec, hbdE, ae_restrict_mem hEm] with y hy hy2 hyE
    refine ⟨hy2.1, ?_⟩
    have := le_max_left (h y - k') 0
    rw [← hvD2 y (hE2 hyE)] at this
    linarith
  · have hcase2 : volume.real E ≤ 2 * volume.real ({y | k' ≤ h y} ∩ E) := by
      push Not at hcase
      linarith
    have hsup2 := PLaplace.isSupersolution_mono (PLaplace.isSupersolution_const_add hsup (-m)) hD
    have hset : {y | k' - m ≤ -m + h y} = {y | k' ≤ h y} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h1 <;> linarith
    have hwh := hc D b ν hν hS x r hr hD _ _ hsup2
      (by filter_upwards [hbd] with y hy; linarith [hy.1]) (k' - m) (by rw [hk']; linarith)
      (by rw [hset]; exact hcase2)
    refine ⟨m + c * (k' - m), M, by
      have : 0 ≤ c * (k' - m) := mul_nonneg hc0 (by rw [hk']; linarith)
      linarith, ?_, ?_⟩
    · rw [hk']
      ring_nf
      linarith
    · filter_upwards [hwh, hbdE] with y hy hy2
      exact ⟨by linarith, hy2.2⟩

/-- Interior oscillation tends to zero locally for a variational obstacle solution. -/
theorem interior_decay {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    [Fact (1 ≤ p)] (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn Q p ν Λ b)
    {B : TopologicalSpace.Opens (Fin n → ℝ)} (hBQ : (B : Set (Fin n → ℝ)) ⊆ Q)
    [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    {w : zeroTraceSubspace B p}
    (hw0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value)
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ (B : Set (Fin n → ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ L : ℝ, 0 < ρ ∧ ∀ᵐ y ∂(volume.restrict (euclidBall x0 ρ : Set (Fin n → ℝ))),
      L ≤ ψ y + (w : SobolevSpace B p).value y ∧
        ψ y + (w : SobolevSpace B p).value y ≤ L + ε := by
  have hp2 : 2 ≤ p := hp.1.le
  have hΛ : 0 ≤ Λ := by linarith [hνΛ.1, hνΛ.2]
  set κ : ℝ := Λ / ν with hκdef
  have hκ : 1 ≤ κ := (one_le_div hνΛ.1).2 hνΛ.2
  have hS : StructureOn Q p ν (κ * ν) b := by
    rw [hκdef, div_mul_cancel₀ _ hνΛ.1.ne']
    exact hb
  obtain ⟨cc, hcc0, hcc1, hcc⟩ := wh_fraction n p κ hp hκ
  obtain ⟨C5, hC5, hU5⟩ := essSup_posPart_le_mean n p κ hp hκ
  set h : (Fin n → ℝ) → ℝ := fun y => ψ y + (w : SobolevSpace B p).value y with hhdef
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 B.isOpen x0 hx0
  set R1 : ℝ := min (δ / 16) (ε / (128 * ((K : ℝ) + 1))) with hR1
  have hR1pos : 0 < R1 := lt_min (by positivity) (by positivity)
  set D : TopologicalSpace.Opens (Fin n → ℝ) := euclidBall x0 (8 * R1) with hDdef
  have hDB : (D : Set (Fin n → ℝ)) ⊆ B := fun y hy => by
    refine hδB ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := (PLaplace.norm_le_len (y - x0)).trans_lt (show len (y - x0) < 8 * R1 from hy)
    have h2 : R1 ≤ δ / 16 := min_le_left _ _
    linarith
  have hDQ : (D : Set (Fin n → ℝ)) ⊆ Q := hDB.trans hBQ
  set kψ : ℝ := ψ x0 + ε / 8 with hkψ
  have hψD : ∀ y ∈ (D : Set (Fin n → ℝ)), ψ x0 - ε / 8 < ψ y ∧ ψ y < kψ := by
    intro y hy
    have h1 : |ψ y - ψ x0| ≤ K * dist y x0 := by
      rw [← Real.dist_eq]
      exact hψ.dist_le_mul y x0
    have h2 : dist y x0 < 8 * R1 := by
      rw [dist_eq_norm]
      exact (PLaplace.norm_le_len _).trans_lt hy
    have h3 : R1 ≤ ε / (128 * ((K : ℝ) + 1)) := min_le_right _ _
    have h4 : (K : ℝ) * dist y x0 ≤ ((K : ℝ) + 1) * (8 * R1) :=
      mul_le_mul (by linarith) h2.le dist_nonneg (by positivity)
    have h5 : ((K : ℝ) + 1) * (8 * R1) ≤ ε / 16 := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 128 * ((K : ℝ) + 1))
      rw [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith
    have := abs_lt.1 (lt_of_le_of_lt h1 (by linarith : (K : ℝ) * dist y x0 < ε / 8))
    exact ⟨by linarith [this.1], by rw [hkψ]; linarith [this.2]⟩
  have hSD : StructureOn D p ν (κ * ν) b := PLaplace.structureOn_mono hS hDQ
  have hsupD : IsSupersolution D p b h _ := PLaplace.isSupersolution_mono
    (PLaplace.obstacle_isSupersolution hp2 hΛ (PLaplace.structureOn_mono hb hBQ) hψ hw0 hvi) hDB
  have hsubk : ∀ k, kψ ≤ k → ∃ (v : (Fin n → ℝ) → ℝ) (V : (Fin n → ℝ) → (Fin n → ℝ)),
      IsSubsolution D p b v V ∧ ∀ y ∈ (D : Set (Fin n → ℝ)), v y = max (h y - k) 0 := by
    intro k hk
    refine ⟨_, _, PLaplace.isSubsolution_cut hp2 hνΛ.1 hΛ hb hBQ hDQ hψ hw0 hvi (k := k)
      (fun y hy => (hψD y hy).2.trans_le hk), fun y hy => ?_⟩
    have hm : max (k - ψ y) 0 = k - ψ y := max_eq_left (by linarith [(hψD y hy).2])
    rw [Set.indicator_of_mem (hDB hy), hm, hhdef]
    congr 1
    ring
  obtain ⟨v0, V0, hsub0, hv0⟩ := hsubk kψ le_rfl
  obtain ⟨-, hE5⟩ := hU5 D b ν hνΛ.1 hSD v0 V0 hsub0 x0 (2 * R1) (by positivity)
    (fun y hy => show len (y - x0) < 8 * R1 from lt_of_le_of_lt hy (by linarith))
  set M' : ℝ := C5 * ⨍ y in (euclidBall x0 (2 * (2 * R1)) : Set (Fin n → ℝ)), max (v0 y) 0
  set m0 : ℝ := ψ x0 - ε / 8 with hm0
  set M0 : ℝ := max (kψ + M') m0 with hM0
  have hball2 : ∀ s : ℝ, s ≤ 2 * R1 → (euclidBall x0 s : Set (Fin n → ℝ)) ⊆ D := fun s hs y hy =>
    show len (y - x0) < 8 * R1 from lt_of_lt_of_le hy (by linarith)
  have hbase : ∀ᵐ y ∂(volume.restrict (euclidBall x0 (2 * R1) : Set (Fin n → ℝ))),
      m0 ≤ h y ∧ h y ≤ M0 := by
    have hae := ae_le_essSup (μ := volume.restrict (euclidBall x0 (2 * R1) : Set (Fin n → ℝ)))
      (f := fun y => ((max (v0 y) 0 : ℝ) : EReal))
    have hw0' := ae_restrict_of_ae_restrict_of_subset ((hball2 _ le_rfl).trans hDB) hw0
    filter_upwards [hae, hw0', ae_restrict_mem (euclidBall x0 (2 * R1)).isOpen.measurableSet]
      with y hy hwy hyE
    have hyD := hball2 _ le_rfl hyE
    simp only [Pi.zero_apply] at hwy
    refine ⟨by rw [hhdef]; linarith [(hψD y hyD).1], ?_⟩
    have h1 : max (v0 y) 0 ≤ M' := EReal.coe_le_coe_iff.1 (hy.trans hE5)
    rw [hv0 y hyD] at h1
    have h2 := le_max_left (h y - kψ) 0
    rw [max_eq_left (le_max_right _ _)] at h1
    exact (by linarith : h y ≤ kψ + M').trans (le_max_left _ _)
  set θ : ℝ := 1 - cc / 2 with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hiter : ∀ j : ℕ, ∃ m M : ℝ, m0 ≤ m ∧ m ≤ M ∧ M - m ≤ max (θ ^ j * (M0 - m0)) (ε / 2) ∧
      ∀ᵐ y ∂(volume.restrict (euclidBall x0 (2 * R1 / 2 ^ j) : Set (Fin n → ℝ))),
        m ≤ h y ∧ h y ≤ M := by
    intro j
    induction j with
    | zero =>
      refine ⟨m0, M0, le_rfl, le_max_right _ _, by simp, by simpa using hbase⟩
    | succ j ih =>
      obtain ⟨m, M, hm0m, hmM, hosc, hbd⟩ := ih
      set r : ℝ := 2 * R1 / 2 ^ (j + 1) with hr
      have hrpos : 0 < r := by positivity
      have e : 2 * r = 2 * R1 / 2 ^ j := by
        rw [hr, pow_succ]
        field_simp
      have hsub2 : (euclidBall x0 r : Set (Fin n → ℝ)) ⊆ (euclidBall x0 (2 * R1 / 2 ^ j)) :=
        fun y hy => show len (y - x0) < 2 * R1 / 2 ^ j from
          lt_of_lt_of_le hy (by rw [← e]; linarith)
      have hle : 2 * R1 / 2 ^ j ≤ 2 * R1 := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      by_cases hsmall : M - m ≤ ε / 2
      · refine ⟨m, M, hm0m, hmM, hsmall.trans (le_max_right _ _),
          ae_restrict_of_ae_restrict_of_subset hsub2 hbd⟩
      · push Not at hsmall
        have hk : kψ ≤ (M + m) / 2 := by rw [hkψ]; linarith
        have hD2 : euclidBall x0 (2 * r) ≤ D := by
          rw [e]
          exact hball2 _ hle
        rw [← e] at hbd
        obtain ⟨m', M'', hmm', hosc', hbd'⟩ := interior_step hcc hcc0.le hνΛ.1 hSD hsupD hsubk
          hrpos hD2 hmM hk hbd
        have hne : (ae (volume.restrict (euclidBall x0 r : Set (Fin n → ℝ)))).NeBot := by
          rw [ae_restrict_neBot]
          exact ((euclidBall x0 r).isOpen.measure_pos volume ⟨x0, show len (x0 - x0) < r by
            rw [sub_self, PLaplace.len_zero]; exact hrpos⟩).ne'
        obtain ⟨y, hy⟩ := hbd'.exists
        refine ⟨m', M'', hm0m.trans hmm', hy.1.trans hy.2, ?_, hbd'⟩
        calc M'' - m' ≤ θ * (M - m) := hosc'
          _ ≤ θ * max (θ ^ j * (M0 - m0)) (ε / 2) := mul_le_mul_of_nonneg_left hosc hθ0
          _ ≤ max (θ ^ (j + 1) * (M0 - m0)) (ε / 2) := by
            rcases le_total (θ ^ j * (M0 - m0)) (ε / 2) with h1 | h1
            · rw [max_eq_right h1]
              exact (mul_le_of_le_one_left (by linarith) hθ1.le).trans (le_max_right _ _)
            · rw [max_eq_left h1, pow_succ]
              refine le_trans (le_of_eq (by ring)) (le_max_left _ _)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, θ ^ j * (M0 - m0) < ε / 2 := by
    have ht : Tendsto (fun j : ℕ => θ ^ j * (M0 - m0)) atTop (𝓝 (0 * (M0 - m0))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const _
    rw [zero_mul] at ht
    exact (ht.eventually (gt_mem_nhds (by linarith))).exists
  obtain ⟨m, M, -, -, hosc, hbd⟩ := hiter j
  refine ⟨2 * R1 / 2 ^ j, m, by positivity, ?_⟩
  filter_upwards [hbd] with y hy
  refine ⟨hy.1, ?_⟩
  have : M - m ≤ ε / 2 := hosc.trans (max_le hj.le le_rfl)
  change h y ≤ m + ε
  linarith [hy.2]

end PLaplace
