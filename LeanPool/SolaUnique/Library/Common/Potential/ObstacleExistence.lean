/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Potential.PenaltyOperator
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence

/-!
# The penalization limit and existence of obstacle solutions
-/

public section

open MeasureTheory Filter Topology Metric PLaplace.Positive
open scoped ENNReal NNReal

namespace PLaplace

/-- Monotonicity transfers the penalized equation to a Minty inequality against nonnegative
competitors. -/
theorem minty_penalized {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b)
    (hmono : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η))
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) {c : ℝ}
    (hc : 0 ≤ c) {A A0 : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hA : ∀ w z : zeroTraceSubspace B p, A w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-c * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x)
    (hA0 : ∀ w z : zeroTraceSubspace B p, A0 w z =
        (∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)),
          (-0 * max (-((w : SobolevSpace B p).value x)) 0) * (z : SobolevSpace B p).value x)
    {w : zeroTraceSubspace B p} (hw : A w = 0) {v : zeroTraceSubspace B p}
    (hv : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(v : SobolevSpace B p).value) :
    0 ≤ A0 v (v - w) := by
  have h1 := PLaplace.penalized_monotone hp2 hΛ hb hmono hF0 le_rfl hA0 v w
  rw [sub_apply] at h1
  have hrel := PLaplace.penalized_eq_add hA hA0 w (v - w)
  have h0 : A w (v - w) = 0 := by rw [hw]; rfl
  rw [h0] at hrel
  have hP : ∫ x in (B : Set (Fin n → ℝ)), (-c * max (-((w : SobolevSpace B p).value x)) 0) *
      ((v - w : zeroTraceSubspace B p) : SobolevSpace B p).value x ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [PLaplace.value_sub v w, hv] with x hx hvx
    simp only [Pi.zero_apply] at hvx ⊢
    rw [hx]
    set a := (w : SobolevSpace B p).value x
    rcases le_total 0 a with h | h
    · rw [max_eq_right (by linarith)]
      simp
    · rw [max_eq_left (by linarith)]
      have : 0 ≤ c * (-a) * ((v : SobolevSpace B p).value x - a) :=
        mul_nonneg (mul_nonneg hc (by linarith)) (by linarith)
      linarith
  linarith

/-- A Minty inequality for nonnegative competitors implies the obstacle variational inequality. -/
theorem minty_limit {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {A0 : zeroTraceSubspace B p → StrongDual ℝ (zeroTraceSubspace B p)}
    (hh : ∀ u v z : zeroTraceSubspace B p, Continuous fun t : ℝ => A0 (u + t • v) z)
    {w : zeroTraceSubspace B p}
    (hw : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value)
    (hmin : ∀ v : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(v : SobolevSpace B p).value →
        0 ≤ A0 v (v - w))
    (z : zeroTraceSubspace B p)
    (hz : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value) :
    0 ≤ A0 w (z - w) := by
  have hpos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ A0 (w + t • (z - w)) (z - w) := by
    intro t ht ht1
    have hv : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        ⇑((w + t • (z - w) : zeroTraceSubspace B p) : SobolevSpace B p).value := by
      filter_upwards [PLaplace.value_add_smul w (z - w) t, PLaplace.value_sub z w, hw, hz]
        with x h1 h2 h3 h4
      simp only [Pi.zero_apply] at h3 h4 ⊢
      rw [h1, h2]
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) h3, mul_nonneg ht.le h4]
    have h := hmin _ hv
    have e : (w + t • (z - w)) - w = t • (z - w) := add_sub_cancel_left _ _
    rw [e, map_smul, smul_eq_mul] at h
    exact (mul_nonneg_iff_of_pos_left ht).1 h
  have hc := (hh w (z - w) (z - w)).tendsto 0
  simp only [zero_smul, add_zero] at hc
  refine ge_of_tendsto' (hc.comp tendsto_one_div_add_atTop_nhds_zero_nat) fun m => ?_
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact hpos _ (by positivity) (by rw [div_le_one hm]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])

/-- Vanishing quadratic penalties and convergence of integrals over measurable sets imply
nonnegativity of the limit on a finite measure space. -/
private theorem nonneg_of_setIntegral_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u : ℕ → X → ℝ} {v : X → ℝ} {k : ℕ → ℕ} (hk : StrictMono k)
    (hI : ∀ j, Integrable (u j) μ) (hv : Integrable v μ)
    (hconv : ∀ s, MeasurableSet s →
      Tendsto (fun i => ∫ x in s, u (k i) x ∂μ) atTop (𝓝 (∫ x in s, v x ∂μ)))
    {C0 : ℝ} (hint : ∀ j, Integrable (fun x => max (-u j x) 0 ^ 2) μ)
    (hpen : ∀ j : ℕ, (j : ℝ) * (∫ x, max (-u j x) 0 ^ 2 ∂μ) ≤ C0) : 0 ≤ᵐ[μ] v := by
  refine ae_nonneg_of_forall_setIntegral_nonneg hv fun s hs _ => ?_
  let M := μ.real Set.univ
  have hM0 : 0 ≤ M := measureReal_nonneg
  have key : ∀ δ : ℝ, 0 < δ → -(δ * M + δ) ≤ ∫ x in s, v x ∂μ := by
    intro δ hδ
    refine ge_of_tendsto (hconv s hs) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (C0 / δ ^ 2)
    filter_upwards [eventually_ge_atTop N] with i hi
    have hki : (N : ℝ) ≤ k i := by exact_mod_cast hi.trans (hk.id_le i)
    have h1 := PLaplace.setIntegral_ge_negPart_sq_bound (hI (k i)) (hint (k i)) hs hδ
    let J := ∫ x, max (-u (k i) x) 0 ^ 2 ∂μ
    have hJ : J ≤ δ * δ := by
      by_contra hJ
      push Not at hJ
      have hδ2 : 0 < δ ^ 2 := by positivity
      have h2 : C0 < (k i : ℝ) * δ ^ 2 := (div_lt_iff₀ hδ2).1 (hN.trans_le hki)
      have h3 : (k i : ℝ) * δ ^ 2 ≤ (k i : ℝ) * J :=
        mul_le_mul_of_nonneg_left (by rw [pow_two]; exact hJ.le) (Nat.cast_nonneg _)
      have hpen' : (k i : ℝ) * J ≤ C0 := hpen (k i)
      exact (not_lt_of_ge (h3.trans hpen')) h2
    have h4 : J / δ ≤ δ := by rw [div_le_iff₀ hδ]; exact hJ
    change -(δ * M + J / δ) ≤ _ at h1
    linarith only [h1, h4]
  by_contra hneg
  push Not at hneg
  let a := ∫ x in s, v x ∂μ
  have hδ : 0 < -a / (2 * (M + 1)) := div_pos (neg_pos.mpr hneg) (by positivity)
  have h := key _ hδ
  have e : -(-a / (2 * (M + 1)) * M + -a / (2 * (M + 1))) = a / 2 := by
    field_simp
    ring
  rw [e] at h
  exact (not_lt_of_ge (show 0 ≤ a by linarith only [h])) hneg

/-- A weak limit of penalized solutions with vanishing negative part is nonnegative. -/
theorem nonneg_of_weakLimit {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {w : ℕ → zeroTraceSubspace B p} {wl : zeroTraceSubspace B p} {k : ℕ → ℕ} (hk : StrictMono k)
    (hconv : ∀ ℓ : StrongDual ℝ (zeroTraceSubspace B p),
      Tendsto (fun i => ℓ (w (k i))) atTop (𝓝 (ℓ wl)))
    {C0 : ℝ}
    (hint : ∀ j, Integrable (fun x => max (-((w j : SobolevSpace B p).value x)) 0 ^ 2)
      (volume.restrict (B : Set (Fin n → ℝ))))
    (hpen : ∀ j : ℕ, (j : ℝ) *
      (∫ x in (B : Set (Fin n → ℝ)), max (-((w j : SobolevSpace B p).value x)) 0 ^ 2) ≤ C0) :
    0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(wl : SobolevSpace B p).value := by
  have hI : ∀ z : zeroTraceSubspace B p,
      Integrable (⇑(z : SobolevSpace B p).value) (volume.restrict (B : Set (Fin n → ℝ))) :=
    fun z => (Lp.memLp _).integrable Fact.out
  refine nonneg_of_setIntegral_limit hk (fun j => hI (w j)) (hI wl) ?_ hint hpen
  intro s hs
  obtain ⟨ℓ, hℓ⟩ := PLaplace.exists_value_functional (W := B) hp1
    (memLp_indicator_const (ENNReal.ofReal (p / (p - 1))) hs.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top _ _)))
  set L : StrongDual ℝ (zeroTraceSubspace B p) := ℓ.comp (zeroTraceSubspace B p).subtypeL
    with hLdef
  have hL : ∀ z : zeroTraceSubspace B p, L z =
      ∫ x in s, (z : SobolevSpace B p).value x ∂(volume.restrict (B : Set (Fin n → ℝ))) := by
    intro z
    change ℓ (z : SobolevSpace B p) = _
    rw [hℓ, ← integral_indicator hs]
    congr 1
    funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  simpa only [hL] using hconv L

/-- A Lipschitz obstacle admits a nonnegative zero-trace correction satisfying the variational
inequality. -/
theorem exists_obstacle_VI {n : ℕ} (hn : 1 ≤ n) {B : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b)
    (hmono : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η))
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ)))) :
    ∃ w : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value ∧
      ∀ z : zeroTraceSubspace B p,
        0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
        0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
          ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)) := by
  have hp1 : 1 < p := by linarith
  have : IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hB.measure_lt_top.ne
  obtain ⟨A0, hA0⟩ := PLaplace.exists_penalized_operator hp2 hΛ hb hF0 0
  choose A hA using fun j : ℕ => PLaplace.exists_penalized_operator hp2 hΛ hb hF0 (j : ℝ)
  choose w hw using fun j : ℕ => PLaplace.exists_penalized_solution hn hp2 hB hν hΛ hb hmono hF0
    (Nat.cast_nonneg j) (hA j)
  set C0 : ℝ := (ν / 2 + (Λ + 1) * (2 * (Λ + 1) / ν) ^ (p - 1)) *
    ∫ x in (B : Set (Fin n → ℝ)), len (F0 x) ^ p with hC0
  have hbd := fun j : ℕ =>
    PLaplace.penalized_bounds hp2 hν hΛ hb hF0 (Nat.cast_nonneg j) (hA j) hA0 (hw j)
  set c1 : ℝ := ν / (2 * 2 ^ p) with hc1
  have hc1pos : 0 < c1 := by positivity
  obtain ⟨K, hK, hKn⟩ := PLaplace.norm_le_grad hn (p := p) hB
  have hgrad : ∀ j, ‖(w j : SobolevSpace B p).grad‖ ≤ max 1 (C0 / c1) := by
    intro j
    rcases le_total ‖(w j : SobolevSpace B p).grad‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · have h1 := Real.self_le_rpow_of_one_le h hp1.le
      have h2 : ‖(w j : SobolevSpace B p).grad‖ ^ p ≤ C0 / c1 := by
        rw [le_div_iff₀ hc1pos]
        linarith [(hbd j).1]
      exact (h1.trans h2).trans (le_max_right _ _)
  have hnorm : ∀ j, ‖w j‖ ≤ K * max 1 (C0 / c1) := fun j =>
    (hKn (w j)).trans (mul_le_mul_of_nonneg_left (hgrad j) hK.le)
  obtain ⟨wl, k, hk, hconv⟩ := @exists_weakly_convergent_subseq (zeroTraceSubspace B p) _
    (zeroTraceSubspace B p).normedSpace _ (reflexive_w1pZero B p hp1) w ⟨_, hnorm⟩
  have hwl := nonneg_of_weakLimit hp1 hk hconv (fun j => (hbd j).2.1)
    (fun j => (hbd j).2.2)
  have hmin : ∀ v : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(v : SobolevSpace B p).value →
        0 ≤ A0 v (v - wl) := by
    intro v hv
    have ht : Tendsto (fun i => A0 v (v - w (k i))) atTop (𝓝 (A0 v (v - wl))) := by
      simp only [map_sub]
      exact tendsto_const_nhds.sub (hconv (A0 v))
    exact ge_of_tendsto' ht fun i => minty_penalized hp2 hΛ hb hmono hF0
      (Nat.cast_nonneg _) (hA (k i)) hA0 (hw (k i)) hv
  refine ⟨wl, hwl, fun z hz => ?_⟩
  have h := minty_limit (PLaplace.penalized_hemicontinuous hp2 hΛ hb hF0 le_rfl hA0) hwl hmin z hz
  rw [hA0] at h
  simp only [neg_zero, zero_mul, integral_zero, add_zero] at h
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [PLaplace.gradField_sub z wl] with x hx
  rw [hx]

end PLaplace
