/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Near

/-! # Iterated short-time smoothing with no input supremum in the final bound -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t s M : ℝ} {x y : X} {n : ℕ}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
    {f : X → ℝ}

theorem smoothing_parameters (hc : 1 ≤ c) (hC : 0 ≤ C) :
    ∃ k n : ℕ, 2 ≤ n ∧ (∑' j : ℕ, ENNReal.ofReal (rowTail c C (j+n))) ≤ ENNReal.ofReal (1/4) ∧
      4*C*c^(n+2) ≤ 2^k := by
  obtain ⟨n,hn,a⟩ := rowTail_small hc hC
  obtain ⟨k,hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    ).eventually (eventually_ge_atTop (4*C*c^(n+2))) |>.exists
  exact ⟨k,n,hn,a,hk⟩

/-- The volume prefactor at the smoothing scale chosen by the weighted iteration. -/
def rowCost (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  2*c^((smoothing_parameters hc hC).choose+1)

theorem row_smoothing_uniform (hc : 1 ≤ c) (D : G.rowVolume R c) (hC : 0 ≤ C) (L : G.rowLip R C)
    (hR : 0 < R) :
    ∀ (u : ℝ → X → ℝ) (M : ℝ), 0 ≤ M →
      (∀ t > 0, ∀ x, 0 ≤ u t x ∧ u t x ≤ M) →
      (∀ t > 0, Measurable (u t)) → (∀ t > 0, Integrable (u t) G.μ) →
      (∀ t > 0, ∫ y, u t y ∂G.μ ≤ 1) →
      (∀ t > 0, ∀ x, (∫ y, G.p t x y * u t y ∂G.μ) = u (2*t) x) →
      ∀ t > 0, t ≤ R^2 → ∀ x, u t x ≤ rowCost hc hC * (G.V x (√t))⁻¹ := by
  let k := (smoothing_parameters hc hC).choose
  obtain ⟨n,hn,a,hk⟩ := (smoothing_parameters hc hC).choose_spec
  let A := 2*c^(k+1)
  have cp : 0 ≤ c := by linarith
  have ap : 0 ≤ A := by unfold A; positivity
  intro u M hm b i r l e
  have y (t) (ht : 0 < t) (x) : Integrable (fun z => G.p t x z * u t z) G.μ := by
    apply ((G.integrable _ ht x).mul_const M).mono'
      ((G.integrable _ ht x).aestronglyMeasurable.mul (i t ht).aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (G.pos t ht x z).le (b t ht z).1)]
    exact mul_le_mul_of_nonneg_left (b t ht z).2 (G.pos t ht x z).le
  intro t ht j x
  suffices w : ∀ δ > (0:ℝ), u t x ≤ A * G.rowWeight δ t x by
    have q := (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto (0:ℝ)) (s := Ioi 0)).add_const (G.V x (√t))⁻¹
    have r := q.const_mul A
    simp only [id_eq,zero_add] at r
    exact ge_of_tendsto r (eventually_mem_nhdsWithin.mono fun z hz => w z hz)
  intro δ hpos
  have hδ := hpos.le
  let N := M/δ
  have hn0 : 0 ≤ N := by unfold N; positivity
  have q (m : ℕ) (t : ℝ) (ht : 0 < t) (j : t ≤ R^2) (x : X) :
      u t x ≤ (A + N/2^m) * G.rowWeight δ t x := by
    induction m generalizing t x with
    | zero =>
      rw [pow_zero,div_one]
      have e : M = N * δ := (div_mul_cancel₀ _ hpos.ne').symm
      exact (b t ht x).2.trans (e.le.trans (mul_le_mul (le_add_of_nonneg_left ap)
        (G.rowWeight_lower δ t x) hδ (add_nonneg ap hn0)))
    | succ m ih =>
      have p := half_pos ht
      have z := (half_le_self ht.le).trans j
      have w := G.row_step hδ hc D hC L hR p z (show 0 ≤ A + N/2^m by positivity)
        (ih _ p z) (fun x => (b _ p x).1) (i _ p) hk hn a (r _ ht) (l _ ht)
        (fun x => by rw [e _ p,two_mul,add_halves]) (y _ p) x
      rw [two_mul (t/2),add_halves] at w
      exact w.trans_eq (by unfold A; rw [pow_succ]; ring)
  have z : Tendsto (fun m : ℕ => N/2^m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have p := (z.const_add A).mul_const (G.rowWeight δ t x)
  rw [add_zero] at p
  exact ge_of_tendsto' p fun m => q m t ht j x

theorem row_smoothing (hc : 1 ≤ c) (D : G.rowVolume R c) (hC : 0 ≤ C) (L : G.rowLip R C)
    (hR : 0 < R) :
    ∃ A : ℝ, ∀ (u : ℝ → X → ℝ) (M : ℝ), 0 ≤ M →
      (∀ t > 0, ∀ x, 0 ≤ u t x ∧ u t x ≤ M) →
      (∀ t > 0, Measurable (u t)) → (∀ t > 0, Integrable (u t) G.μ) →
      (∀ t > 0, ∫ y, u t y ∂G.μ ≤ 1) →
      (∀ t > 0, ∀ x, (∫ y, G.p t x y * u t y ∂G.μ) = u (2*t) x) →
      ∀ t > 0, t ≤ R^2 → ∀ x, u t x ≤ A * (G.V x (√t))⁻¹ := by
  exact ⟨_,G.row_smoothing_uniform hc D hC L hR⟩

end ShortTimeKernel
end
end LiYau
