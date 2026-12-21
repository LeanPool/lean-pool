/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.BlockData
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# Convergence and uniform bound of the rescaled hitting expectation

For block data converging to the sites `L` (`KlBlocks`), the rescaled hitting expectation of NQR
(2.2) converges to `klHitLim` (`tendsto_klBarHit`), and it is bounded by
`C e^{cu} min(1, e^{λv})`, uniformly in `v ∈ ℝ` and in `u ≤ A`, eventually
(`eventually_abs_klBarHit_le`). Induction on the blocks.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZIdentification.RBM.KernelLimit

open KPZIdentification.RBM.LimitKernel

variable {α : Type*} {l : Filter α} {δ : α → ℝ} {t x : ℝ}

private theorem kl_pred_rows {N : α → ℕ} {y : ℝ} (hδ : Tendsto δ l (𝓝[>] 0))
    (hN : Tendsto (fun e => δ e ^ 2 * (N e - t / δ e ^ 3)) l (𝓝 (2 * (x - y))))
    (h1 : ∀ᶠ e in l, 1 ≤ N e) :
    Tendsto (fun e => δ e ^ 2 * (((N e - 1 : ℕ) : ℝ) - t / δ e ^ 3)) l
      (𝓝 (-2 * (y - x))) := by
  have h := hN.sub ((tendsto_nhdsWithin_iff.mp hδ).1.pow 2)
  have e : 2 * (x - y) - 0 ^ 2 = -2 * (y - x) := by ring
  rw [e] at h
  refine h.congr' (h1.mono fun a ha => ?_)
  beta_reduce
  rw [Nat.cast_sub ha, Nat.cast_one]
  ring

/-- The rescaled position of the payoff in the first row. -/
private theorem kl_coord {N : ℕ} {d O z T u v : ℝ} (hd : 0 < d) (h1 : 1 ≤ N) :
    d * (O + d⁻¹ * v - (z + d⁻¹ * u) - T - ((N - 1 : ℕ) : ℝ)) =
      d * (O - z - T - N) + d + (v - u) := by
  rw [Nat.cast_sub h1, Nat.cast_one]
  field_simp
  ring

private theorem kl_next_rows {N m : α → ℕ} {y y' : ℝ}
    (hN : Tendsto (fun e => δ e ^ 2 * (N e - t / δ e ^ 3)) l (𝓝 (2 * (x - y))))
    (hm : Tendsto (fun e => δ e ^ 2 * m e) l (𝓝 (2 * (y' - y)))) (hmN : ∀ᶠ e in l, m e ≤ N e) :
    Tendsto (fun e => δ e ^ 2 * (((N e - m e : ℕ) : ℝ) - t / δ e ^ 3)) l
      (𝓝 (2 * (x - y'))) := by
  have h := hN.sub hm
  have e : 2 * (x - y) - 2 * (y' - y) = 2 * (x - y') := by ring
  rw [e] at h
  refine h.congr' (hmN.mono fun a ha => ?_)
  beta_reduce
  rw [Nat.cast_sub ha]
  ring

private theorem kl_next_origin {N m : α → ℕ} {O z : α → ℝ}
    (hO : Tendsto (fun e => δ e * (O e - z e - t / δ e ^ 3 - N e)) l (𝓝 0))
    (hmN : ∀ᶠ e in l, m e ≤ N e) :
    Tendsto (fun e => δ e * (O e - m e - z e - t / δ e ^ 3 - ((N e - m e : ℕ) : ℝ))) l
      (𝓝 0) := by
  refine hO.congr' (hmN.mono fun a ha => ?_)
  beta_reduce
  rw [Nat.cast_sub ha]
  ring

/-- Uniform bound of the payoff at a hit in the first row. -/
private theorem kl_start_le (ht : 0 < t) (hδ : Tendsto δ l (𝓝[>] 0)) {c lam A : ℝ}
    (hc : 0 ≤ c) (hlam : 0 ≤ lam) {p : ℝ × ℝ} {N : α → ℕ} {O z b : α → ℝ}
    (hb : Tendsto (fun e => δ e * (b e - O e)) l (𝓝 (-p.2)))
    (hN : Tendsto (fun e => δ e ^ 2 * (N e - t / δ e ^ 3)) l (𝓝 (2 * (x - p.1))))
    (hO : Tendsto (fun e => δ e * (O e - z e - t / δ e ^ 3 - N e)) l (𝓝 0))
    (h1 : ∀ᶠ e in l, 1 ≤ N e) (hcp : 0 < t * c + (x - p.1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in l, ∀ u ≤ A, ∀ v : ℝ, b e ≤ O e + (δ e)⁻¹ * v →
      |klBar (δ e) t (N e - 1) (O e + (δ e)⁻¹ * v - (z e + (δ e)⁻¹ * u))| ≤
        C * Real.exp (c * u) * klWeight lam v := by
  obtain ⟨C, hC, hev⟩ := eventually_abs_klBar_le ht hδ (kl_pred_rows hδ hN h1)
    (show 0 < t * c - (p.1 - x) by linarith) (p.2 + 2 + A)
  have hw := klWeight_pos lam (-(p.2 + 1))
  refine ⟨C * Real.exp (c * (p.2 + 2)) / klWeight lam (-(p.2 + 1)), by positivity, ?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp hδ).2, hev, h1,
    hb.eventually_const_lt (show -p.2 - 1 < -p.2 by linarith),
    hO.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with e he hbar h1e hbe hOe u hu v hv
  have he' : 0 < δ e := he
  have hv1 : -(p.2 + 1) ≤ v := by
    have h := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hv) he'.le
    rw [mul_inv_cancel_left₀ he'.ne'] at h
    linarith
  have h := hbar (O e + (δ e)⁻¹ * v - (z e + (δ e)⁻¹ * u))
  rw [kl_coord he' h1e] at h
  refine (h (by linarith)).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hw]
  have h2 : Real.exp (-c * (δ e * (O e - z e - t / δ e ^ 3 - N e) + δ e + (v - u))) ≤
      Real.exp (c * (p.2 + 2)) * Real.exp (c * u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 : -(p.2 + 2) ≤ δ e * (O e - z e - t / δ e ^ 3 - N e) + δ e + v := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hc
    linarith
  have h5 := klWeight_lower hlam hv1
  calc C * Real.exp (-c * (δ e * (O e - z e - t / δ e ^ 3 - N e) + δ e + (v - u))) *
        klWeight lam (-(p.2 + 1))
      ≤ C * (Real.exp (c * (p.2 + 2)) * Real.exp (c * u)) * klWeight lam v := by gcongr
    _ = _ := by ring

/-- The rescaled transition density in the scaled variables. -/
private theorem kl_gamma_scaled (hδ : Tendsto δ l (𝓝[>] 0)) {m : α → ℕ} {r lam : ℝ}
    (hm : Tendsto (fun e => δ e ^ 2 * m e) l (𝓝 (2 * r))) (hr : 0 < r) (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in l, ∀ v y : ℝ,
      |(δ e)⁻¹ * klGamma (m e) (m e + (δ e)⁻¹ * (v - y))| ≤
        C * Real.exp (-(lam + 1) * |v - y|) := by
  obtain ⟨C, hC, hev⟩ := eventually_klGamma_le hδ hm hr (show 0 ≤ lam + 1 by linarith)
  refine ⟨C, hC, ?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp hδ).2, hev] with e he h v y
  have he' : 0 < δ e := he
  have h1 := h (m e + (δ e)⁻¹ * (v - y))
  rw [add_sub_cancel_left, mul_inv_cancel_left₀ he'.ne'] at h1
  rwa [abs_of_nonneg (mul_nonneg (inv_pos.mpr he').le (klGamma_nonneg _ _))]

/-- **Uniform bound** for the rescaled hitting expectation. -/
theorem eventually_abs_klBarHit_le (ht : 0 < t) (hδ : Tendsto δ l (𝓝[>] 0)) {c lam A : ℝ}
    (hc : 0 ≤ c) (hlam : 0 ≤ lam) {z : α → ℝ} (L : List (ℝ × ℝ)) :
    ∀ (p : ℝ × ℝ) (X : α → ℕ → ℝ) (N : α → ℕ) (O : α → ℝ),
      (p :: L).Pairwise (fun p q => p.1 < q.1) → KlBlocks l δ (p :: L) X N O →
      Tendsto (fun e => δ e ^ 2 * (N e - t / δ e ^ 3)) l (𝓝 (2 * (x - p.1))) →
      Tendsto (fun e => δ e * (O e - z e - t / δ e ^ 3 - N e)) l (𝓝 0) →
      (∀ q ∈ p :: L, 0 < t * c + (x - q.1)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in l, ∀ u ≤ A, ∀ v : ℝ,
        |klBarHit (δ e) t (X e) (N e) (z e + (δ e)⁻¹ * u) (O e + (δ e)⁻¹ * v)| ≤
          C * Real.exp (c * u) * klWeight lam v := by
  induction L with
  | nil =>
    intro p X N O _ hB hN hO hcL
    obtain ⟨b, hb, hX⟩ := hB
    obtain ⟨C, hC, hev⟩ := kl_start_le (A := A) ht hδ hc hlam hb hN hO
      (hX.mono fun _ h => h.1) (hcL p List.mem_cons_self)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hX, hev] with e hXe h u hu v
    by_cases hv : b e ≤ O e + (δ e)⁻¹ * v
    · rw [klBarHit_start hXe.1 (by rwa [hXe.2 1 le_rfl hXe.1])]
      exact h u hu v hv
    · rw [klBarHit_last hXe.2 (not_le.mp hv), abs_zero]
      have := klWeight_pos lam v
      positivity
  | cons q L ih =>
    intro p X N O hL hB hN hO hcL
    obtain ⟨b, m, hb, hm, hX, hB'⟩ := hB
    obtain ⟨hp, hL'⟩ := List.pairwise_cons.mp hL
    have hmN : ∀ᶠ e in l, m e ≤ N e := hX.mono fun _ h => h.2.1
    obtain ⟨D, hD, hih⟩ := ih q _ _ _ hL' hB' (kl_next_rows hN hm hmN) (kl_next_origin hO hmN)
      fun r hr => hcL r (List.mem_cons_of_mem _ hr)
    obtain ⟨C, hC, hev⟩ := kl_start_le (A := A) ht hδ hc hlam hb hN hO
      (hX.mono fun _ h => h.1.trans h.2.1) (hcL p List.mem_cons_self)
    obtain ⟨E, hE, hg⟩ := kl_gamma_scaled hδ hm (sub_pos.mpr (hp q List.mem_cons_self)) hlam
    have hM := klMass_nonneg
    refine ⟨C + E * D * klMass, by positivity, ?_⟩
    filter_upwards [(tendsto_nhdsWithin_iff.mp hδ).2, hX, hev, hih, hg] with
      e he hXe h hi hge u hu v
    have hw := klWeight_pos lam v
    by_cases hv : b e ≤ O e + (δ e)⁻¹ * v
    · rw [klBarHit_start (hXe.1.trans hXe.2.1) (by rwa [hXe.2.2 1 le_rfl hXe.1])]
      refine (h u hu v hv).trans ?_
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · rw [klBarHit_block he hXe.1 hXe.2.1 hXe.2.2 (not_le.mp hv)]
      refine (kl_conv_le (v := v) hlam hE (by positivity : 0 ≤ D * Real.exp (c * u))
        (hge v) (hi u hu)).trans ?_
      have : 0 ≤ C * Real.exp (c * u) * klWeight lam v := by positivity
      linarith

/-- **Pointwise limit** of the rescaled hitting expectation, off the barriers. -/
theorem tendsto_klBarHit [l.IsCountablyGenerated] (t : Ioi (0 : ℝ))
    (hδ : Tendsto δ l (𝓝[>] 0)) {c : ℝ} (hc : 0 ≤ c) {z : α → ℝ} (u : ℝ) (L : List (ℝ × ℝ)) :
    ∀ (p : ℝ × ℝ) (X : α → ℕ → ℝ) (N : α → ℕ) (O : α → ℝ),
      (p :: L).Pairwise (fun p q => p.1 < q.1) → KlBlocks l δ (p :: L) X N O →
      Tendsto (fun e => δ e ^ 2 * (N e - t.val / δ e ^ 3)) l (𝓝 (2 * (x - p.1))) →
      Tendsto (fun e => δ e * (O e - z e - t.val / δ e ^ 3 - N e)) l (𝓝 0) →
      (∀ q ∈ p :: L, 0 < t.val * c + (x - q.1)) →
      ∀ v : ℝ, (∀ q ∈ p :: L, v ≠ -q.2) →
        Tendsto (fun e => klBarHit (δ e) t.val (X e) (N e) (z e + (δ e)⁻¹ * u)
          (O e + (δ e)⁻¹ * v)) l (𝓝 (klHitLim t x u (p :: L) v)) := by
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hδ0 := (tendsto_nhdsWithin_iff.mp hδ).1
  -- a hit in the first row
  have hstart (p : ℝ × ℝ) (X : α → ℕ → ℝ) (N : α → ℕ) (O b : α → ℝ)
      (hb : Tendsto (fun e => δ e * (b e - O e)) l (𝓝 (-p.2)))
      (hN : Tendsto (fun e => δ e ^ 2 * (N e - t.val / δ e ^ 3)) l (𝓝 (2 * (x - p.1))))
      (hO : Tendsto (fun e => δ e * (O e - z e - t.val / δ e ^ 3 - N e)) l (𝓝 0))
      (h1 : ∀ᶠ e in l, 1 ≤ N e ∧ X e 1 = b e) (v : ℝ) (hv : -p.2 < v) :
      Tendsto (fun e => klBarHit (δ e) t.val (X e) (N e) (z e + (δ e)⁻¹ * u)
        (O e + (δ e)⁻¹ * v)) l (𝓝 (nqrAiryProfile t (x - p.1) (v - u))) := by
    have hw : Tendsto (fun e => δ e * (O e + (δ e)⁻¹ * v - (z e + (δ e)⁻¹ * u) -
        t.val / δ e ^ 3 - ((N e - 1 : ℕ) : ℝ))) l (𝓝 (v - u)) := by
      have h := (hO.add hδ0).add_const (v - u)
      rw [add_zero, zero_add] at h
      refine h.congr' ?_
      filter_upwards [hpos, h1] with e he h1e
      exact (kl_coord he h1e.1).symm
    have h := tendsto_klBar t hδ (kl_pred_rows hδ hN (h1.mono fun _ h => h.1)) hw
    rw [neg_sub] at h
    refine h.congr' ?_
    filter_upwards [hpos, h1, hb.eventually_lt_const hv] with e he h1e hbe
    have he' : 0 < δ e := he
    refine (klBarHit_start h1e.1 ?_).symm
    rw [h1e.2, ← sub_le_iff_le_add', inv_mul_eq_div, le_div_iff₀ he', mul_comm]
    exact hbe.le
  have hbelow (p : ℝ × ℝ) (O b : α → ℝ)
      (hb : Tendsto (fun e => δ e * (b e - O e)) l (𝓝 (-p.2))) (v : ℝ) (hv : v < -p.2) :
      ∀ᶠ e in l, O e + (δ e)⁻¹ * v < b e := by
    filter_upwards [hpos, hb.eventually_const_lt hv] with e he hbe
    have he' : 0 < δ e := he
    rw [← lt_sub_iff_add_lt', inv_mul_eq_div, div_lt_iff₀ he', mul_comm]
    exact hbe
  induction L with
  | nil =>
    intro p X N O _ hB hN hO _ v hv
    obtain ⟨b, hb, hX⟩ := hB
    simp only [klHitLim]
    rcases lt_or_gt_of_ne (hv p List.mem_cons_self) with h | h
    · rw [ite_eq_right (not_le.mpr h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hX, hbelow p O b hb v h] with e hXe hbe
      exact (klBarHit_last hXe.2 hbe).symm
    · rw [ite_eq_left h.le]
      exact hstart p X N O b hb hN hO (hX.mono fun e h => ⟨h.1, h.2 1 le_rfl h.1⟩) v h
  | cons q L ih =>
    intro p X N O hL hB hN hO hcL v hv
    obtain ⟨b, m, hb, hm, hX, hB'⟩ := hB
    obtain ⟨hp, hL'⟩ := List.pairwise_cons.mp hL
    have hr := sub_pos.mpr (hp q List.mem_cons_self)
    have hmN : ∀ᶠ e in l, m e ≤ N e := hX.mono fun _ h => h.2.1
    have hN' := kl_next_rows hN hm hmN
    have hO' := kl_next_origin hO hmN
    have hcL' : ∀ r ∈ q :: L, 0 < t.val * c + (x - r.1) :=
      fun r hr => hcL r (List.mem_cons_of_mem _ hr)
    simp only [klHitLim]
    rcases lt_or_gt_of_ne (hv p List.mem_cons_self) with h | h
    swap
    · rw [ite_eq_left h.le]
      exact hstart p X N O b hb hN hO
        (hX.mono fun e h => ⟨h.1.trans h.2.1, h.2.2 1 le_rfl h.1⟩) v h
    rw [ite_eq_right (not_le.mpr h)]
    obtain ⟨D, hD, hbd⟩ := eventually_abs_klBarHit_le (A := u) (lam := 0) t.property hδ hc le_rfl
      L q _ _ _ hL' hB' hN' hO' hcL'
    obtain ⟨E, hE, hg⟩ := kl_gamma_scaled (lam := 0) hδ hm hr le_rfl
    have hlim : Tendsto (fun e => ∫ y, (δ e)⁻¹ * klGamma (m e) (m e + (δ e)⁻¹ * (v - y)) *
        klBarHit (δ e) t.val (fun i => X e (i + m e)) (N e - m e) (z e + (δ e)⁻¹ * u)
          (O e - m e + (δ e)⁻¹ * y)) l
        (𝓝 (∫ y, klHeat (q.1 - p.1) (v - y) * klHitLim t x u (q :: L) y)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => E * (D * Real.exp (c * u)) * klWeight 0 v * Real.exp (-|v - y|))
        ?_ ?_ ((integrable_exp_neg_abs_sub v).const_mul _) ?_
      · refine Eventually.of_forall fun e => Measurable.aestronglyMeasurable ?_
        exact (((measurable_klGamma _).comp (by fun_prop)).const_mul _).mul
          ((measurable_klBarHit _ _ _ _ _).comp (by fun_prop))
      · filter_upwards [hbd, hg] with e h1 h2
        exact Eventually.of_forall fun y =>
          kl_conv_pointwise le_rfl hE (by positivity) (h2 v y) (h1 u le_rfl y)
      · have hfin : ((fun r : ℝ × ℝ => -r.2) '' {r | r ∈ q :: L}).Finite :=
          (List.finite_toSet (q :: L)).image _
        filter_upwards [hfin.countable.ae_notMem volume] with y hy
        refine Tendsto.mul ?_ (ih q _ _ _ hL' hB' hN' hO' hcL' y fun r hr hry =>
          hy ⟨r, hr, hry.symm⟩)
        refine tendsto_klGamma hδ hm hr (tendsto_const_nhds.congr' ?_)
        filter_upwards [hpos] with e he
        have he' : 0 < δ e := he
        rw [add_sub_cancel_left, mul_inv_cancel_left₀ he'.ne']
    refine hlim.congr' ?_
    filter_upwards [hpos, hX, hbelow p O b hb v h] with e he hXe hbe
    exact (klBarHit_block he hXe.1 hXe.2.1 hXe.2.2 hbe).symm

end KPZIdentification.RBM.KernelLimit

end
