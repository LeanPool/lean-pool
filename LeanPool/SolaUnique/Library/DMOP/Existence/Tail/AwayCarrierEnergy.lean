/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.BoccardoMuratTest
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.EnergyTermLimit
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Energy away from the polar carriers

Control the limiting terms in the strip and Boccardo–Murat tests by
bounded-flux estimates, weak convergence, and narrow convergence.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- Products of a family bounded in `Lᵖ` with a fixed `L^q` function (`p, q` conjugate) are
uniformly integrable (Hölder on small sets). -/
theorem DE1_unifIntegrable_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ENNReal}
    [hpq : p.HolderConjugate q] (hq : q ≠ ⊤) (hq1 : 1 ≤ q)
    {A : ℕ → α → ℝ} {K : ENNReal} (hK : K ≠ ⊤) (hA : ∀ j, eLpNorm (A j) p μ ≤ K)
    {B : α → ℝ} (hB : MemLp B q μ) :
    UnifIntegrable (fun j x => A j x * B x) 1 μ := by
  have hUB : UnifIntegrable (fun _ : ℕ => B) q μ := unifIntegrable_const hq1 hq hB
  rw [unifIntegrable_iff'] at hUB ⊢
  intro ε hε
  have hK1 : K + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hK, ENNReal.one_ne_top⟩
  have hK0 : K + 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
  set ε' : ENNReal := ε / (K + 1) with hε'
  have hε'0 : 0 < ε' := ENNReal.div_pos hε.ne' hK1
  obtain ⟨δ, hδ, hδB⟩ := hUB ε' hε'0
  refine ⟨δ, hδ, fun j s hs hμs => ?_⟩
  calc eLpNorm (fun x => A j x * B x) 1 (μ.restrict s)
      ≤ 1 * eLpNorm (A j) p (μ.restrict s) * eLpNorm B q (μ.restrict s) :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos (· * ·) 1
          (fun hf hg => hf.mul hg) (Eventually.of_forall fun x => by
            rw [one_mul, eNorm_mul]) one_pos
    _ ≤ 1 * K * ε' := by
        gcongr
        · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hA j)
        · exact hδB j s hs hμs
    _ ≤ (K + 1) * ε' := by
        rw [one_mul]
        gcongr
        exact le_self_add
    _ = ε := ENNReal.mul_div_cancel hK0 hK1

/-- `dot` is symmetric. -/
theorem DE1_dot_comm {n : ℕ} (ξ η : Fin n → ℝ) : dot ξ η = dot η ξ := by
  simp only [dot]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Weak-strong pairing: if `A_j → A` a.e. with `‖|A_j|‖_{L^p} ≤ K` and `|A| ∈ Lᵖ`, and
`|B| ∈ L^q` (`p, q` conjugate), then `∫ A_j·B → ∫ A·B` (Vitali with `DE1_unifIntegrable_mul`). -/
theorem DE1_tendsto_dot_of_bdd {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p q : ENNReal} [hpq : p.HolderConjugate q] (hq : q ≠ ⊤) (hq1 : 1 ≤ q)
    {A : ℕ → α → (Fin n → ℝ)} {A₀ : α → (Fin n → ℝ)}
    (hAm : ∀ j, AEStronglyMeasurable (A j) μ) {K : ENNReal} (hK : K ≠ ⊤)
    (hA : ∀ j, eLpNorm (fun x => len (A j x)) p μ ≤ K)
    (hA₀m : AEStronglyMeasurable A₀ μ) (hA₀ : MemLp (fun x => len (A₀ x)) p μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => A j x) atTop (𝓝 (A₀ x)))
    {B : α → (Fin n → ℝ)} (hBm : AEStronglyMeasurable B μ)
    (hB : MemLp (fun x => len (B x)) q μ) :
    Tendsto (fun j => ∫ x, dot (A j x) (B x) ∂μ) atTop (𝓝 (∫ x, dot (A₀ x) (B x) ∂μ)) := by
  have hUI : UnifIntegrable (fun j x => len (A j x) * len (B x)) 1 μ :=
    DE1_unifIntegrable_mul hq hq1 hK hA hB
  have hm : ∀ j, AEStronglyMeasurable (fun x => dot (A j x) (B x)) μ := fun j =>
    continuous_dot.comp_aestronglyMeasurable ((hAm j).prodMk hBm)
  have hUI' : UnifIntegrable (fun j x => dot (A j x) (B x)) 1 μ :=
    DE1_unifIntegrable_of_le hUI hm (fun j => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (len_nonneg _) (len_nonneg _))]
      exact abs_dot_le _ _)
  have hI : Integrable (fun x => dot (A₀ x) (B x)) μ :=
    (hA₀.integrable_mul hB).mono' (continuous_dot.comp_aestronglyMeasurable
      (hA₀m.prodMk hBm)) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact abs_dot_le _ _)
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun j => dot (A j x) (B x)) atTop (𝓝 (dot (A₀ x) (B x))) :=
    hlim.mono fun x hx => (continuous_dot.tendsto _).comp (hx.prodMk_nhds tendsto_const_nhds)
  have hv := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hm
    (memLp_one_iff_integrable.2 hI) hUI' hconv
  have hAi : ∀ j, Integrable (fun x => dot (A j x) (B x)) μ := fun j => by
    have hfin : eLpNorm (fun x => len (A j x)) p μ < ⊤ :=
      lt_of_le_of_lt (hA j) (lt_top_iff_ne_top.2 hK)
    have hAj : MemLp (fun x => len (A j x)) p μ := hfin
    exact (hAj.integrable_mul hB).mono' (hm j) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_dot_le _ _)
  have _ := hI
  exact tendsto_integral_of_L1' _ (Eventually.of_forall hAi) hv

/-- A uniform `Lᵖ'` bound for the flux: `‖|a(x, Dy)|‖_{p'} ≤ Λ (‖k₀‖_{p'} + ‖Dy‖ₚ^{p-1})`. -/
theorem DE1_flux_eLpNorm_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    (y : SobolevSpace Ω p) :
    eLpNorm (fun x => len (a x (WithLp.ofLp (y.grad x)))) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ‖Λ‖ₑ * (eLpNorm k₀ (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) + ENNReal.ofReal (‖y.grad‖ ^ (p - 1))) := by
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : (1 : ENNReal) ≤ ENNReal.ofReal (p / (p - 1)) :=
    ENNReal.one_le_ofReal.2 (by rw [le_div_iff₀ hp1]; linarith)
  have hgm : AEStronglyMeasurable (fun x => ‖y.grad x‖ ^ (p - 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_norm.rpow_const fun _ => Or.inr hp1.le).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable y.grad)
  calc eLpNorm (fun x => len (a x (WithLp.ofLp (y.grad x)))) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ)))
      ≤ eLpNorm (fun x => Λ * (k₀ x + ‖y.grad x‖ ^ (p - 1))) (ENNReal.ofReal (p / (p - 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
        refine eLpNorm_mono_ae (DE1_continuous_len.comp_aestronglyMeasurable
            (aestronglyMeasurable_caratheodory_comp ha
          ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))) ?_
        filter_upwards [hgrow] with x hx
        rw [norm_len, Real.norm_eq_abs]
        have h1 := hx.2 (WithLp.ofLp (y.grad x))
        rw [← norm_ofLp_eq_len (y.grad x)] at h1
        exact h1.trans (le_abs_self _)
    _ = ‖Λ‖ₑ * eLpNorm (fun x => k₀ x + ‖y.grad x‖ ^ (p - 1))
          (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        eLpNorm_const_smul Λ (fun x => k₀ x + ‖y.grad x‖ ^ (p - 1)) _ _
    _ ≤ ‖Λ‖ₑ * (eLpNorm k₀ (ENNReal.ofReal (p / (p - 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (fun x => ‖y.grad x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
            (volume.restrict (Ω : Set (Fin n → ℝ)))) :=
        mul_le_mul' le_rfl (eLpNorm_add_le hq1)
    _ = ‖Λ‖ₑ * (eLpNorm k₀ (ENNReal.ofReal (p / (p - 1)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) + ENNReal.ofReal (‖y.grad‖ ^ (p - 1))) := by
        congr 2
        rw [eLpNorm_norm_rpow _ (Lp.aestronglyMeasurable y.grad) hp1,
          ← ENNReal.ofReal_mul (by positivity),
          show p / (p - 1) * (p - 1) = p by field_simp, Lp.norm_def,
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp1.le,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

/-- The flux and vector terms against a bounded vector field `B` (`|B| ≤ C_B`):
`∫ h(w_j) (a(x, Dw_j) - g)·B → ∫ h(u) (a(x, G) - g)·B` (`DE1_tendsto_flux` and dominated
convergence). -/
theorem DE1_tendsto_flux_bdd {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {w : ℕ → SobolevSpace Ω p} {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {h : ℝ → ℝ} (hh : Continuous h) {Ch : ℝ} (hCh : ∀ t, |h t| ≤ Ch)
    {B : (Fin n → ℝ) → (Fin n → ℝ)}
    (hBm : AEStronglyMeasurable B (volume.restrict (Ω : Set (Fin n → ℝ)))) {CB : ℝ}
    (hBb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), len (B x) ≤ CB) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
        dot (a x (WithLp.ofLp ((w j).grad x)) - g x) (B x))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x) - g x) (B x))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hn0 : (n : ℝ) < n + 1 := by linarith
  have hBtopE : MemLp (fun x => WithLp.toLp 2 (B x)) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hBm) CB
      (hBb.mono fun x hx => by
        rw [norm_ofLp_eq_len]
        exact hx)
  have hBtop : MemLp B ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hBtopE).ae_eq
      (Eventually.of_forall fun x => rfl)
  have hBr : MemLp B (ENNReal.ofReal (n + 1)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hBtop.mono_exponent le_top
  have hBp : MemLp B (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hBtop.mono_exponent le_top
  obtain ⟨hIa, hTa⟩ := DE1_tendsto_flux hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hh hCh hn0 hBr
  have hgB : Integrable (fun x => dot (g x) (B x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_dot hp hg hBp
  have hwm : ∀ j, AEStronglyMeasurable (fun x => (w j).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => Lp.aestronglyMeasurable _
  have hum : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hwm hu
  have hTg := DE1_tendsto_comp_mul hwm hu hh hCh hgB
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh 0)
  have hIj : ∀ j, Integrable (fun x => h ((w j).value x) *
      dot (a x (WithLp.ofLp ((w j).grad x))) (B x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun j => by
    have hDw : AEStronglyMeasurable (fun x => WithLp.ofLp ((w j).grad x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    have hA1 := (DE1_memLp_flux hp ha hk₀ hgrow (w j)).integrable
      (ENNReal.one_le_ofReal.2 (by
        rw [le_div_iff₀ (by linarith)]
        linarith))
    refine (hA1.const_mul (Ch * |CB|)).mono'
      ((hh.comp_aestronglyMeasurable (hwm j)).mul (continuous_dot.comp_aestronglyMeasurable
        ((aestronglyMeasurable_caratheodory_comp ha hDw).prodMk hBm))) ?_
    filter_upwards [hBb] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have h2 := abs_dot_le (a x (WithLp.ofLp ((w j).grad x))) (B x)
    have h4 := len_nonneg (a x (WithLp.ofLp ((w j).grad x)))
    calc |h ((w j).value x)| * |dot (a x (WithLp.ofLp ((w j).grad x))) (B x)|
        ≤ Ch * (len (a x (WithLp.ofLp ((w j).grad x))) * |CB|) :=
          mul_le_mul (hCh _) (h2.trans (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self _)) h4))
            (abs_nonneg _) hCh0
      _ = Ch * |CB| * len (a x (WithLp.ofLp ((w j).grad x))) := by ring
  have hgj : ∀ j, Integrable (fun x => h ((w j).value x) * dot (g x) (B x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    DE1_integrable_bdd_mul hgB (hh.comp_aestronglyMeasurable (hwm j))
      (Eventually.of_forall fun x => hCh _)
  have hgu : Integrable (fun x => h (u x) * dot (g x) (B x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgB (hh.comp_aestronglyMeasurable hum)
      (Eventually.of_forall fun x => hCh _)
  have e1 : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
      dot (a x (WithLp.ofLp ((w j).grad x)) - g x) (B x) =
      (∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) *
        dot (a x (WithLp.ofLp ((w j).grad x))) (B x)) -
      ∫ x in (Ω : Set (Fin n → ℝ)), h ((w j).value x) * dot (g x) (B x) := fun j => by
    rw [← integral_sub (hIj j) (hgj j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_sub_left]
    ring
  have l1 : ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x) - g x) (B x) =
      (∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (B x)) -
      ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (g x) (B x) := by
    rw [← integral_sub hIa hgu]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_sub_left]
    ring
  rw [l1]
  exact (hTa.sub hTg).congr fun j => (e1 j).symm

/-- `x^{p-1} ≤ 1 + D` when `x^p ≤ D`, `x ≥ 0`, `p > 1`. -/
theorem DE1_rpow_sub_one_le {p x D : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hxD : x ^ p ≤ D) :
    x ^ (p - 1) ≤ 1 + D := by
  have hD : 0 ≤ D := (Real.rpow_nonneg hx _).trans hxD
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h (show (0 : ℝ) ≤ p - 1 by linarith)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (show p - 1 ≤ p by linarith)
    linarith

/-- `|s| ≤ 1`, `|t| ≤ 1` give `|s| |t| ≤ 1`. -/
theorem DE1_abs_mul_le_one {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) : |s| * |t| ≤ 1 := by
  have := mul_le_mul hs ht (abs_nonneg _) zero_le_one
  rwa [one_mul] at this

/-- The truncated fluxes `h_L(w_j) (1 - Ψ) a(x, Dw_j)` (`h_L = 0` off `|t| < L + 1`) are bounded in
`Lᵖ'` through the level-`(L + 1)` truncations and converge a.e., so they pair with any `B` with
`|B| ∈ Lᵖ` (`DE1_tendsto_dot_of_bdd`). -/
theorem DE1_lim_flux_trunc {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {w : ℕ → SobolevSpace Ω p} {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    (hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G)
    {L : ℝ} (hL : 0 ≤ L) {Ψ : (Fin n → ℝ) → ℝ} (hΨ : Continuous Ψ)
    (hΨ01 : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) {B : (Fin n → ℝ) → (Fin n → ℝ)}
    (hBm : AEStronglyMeasurable B (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hBl : MemLp (fun x => len (B x)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    (∀ j, Integrable (fun x => dot ((max 0 (min 1 (L + 1 - |(w j).value x|)) * (1 - Ψ x)) •
      a x (WithLp.ofLp ((w j).grad x))) (B x)) (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
    Integrable (fun x => dot ((max 0 (min 1 (L + 1 - |u x|)) * (1 - Ψ x)) • a x (G x)) (B x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot ((max 0 (min 1 (L + 1 - |(w j).value x|)) * (1 - Ψ x)) •
        a x (WithLp.ofLp ((w j).grad x))) (B x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)),
        dot ((max 0 (min 1 (L + 1 - |u x|)) * (1 - Ψ x)) • a x (G x)) (B x))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hL1 : 0 < L + 1 := by linarith
  obtain ⟨hcl, hcb, -, hc0, -, -⟩ := DE1_hcut L
  set hc : ℝ → ℝ := fun t => max 0 (min 1 (L + 1 - |t|)) with hcdef
  have hcb' : ∀ t, |hc t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [(hcb t).1], (hcb t).2⟩
  have hΨb : ∀ x, |1 - Ψ x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hΨ01 x).2], by linarith [(hΨ01 x).1]⟩
  have hΨm : AEStronglyMeasurable (fun x => 1 - Ψ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_const.sub hΨ).aestronglyMeasurable
  have hwm : ∀ j, AEStronglyMeasurable (fun x => (w j).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => Lp.aestronglyMeasurable _
  have hum : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hwm hu
  have hDw : ∀ j, AEStronglyMeasurable (fun x => WithLp.ofLp ((w j).grad x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hGm : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hDw hG
  have hAm : ∀ j, AEStronglyMeasurable (fun x => (hc ((w j).value x) * (1 - Ψ x)) •
      a x (WithLp.ofLp ((w j).grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    ((hcl.continuous.comp_aestronglyMeasurable (hwm j)).mul hΨm).smul
        (aestronglyMeasurable_caratheodory_comp ha (hDw j))
  obtain ⟨VL, hVL⟩ := hUg (L + 1) hL1
  choose vL hvL0 hvLv hvLg hvLb using fun j => hC j (L + 1) hL1
  have hlenA : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      len ((hc ((w j).value x) * (1 - Ψ x)) • a x (WithLp.ofLp ((w j).grad x))) ≤
        len (a x (WithLp.ofLp ((vL j).grad x))) := fun j => by
    filter_upwards [hvLg j] with x hx
    rw [DE1_len_smul]
    by_cases hlt : |(w j).value x| < L + 1
    · have e : WithLp.ofLp ((vL j).grad x) = WithLp.ofLp ((w j).grad x) := by
        rw [hx]
        simp only [hlt, ↓reduceIte]
      rw [e, abs_mul]
      exact mul_le_of_le_one_left (len_nonneg _) (DE1_abs_mul_le_one (hcb' _) (hΨb x))
    · rw [show hc ((w j).value x) = 0 from hc0 _ (not_lt.1 hlt), zero_mul, abs_zero, zero_mul]
      exact len_nonneg _
  have hK : ∀ j, eLpNorm (fun x => len ((hc ((w j).value x) * (1 - Ψ x)) •
      a x (WithLp.ofLp ((w j).grad x)))) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ‖Λ‖ₑ * (eLpNorm k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) +
        ENNReal.ofReal (1 + C * (L + 1))) := fun j => by
    refine (eLpNorm_mono_ae (DE1_continuous_len.comp_aestronglyMeasurable (hAm j))
      ((hlenA j).mono fun x hx => ?_)).trans ((DE1_flux_eLpNorm_le hp ha hgrow (vL j)).trans ?_)
    · rw [Real.norm_of_nonneg (len_nonneg _), Real.norm_of_nonneg (len_nonneg _)]
      exact hx
    · gcongr
      exact DE1_rpow_sub_one_le hp (norm_nonneg _) (hvLb j)
  have hKt : ‖Λ‖ₑ * (eLpNorm k₀ (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) + ENNReal.ofReal (1 + C * (L + 1))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hk₀.eLpNorm_ne_top,
      ENNReal.ofReal_ne_top⟩)
  have hA₀m : AEStronglyMeasurable (fun x => (hc (u x) * (1 - Ψ x)) • a x (G x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((hcl.continuous.comp_aestronglyMeasurable hum).mul hΨm).smul
        (aestronglyMeasurable_caratheodory_comp ha hGm)
  have hlenA₀ : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      len ((hc (u x) * (1 - Ψ x)) • a x (G x)) ≤ len (a x (WithLp.ofLp (VL.grad x))) := by
    filter_upwards [hVL] with x hx
    rw [DE1_len_smul]
    by_cases hlt : |u x| < L + 1
    · rw [hx, Set.indicator_of_mem (show x ∈ {x | |u x| < L + 1} from hlt), abs_mul]
      exact mul_le_of_le_one_left (len_nonneg _) (DE1_abs_mul_le_one (hcb' _) (hΨb x))
    · rw [show hc (u x) = 0 from hc0 _ (not_lt.1 hlt), zero_mul, abs_zero, zero_mul]
      exact len_nonneg _
  have hA₀ : MemLp (fun x => len ((hc (u x) * (1 - Ψ x)) • a x (G x)))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_memLp_flux hp ha hk₀ hgrow VL).of_le
      (DE1_continuous_len.comp_aestronglyMeasurable hA₀m) (hlenA₀.mono fun x hx => by
        rw [Real.norm_of_nonneg (len_nonneg _), Real.norm_of_nonneg (len_nonneg _)]
        exact hx)
  have hAlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (hc ((w j).value x) * (1 - Ψ x)) • a x (WithLp.ofLp ((w j).grad x)))
        atTop (𝓝 ((hc (u x) * (1 - Ψ x)) • a x (G x))) := by
    filter_upwards [hu, hG, ha.2] with x h1 h2 h3
    exact ((((hcl.continuous.tendsto _).comp h1).mul_const _)).smul ((h3.tendsto _).comp h2)
  refine ⟨fun j => ((DE1_memLp_flux hp ha hk₀ hgrow (vL j)).integrable_mul hBl).mono'
      (continuous_dot.comp_aestronglyMeasurable ((hAm j).prodMk hBm))
      ((hlenA j).mono fun x hx => by
        rw [Real.norm_eq_abs]
        exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right hx (len_nonneg _))),
    (hA₀.integrable_mul hBl).mono' (continuous_dot.comp_aestronglyMeasurable
      (hA₀m.prodMk hBm)) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact abs_dot_le _ _), ?_⟩
  exact DE1_tendsto_dot_of_bdd (p := ENNReal.ofReal (p / (p - 1)))
    (q := ENNReal.ofReal p) ENNReal.ofReal_ne_top (ENNReal.one_le_ofReal.2 Fact.out)
    hAm hKt hK hA₀m hA₀ hAlim hBm hBl

/-- The first two terms of the Boccardo–Murat bound: `∫ (1 - Ψ) g·Dv_j +
∫ h_L(w_j) (1 - Ψ) (a(x, Dw_j) - g)·DV → ∫ (1 - Ψ) a(x, DV)·DV`, where `v_j = T_M w_j`,
`DV = 1_{|u|<M} G` and `M ≤ L` (weak convergence of `Dv_j`; the fluxes `h_L(w_j) a(x, Dw_j)` are
bounded in `Lᵖ'` through the level `L + 1` and converge a.e.). -/
theorem DE1_lim_T12 {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {w : ℕ → SobolevSpace Ω p} {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    (hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G)
    {M : ℝ} (hM0 : 0 < M) {L : ℝ} (hML : M ≤ L)
    (v : ℕ → SobolevSpace Ω p) (hv0 : ∀ j, v j ∈ zeroTraceSubspace Ω p)
    (hvv : ∀ j, (v j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => trunc M hM0 ((w j).value x)))
    (hvb : ∀ j, ‖(v j).grad‖ ^ p ≤ C * M)
    (V : SobolevSpace Ω p)
    (hVv : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM0 (u x)))
    (hVg : (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < M}.indicator G)
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : Continuous Ψ) (hΨ01 : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) :
    Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (g x) (WithLp.ofLp ((v j).grad x))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (L + 1 - |(w j).value x|)) *
        ((1 - Ψ x) * dot (a x (WithLp.ofLp ((w j).grad x)) - g x) (WithLp.ofLp (V.grad x))))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hDV : AEStronglyMeasurable (fun x => WithLp.ofLp (V.grad x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hDVl : MemLp (fun x => len (WithLp.ofLp (V.grad x))) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp V.grad).norm.ae_eq (Eventually.of_forall fun x => norm_ofLp_eq_len _)
  obtain ⟨hint1, hint1', hI1⟩ := DE1_lim_flux_trunc hΩ hp ha hk₀ hgrow hC hu hG hUg
    (show (0 : ℝ) ≤ L by linarith) hΨ hΨ01 hDV hDVl
  obtain ⟨hcl, hcb, hc1, -, -, -⟩ := DE1_hcut L
  have hcb' : ∀ t, |max 0 (min 1 (L + 1 - |t|))| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [(hcb t).1], (hcb t).2⟩
  have hΨb : ∀ x, |1 - Ψ x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hΨ01 x).2], by linarith [(hΨ01 x).1]⟩
  have hΨm : AEStronglyMeasurable (fun x => 1 - Ψ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_const.sub hΨ).aestronglyMeasurable
  have hwm : ∀ j, AEStronglyMeasurable (fun x => (w j).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => Lp.aestronglyMeasurable _
  have hum : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hwm hu
  have hDVp : MemLp (fun x => WithLp.ofLp (V.grad x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' (Lp.memLp V.grad)).ae_eq
      (Eventually.of_forall fun x => rfl)
  have hgl : MemLp (fun x => len (g x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hE' := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hg
    exact hE'.norm.ae_eq (Eventually.of_forall fun x => by
      simp only
      rw [norm_ofLp_eq_len]
      rfl)
  -- the first term: weak convergence of `Dv_j`
  have hT1 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
      dot (g x) (WithLp.ofLp ((v j).grad x))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) * dot (g x) (WithLp.ofLp (V.grad x)))) := by
    obtain ⟨K0, hK0, hK⟩ := DE1_norm_le_grad (by omega : 1 ≤ n) Ω hΩ p
    have hgb : ∀ j, ‖(v j).grad‖ ≤ (C * M) ^ (1 / p) := fun j => by
      have hCM : 0 ≤ C * M := (Real.rpow_nonneg (norm_nonneg _) _).trans (hvb j)
      calc ‖(v j).grad‖ = (‖(v j).grad‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ (C * M) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hvb j) (by positivity)
    have hvn : ∀ j, ‖v j‖ ≤ K0 * (C * M) ^ (1 / p) := fun j =>
      (hK ⟨v j, hv0 j⟩).trans (mul_le_mul_of_nonneg_left (hgb j) hK0.le)
    have hvc : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |(v j).value x| ≤ M :=
      fun j => (hvv j).mono fun x hx => by
        rw [hx]
        exact (abs_trunc_le_both M hM0 _).2
    have hvl : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => (v j).value x) atTop (𝓝 (V.value x)) := by
      filter_upwards [hu, ae_all_iff.2 hvv, hVv] with x h1 h2 h3
      rw [h3]
      simp only [h2]
      exact ((continuous_trunc M hM0).tendsto _).comp h1
    have hAm : AEStronglyMeasurable (fun x => (1 - Ψ x) • g x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := hΨm.smul hg.aestronglyMeasurable
    have hA : MemLp (fun x => len ((1 - Ψ x) • g x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      hgl.of_le (DE1_continuous_len.comp_aestronglyMeasurable hAm)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (len_nonneg _), Real.norm_of_nonneg (len_nonneg _),
            DE1_len_smul]
          exact (mul_le_of_le_one_left (len_nonneg _) (hΨb x)))
    have h := DE1_tendsto_grad_pairing hΩ hp hAm hA v hv0 V hvn hvc hvl
    simp only [DE1_dot_smul_left] at h
    exact h
  -- the second term, split into the flux part and the `g` part
  have hgV : Integrable (fun x => (1 - Ψ x) * dot (g x) (WithLp.ofLp (V.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul (DE1_integrable_dot hp hg hDVp) hΨm (Eventually.of_forall hΨb)
  have hI2 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      max 0 (min 1 (L + 1 - |(w j).value x|)) *
        ((1 - Ψ x) * dot (g x) (WithLp.ofLp (V.grad x)))) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (L + 1 - |u x|)) *
        ((1 - Ψ x) * dot (g x) (WithLp.ofLp (V.grad x))))) :=
    DE1_tendsto_comp_mul hwm hu hcl.continuous hcb' hgV
  have hint2 : ∀ j, Integrable (fun x => max 0 (min 1 (L + 1 - |(w j).value x|)) *
      ((1 - Ψ x) * dot (g x) (WithLp.ofLp (V.grad x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    DE1_integrable_bdd_mul hgV (hcl.continuous.comp_aestronglyMeasurable (hwm j))
      (Eventually.of_forall fun x => hcb' _)
  have hsplit : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (L + 1 - |(w j).value x|)) *
      ((1 - Ψ x) * dot (a x (WithLp.ofLp ((w j).grad x)) - g x) (WithLp.ofLp (V.grad x))) =
      (∫ x in (Ω : Set (Fin n → ℝ)), dot ((max 0 (min 1 (L + 1 - |(w j).value x|)) * (1 - Ψ x)) •
        a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (V.grad x))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (L + 1 - |(w j).value x|)) *
        ((1 - Ψ x) * dot (g x) (WithLp.ofLp (V.grad x))) := fun j => by
    rw [← integral_sub (hint1 j) (hint2 j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [DE1_dot_smul_left, dot_sub_left]
    ring
  -- the limit
  have hint2' : Integrable (fun x => max 0 (min 1 (L + 1 - |u x|)) *
      ((1 - Ψ x) * dot (g x) (WithLp.ofLp (V.grad x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgV (hcl.continuous.comp_aestronglyMeasurable hum)
      (Eventually.of_forall fun x => hcb' _)
  have hlimeq : (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) * dot (g x) (WithLp.ofLp (V.grad x))) +
      ((∫ x in (Ω : Set (Fin n → ℝ)), dot ((max 0 (min 1 (L + 1 - |u x|)) * (1 - Ψ x)) •
        a x (G x)) (WithLp.ofLp (V.grad x))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (L + 1 - |u x|)) *
        ((1 - Ψ x) * dot (g x) (WithLp.ofLp (V.grad x)))) =
      ∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x)) := by
    rw [← add_sub_assoc, ← DE1_integral_add_sub hgV hint1' hint2']
    refine integral_congr_ae ?_
    filter_upwards [hVg] with x hx
    rw [hx]
    by_cases hlt : |u x| < M
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hlt),
        show max 0 (min 1 (L + 1 - |u x|)) = 1 from hc1 _ (by linarith), DE1_dot_smul_left]
      ring
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < M} from hlt), DE1_dot_smul_left]
      simp [dot]
  rw [← hlimeq]
  refine (hT1.add (hI1.sub hI2)).congr fun j => ?_
  rw [hsplit j]

/-- The gradient of a smooth compactly supported function is bounded. -/
theorem DE1_bound_grad {n : ℕ} {Ψ : (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨc : HasCompactSupport Ψ) :
    ∃ CΨ : ℝ, 0 ≤ CΨ ∧ ∀ x, len (fun i => fderiv ℝ Ψ x (Pi.single i 1)) ≤ CΨ := by
  have hcont : Continuous fun x => (fun i => fderiv ℝ Ψ x (Pi.single i 1) : Fin n → ℝ) :=
    continuous_pi fun i => (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgc : HasCompactSupport fun x => (fun i => fderiv ℝ Ψ x (Pi.single i 1) : Fin n → ℝ) :=
    (hΨc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => fun i => L (Pi.single i 1)) (by
        funext i
        simp)
  have hl0 : len (0 : Fin n → ℝ) = 0 := by
    have := DE1_len_smul 0 (0 : Fin n → ℝ)
    rwa [zero_smul, abs_zero, zero_mul] at this
  obtain ⟨C, hC⟩ := (DE1_continuous_len.comp hcont).bounded_above_of_compact_support
    (hgc.comp_left hl0)
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have h := hC x
  rw [Function.comp_apply, Real.norm_of_nonneg (len_nonneg _)] at h
  exact h.trans (le_max_left _ _)

/-- Integrability of `h(w) (a(x, Dw) - g)·B` for `h`, `B` bounded. -/
theorem DE1_integrable_flux_bdd {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : SobolevSpace Ω p) {h : ℝ → ℝ} (hh : Continuous h) {Ch : ℝ} (hCh : ∀ t, |h t| ≤ Ch)
    {B : (Fin n → ℝ) → (Fin n → ℝ)}
    (hBm : AEStronglyMeasurable B (volume.restrict (Ω : Set (Fin n → ℝ)))) {CB : ℝ}
    (hBb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), len (B x) ≤ CB) :
    Integrable (fun x => h (w.value x) * dot (a x (WithLp.ofLp (w.grad x)) - g x) (B x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : (1 : ENNReal) ≤ ENNReal.ofReal (p / (p - 1)) :=
    ENNReal.one_le_ofReal.2 (by rw [le_div_iff₀ hp1]; linarith)
  have hBtopE : MemLp (fun x => WithLp.toLp 2 (B x)) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hBm) CB
      (hBb.mono fun x hx => by
        rw [norm_ofLp_eq_len]
        exact hx)
  have hBtop : MemLp B ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' hBtopE).ae_eq
      (Eventually.of_forall fun x => rfl)
  have hgB : Integrable (fun x => dot (g x) (B x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_dot hp hg (hBtop.mono_exponent le_top)
  have hDw : AEStronglyMeasurable (fun x => WithLp.ofLp (w.grad x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have haB : Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (B x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (((DE1_memLp_flux hp ha hk₀ hgrow w).integrable hq1).const_mul CB).mono'
      (continuous_dot.comp_aestronglyMeasurable ((aestronglyMeasurable_caratheodory_comp ha
          hDw).prodMk hBm))
      (hBb.mono fun x hx => by
        rw [Real.norm_eq_abs]
        refine (abs_dot_le _ _).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hx (len_nonneg _))
  have hI : Integrable (fun x => h (w.value x) *
      (dot (a x (WithLp.ofLp (w.grad x))) (B x) - dot (g x) (B x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul (haB.sub hgB)
      (hh.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w.value))
      (Eventually.of_forall fun x => hCh _)
  refine hI.congr (Eventually.of_forall fun x => ?_)
  simp only [dot_sub_left]

/-- The third term of the Boccardo–Murat bound tends to `0`:
`∫ (H(w_j) - h_L(w_j) V) (a(x, Dw_j) - g)·DΨ → ∫ (H(u) - h_L(u) V) (a(x, G) - g)·DΨ = 0`, since
`H = h_L T_M` and `V = T_M u`. -/
theorem DE1_lim_T3 {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {w : ℕ → SobolevSpace Ω p} {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM0 : 0 < M) {L : ℝ} (hML : M ≤ L) (V : SobolevSpace Ω p)
    (hVv : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM0 (u x)))
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      ((max (-M) (min ((w j).value x) M) - M * (max (-(L + 1)) (min ((w j).value x) (L + 1)) -
          max (-L) (min ((w j).value x) L))) -
        max 0 (min 1 (L + 1 - |(w j).value x|)) * V.value x) *
        dot (a x (WithLp.ofLp ((w j).grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)))
      atTop (𝓝 0) := by
  have hL : 0 < L := lt_of_lt_of_le hM0 hML
  obtain ⟨⟨Lc, hHl⟩, -, hHeq⟩ := DE1_Hcut hM0 hML
  obtain ⟨hcl, hcb, -, -, -, -⟩ := DE1_hcut L
  have hcb' : ∀ t, |max 0 (min 1 (L + 1 - |t|))| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [(hcb t).1], (hcb t).2⟩
  have hHb : ∀ t, |max (-M) (min t M) - M * (max (-(L + 1)) (min t (L + 1)) -
      max (-L) (min t L))| ≤ M := fun t => by
    rw [hHeq t, abs_mul]
    have h2 : |max (-M) (min t M)| ≤ M :=
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    nlinarith [abs_nonneg (max 0 (min 1 (L + 1 - |t|))), abs_nonneg (max (-M) (min t M)), hcb' t]
  obtain ⟨CΨ, hCΨ0, hCΨ⟩ := DE1_bound_grad hΨ hΨc
  have hcont : Continuous fun x => (fun i => fderiv ℝ Ψ x (Pi.single i 1) : Fin n → ℝ) :=
    continuous_pi fun i => (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hBm : AEStronglyMeasurable (fun x => V.value x • (fun i => fderiv ℝ Ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.aestronglyMeasurable V.value).smul hcont.aestronglyMeasurable
  have hBb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      len (V.value x • (fun i => fderiv ℝ Ψ x (Pi.single i 1))) ≤ M * CΨ := by
    filter_upwards [hVv] with x hx
    rw [DE1_len_smul, hx]
    exact mul_le_mul (abs_trunc_le_both M hM0 _).2 (hCΨ x) (len_nonneg _) hM0.le
  have hP1 := (DE1_tendsto_flux_sub hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg hHl.continuous hHb hΨ
    hΨc).2.1
  have hP2 := DE1_tendsto_flux_bdd hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg hcl.continuous hcb'
    hBm hBb
  have hCΨb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      len (fun i => fderiv ℝ Ψ x (Pi.single i 1)) ≤ CΨ := Eventually.of_forall hCΨ
  have heq : ∫ x in (Ω : Set (Fin n → ℝ)),
      (max (-M) (min (u x) M) - M * (max (-(L + 1)) (min (u x) (L + 1)) -
        max (-L) (min (u x) L))) * dot (a x (G x) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)) =
      ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (L + 1 - |u x|)) *
        dot (a x (G x) - g x) (V.value x • (fun i => fderiv ℝ Ψ x (Pi.single i 1))) := by
    refine integral_congr_ae ?_
    filter_upwards [hVv] with x hx
    rw [dot_smul, hHeq (u x), hx]
    simp only [trunc]
    ring
  have h := hP1.sub hP2
  rw [heq, sub_self] at h
  refine h.congr fun j => ?_
  rw [← integral_sub (DE1_integrable_flux_bdd hΩ hp ha hk₀ hgrow hg (w j) hHl.continuous hHb
    hcont.aestronglyMeasurable hCΨb) (DE1_integrable_flux_bdd hΩ hp ha hk₀ hgrow hg (w j)
    hcl.continuous hcb' hBm hBb)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [dot_smul]
  ring

/-- The fourth term of the Boccardo–Murat bound tends to `0` (dominated convergence; the limit
integrand `f (1 - Ψ) (H(u) - h_L(u) V)` vanishes since `H = h_L T_M` and `V = T_M u`). -/
theorem DE1_lim_T4 {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    {fj : ℕ → (Fin n → ℝ) → ℝ}
    (hfjm : ∀ j, AEStronglyMeasurable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfjle : ∀ j x, |fj j x| ≤ |f x|)
    (hfjlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => fj j x) atTop (𝓝 (f x)))
    {w : ℕ → SobolevSpace Ω p} {u : (Fin n → ℝ) → ℝ}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    {M : ℝ} (hM0 : 0 < M) {L : ℝ} (hML : M ≤ L) (V : SobolevSpace Ω p)
    (hVv : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM0 (u x)))
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : Continuous Ψ) (hΨ01 : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), fj j x * ((1 - Ψ x) *
      ((max (-M) (min ((w j).value x) M) - M * (max (-(L + 1)) (min ((w j).value x) (L + 1)) -
          max (-L) (min ((w j).value x) L))) -
        max 0 (min 1 (L + 1 - |(w j).value x|)) * V.value x))) atTop (𝓝 0) := by
  obtain ⟨⟨Lc, hHl⟩, -, hHeq⟩ := DE1_Hcut hM0 hML
  obtain ⟨hcl, hcb, -, -, -, -⟩ := DE1_hcut L
  have hcb' : ∀ t, |max 0 (min 1 (L + 1 - |t|))| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [(hcb t).1], (hcb t).2⟩
  have hHb : ∀ t, |max (-M) (min t M) - M * (max (-(L + 1)) (min t (L + 1)) -
      max (-L) (min t L))| ≤ M := fun t => by
    rw [hHeq t, abs_mul]
    have h2 : |max (-M) (min t M)| ≤ M :=
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    nlinarith [abs_nonneg (max 0 (min 1 (L + 1 - |t|))), abs_nonneg (max (-M) (min t M)), hcb' t]
  have hΨb : ∀ x, |1 - Ψ x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hΨ01 x).2], by linarith [(hΨ01 x).1]⟩
  have hVb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |V.value x| ≤ M :=
    hVv.mono fun x hx => by
      rw [hx]
      exact (abs_trunc_le_both M hM0 _).2
  have hwm : ∀ j, AEStronglyMeasurable (fun x => (w j).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => Lp.aestronglyMeasurable _
  have hΨm : AEStronglyMeasurable (fun x => 1 - Ψ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_const.sub hΨ).aestronglyMeasurable
  have hm : ∀ j, AEStronglyMeasurable (fun x => fj j x * ((1 - Ψ x) *
      ((max (-M) (min ((w j).value x) M) - M * (max (-(L + 1)) (min ((w j).value x) (L + 1)) -
          max (-L) (min ((w j).value x) L))) -
        max 0 (min 1 (L + 1 - |(w j).value x|)) * V.value x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    (hfjm j).mul (hΨm.mul ((hHl.continuous.comp_aestronglyMeasurable (hwm j)).sub
      ((hcl.continuous.comp_aestronglyMeasurable (hwm j)).mul
        (Lp.aestronglyMeasurable V.value))))
  have h := tendsto_integral_of_dominated_convergence (f := fun _ => 0)
    (F := fun j x => fj j x * ((1 - Ψ x) *
      ((max (-M) (min ((w j).value x) M) - M * (max (-(L + 1)) (min ((w j).value x) (L + 1)) -
          max (-L) (min ((w j).value x) L))) -
        max 0 (min 1 (L + 1 - |(w j).value x|)) * V.value x)))
    (fun x => 2 * M * |f x|) hm
    (hf.abs.const_mul _)
    (fun j => by
      filter_upwards [hVb] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := hfjle j x
      have h2 := hHb ((w j).value x)
      have h3 : |max 0 (min 1 (L + 1 - |(w j).value x|)) * V.value x| ≤ M := by
        rw [abs_mul]
        nlinarith [hcb' ((w j).value x), abs_nonneg (max 0 (min 1 (L + 1 - |(w j).value x|))),
          abs_nonneg (V.value x)]
      have h4 := abs_sub _ _ |>.trans (add_le_add h2 h3)
      have h5 := mul_le_mul (hΨb x) h4 (abs_nonneg _) zero_le_one
      calc |fj j x| * (|1 - Ψ x| * |_|) ≤ |f x| * (1 * (M + M)) :=
            mul_le_mul h1 h5 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
        _ = 2 * M * |f x| := by ring)
    (by
      filter_upwards [hfjlim, hu, hVv] with x h1 h2 h3
      have hc : Tendsto (fun _ : ℕ => 1 - Ψ x) atTop (𝓝 (1 - Ψ x)) := tendsto_const_nhds
      have hlim := h1.mul (hc.mul ((((hHl.continuous.tendsto _).comp h2)).sub
        (((hcl.continuous.tendsto _).comp h2).mul_const (V.value x))))
      have e : f x * ((1 - Ψ x) * ((max (-M) (min (u x) M) - M * (max (-(L + 1))
          (min (u x) (L + 1)) - max (-L) (min (u x) L))) -
          max 0 (min 1 (L + 1 - |u x|)) * V.value x)) = 0 := by
        rw [hHeq (u x), h3]
        simp only [trunc]
        ring
      rw [e] at hlim
      exact hlim)
  simpa using h

/-- Dominated convergence to `0` for `h_N(u) F` when `h_N → 0` pointwise, `|h_N| ≤ C`. -/
theorem DE1_tendsto_vanishC {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) {hN : ℕ → ℝ → ℝ}
    (hc : ∀ N, Continuous (hN N)) {C : ℝ} (hb : ∀ N t, |hN N t| ≤ C)
    (h0 : ∀ t, Tendsto (fun N => hN N t) atTop (𝓝 0)) {F : α → ℝ} (hF : Integrable F μ) :
    Tendsto (fun N => ∫ x, hN N (u x) * F x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (F := fun N x => hN N (u x) * F x)
    (f := fun _ => 0) (fun x => C * |F x|)
    (fun N => ((hc N).comp_aestronglyMeasurable hu).mul hF.aestronglyMeasurable)
    (hF.abs.const_mul C)
    (fun N => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb N _) (abs_nonneg _))
    (Eventually.of_forall fun x => by simpa using (h0 (u x)).mul_const (F x))
  simpa using h

/-- Dominated convergence for `fj_j h(v_j) φ`, `|fj_j| ≤ |f|`, `|h| ≤ C`, `|φ| ≤ 1`. -/
theorem DE1_tendsto_fj_mulC {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {fj : ℕ → α → ℝ}
    (hfjm : ∀ j, AEStronglyMeasurable (fj j) μ) (hfjle : ∀ j x, |fj j x| ≤ |f x|)
    (hfjlim : ∀ᵐ x ∂μ, Tendsto (fun j => fj j x) atTop (𝓝 (f x)))
    {v : ℕ → α → ℝ} {u : α → ℝ} (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hu : ∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    {h : ℝ → ℝ} (hh : Continuous h) {C : ℝ} (hC : ∀ t, |h t| ≤ C)
    {φ : α → ℝ} (hφ : AEStronglyMeasurable φ μ) (hφ1 : ∀ x, |φ x| ≤ 1) :
    Tendsto (fun j => ∫ x, fj j x * (h (v j x) * φ x) ∂μ) atTop
      (𝓝 (∫ x, f x * (h (u x) * φ x) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x => C * |f x|)
    (fun j => (hfjm j).mul ((hh.comp_aestronglyMeasurable (hv j)).mul hφ))
    (hf.abs.const_mul C)
    (fun j => Eventually.of_forall fun x => by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := hfjle j x
      have h2 := hC (v j x)
      have h3 := hφ1 x
      have hC0 : 0 ≤ C := (abs_nonneg _).trans h2
      calc |fj j x| * (|h (v j x)| * |φ x|) ≤ |f x| * (C * 1) :=
            mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) hC0)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
        _ = C * |f x| := by ring)
    (by
      filter_upwards [hfjlim, hu] with x h1 h2
      exact h1.mul (((hh.tendsto _).comp h2).mul_const _))

/-- The wide strip profiles `ζ_N` tend to `0` pointwise as `N → ∞`. -/
theorem DE1_wcut_tendsto (t : ℝ) :
    Tendsto (fun N : ℕ => max (min (t + (1 - (N : ℝ))) 3) 0 +
      min (max (t + ((N : ℝ) - 1)) (-3)) 0) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|t| + 1⌉₊] with N hN
  have h1 : |t| + 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have h2 := neg_abs_le t
  have h3 := le_abs_self t
  rw [max_eq_right (min_le_of_left_le (by linarith)),
    min_eq_right (le_max_of_le_left (by linarith))]
  norm_num

/-- Away from the carriers: for a fixed cutoff `Ψ`, the energy of the truncations on `{Ψ < 1}`
satisfies `limsup ∫ (1 - Ψ) a(x, Dw_j)·Dv_j ≤ ∫ (1 - Ψ) a(x, DV)·DV + 8M (⟨μp, 1 - Ψ⟩ +
⟨μm, 1 - Ψ⟩)` (the Boccardo–Murat bound `DE1_bm_le` and the strip bound `DE1_strip_le` at a level
`L` chosen large, then the limits of their terms). -/
theorem DE1_away_le {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    {fj : ℕ → (Fin n → ℝ) → ℝ}
    (hfjm : ∀ j, AEStronglyMeasurable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfjle : ∀ j x, |fj j x| ≤ |f x|)
    (hfjlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => fj j x) atTop (𝓝 (f x)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hEg0 : ∀ x, 0 ≤ Eg x)
    (hY : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot (a x z) z - dot (g x) z + Eg x)
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {ρP ρM : ℕ → (Fin n → ℝ) → NNReal} (hρPm : ∀ j, Measurable (ρP j))
    (hρMm : ∀ j, Measurable (ρM j))
    (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hP : Tendsto (fun j => DE1_densityMeasure (ρP j) (hiP j)) atTop (𝓝 μp))
    (hM : Tendsto (fun j => DE1_densityMeasure (ρM j) (hiM j)) atTop (𝓝 μm))
    {w : ℕ → SobolevSpace Ω p} (hw0 : ∀ j, w j ∈ zeroTraceSubspace Ω p)
    (hw : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj j x + (ρP j x : ℝ) - (ρM j x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    (hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G)
    {M : ℝ} (hM0 : 0 < M)
    (v : ℕ → SobolevSpace Ω p) (hv0 : ∀ j, v j ∈ zeroTraceSubspace Ω p)
    (hvv : ∀ j, (v j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => trunc M hM0 ((w j).value x)))
    (hvb : ∀ j, ‖(v j).grad‖ ^ p ≤ C * M)
    (V : SobolevSpace Ω p) (hV0 : V ∈ zeroTraceSubspace Ω p)
    (hVv : V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc M hM0 (u x)))
    (hVg : (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < M}.indicator G)
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (hΨs : tsupport Ψ ⊆ (Ω : Set (Fin n → ℝ))) (hΨ01 : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp ((v j).grad x)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x))) +
      8 * M * ((∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) +
        ∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) + δ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hfj : ∀ j, Integrable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    hf.abs.mono' (hfjm j) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hfjle j x)
  have hwm : ∀ j, AEStronglyMeasurable (fun x => (w j).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => Lp.aestronglyMeasurable _
  have hum : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hwm hu
  have hΨb : ∀ x, |1 - Ψ x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hΨ01 x).2], by linarith [(hΨ01 x).1]⟩
  have hΨm : AEStronglyMeasurable (fun x => 1 - Ψ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_const.sub hΨ.continuous).aestronglyMeasurable
  have hVb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |V.value x| ≤ M :=
    hVv.mono fun x hx => by
      rw [hx]
      exact (abs_trunc_le_both M hM0 _).2
  -- the choice of the level `L = N`
  obtain ⟨hIF, -, -⟩ := DE1_tendsto_flux_sub hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg
    (h := fun _ => (1 : ℝ)) continuous_const (Ch := 1) (fun _ => by norm_num) hΨ hΨc
  have hζc : ∀ N : ℕ, Continuous (fun t : ℝ => max (min (t + (1 - (N : ℝ))) 3) 0 +
      min (max (t + ((N : ℝ) - 1)) (-3)) 0) := fun N =>
    (((continuous_id.add continuous_const).min continuous_const).max continuous_const).add
      (((continuous_id.add continuous_const).max continuous_const).min continuous_const)
  have hζb : ∀ (N : ℕ) (t : ℝ), |max (min (t + (1 - (N : ℝ))) 3) 0 +
      min (max (t + ((N : ℝ) - 1)) (-3)) 0| ≤ 3 := fun N t => by
    have h1 : 0 ≤ max (min (t + (1 - (N : ℝ))) 3) 0 := le_max_right _ _
    have h2 : max (min (t + (1 - (N : ℝ))) 3) 0 ≤ 3 := max_le (min_le_right _ _) (by norm_num)
    have h3 : min (max (t + ((N : ℝ) - 1)) (-3)) 0 ≤ 0 := min_le_right _ _
    have h4 : -3 ≤ min (max (t + ((N : ℝ) - 1)) (-3)) 0 := le_min (le_max_right _ _) (by norm_num)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hs1 := DE1_tendsto_vanishC hum hζc hζb DE1_wcut_tendsto hIF
  have hfΨ : Integrable (fun x => f x * (1 - Ψ x)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hf hΨm (Eventually.of_forall hΨb)).congr
      (Eventually.of_forall fun x => by ring)
  have hs2 := DE1_tendsto_vanishC hum hζc hζb DE1_wcut_tendsto hfΨ
  obtain ⟨hmc, hmb, -, hmt⟩ := DE1_mtcut
  have ht7 := DE1_tendsto_vanishC hum (fun N => hmc N) (C := 1)
    (fun N t => abs_le.2 ⟨by linarith [(hmb N t).1], (hmb N t).2⟩) hmt hEg
  have hsmall := (((hs1.abs.const_mul (2 * M)).add (hs2.abs.const_mul (2 * M))).add
    (ht7.abs.const_mul (6 * M)))
  simp only [abs_zero, mul_zero, add_zero] at hsmall
  obtain ⟨N, hN, hNs⟩ := ((eventually_ge_atTop (⌈M⌉₊ + 1)).and
    (hsmall.eventually (gt_mem_nhds (a := δ / 2) (by positivity)))).exists
  have hNM : M ≤ (N : ℝ) := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈M⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hN1 : (1 : ℝ) ≤ N := by
    have h2 : ((⌈M⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith [Nat.cast_nonneg (α := ℝ) ⌈M⌉₊]
  -- the limits of the terms at the level `N`
  have hT12 := DE1_lim_T12 hn hΩ hp ha hk₀ hgrow hg hC hu hG hUg hM0 hNM v hv0 hvv hvb V hVv hVg
    hΨ.continuous hΨ01
  have hT3 := DE1_lim_T3 hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg hM0 hNM V hVv hΨ hΨc
  have hT4 := DE1_lim_T4 hf hfjm hfjle hfjlim hu hM0 hNM V hVv hΨ.continuous hΨ01
  have hS1 := (DE1_tendsto_flux_sub hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg (hζc N) (hζb N)
    hΨ hΨc).2.1
  have hS2 := DE1_tendsto_fj_mulC hf hfjm hfjle hfjlim hwm hu (hζc N) (hζb N) hΨm hΨb
  have hP5 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ) * (1 - Ψ x)) atTop
      (𝓝 (∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω)))) :=
    DE1_tendsto_narrow hρPm hiP hP (continuous_const.sub hΨ.continuous) hΨb
  have hM5 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) * (1 - Ψ x)) atTop
      (𝓝 (∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))) :=
    DE1_tendsto_narrow hρMm hiM hM (continuous_const.sub hΨ.continuous) hΨb
  have hT7 := DE1_tendsto_comp_mul hwm hu (hmc N) (C := 1)
    (fun t => abs_le.2 ⟨by linarith [(hmb N t).1], (hmb N t).2⟩) hEg
  have hR := ((((((hT12.add hT3).add hT4).add (hS1.const_mul (2 * M))).add
    (hS2.const_mul (2 * M))).add ((hP5.add hM5).const_mul (8 * M))).add (hT7.const_mul (6 * M)))
  have hlt : (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x))) + 0 + 0 +
      2 * M * (∫ x in (Ω : Set (Fin n → ℝ)), (max (min (u x + (1 - (N : ℝ))) 3) 0 +
        min (max (u x + ((N : ℝ) - 1)) (-3)) 0) *
        dot (a x (G x) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1))) +
      2 * M * (∫ x in (Ω : Set (Fin n → ℝ)), f x * ((max (min (u x + (1 - (N : ℝ))) 3) 0 +
        min (max (u x + ((N : ℝ) - 1)) (-3)) 0) * (1 - Ψ x))) +
      8 * M * ((∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) +
        ∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) +
      6 * M * (∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (|u x| - (N : ℝ) + 2)) * Eg x) <
      (∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        dot (a x (WithLp.ofLp (V.grad x))) (WithLp.ofLp (V.grad x))) +
      8 * M * ((∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω))) +
        ∫ x, (1 - Ψ (x : Fin n → ℝ)) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω))) + δ := by
    have e2 : ∫ x in (Ω : Set (Fin n → ℝ)), f x * ((max (min (u x + (1 - (N : ℝ))) 3) 0 +
        min (max (u x + ((N : ℝ) - 1)) (-3)) 0) * (1 - Ψ x)) =
        ∫ x in (Ω : Set (Fin n → ℝ)), (max (min (u x + (1 - (N : ℝ))) 3) 0 +
          min (max (u x + ((N : ℝ) - 1)) (-3)) 0) * (f x * (1 - Ψ x)) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e2]
    have hM2 : 0 ≤ 2 * M := by linarith
    have hM6 : 0 ≤ 6 * M := by linarith
    have a1 := mul_le_mul_of_nonneg_left (le_abs_self (∫ x in (Ω : Set (Fin n → ℝ)),
      (max (min (u x + (1 - (N : ℝ))) 3) 0 + min (max (u x + ((N : ℝ) - 1)) (-3)) 0) *
        dot (a x (G x) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)))) hM2
    have a2 := mul_le_mul_of_nonneg_left (le_abs_self (∫ x in (Ω : Set (Fin n → ℝ)),
      (max (min (u x + (1 - (N : ℝ))) 3) 0 + min (max (u x + ((N : ℝ) - 1)) (-3)) 0) *
        (f x * (1 - Ψ x)))) hM2
    have a3 := mul_le_mul_of_nonneg_left (le_abs_self (∫ x in (Ω : Set (Fin n → ℝ)),
      max 0 (min 1 (|u x| - (N : ℝ) + 2)) * Eg x)) hM6
    linarith
  filter_upwards [hR.eventually (gt_mem_nhds hlt)] with j hj
  have hT : ∀ (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) := fun k hk => by
    obtain ⟨z, hz0, hzv, hzg, -⟩ := hC j k hk
    exact ⟨z, hz0, hzv, hzg⟩
  have hbm := DE1_bm_le hΩ hp ha hk₀ hgrow hg hEg hEg0 hY (hfj j) (hiP j) (hiM j) (w j) (hw0 j)
    (hw j) hT hM0 hNM hN1 (v j) (hvv j) V hV0 hVb hΨ hΨc hΨs hΨ01
  have hst := DE1_strip_le hΩ hp ha hk₀ hgrow hg hEg hEg0 (hfj j) (hiP j) (hiM j) (w j) (hw0 j)
    (hw j) hΨ hΨc hΨs hΨ01 hN1
  have hρ : ∫ x in (Ω : Set (Fin n → ℝ)), ((ρP j x : ℝ) + (ρM j x : ℝ)) * (1 - Ψ x) =
      (∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ) * (1 - Ψ x)) +
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) * (1 - Ψ x) := by
    rw [← integral_add ((DE1_integrable_bdd_mul (hiP j) hΨm (Eventually.of_forall hΨb)).congr
      (Eventually.of_forall fun x => by ring)) ((DE1_integrable_bdd_mul (hiM j) hΨm
        (Eventually.of_forall hΨb)).congr (Eventually.of_forall fun x => by ring))]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hρ] at hbm hst
  have hM2 : 0 ≤ 2 * M := by linarith
  have hst' := mul_le_mul_of_nonneg_left hst hM2
  linarith

end PLaplace.DMOP

end
