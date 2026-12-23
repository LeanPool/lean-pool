/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SobolevDual.LpDuality
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Sobolev.OneSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.Order.Bounds.Basic

/-!
# Value and gradient densities of loads on `W^{1,p}`

For a bounded open `Ω ⊆ ℝⁿ`, `n ≥ 1`, and `1 < p < ∞`, every continuous linear functional `L`
on `W^{1,p}(Ω)` is `v ↦ ∫_Ω (f v + ⟪G, Dv⟫)` for some `f ∈ L^{p′}(Ω)` and
`G ∈ L^{p′}(Ω; ℝⁿ)`, `p′ = p / (p - 1)`, with `∫_Ω f = L(1)` and
`(‖f‖^{p′} + ‖G‖^{p′})^{1/p′} = ‖L‖` (`PLaplace.exists_value_gradient_density_norm_eq`).

Proof. `W^{1,p}(Ω)` is a submodule of the `p`-product `WithLp p (Lᵖ(Ω) × Lᵖ(Ω; ℝⁿ))` with the
induced norm, so Hahn–Banach extends `L` to a functional `Λ` on the product with the same norm.
Write `Λ (u, w) = φ u + ψ w`. On a `p`-product, `‖Λ‖ = (‖φ‖^{p′} + ‖ψ‖^{p′})^{1/p′}`
(`N3_opNorm_eq`): `≤` by the two-term Hölder inequality (`N3_add_mul_le`), `≥` by testing `Λ`
on `(‖φ‖^{p′-1} u, ‖ψ‖^{p′-1} w)` with `u`, `w` in the unit balls almost norming `φ`, `ψ`
`N3_exists_norm_le_one_le_apply`. `Lᵖ`–`Lᵖ′` duality on the finite measure
`volume.restrict Ω` represents `φ` by `f` and `ψ` by `G` with equal norms; the two integrals
combine into one because both integrands are integrable (`N3_integrable_inner`). Testing with
`oneSobolev`, whose value is `1` and gradient `0` a.e., gives `∫ f = L(1)`.
-/

public section

open MeasureTheory

namespace PLaplace

section N3Helpers

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
/-- The `p`-product norm of a pair. -/
theorem N3_norm_toLp {p : ℝ} (hp : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)] (u : A) (v : B) :
    ‖WithLp.toLp (ENNReal.ofReal p) (u, v)‖ = (‖u‖ ^ p + ‖v‖ ^ p) ^ (1 / p) := by
  rw [WithLp.prod_norm_eq_add (by rw [ENNReal.toReal_ofReal hp.le]; exact hp),
    ENNReal.toReal_ofReal hp.le, WithLp.toLp_fst, WithLp.toLp_snd]

/-- Hölder's inequality for two nonnegative terms. -/
theorem N3_add_mul_le {p q : ℝ} (hpq : p.HolderConjugate q) {a b s t : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    a * s + b * t ≤ (a ^ q + b ^ q) ^ (1 / q) * (s ^ p + t ^ p) ^ (1 / p) := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin 2)) hpq.symm
    (f := ![a, b]) (g := ![s, t])
    (fun i _ => by fin_cases i <;> simpa) (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h

/-- A real functional almost attains its norm on the closed unit ball. -/
theorem N3_exists_norm_le_one_le_apply (φ : StrongDual ℝ A) {r : ℝ} (hr : r < 1) :
    ∃ u : A, ‖u‖ ≤ 1 ∧ r * ‖φ‖ ≤ φ u := by
  rcases (norm_nonneg φ).eq_or_lt with h0 | hpos
  · exact ⟨0, by simp, by rw [← h0, mul_zero, map_zero]⟩
  · obtain ⟨x, hx, hφx⟩ := φ.exists_lt_apply_of_lt_opNorm (mul_lt_of_lt_one_left hpos hr)
    rw [Real.norm_eq_abs] at hφx
    rcases le_total 0 (φ x) with h | h
    · rw [abs_of_nonneg h] at hφx
      exact ⟨x, hx.le, hφx.le⟩
    · rw [abs_of_nonpos h] at hφx
      refine ⟨-x, by rw [norm_neg]; exact hx.le, ?_⟩
      rw [map_neg]
      exact hφx.le

/-- Upper bound for the norm of a functional on a `p`-product. -/
theorem N3_opNorm_le {p q : ℝ} (hpq : p.HolderConjugate q) [Fact (1 ≤ ENNReal.ofReal p)]
    (Λ : StrongDual ℝ (WithLp (ENNReal.ofReal p) (A × B))) (φ : StrongDual ℝ A)
    (ψ : StrongDual ℝ B) (hΛ : ∀ u v, Λ (WithLp.toLp (ENNReal.ofReal p) (u, v)) = φ u + ψ v) :
    ‖Λ‖ ≤ (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / q) := by
  refine Λ.opNorm_le_bound (by positivity) fun x => ?_
  have hx : x = WithLp.toLp (ENNReal.ofReal p) (x.fst, x.snd) := rfl
  rw [hx, hΛ, N3_norm_toLp hpq.pos]
  calc ‖φ x.fst + ψ x.snd‖ ≤ ‖φ‖ * ‖x.fst‖ + ‖ψ‖ * ‖x.snd‖ :=
        (norm_add_le _ _).trans (add_le_add (φ.le_opNorm _) (ψ.le_opNorm _))
    _ ≤ _ := N3_add_mul_le hpq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

/-- Lower bound for the norm of a functional on a `p`-product. -/
theorem N3_le_opNorm {p q : ℝ} (hpq : p.HolderConjugate q) [Fact (1 ≤ ENNReal.ofReal p)]
    (Λ : StrongDual ℝ (WithLp (ENNReal.ofReal p) (A × B))) (φ : StrongDual ℝ A)
    (ψ : StrongDual ℝ B) (hΛ : ∀ u v, Λ (WithLp.toLp (ENNReal.ofReal p) (u, v)) = φ u + ψ v) :
    (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / q) ≤ ‖Λ‖ := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have ha : 0 ≤ ‖φ‖ := norm_nonneg φ
  have hb : 0 ≤ ‖ψ‖ := norm_nonneg ψ
  have hS0 : 0 ≤ ‖φ‖ ^ q + ‖ψ‖ ^ q := by positivity
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS, Real.zero_rpow (by positivity)]
    exact norm_nonneg _
  -- `c ^ (q - 1) * c = c ^ q` and `(c ^ (q - 1)) ^ p = c ^ q` for `c ≥ 0`
  have hmul : ∀ c : ℝ, 0 ≤ c → c ^ (q - 1) * c = c ^ q := fun c hc => by
    conv_rhs => rw [show q = (q - 1) + 1 by ring,
      Real.rpow_add' hc (by rw [sub_add_cancel]; exact hq0.ne'), Real.rpow_one]
  have hpow : ∀ c : ℝ, 0 ≤ c → (c ^ (q - 1)) ^ p = c ^ q := fun c hc => by
    rw [← Real.rpow_mul hc, hpq.symm.sub_one_mul_conj]
  have key : ∀ r < 1, r * (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / q) ≤ ‖Λ‖ := by
    intro r hr
    obtain ⟨u, hu, hφu⟩ := N3_exists_norm_le_one_le_apply φ hr
    obtain ⟨v, hv, hψv⟩ := N3_exists_norm_le_one_le_apply ψ hr
    have hα : 0 ≤ ‖φ‖ ^ (q - 1) := Real.rpow_nonneg ha _
    have hβ : 0 ≤ ‖ψ‖ ^ (q - 1) := Real.rpow_nonneg hb _
    set x := WithLp.toLp (ENNReal.ofReal p) ((‖φ‖ ^ (q - 1)) • u, (‖ψ‖ ^ (q - 1)) • v)
    have h1 : r * (‖φ‖ ^ q + ‖ψ‖ ^ q) ≤ Λ x := by
      rw [hΛ, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hmul _ ha, ← hmul _ hb]
      calc r * (‖φ‖ ^ (q - 1) * ‖φ‖ + ‖ψ‖ ^ (q - 1) * ‖ψ‖)
          = ‖φ‖ ^ (q - 1) * (r * ‖φ‖) + ‖ψ‖ ^ (q - 1) * (r * ‖ψ‖) := by ring
        _ ≤ ‖φ‖ ^ (q - 1) * φ u + ‖ψ‖ ^ (q - 1) * ψ v := by gcongr
    have h2 : ‖x‖ ≤ (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / p) := by
      rw [N3_norm_toLp hp0, ← hpow _ ha, ← hpow _ hb]
      have hu' : ‖(‖φ‖ ^ (q - 1)) • u‖ ≤ ‖φ‖ ^ (q - 1) := by
        rw [norm_smul, Real.norm_of_nonneg hα]
        exact mul_le_of_le_one_right hα hu
      have hv' : ‖(‖ψ‖ ^ (q - 1)) • v‖ ≤ ‖ψ‖ ^ (q - 1) := by
        rw [norm_smul, Real.norm_of_nonneg hβ]
        exact mul_le_of_le_one_right hβ hv
      gcongr
    have h3 : Λ x ≤ ‖Λ‖ * ‖x‖ := (le_abs_self _).trans (Λ.le_opNorm x)
    have hsplit : ‖φ‖ ^ q + ‖ψ‖ ^ q =
        (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / q) * (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / p) := by
      rw [← Real.rpow_add hS, one_div, one_div,
        show q⁻¹ + p⁻¹ = 1 by rw [add_comm]; exact hpq.inv_add_inv_eq_one, Real.rpow_one]
    have h4 : r * (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / q) * (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / p) ≤
        ‖Λ‖ * (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / p) := by
      rw [mul_assoc, ← hsplit]
      calc r * (‖φ‖ ^ q + ‖ψ‖ ^ q) ≤ ‖Λ‖ * ‖x‖ := h1.trans h3
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_right h4 (Real.rpow_pos_of_pos hS _)
  by_contra hlt
  rw [not_le] at hlt
  set c := (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / q)
  have hc : 0 < c := Real.rpow_pos_of_pos hS _
  have hΛ0 : 0 ≤ ‖Λ‖ := norm_nonneg Λ
  have hr : (‖Λ‖ / c + 1) / 2 < 1 := by
    rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]
    have : ‖Λ‖ / c < 1 := (div_lt_one hc).2 hlt
    linarith
  have h := key _ hr
  have hcalc : (‖Λ‖ / c + 1) / 2 * c = (‖Λ‖ + c) / 2 := by
    field_simp
  rw [hcalc] at h
  linarith

/-- The norm of a functional on a `p`-product is the `p′`-combination of the norms of its two
components. -/
theorem N3_opNorm_eq {p q : ℝ} (hpq : p.HolderConjugate q) [Fact (1 ≤ ENNReal.ofReal p)]
    (Λ : StrongDual ℝ (WithLp (ENNReal.ofReal p) (A × B))) (φ : StrongDual ℝ A)
    (ψ : StrongDual ℝ B) (hΛ : ∀ u v, Λ (WithLp.toLp (ENNReal.ofReal p) (u, v)) = φ u + ψ v) :
    ‖Λ‖ = (‖φ‖ ^ q + ‖ψ‖ ^ q) ^ (1 / q) :=
  le_antisymm (N3_opNorm_le hpq Λ φ ψ hΛ) (N3_le_opNorm hpq Λ φ ψ hΛ)

/-- Hölder: the pointwise pairing of an `Lᵠ` and an `Lᵖ` function is integrable. -/
theorem N3_integrable_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ENNReal}
    [ENNReal.HolderConjugate q p] (G : Lp E q μ) (w : Lp E p μ) :
    Integrable (fun x => inner ℝ (G x) (w x)) μ :=
  Integrable.mono' ((Lp.memLp G).norm.integrable_mul (Lp.memLp w).norm)
    (AEStronglyMeasurable.inner (Lp.aestronglyMeasurable G) (Lp.aestronglyMeasurable w))
    (ae_of_all _ fun x => norm_inner_le_norm (G x) (w x))

end N3Helpers

/-- Every continuous linear functional `L` on `W^{1,p}(Ω)`, `Ω` bounded open, `n ≥ 1`,
`1 < p < ∞`, is `v ↦ ∫_Ω (f v + G · Dv)` for some `f ∈ L^{p'}(Ω)` and `G ∈ L^{p'}(Ω; ℝⁿ)` with
`∫_Ω f = L(1)` and `(‖f‖^{p'} + ‖G‖^{p'})^{1/p'} = ‖L‖`, the operator norm for the `p`-product
norm of `W^{1,p}(Ω)`. -/
theorem exists_value_gradient_density_norm_eq {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (L : StrongDual ℝ (SobolevSpace Ω p)) :
    ∃ (f : Lp ℝ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
      (G : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ)))),
      (∀ v : SobolevSpace Ω p,
        L v = ∫ x, (f x * v.value x + inner ℝ (G x) (v.grad x))
          ∂volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∫ x, f x ∂volume.restrict (Ω : Set (Fin n → ℝ))) = L (oneSobolev Ω hΩb p) ∧
      (‖f‖ ^ (p / (p - 1)) + ‖G‖ ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) = ‖L‖ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    hpq.symm.ennrealOfReal
  obtain ⟨Λ, hΛL, hΛn⟩ := exists_extension_norm_eq (sobolevSubmodule Ω p) L
  let e := WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ
    (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))))
  let φ := (Λ.comp e.symm.toContinuousLinearMap).comp (ContinuousLinearMap.inl ℝ _ _)
  let ψ := (Λ.comp e.symm.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ _ _)
  have hΛ : ∀ u v, Λ (WithLp.toLp (ENNReal.ofReal p) (u, v)) = φ u + ψ v := by
    intro u v
    simp only [φ, ψ, e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply, ← map_add, ← WithLp.toLp_add,
      Prod.mk_add_mk, add_zero, zero_add]
  obtain ⟨f, hf, hfn⟩ := exists_lp_inner_density_norm_eq hp φ
  obtain ⟨G, hG, hGn⟩ := exists_lp_inner_density_norm_eq hp ψ
  have hrep : ∀ v : SobolevSpace Ω p,
      L v = ∫ x, (f x * v.value x + inner ℝ (G x) (v.grad x))
        ∂volume.restrict (Ω : Set (Fin n → ℝ)) := by
    intro v
    have hv : L v = φ v.value + ψ v.grad := by
      rw [← hΛL, ← hΛ]
      rfl
    rw [hv, hf, hG, ← integral_add (N3_integrable_inner f v.value)
      (N3_integrable_inner G v.grad)]
    simp only [Real.inner_apply]
  refine ⟨f, G, hrep, ?_, ?_⟩
  · rw [hrep]
    have h1 : ⇑(oneSobolev Ω hΩb p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun _ => (1 : ℝ) := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
    have h2 : ⇑(oneSobolev Ω hΩb p).grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] 0 :=
      Lp.coeFn_zero _ _ _
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, Pi.zero_apply, inner_zero_right, mul_one, add_zero]
  · rw [hfn, hGn, hΛn.symm, N3_opNorm_eq hpq Λ φ ψ hΛ]

end PLaplace

end
