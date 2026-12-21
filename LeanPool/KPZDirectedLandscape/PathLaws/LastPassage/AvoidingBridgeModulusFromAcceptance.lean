/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.UniformFreeBridgeModulus
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Avoiding bridge modulus from acceptance -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PathLaws.BrownianBridgeGibbs

/-- Corwin–Hammond, Proposition 3.6, equations (12)–(15): conditioning a
finite free bridge product on any event of uniformly positive mass preserves
the uniform modulus estimate, using `uniform_free_bridge_modulus_windows_product`. -/
theorem uniform_conditioned_bridge_modulus_windows_product
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (n : ℕ) (T M ρ η ε : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (ℓ r : ℝ) (h : ℓ < r),
      ℓ ∈ Icc (-T - 2) (-T) → r ∈ Icc T (T + 2) →
      ∀ (x y : Fin n → ℝ), (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      ∀ E : Set (Fin n → C(Icc ℓ r, ℝ)), MeasurableSet E →
      ENNReal.ofReal η ≤ (Measure.pi (fun i : Fin n =>
        (brownianBridgeLaw h (x i) (y i) W : Measure C(Icc ℓ r, ℝ)))) E →
      (((Measure.pi (fun i : Fin n =>
        (brownianBridgeLaw h (x i) (y i) W : Measure C(Icc ℓ r, ℝ)))) E)⁻¹ •
        (Measure.pi (fun i : Fin n =>
        (brownianBridgeLaw h (x i) (y i) W : Measure C(Icc ℓ r, ℝ)))).restrict E)
        {p | ∃ i : Fin n, ∃ u v : Icc ℓ r,
          dist u v ≤ δ ∧ ρ < dist (p i u) (p i v)} < ENNReal.ofReal ε := by
  -- Choose the free error budget before the interval, endpoints and event.
  obtain ⟨δ, hδ, hfree⟩ := uniform_free_bridge_modulus_windows_product W hW n T M ρ
    (η * ε) hT hM hρ (mul_pos hη hε)
  refine ⟨δ, hδ, ?_⟩
  intro ℓ r h hℓ hr x y hx hy E _hE hmass
  let μ := Measure.pi (fun i : Fin n =>
    (brownianBridgeLaw h (x i) (y i) W : Measure C(Icc ℓ r, ℝ)))
  let B : Set (Fin n → C(Icc ℓ r, ℝ)) := {p | ∃ i : Fin n, ∃ u v : Icc ℓ r,
    dist u v ≤ δ ∧ ρ < dist (p i u) (p i v)}
  have hb : μ B < ENNReal.ofReal η * ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_mul hη.le]
    exact hfree ℓ r h hℓ hr x y hx hy
  -- Restriction cannot increase mass, and the acceptance lower bound controls its inverse.
  change ((μ E)⁻¹ • μ.restrict E) B < ENNReal.ofReal ε
  rw [smul_apply, smul_eq_mul]
  calc
    (μ E)⁻¹ * μ.restrict E B ≤ (ENNReal.ofReal η)⁻¹ * μ B :=
      mul_le_mul' (ENNReal.inv_le_inv.mpr hmass) (Measure.restrict_apply_le E B)
    _ < (ENNReal.ofReal η)⁻¹ * (ENNReal.ofReal η * ENNReal.ofReal ε) := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr
        ENNReal.ofReal_ne_top)
        (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hη))) hb
    _ = ENNReal.ofReal ε := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hη))
        ENNReal.ofReal_ne_top, one_mul]


/-- Corwin–Hammond, Proposition 3.6, equations (12)–(15): integrating the
conditioned modulus over an exterior law adds at most the mass of the exceptional
exterior event. Proposition 3.5 supplies the endpoint and acceptance bounds.
The conditional-law identity is a separate input, integrated by
`Measure.compProd_apply_prod`. -/
theorem integrated_conditioned_bridge_modulus_windows_product
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (n : ℕ) (T M ρ η ε : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (ℓ r : ℝ) (h : ℓ < r),
      ℓ ∈ Icc (-T - 2) (-T) → r ∈ Icc T (T + 2) →
      ∀ {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
        (κ : Kernel S (Fin n → C(Icc ℓ r, ℝ))) [IsMarkovKernel κ]
        (G : Set S), MeasurableSet G →
      ∀ (x y : S → Fin n → ℝ) (E : S → Set (Fin n → C(Icc ℓ r, ℝ)))
        (q : ℝ≥0∞), ν Gᶜ ≤ q →
      (∀ s ∈ G, (∀ i, |x s i| ≤ M) ∧ (∀ i, |y s i| ≤ M) ∧
        MeasurableSet (E s) ∧
        ENNReal.ofReal η ≤ (Measure.pi (fun i : Fin n =>
          (brownianBridgeLaw h (x s i) (y s i) W : Measure C(Icc ℓ r, ℝ)))) (E s) ∧
        κ s = ((Measure.pi (fun i : Fin n =>
          (brownianBridgeLaw h (x s i) (y s i) W : Measure C(Icc ℓ r, ℝ)))) (E s))⁻¹ •
          (Measure.pi (fun i : Fin n =>
          (brownianBridgeLaw h (x s i) (y s i) W : Measure C(Icc ℓ r, ℝ)))).restrict (E s)) →
      (ν ⊗ₘ κ) (univ ×ˢ {p | ∃ i : Fin n, ∃ u v : Icc ℓ r,
        dist u v ≤ δ ∧ ρ < dist (p i u) (p i v)}) ≤ ENNReal.ofReal ε + q := by
  -- The same scale works for every good conditional fiber.
  obtain ⟨δ, hδ, hbound⟩ := uniform_conditioned_bridge_modulus_windows_product
    W hW n T M ρ η ε hT hM hρ hη hε
  refine ⟨δ, hδ, ?_⟩
  intro ℓ r h hℓ hr S _ ν _ κ _ G hG x y E q hq hgood
  let B : Set (Fin n → C(Icc ℓ r, ℝ)) := {p | ∃ i : Fin n, ∃ u v : Icc ℓ r,
    dist u v ≤ δ ∧ ρ < dist (p i u) (p i v)}
  have hB : MeasurableSet B := by
    have heq : B = ⋃ i : Fin n, ⋃ u : Icc ℓ r, ⋃ v : Icc ℓ r,
        ⋃ (_ : dist u v ≤ δ), {p : Fin n → C(Icc ℓ r, ℝ) |
          ρ < dist (p i u) (p i v)} := by
      ext p
      simp only [B, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [heq]
    exact (isOpen_iUnion fun i => isOpen_iUnion fun u => isOpen_iUnion fun v =>
      isOpen_iUnion fun _ => isOpen_lt continuous_const
        (((continuous_eval_const u).comp (continuous_apply i)).dist
          ((continuous_eval_const v).comp (continuous_apply i)))).measurableSet
  -- The conditional-law identity supplies the normalized restriction on good fibers.
  have hfiber (s : S) (hs : s ∈ G) : κ s B ≤ ENNReal.ofReal ε := by
    obtain ⟨hx, hy, hE, hm, hk⟩ := hgood s hs
    rw [hk]
    exact le_of_lt (hbound ℓ r h hℓ hr (x s) (y s) hx hy (E s) hE hm)
  -- Split the joint mass into good and exceptional exterior fibers.
  change (ν ⊗ₘ κ) (univ ×ˢ B) ≤ _
  rw [Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ]
  have hgoodint : (∫⁻ s in G, κ s B ∂ν) ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ ∫⁻ _ in G, ENNReal.ofReal ε ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hG] with s hs
        exact hfiber s hs
      _ = ENNReal.ofReal ε * ν G := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal ε := by
        calc
          _ ≤ ENNReal.ofReal ε * 1 := mul_le_mul' le_rfl (by simpa using (measure_mono (subset_univ
            G) : ν G ≤ ν univ))
          _ = _ := mul_one _
  -- A Markov kernel contributes at most one on each exceptional fiber.
  have hbadint : (∫⁻ s in Gᶜ, κ s B ∂ν) ≤ q := by
    calc
      _ ≤ ∫⁻ _ in Gᶜ, (1 : ℝ≥0∞) ∂ν :=
        lintegral_mono fun s => by simpa using (measure_mono (subset_univ B) : κ s B ≤ κ s univ)
      _ = ν Gᶜ := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
      _ ≤ q := hq
  rw [← lintegral_add_compl (fun s => κ s B) hG]
  exact add_le_add hgoodint hbadint

end PathLaws.BrownianBridgeGibbs
