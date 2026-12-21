/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingBridgeModulusFromAcceptance
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.NormalizedSuffix

/-! # CH random window bridge modulus -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PathLaws.BrownianBridgeGibbs

/-- Corwin–Hammond Proposition 3.6, equations (12)–(15): after affine
reindexing, the uniform conditioned-bridge estimate applies simultaneously to
all windows. The physical estimate is
`uniform_conditioned_bridge_modulus_windows_product`. -/
theorem normalized_conditioned_bridge_modulus_windows_product
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (n : ℕ) (T M ρ η ε : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (ℓ r : ℝ) (h : ℓ < r),
      ℓ ∈ Icc (-T - 2) (-T) → r ∈ Icc T (T + 2) →
      ∀ (x y : Fin n → ℝ), (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      ∀ E : Set (Fin n → C(Icc ℓ r, ℝ)), MeasurableSet E →
      ENNReal.ofReal η ≤ (Measure.pi (fun i : Fin n =>
        (brownianBridgeLaw h (x i) (y i) W : Measure C(Icc ℓ r, ℝ)))) E →
      (Measure.map (fun p i => bridgeTimeChange h (p i))
        (((Measure.pi (fun i : Fin n =>
          (brownianBridgeLaw h (x i) (y i) W : Measure C(Icc ℓ r, ℝ)))) E)⁻¹ •
          (Measure.pi (fun i : Fin n =>
          (brownianBridgeLaw h (x i) (y i) W : Measure C(Icc ℓ r, ℝ)))).restrict E))
        {p | ∃ i : Fin n, ∃ u v : Icc (0 : ℝ) 1,
          dist u v ≤ δ₀ ∧ ρ < dist (p i u) (p i v)} < ENNReal.ofReal ε := by
  -- Choose the physical scale uniformly before choosing a window.
  obtain ⟨δ, hδ, hb⟩ := uniform_conditioned_bridge_modulus_windows_product
    W hW n T M ρ η ε hT hM hρ hη hε
  refine ⟨δ / (2 * T + 4), div_pos hδ (by linarith), ?_⟩
  intro ℓ r h hℓ hr x y hx hy E hE hm
  let B : Set (Fin n → C(Icc (0 : ℝ) 1, ℝ)) := {p | ∃ i : Fin n,
    ∃ u v : Icc (0 : ℝ) 1, dist u v ≤ δ / (2 * T + 4) ∧ ρ < dist (p i u) (p i v)}
  -- Strict value tests make the failure event open.
  have hB : MeasurableSet B := by
    have heq : B = ⋃ i : Fin n, ⋃ u : Icc (0 : ℝ) 1, ⋃ v : Icc (0 : ℝ) 1,
        ⋃ (_ : dist u v ≤ δ / (2 * T + 4)), {p : Fin n → C(Icc (0 : ℝ) 1, ℝ) |
          ρ < dist (p i u) (p i v)} := by
      ext p
      simp only [B, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [heq]
    exact (isOpen_iUnion fun i => isOpen_iUnion fun u => isOpen_iUnion fun v =>
      isOpen_iUnion fun _ => isOpen_lt continuous_const
        (((continuous_eval_const u).comp (continuous_apply i)).dist
          ((continuous_eval_const v).comp (continuous_apply i)))).measurableSet
  have hmap : Measurable (fun (p : Fin n → C(Icc ℓ r, ℝ)) i => bridgeTimeChange h (p i)) :=
    Measurable.of_eval (fun i => (continuous_bridgeTimeChange h).measurable.comp
      (measurable_pi_apply i))
  change (Measure.map _ _) B < _
  rw [Measure.map_apply hmap hB]
  apply lt_of_le_of_lt (measure_mono ?_) (hb ℓ r h hℓ hr x y hx hy E hE hm)
  intro p hp
  obtain ⟨i, u, v, huv, hv⟩ := hp
  refine ⟨i, bridgeUnitTime h u, bridgeUnitTime h v, ?_, hv⟩
  -- The affine clock magnifies distances by at most the maximal duration.
  have hd : r - ℓ ≤ 2 * T + 4 := by rcases hℓ with ⟨hℓ, _⟩; rcases hr with ⟨_, hr⟩; linarith
  have hu : 0 ≤ dist u v := dist_nonneg
  have hscale : (r - ℓ) * dist u v ≤ δ := by
    calc
      _ ≤ (2 * T + 4) * (δ / (2 * T + 4)) :=
        mul_le_mul hd huv hu (by linarith)
      _ = δ := by field_simp
  convert hscale using 1
  simp only [Subtype.dist_eq, Real.dist_eq, bridgeUnitTime, ContinuousMap.coe_mk]
  rw [show ℓ + (r - ℓ) * (u : ℝ) - (ℓ + (r - ℓ) * (v : ℝ)) =
    (r - ℓ) * ((u : ℝ) - (v : ℝ)) by ring, abs_mul, abs_of_pos (sub_pos.mpr h)]

/-- Corwin–Hammond Proposition 3.6, equations (12)–(15): the normalized
conditioned bridge estimate survives mixing, with the exceptional exterior mass
added. The fiber estimate is `normalized_conditioned_bridge_modulus_windows_product`;
the almost-sure probability hypothesis matches the certificate in
`rescaledMelon_stopping_gibbs_joint_law`. -/
theorem integrated_normalized_conditioned_bridge_modulus_windows_product
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (n : ℕ) (T M ρ η ε : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (κ : Kernel S (Fin n → C(Icc (0 : ℝ) 1, ℝ))) [IsFiniteKernel κ]
      (G : Set S), MeasurableSet G →
      (∀ᵐ s ∂ν, IsProbabilityMeasure (κ s)) →
      ∀ (ℓ r : S → ℝ) (h : ∀ s, ℓ s < r s)
        (x y : S → Fin n → ℝ)
        (E : ∀ s, Set (Fin n → C(Icc (ℓ s) (r s), ℝ)))
        (q : ℝ≥0∞), ν Gᶜ ≤ q →
      (∀ s ∈ G, ℓ s ∈ Icc (-T - 2) (-T) ∧ r s ∈ Icc T (T + 2) ∧
        (∀ i, |x s i| ≤ M) ∧ (∀ i, |y s i| ≤ M) ∧ MeasurableSet (E s) ∧
        ENNReal.ofReal η ≤ (Measure.pi (fun i : Fin n =>
          (brownianBridgeLaw (h s) (x s i) (y s i) W : Measure C(Icc (ℓ s) (r s), ℝ)))) (E s) ∧
        κ s = Measure.map (fun p i => bridgeTimeChange (h s) (p i))
          (((Measure.pi (fun i : Fin n =>
            (brownianBridgeLaw (h s) (x s i) (y s i) W : Measure C(Icc (ℓ s) (r s), ℝ)))) (E s))⁻¹ •
            (Measure.pi (fun i : Fin n =>
            (brownianBridgeLaw (h s) (x s i) (y s i) W : Measure C(Icc (ℓ s) (r s), ℝ)))).restrict
              (E s))) →
      (ν ⊗ₘ κ) (univ ×ˢ {p | ∃ i : Fin n, ∃ u v : Icc (0 : ℝ) 1,
        dist u v ≤ δ₀ ∧ ρ < dist (p i u) (p i v)}) ≤ ENNReal.ofReal ε + q := by
  obtain ⟨δ, hδ, hb⟩ := normalized_conditioned_bridge_modulus_windows_product
    W hW n T M ρ η ε hT hM hρ hη hε
  refine ⟨δ, hδ, ?_⟩
  intro S _ ν _ κ _ G hG hprob ℓ r h x y E q hq hgood
  let B : Set (Fin n → C(Icc (0 : ℝ) 1, ℝ)) := {p | ∃ i : Fin n,
    ∃ u v : Icc (0 : ℝ) 1, dist u v ≤ δ ∧ ρ < dist (p i u) (p i v)}
  -- Strict value tests make the failure event open.
  have hB : MeasurableSet B := by
    have heq : B = ⋃ i : Fin n, ⋃ u : Icc (0 : ℝ) 1, ⋃ v : Icc (0 : ℝ) 1,
        ⋃ (_ : dist u v ≤ δ), {p : Fin n → C(Icc (0 : ℝ) 1, ℝ) |
          ρ < dist (p i u) (p i v)} := by
      ext p
      simp only [B, mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [heq]
    exact (isOpen_iUnion fun i => isOpen_iUnion fun u => isOpen_iUnion fun v =>
      isOpen_iUnion fun _ => isOpen_lt continuous_const
        (((continuous_eval_const u).comp (continuous_apply i)).dist
          ((continuous_eval_const v).comp (continuous_apply i)))).measurableSet
  -- Apply the common physical scale on every good fiber.
  have hfiber (s : S) (hs : s ∈ G) : κ s B ≤ ENNReal.ofReal ε := by
    obtain ⟨hℓ, hr, hx, hy, hE, hm, hk⟩ := hgood s hs
    rw [hk]
    exact le_of_lt (hb (ℓ s) (r s) (h s) hℓ hr (x s) (y s) hx hy (E s) hE hm)
  -- Integrate on the good event and its complement.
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
  have hbadint : (∫⁻ s in Gᶜ, κ s B ∂ν) ≤ q := by
    calc
      _ ≤ ∫⁻ _ in Gᶜ, (1 : ℝ≥0∞) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae hprob] with s hs
        let _ : IsProbabilityMeasure (κ s) := hs
        simpa using (measure_mono (subset_univ B) : κ s B ≤ κ s univ)
      _ = ν Gᶜ := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
      _ ≤ q := hq
  rw [← lintegral_add_compl (fun s => κ s B) hG]
  exact add_le_add hgoodint hbadint

end PathLaws.BrownianBridgeGibbs
