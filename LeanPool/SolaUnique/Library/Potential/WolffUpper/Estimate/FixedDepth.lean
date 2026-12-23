/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.LevelIncrement
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.AnnularReplacement
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.QuantilesAndAnnuli
public import LeanPool.SolaUnique.Library.Potential.Wolff.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs

/-!
# The fixed-depth Wolff bound

The dyadic iteration bounds the infimum of a continuous approximant by
the finite potential sum. Limit and shell estimates prepare the passage
to the Wolff potential.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- The dyadic term `(m(Bc(x, r)) / r^{n-p})^{1/(p-1)}` of a measure `m` on `ℝⁿ`, with the closed
Euclidean ball `Bc(x, r) = {y | len (y - x) ≤ r}`. -/
@[expose] noncomputable def WU2_term {n : ℕ} (p : ℝ) (m : Measure (Fin n → ℝ)) (x : Fin n → ℝ)
    (r : ℝ) : ENNReal :=
  (m {y | len (y - x) ≤ r} / ENNReal.ofReal r ^ ((n : ℝ) - p)) ^ (1 / (p - 1))

section DyadicIteration

open _root_.PLaplace.Positive

/-- One level increment of the replacement `v`: `WU2_level_step` with the mass bound
`WU2_mass` and the shifted essential infimum. -/
theorem WU2_chain_step {n : ℕ} {p ν Λ C₁ δ : ℝ} (hp1 : 1 < p) (hΛ : 0 < Λ)
    (hLS : ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (ρ : ℝ), 0 < ρ →
      Positive.StructureOn (euclidBall x (4 * ρ)) p ν Λ b →
      ∀ (A : TopologicalSpace.Opens (Fin n → ℝ)),
        (A : Set (Fin n → ℝ)) ⊆ (euclidBall x (4 * ρ) : Set (Fin n → ℝ)) →
        (∀ y, ρ < len (y - x) → len (y - x) < 3 * ρ / 2 → y ∈ (A : Set (Fin n → ℝ))) →
      ∀ (v : (Fin n → ℝ) → ℝ) (Gv : (Fin n → ℝ) → (Fin n → ℝ)), Measurable v →
        Positive.IsSupersolution (euclidBall x (4 * ρ)) p b v Gv →
        Positive.IsSubsolution A p b v Gv →
      ∀ μ₀ : ℝ, 0 ≤ μ₀ →
        (∀ (ψ : (Fin n → ℝ) → ℝ) (Ψ : (Fin n → ℝ) → (Fin n → ℝ)), (∀ y, 0 ≤ ψ y) →
          (∀ y, ψ y ≤ 1) → (∀ y, 4 * ρ / 3 < len (y - x) → ψ y = 0) →
          (∀ y, 4 * ρ / 3 < len (y - x) → Ψ y = 0) → LocallyIntegrable ψ volume →
          MemLp Ψ (ENNReal.ofReal p) volume → HasWeakGradient (euclidBall x (4 * ρ)) ψ Ψ →
          ∫ y in (euclidBall x (4 * ρ) : Set (Fin n → ℝ)), dot (b y (Gv y)) (Ψ y) ≤ μ₀) →
      ∀ a a' M m : ℝ,
        volume.real ({y | a < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) ≤
          δ * volume.real (euclidBall x (2 * ρ) : Set (Fin n → ℝ)) →
        δ * volume.real (euclidBall x ρ : Set (Fin n → ℝ)) ≤
          volume.real ({y | a' ≤ v y} ∩ (euclidBall x ρ : Set (Fin n → ℝ))) →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (4 * ρ) : Set (Fin n → ℝ))), M ≤ v y) →
        essInf (fun y => ((v y - M : ℝ) : EReal))
          (volume.restrict (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) = (m : EReal) →
        a' - a ≤ C₁ * (μ₀ / ρ ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) + m / 2)
    {D : TopologicalSpace.Opens (Fin n → ℝ)} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn D p ν Λ b) {h : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hjh : MemSobolevLoc D p hp1.le h H) {m : Measure D}
    (hR : IsRieszMeasure D b (fun y => (h y : EReal)) m) {x : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h4D : (euclidBall x (4 * ρ) : Set (Fin n → ℝ)) ⊆ D) {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hann : ∀ y, ρ < len (y - x) → len (y - x) < 3 * ρ / 2 → y ∈ (U : Set (Fin n → ℝ)))
    (hcol : ∀ y, 13 * ρ / 8 ≤ len (y - x) → len (y - x) ≤ 15 * ρ / 8 →
      y ∉ (U : Set (Fin n → ℝ)))
    {v : (Fin n → ℝ) → ℝ} {Gv : (Fin n → ℝ) → (Fin n → ℝ)} (hvm : Measurable v)
    (hvs : IsSupersolution D p b v Gv) (hvU : IsSubsolution U p b v Gv)
    (hout : ∀ᵐ y ∂(volume.restrict (D : Set (Fin n → ℝ))), y ∉ U → Gv y = H y)
    {a a' M e : ℝ}
    (ha : volume.real ({y | a < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) ≤
      δ * volume.real (euclidBall x (2 * ρ) : Set (Fin n → ℝ)))
    (ha' : δ * volume.real (euclidBall x ρ : Set (Fin n → ℝ)) ≤
      volume.real ({y | a' ≤ v y} ∩ (euclidBall x ρ : Set (Fin n → ℝ))))
    (hM : ∀ᵐ y ∂(volume.restrict (euclidBall x (4 * ρ) : Set (Fin n → ℝ))), M ≤ v y)
    (he : essInf (fun y => (v y : EReal))
      (volume.restrict (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) = (e : EReal)) :
    a' - a ≤ C₁ * ((((m.map Subtype.val) {y | len (y - x) ≤ 2 * ρ}).toReal) /
      ρ ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) + (e - M) / 2 := by
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hb4 := PLaplace.structureOn_mono hb h4D
  have hvs4 := PLaplace.isSupersolution_mono hvs h4D
  have hcol' : ∀ᵐ y ∂(volume.restrict (euclidBall x (4 * ρ) : Set (Fin n → ℝ))),
      13 * ρ / 8 ≤ len (y - x) → len (y - x) ≤ 15 * ρ / 8 → Gv y = H y := by
    refine ae_restrict_of_ae_restrict_of_subset h4D ?_
    filter_upwards [hout] with y hy h1 h2
    exact hy (hcol y h1 h2)
  refine hLS b x ρ hρ hb4 (U ⊓ euclidBall x (4 * ρ)) (fun y hy => hy.2)
    (fun y h1 h2 => ⟨hann y h1 h2, show len (y - x) < 4 * ρ by linarith⟩) v Gv hvm hvs4
    (WU2_isSubsolution_mono hvU (fun y hy => hy.1)) _ ENNReal.toReal_nonneg
    (WU2_mass hp1 hΛ.le hb hjh hR hρ h4D hvs4 hcol') a a' M (e - M) ha ha' hM ?_
  rw [WU2_essInf_sub, he]
  rfl

/-- The base of the chain: a `δ`-quantile of `v ≤ h` on `B(x, R/2)` is controlled by the weak
Harnack bound of `h` on `B(x, R)`. -/
theorem WU2_base {n : ℕ} {x : Fin n → ℝ} {R δ CH mh a : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hCH : 0 ≤ CH) (hmh : 0 ≤ mh) {h v : (Fin n → ℝ) → ℝ}
    (hint : IntegrableOn (fun y => max (h y) 0 ^ (1 : ℝ)) (euclidBall x R : Set (Fin n → ℝ)))
    (hmean : (⨍ y in (euclidBall x R : Set (Fin n → ℝ)), max (h y) 0 ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤
      CH * mh)
    (hvh : ∀ᵐ y ∂(volume.restrict (euclidBall x (R / 2) : Set (Fin n → ℝ))), v y ≤ h y)
    (ha : δ * volume.real (euclidBall x (R / 2) : Set (Fin n → ℝ)) ≤
      volume.real ({y | a ≤ v y} ∩ (euclidBall x (R / 2) : Set (Fin n → ℝ)))) :
    a ≤ 2 ^ n * CH * mh / δ := by
  rcases le_or_gt a 0 with ha0 | ha0
  · exact ha0.trans (by positivity)
  set B1 := (euclidBall x (R / 2) : Set (Fin n → ℝ)) with hB1
  set B := (euclidBall x R : Set (Fin n → ℝ)) with hB
  have hB1m : MeasurableSet B1 := (euclidBall x (R / 2)).isOpen.measurableSet
  have hB1B : B1 ⊆ B := fun y hy => by
    change len (y - x) < R
    have : len (y - x) < R / 2 := hy
    linarith
  have hω := WU2_unitBall_pos n
  have hv1 : volume.real B1 = (R / 2) ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin
      n)) 1) :=
    PLaplace.volume_real_euclidBall x (by positivity)
  have hv : volume.real B = R ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    PLaplace.volume_real_euclidBall x hR
  have hvB : volume.real B = 2 ^ n * volume.real B1 := by
    rw [hv, hv1, div_pow]
    field_simp
  have hB1pos : 0 < volume.real B1 := by rw [hv1]; positivity
  have hf : ∀ y, max (h y) 0 ^ (1 : ℝ) = max (h y) 0 := fun y => Real.rpow_one _
  simp only [hf] at hint hmean
  rw [div_one, Real.rpow_one, setAverage_eq, smul_eq_mul] at hmean
  -- Markov on `B1`
  have hfin : volume ({y | a ≤ max (h y) 0} ∩ B1) ≠ ⊤ :=
    ((measure_mono (Set.inter_subset_right.trans
      (show B1 ⊆ {y | len (y - x) ≤ R / 2} from fun y hy =>
        (show len (y - x) ≤ R / 2 from le_of_lt hy)))).trans_lt
      (PLaplace.isCompact_euclidClosedBall x (R / 2)).measure_lt_top).ne
  have hvh' := (ae_restrict_iff' hB1m).1 hvh
  have hS : volume.real ({y | a ≤ v y} ∩ B1) ≤ volume.real ({y | a ≤ max (h y) 0} ∩ B1) := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono hfin (measure_mono_ae ?_)
    filter_upwards [hvh'] with y hy hyS
    exact ⟨le_trans hyS.1 ((hy hyS.2).trans (le_max_left _ _)), hyS.2⟩
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict B1)
    (f := fun y => max (h y) 0) (ae_of_all _ fun y => le_max_right _ _) (hint.mono_set hB1B) a
  rw [measureReal_def, Measure.restrict_apply' hB1m, ← measureReal_def] at hM
  have hI : ∫ y in B1, max (h y) 0 ≤ ∫ y in B, max (h y) 0 :=
    setIntegral_mono_set hint (ae_of_all _ fun y => le_max_right _ _)
      (ae_of_all _ (fun _ hx => hB1B hx))
  have hBpos : 0 < volume.real B := by rw [hvB]; positivity
  have hmean' : ∫ y in B, max (h y) 0 ≤ volume.real B * (CH * mh) :=
    (inv_mul_le_iff₀ hBpos).1 hmean
  rw [hvB] at hmean'
  have h1 : a * (δ * volume.real B1) ≤ a * volume.real ({y | a ≤ max (h y) 0} ∩ B1) :=
    mul_le_mul_of_nonneg_left (ha.trans hS) ha0.le
  have h2 : a * δ * volume.real B1 ≤ 2 ^ n * CH * mh * volume.real B1 := by
    have := h1.trans (hM.trans (hI.trans hmean'))
    linarith
  rw [le_div_iff₀ hδ]
  exact le_of_mul_le_mul_right h2 hB1pos

/-- The level-step term at radius `ρ` is `2^{(n-p)/(p-1)}` times the dyadic term at `2ρ`. -/
theorem WU2_term_toReal {n : ℕ} (p : ℝ) (μ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ((μ {y | len (y - x) ≤ 2 * ρ}).toReal / ρ ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) =
      2 ^ (((n : ℝ) - p) * (1 / (p - 1))) *
        (((μ {y | len (y - x) ≤ 2 * ρ} / ENNReal.ofReal (2 * ρ) ^ ((n : ℝ) - p)) ^
          (1 / (p - 1)) : ENNReal)).toReal := by
  set M := (μ {y | len (y - x) ≤ 2 * ρ}).toReal with hM
  set s := (n : ℝ) - p with hs
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_div, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by positivity), ← hM, Real.mul_rpow (by norm_num) hρ.le]
  have h2s : 0 < (2 : ℝ) ^ s := by positivity
  have hρs : 0 < ρ ^ s := Real.rpow_pos_of_pos hρ s
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hY : 0 ≤ M / (2 ^ s * ρ ^ s) := by positivity
  have e1 : M / ρ ^ s = 2 ^ s * (M / (2 ^ s * ρ ^ s)) := by
    field_simp
  rw [e1, Real.mul_rpow h2s.le hY, ← Real.rpow_mul (by norm_num)]

theorem WU2_map_ne_top {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {m : Measure D}
    [IsLocallyFiniteMeasure m] (x : Fin n → ℝ) (r : ℝ)
    (hD : {y | len (y - x) ≤ r} ⊆ (D : Set (Fin n → ℝ))) :
    (m.map Subtype.val) {y | len (y - x) ≤ r} ≠ ⊤ := by
  rw [Measure.map_apply measurable_subtype_coe
    (isClosed_le (PLaplace.continuous_len_sub x) continuous_const).measurableSet]
  exact (PLaplace.isCompact_preimage D x r hD).measure_lt_top.ne

/-- The essential infimum of a nonnegative `v` over a ball, below a `δ`-quantile `a`, is a real
number in `[0, a]`. -/
theorem WU2_essInf_real {n : ℕ} {B : Set (Fin n → ℝ)} (hB0 : 0 < volume.real B)
    {v : (Fin n → ℝ) → ℝ} (hv : Measurable v) (hv0 : ∀ᵐ y ∂(volume.restrict B), 0 ≤ v y)
    {δ a : ℝ} (hδ1 : δ < 1) (ha : volume.real ({y | a < v y} ∩ B) ≤ δ * volume.real B) :
    ∃ e : ℝ, essInf (fun y => (v y : EReal)) (volume.restrict B) = (e : EReal) ∧ 0 ≤ e ∧
      e ≤ a := by
  have h1 : essInf (fun y => (v y : EReal)) (volume.restrict B) ≤ (a : EReal) :=
    WU2_essInf_le_of_meas (WU2_quantile_pos hB0 hv hδ1 ha)
  have h0 : (0 : EReal) ≤ essInf (fun y => (v y : EReal)) (volume.restrict B) := by
    refine le_essInf_of_ae_le 0 ?_
    filter_upwards [hv0] with y hy
    exact EReal.coe_nonneg.2 hy
  set E := essInf (fun y => (v y : EReal)) (volume.restrict B) with hE
  have hE1 : E ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) h1
  have hE2 : E ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot h0
  refine ⟨E.toReal, (EReal.coe_toReal hE1 hE2).symm, EReal.toReal_nonneg h0, ?_⟩
  have := EReal.toReal_le_toReal h1 hE2 (EReal.coe_ne_top a)
  rwa [EReal.toReal_coe] at this

/-- The `(k+1)`-st level increment of the replacement on the dyadic balls `B(x, R/2^j)`. -/
theorem WU2_chain_j {n : ℕ} {p ν Λ C₁ δ : ℝ} (hp1 : 1 < p) (hΛ : 0 < Λ)
    (hLS : ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (ρ : ℝ), 0 < ρ →
      Positive.StructureOn (euclidBall x (4 * ρ)) p ν Λ b →
      ∀ (A : TopologicalSpace.Opens (Fin n → ℝ)),
        (A : Set (Fin n → ℝ)) ⊆ (euclidBall x (4 * ρ) : Set (Fin n → ℝ)) →
        (∀ y, ρ < len (y - x) → len (y - x) < 3 * ρ / 2 → y ∈ (A : Set (Fin n → ℝ))) →
      ∀ (v : (Fin n → ℝ) → ℝ) (Gv : (Fin n → ℝ) → (Fin n → ℝ)), Measurable v →
        Positive.IsSupersolution (euclidBall x (4 * ρ)) p b v Gv →
        Positive.IsSubsolution A p b v Gv →
      ∀ μ₀ : ℝ, 0 ≤ μ₀ →
        (∀ (ψ : (Fin n → ℝ) → ℝ) (Ψ : (Fin n → ℝ) → (Fin n → ℝ)), (∀ y, 0 ≤ ψ y) →
          (∀ y, ψ y ≤ 1) → (∀ y, 4 * ρ / 3 < len (y - x) → ψ y = 0) →
          (∀ y, 4 * ρ / 3 < len (y - x) → Ψ y = 0) → LocallyIntegrable ψ volume →
          MemLp Ψ (ENNReal.ofReal p) volume → HasWeakGradient (euclidBall x (4 * ρ)) ψ Ψ →
          ∫ y in (euclidBall x (4 * ρ) : Set (Fin n → ℝ)), dot (b y (Gv y)) (Ψ y) ≤ μ₀) →
      ∀ a a' M m : ℝ,
        volume.real ({y | a < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) ≤
          δ * volume.real (euclidBall x (2 * ρ) : Set (Fin n → ℝ)) →
        δ * volume.real (euclidBall x ρ : Set (Fin n → ℝ)) ≤
          volume.real ({y | a' ≤ v y} ∩ (euclidBall x ρ : Set (Fin n → ℝ))) →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (4 * ρ) : Set (Fin n → ℝ))), M ≤ v y) →
        essInf (fun y => ((v y - M : ℝ) : EReal))
          (volume.restrict (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) = (m : EReal) →
        a' - a ≤ C₁ * (μ₀ / ρ ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) + m / 2)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} {R : ℝ} (hR : 0 < R)
    (hb : StructureOn (euclidBall x (5 * R / 2)) p ν Λ b) {h : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → (Fin n → ℝ)} (hjh : MemSobolevLoc (euclidBall x (5 * R / 2)) p hp1.le h H)
    {m : Measure (euclidBall x (5 * R / 2))}
    (hRz : IsRieszMeasure (euclidBall x (5 * R / 2)) b (fun y => (h y : EReal)) m) {N : ℕ}
    {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (hUann : ∀ i, 2 ≤ i → i ≤ N → ∀ y, R / 2 ^ i < len (y - x) →
      len (y - x) < 3 * (R / 2 ^ i) / 2 → y ∈ (U : Set (Fin n → ℝ)))
    (hUmem : ∀ y ∈ (U : Set (Fin n → ℝ)), ∃ i, 2 ≤ i ∧ i ≤ N ∧ R / 2 ^ i < len (y - x) ∧
      len (y - x) < 3 * (R / 2 ^ i) / 2)
    {v : (Fin n → ℝ) → ℝ} {Gv : (Fin n → ℝ) → (Fin n → ℝ)} (hvm : Measurable v)
    (hvs : IsSupersolution (euclidBall x (5 * R / 2)) p b v Gv) (hvU : IsSubsolution U p b v Gv)
    (hout : ∀ᵐ y ∂(volume.restrict (euclidBall x (5 * R / 2) : Set (Fin n → ℝ))),
      y ∉ U → Gv y = H y)
    {a e : ℕ → ℝ}
    (ha : ∀ j, volume.real ({y | a j < v y} ∩ (euclidBall x (R / 2 ^ j) : Set (Fin n → ℝ))) ≤
        δ * volume.real (euclidBall x (R / 2 ^ j) : Set (Fin n → ℝ)) ∧
      δ * volume.real (euclidBall x (R / 2 ^ j) : Set (Fin n → ℝ)) ≤
        volume.real ({y | a j ≤ v y} ∩ (euclidBall x (R / 2 ^ j) : Set (Fin n → ℝ))))
    (he : ∀ j, essInf (fun y => (v y : EReal))
      (volume.restrict (euclidBall x (R / 2 ^ j) : Set (Fin n → ℝ))) = (e j : EReal))
    {k : ℕ} (hkN : k + 2 ≤ N) :
    a (k + 2) - a (k + 1) ≤ C₁ * (2 ^ (((n : ℝ) - p) * (1 / (p - 1))) *
      (WU2_term p (m.map Subtype.val) x (R / 2 ^ (k + 1))).toReal) + (e (k + 1) - e k) / 2 := by
  set ρ := R / 2 ^ (k + 2) with hρdef
  have hρ : 0 < ρ := by positivity
  have e2 : 2 * ρ = R / 2 ^ (k + 1) := by
    rw [hρdef, pow_succ]
    field_simp
  have e4 : 4 * ρ = R / 2 ^ k := by
    rw [hρdef, pow_succ, pow_succ]
    field_simp
    ring
  have hk : R / 2 ^ k ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
  have h4D : (euclidBall x (4 * ρ) : Set (Fin n → ℝ)) ⊆ euclidBall x (5 * R / 2) :=
    fun y hy => by
      change len (y - x) < 5 * R / 2
      have : len (y - x) < 4 * ρ := hy
      linarith
  have : IsLocallyFiniteMeasure m := hRz.2.2.1
  have hfin := WU2_map_ne_top (m := m) x (2 * ρ) (fun y hy => by
    change len (y - x) < 5 * R / 2
    have : len (y - x) ≤ 2 * ρ := hy
    linarith)
  have hA := (ha (k + 1)).1
  rw [← e2] at hA
  have hA' := (ha (k + 2)).2
  have hM : ∀ᵐ y ∂(volume.restrict (euclidBall x (4 * ρ) : Set (Fin n → ℝ))), e k ≤ v y := by
    rw [e4]
    filter_upwards [ae_essInf_le (μ := volume.restrict (euclidBall x (R / 2 ^ k) :
      Set (Fin n → ℝ))) (f := fun y => (v y : EReal))] with y hy
    rw [he k] at hy
    exact EReal.coe_le_coe_iff.1 hy
  have hE := he (k + 1)
  rw [← e2] at hE
  have res := WU2_chain_step hp1 hΛ hLS hb hjh hRz hρ h4D (U := U)
    (hUann (k + 2) (by omega) hkN)
    (fun y h1 h2 hy => by
      obtain ⟨i, -, -, h3, h4⟩ := hUmem y hy
      exact WU2_collar_annulus hR (j := k + 1) h1 h2 h3 h4)
    hvm hvs hvU hout hA hA' hM hE
  rw [WU2_term_toReal p _ x hρ, e2] at res
  exact res

/-- The chain of level increments, summed: `a_N ≤ 2 a_1 + 2 C₁ κ ∑_{1 ≤ j < N} T_j`. -/
theorem WU2_chain_sum {a e T : ℕ → ℝ} {C₁ κ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hstep : ∀ k, k + 2 ≤ N → a (k + 2) - a (k + 1) ≤ C₁ * (κ * T (k + 1)) + (e (k + 1) - e k) / 2)
    (he0 : 0 ≤ e 0) (heN : e (N - 1) ≤ a N) :
    a N ≤ 2 * a 1 + 2 * C₁ * κ * ∑ j ∈ Finset.Ico 1 N, T j := by
  have h := WU2_telescope (a := a) (e := e) (X := fun j => κ * T j) (C₁ := C₁) N hN
    (fun j hj hjN => by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have := hstep k (by omega)
      rw [Nat.add_sub_cancel]
      exact this)
  rw [← Finset.mul_sum] at h
  nlinarith

/-- The fixed-depth estimate in real numbers, for `N ≥ 1`: a point `y` of `Bc(x, R/2^N)` and a
lower bound `mh` of `h` on `B(x, R)` with `h y ≤ C (mh + ∑_{k ≤ N} T_k)`. -/
theorem WU2_fixedDepth_real {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) (ν Λ : ℝ)
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (R : ℝ), 0 < R →
        Positive.StructureOn (euclidBall x (5 * R / 2)) p ν Λ b →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (5 * R / 2) : Set (Fin n → ℝ))),
          ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b y ξ - b y η) (ξ - η)) →
        ∀ (h : (Fin n → ℝ) → ℝ) (m : Measure (euclidBall x (5 * R / 2))),
          ContinuousOn h (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)) →
          ∀ H : (Fin n → ℝ) → (Fin n → ℝ),
            Positive.IsSupersolution (euclidBall x (5 * R / 2)) p b h H →
          Positive.IsRieszMeasure (euclidBall x (5 * R / 2)) b (fun y => (h y : EReal)) m →
          (∀ y ∈ (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)), 0 ≤ h y) →
          ∀ N : ℕ, 1 ≤ N → ∃ y, len (y - x) ≤ R / 2 ^ N ∧ ∃ mh : ℝ,
            (∀ z ∈ (euclidBall x R : Set (Fin n → ℝ)), mh ≤ h z) ∧
            h y ≤ C * (mh + ∑ k ∈ Finset.range (N + 1),
              (WU2_term p (m.map Subtype.val) x (R / 2 ^ k)).toReal) := by
  have hp1 : 1 < p := by linarith
  have hn : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  obtain ⟨C₁, δ, hC₁, hδ0, hδ1, hLS⟩ := WU2_level_step (n := n) p ν Λ hp hpn hν hΛ
  set κ := max 1 (Λ / ν) with hκ
  have hq : 1 < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨CH, hCH, hWH⟩ := weakHarnack n p κ 1 ⟨hp, hpn⟩ (le_max_left _ _) ⟨one_pos, hq⟩
  set κ2 := (2 : ℝ) ^ (((n : ℝ) - p) * (1 / (p - 1))) with hκ2
  have hκ20 : 0 ≤ κ2 := by positivity
  set K := 2 ^ n * CH / δ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max 1 (max (2 * K) (2 * C₁ * κ2)), le_max_left _ _, ?_⟩
  intro b x R hR hb hm h m hc H hsup hRz hh0 N hN
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hDm : MeasurableSet (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)) :=
    (euclidBall x (5 * R / 2)).isOpen.measurableSet
  -- the replacement in the annuli `R/2^i < |y - x| < 3(R/2^i)/2`, `2 ≤ i ≤ N`
  obtain ⟨U, hUc, hUcl, hUann, hUmem⟩ := WU2_annuli x hR N
  have hUD : closure (U : Set (Fin n → ℝ)) ⊆ euclidBall x (5 * R / 2) := hUcl.trans fun y hy => by
    change len (y - x) < 5 * R / 2
    have : len (y - x) ≤ 3 * R / 8 := hy
    linarith
  obtain ⟨v, Gv, hvm, hvs, hvU, hvb, hvout⟩ :=
    WU2_replace hn hUc hUD hp.le hν hΛ hb hm hc hsup hh0
  -- the dyadic balls
  have hBD : ∀ j : ℕ, (euclidBall x (R / 2 ^ j) : Set (Fin n → ℝ)) ⊆ euclidBall x (5 * R / 2) :=
    fun j y hy => by
      change len (y - x) < 5 * R / 2
      have : len (y - x) < R / 2 ^ j := hy
      have : R / 2 ^ j ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
      linarith
  have hBf : ∀ j : ℕ, volume (euclidBall x (R / 2 ^ j) : Set (Fin n → ℝ)) ≠ ⊤ := fun j =>
    ((measure_mono (show (euclidBall x (R / 2 ^ j) : Set (Fin n → ℝ)) ⊆
      {y | len (y - x) ≤ R / 2 ^ j} from fun y hy =>
        (show len (y - x) ≤ R / 2 ^ j from le_of_lt hy))).trans_lt
      (PLaplace.isCompact_euclidClosedBall x _).measure_lt_top).ne
  have hω := WU2_unitBall_pos n
  have hB0 : ∀ j : ℕ, 0 < volume.real (euclidBall x (R / 2 ^ j) : Set (Fin n → ℝ)) := fun j => by
    rw [PLaplace.volume_real_euclidBall x (by positivity)]
    exact mul_pos (pow_pos (by positivity) _) hω
  choose a ha using fun j : ℕ => WU2_quantile (hBf j) (hB0 j) hvm hδ0 hδ1
  have hv0 : ∀ j : ℕ, ∀ᵐ y ∂(volume.restrict (euclidBall x (R / 2 ^ j) : Set (Fin n → ℝ))),
      0 ≤ v y := fun j =>
    ae_restrict_of_ae_restrict_of_subset (hBD j) (hvb.mono fun y hy => hy.1)
  choose e he using fun j : ℕ => WU2_essInf_real (hB0 j) hvm (hv0 j) hδ1 (ha j).1
  have hemono : ∀ j : ℕ, e j ≤ e (j + 1) := fun j => by
    have hsub : (euclidBall x (R / 2 ^ (j + 1)) : Set (Fin n → ℝ)) ⊆ euclidBall x (R / 2 ^ j) :=
      fun y hy => by
        change len (y - x) < R / 2 ^ j
        have : len (y - x) < R / 2 ^ (j + 1) := hy
        have : R / 2 ^ (j + 1) ≤ R / 2 ^ j := div_le_div_of_nonneg_left hR.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
        linarith
    have h1 := essInf_antitone_measure (f := fun y => (v y : EReal))
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono hsub (le_refl (volume : Measure (Fin n → ℝ)))))
    rw [(he j).1, (he (j + 1)).1] at h1
    exact EReal.coe_le_coe_iff.1 h1
  -- the level increments
  have hout : ∀ᵐ y ∂(volume.restrict (euclidBall x (5 * R / 2) : Set (Fin n → ℝ))),
      y ∉ U → Gv y = H y := by
    filter_upwards [hvout] with y hy h1
    exact (hy h1).2
  have hstep := fun k (hk : k + 2 ≤ N) => WU2_chain_j hp1 hΛ hLS hR hb hsup.2.1 hRz hUann hUmem
    hvm hvs hvU hout (fun j => ha j) (fun j => (he j).1) hk
  -- the base: weak Harnack for `h` on `B(x, R)`
  have hbκ : StructureOn (euclidBall x (5 * R / 2)) p ν (κ * ν) b :=
    WU2_structureOn_le ((div_le_iff₀ hν).1 (le_max_right _ _)) hb
  have h2R : (euclidBall x (2 * R) : Set (Fin n → ℝ)) ⊆ euclidBall x (5 * R / 2) := fun y hy => by
    change len (y - x) < 5 * R / 2
    have : len (y - x) < 2 * R := hy
    linarith
  obtain ⟨hint, mh, hmh0, hmhE, hmean⟩ := hWH (euclidBall x (5 * R / 2)) b ν hν hbκ x R hR h2R h H
    (PLaplace.isSupersolution_mono hsup h2R) ((ae_restrict_iff' (euclidBall x (2 *
        R)).isOpen.measurableSet).2
      (ae_of_all _ fun y hy => hh0 y (h2R hy)))
  have hRD : (euclidBall x R : Set (Fin n → ℝ)) ⊆ euclidBall x (5 * R / 2) := by
    simpa using hBD 0
  have hmhle := WU2_le_of_essInf (euclidBall x R).isOpen (hc.mono hRD) hmhE
  have hvh : ∀ᵐ y ∂(volume.restrict (euclidBall x (R / 2) : Set (Fin n → ℝ))), v y ≤ h y := by
    have := ae_restrict_of_ae_restrict_of_subset (hBD 1) (hvb.mono fun y hy => hy.2)
    simpa using this
  have ha1 : a 1 ≤ K * mh := by
    have h1 := (ha 1).2
    simp only [pow_one] at h1
    have := WU2_base hR hδ0 (by linarith) hmh0 hint hmean hvh h1
    rw [hK]
    calc a 1 ≤ 2 ^ n * CH * mh / δ := this
      _ = 2 ^ n * CH / δ * mh := by ring
  -- the point of `B(x, R/2^N)`
  have hfg : ∀ᵐ y ∂(volume.restrict (euclidBall x (R / 2 ^ N) : Set (Fin n → ℝ))), v y = h y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hBD N) hvout,
      ae_restrict_mem (euclidBall x (R / 2 ^ N)).isOpen.measurableSet] with y h1 h2
    refine (h1 fun hyU => ?_).1
    obtain ⟨i, -, hiN, h3, -⟩ := hUmem y hyU
    have : R / 2 ^ N ≤ R / 2 ^ i := div_le_div_of_nonneg_left hR.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hiN)
    have : len (y - x) < R / 2 ^ N := h2
    linarith
  obtain ⟨y, hyB, hyle⟩ := WU2_exists_point (euclidBall x (R / 2 ^ N)).isOpen.measurableSet
    (WU2_quantile_pos (hB0 N) hvm hδ1 (ha N).1) hfg
  -- assembling
  have heN : e (N - 1) ≤ a N := by
    have h1 : e (N - 1) ≤ e N := by
      have := hemono (N - 1)
      rwa [Nat.sub_add_cancel hN] at this
    exact h1.trans (he N).2.2
  have hsum := WU2_chain_sum (T := fun j => (WU2_term p (m.map Subtype.val) x (R / 2 ^ j)).toReal)
    hN hstep (he 0).2.1 heN
  have hT0 : ∀ j, 0 ≤ (WU2_term p (m.map Subtype.val) x (R / 2 ^ j)).toReal := fun j =>
    ENNReal.toReal_nonneg
  have hS1 : ∑ j ∈ Finset.Ico 1 N, (WU2_term p (m.map Subtype.val) x (R / 2 ^ j)).toReal ≤
      ∑ k ∈ Finset.range (N + 1), (WU2_term p (m.map Subtype.val) x (R / 2 ^ k)).toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_range]
      omega) fun j _ _ => hT0 j
  have hS0 : 0 ≤ ∑ k ∈ Finset.range (N + 1),
      (WU2_term p (m.map Subtype.val) x (R / 2 ^ k)).toReal := Finset.sum_nonneg fun j _ => hT0 j
  refine ⟨y, le_of_lt hyB, mh, hmhle, ?_⟩
  set S := ∑ k ∈ Finset.range (N + 1), (WU2_term p (m.map Subtype.val) x (R / 2 ^ k)).toReal
  set S' := ∑ j ∈ Finset.Ico 1 N, (WU2_term p (m.map Subtype.val) x (R / 2 ^ j)).toReal
  set C := max 1 (max (2 * K) (2 * C₁ * κ2)) with hC
  have hC1 : 2 * K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : 2 * C₁ * κ2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC₁κ : 0 ≤ 2 * C₁ * κ2 := by positivity
  have e1 : 2 * K * mh ≤ C * mh := mul_le_mul_of_nonneg_right hC1 hmh0
  have e2 : 2 * C₁ * κ2 * S' ≤ C * S :=
    mul_le_mul hC2 hS1 (Finset.sum_nonneg fun j _ => hT0 j) (le_trans hC₁κ hC2)
  calc h y ≤ a N := hyle
    _ ≤ 2 * a 1 + 2 * C₁ * κ2 * S' := hsum
    _ ≤ 2 * (K * mh) + 2 * C₁ * κ2 * S' := by linarith
    _ ≤ C * (mh + S) := by nlinarith

end DyadicIteration

/-- The fixed-depth upper estimate for continuous approximants with constant `C`: for every field
`b` structural and strictly monotone on `D = B(x, 5R/2)`,
`R > 0`, and every nonnegative continuous superharmonic weak supersolution `h` on `D` with Riesz
measure `m` on `D`, at every depth `N`,
`inf_{Bc(x, R/2^N)} h ≤ C (inf_{B(x,R)} h + ∑_{k ≤ N} (m(Bc(x, R/2^k)) / (R/2^k)^{n-p})^{1/(p-1)})`
in `EReal`. -/
@[expose] def WU2_FixedDepth (n : ℕ) (p ν Λ C : ℝ) : Prop :=
  ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (R : ℝ), 0 < R →
    Positive.StructureOn (euclidBall x (5 * R / 2)) p ν Λ b →
    (∀ᵐ y ∂(volume.restrict (euclidBall x (5 * R / 2) : Set (Fin n → ℝ))),
      ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b y ξ - b y η) (ξ - η)) →
    ∀ (h : (Fin n → ℝ) → ℝ) (m : Measure (euclidBall x (5 * R / 2))),
      ContinuousOn h (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)) →
      Positive.IsSuperharmonic (euclidBall x (5 * R / 2)) p b (fun y => (h y : EReal)) →
      (∃ H : (Fin n → ℝ) → (Fin n → ℝ),
        Positive.IsSupersolution (euclidBall x (5 * R / 2)) p b h H) →
      Positive.IsRieszMeasure (euclidBall x (5 * R / 2)) b (fun y => (h y : EReal)) m →
      (∀ y ∈ (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)), 0 ≤ h y) →
      ∀ N : ℕ,
        (⨅ y : ({y : Fin n → ℝ | len (y - x) ≤ R / 2 ^ N} : Set (Fin n → ℝ)), (h y : EReal)) ≤
          (C : EReal) * ((⨅ y : (euclidBall x R : Set (Fin n → ℝ)), (h y : EReal)) +
            ((∑ k ∈ Finset.range (N + 1), WU2_term p (m.map Subtype.val) x (R / 2 ^ k) :
              ENNReal) : EReal))

/-- The fixed-depth estimate holds with a constant
`C = C(n, p, ν, Λ) ≥ 1`. -/
theorem WU2_exists_fixedDepth {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (R : ℝ), 0 < R →
        Positive.StructureOn (euclidBall x (5 * R / 2)) p ν Λ b →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (5 * R / 2) : Set (Fin n → ℝ))),
          ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (b y ξ - b y η) (ξ - η)) →
        ∀ (h : (Fin n → ℝ) → ℝ) (m : Measure (euclidBall x (5 * R / 2))),
          ContinuousOn h (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)) →
          Positive.IsSuperharmonic (euclidBall x (5 * R / 2)) p b (fun y => (h y : EReal)) →
          (∃ H : (Fin n → ℝ) → (Fin n → ℝ),
            Positive.IsSupersolution (euclidBall x (5 * R / 2)) p b h H) →
          Positive.IsRieszMeasure (euclidBall x (5 * R / 2)) b (fun y => (h y : EReal)) m →
          (∀ y ∈ (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)), 0 ≤ h y) →
          ∀ N : ℕ,
            (⨅ y : {y : Fin n → ℝ | len (y - x) ≤ R / 2 ^ N}, (h y : EReal)) ≤
              (C : EReal) * ((⨅ y : (euclidBall x R : Set (Fin n → ℝ)), (h y : EReal)) +
                ((∑ k ∈ Finset.range (N + 1), WU2_term p (m.map Subtype.val) x (R / 2 ^ k) :
                  ENNReal) : EReal)) := by
  obtain ⟨C, hC, hreal⟩ := WU2_fixedDepth_real p hp hpn ν Λ hν hΛ
  refine ⟨C, hC, ?_⟩
  intro b x R hR hb hm h m hc _ hH hRz hh0 N
  obtain ⟨H, hsup⟩ := hH
  have hp1 : 1 < p := by linarith
  have hC0 : 0 ≤ C := by linarith
  have : IsLocallyFiniteMeasure m := hRz.2.2.1
  have hRD : ∀ y ∈ (euclidBall x R : Set (Fin n → ℝ)),
      y ∈ (euclidBall x (5 * R / 2) : Set (Fin n → ℝ)) := fun y hy => by
    change len (y - x) < 5 * R / 2
    have : len (y - x) < R := hy
    linarith
  -- the infimum over `B(x, R)` is a nonnegative real
  set ι := ⨅ y : (euclidBall x R : Set (Fin n → ℝ)), (h y : EReal) with hι
  have hι0 : 0 ≤ ι := le_iInf fun y => EReal.coe_nonneg.2 (hh0 y (hRD y y.2))
  have hxR : x ∈ (euclidBall x R : Set (Fin n → ℝ)) := by
    change len (x - x) < R
    rw [sub_self, PLaplace.len_zero]
    exact hR
  have hιtop : ι ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (h x)) (iInf_le (fun y : (euclidBall x R :
      Set (Fin n → ℝ)) => (h y : EReal)) ⟨x, hxR⟩)
  have hιbot : ι ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hι0
  have hιeq : ι = ((ι.toReal : ℝ) : EReal) := (EReal.coe_toReal hιtop hιbot).symm
  have hιr0 : 0 ≤ ι.toReal := EReal.toReal_nonneg hι0
  -- the dyadic sum is finite
  set S := ∑ k ∈ Finset.range (N + 1), WU2_term p (m.map Subtype.val) x (R / 2 ^ k) with hS
  have hfin : ∀ k ∈ Finset.range (N + 1), WU2_term p (m.map Subtype.val) x (R / 2 ^ k) ≠ ⊤ := by
    intro k _
    have hr : 0 < R / 2 ^ k := by positivity
    have hRk : R / 2 ^ k ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    refine ENNReal.rpow_ne_top_of_nonneg (by
      have : 0 < p - 1 := by linarith
      positivity) (ENNReal.div_ne_top (WU2_map_ne_top x _ fun y hy => by
        change len (y - x) < 5 * R / 2
        have : len (y - x) ≤ R / 2 ^ k := hy
        linarith) ?_)
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr) ENNReal.ofReal_ne_top).ne'
  have hSne : S ≠ ⊤ := ENNReal.sum_ne_top.2 hfin
  have hSeq : (S : EReal) = ((S.toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal hSne).symm
  have hSr : S.toReal = ∑ k ∈ Finset.range (N + 1),
      (WU2_term p (m.map Subtype.val) x (R / 2 ^ k)).toReal := ENNReal.toReal_sum hfin
  have hSr0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  -- the bound by a real number
  have key : ∃ K : ℝ, (⨅ y : {y : Fin n → ℝ | len (y - x) ≤ R / 2 ^ N}, (h y : EReal)) ≤
      (K : EReal) ∧ K ≤ C * (ι.toReal + S.toReal) := by
    rcases Nat.eq_zero_or_pos N with hN0 | hN
    · refine ⟨ι.toReal, ?_, by nlinarith⟩
      rw [← hιeq]
      refine le_iInf fun y => iInf_le_of_le ⟨y, ?_⟩ le_rfl
      change len ((y : Fin n → ℝ) - x) ≤ R / 2 ^ N
      rw [hN0, pow_zero, div_one]
      exact le_of_lt y.2
    · obtain ⟨y, hy, mh, hmh, hle⟩ := hreal b x R hR hb hm h m hc H hsup hRz hh0 N hN
      refine ⟨h y, iInf_le (fun z : {y : Fin n → ℝ | len (y - x) ≤ R / 2 ^ N} => (h z : EReal))
        ⟨y, hy⟩, ?_⟩
      have hmhι : mh ≤ ι.toReal := by
        have h1 : (mh : EReal) ≤ ι := le_iInf fun z => EReal.coe_le_coe_iff.2 (hmh z z.2)
        rw [hιeq] at h1
        exact EReal.coe_le_coe_iff.1 h1
      rw [hSr]
      calc h y ≤ C * (mh + ∑ k ∈ Finset.range (N + 1),
            (WU2_term p (m.map Subtype.val) x (R / 2 ^ k)).toReal) := hle
        _ ≤ C * (ι.toReal + ∑ k ∈ Finset.range (N + 1),
            (WU2_term p (m.map Subtype.val) x (R / 2 ^ k)).toReal) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0
  obtain ⟨K, hK1, hK2⟩ := key
  calc (⨅ y : {y : Fin n → ℝ | len (y - x) ≤ R / 2 ^ N}, (h y : EReal))
      ≤ (K : EReal) := hK1
    _ ≤ ((C * (ι.toReal + S.toReal) : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hK2
    _ = (C : EReal) * (ι + (S : EReal)) := by
      rw [hιeq, hSeq]
      norm_cast

section LimitEstimates

/-- The dyadic term `t ↦ (t / r^{n-p})^{1/(p-1)}`, `r > 0`, is monotone and continuous in the
mass `t`. -/
theorem WU2_term_fn {n : ℕ} (p : ℝ) (hp : 1 < p) (r : ℝ) (hr : 0 < r) :
    Monotone (fun t : ENNReal => (t / ENNReal.ofReal r ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) ∧
      Continuous (fun t : ENNReal => (t / ENNReal.ofReal r ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) := by
  have he : 0 ≤ 1 / (p - 1) := by
    have : 0 < p - 1 := by linarith
    positivity
  have hc0 : ENNReal.ofReal r ^ ((n : ℝ) - p) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr) ENNReal.ofReal_ne_top).ne'
  exact ⟨fun s t hst => ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hst _) he,
    ENNReal.continuous_rpow_const.comp (ENNReal.continuous_div_const _ hc0)⟩

/-- If `limsup_j a k j ≤ b k` for each `k < M`, then for monotone continuous `g k`,
`limsup_j ∑_{k < M} g k (a k j) ≤ ∑_{k < M} g k (b k)`: compare with the room `b k + δ`. -/
theorem WU2_limsup_sum_le (M : ℕ) (a : ℕ → ℕ → ENNReal) (b : ℕ → ENNReal)
    (g : ℕ → ENNReal → ENNReal) (hgm : ∀ k, Monotone (g k)) (hgc : ∀ k, Continuous (g k))
    (h : ∀ k ∈ Finset.range M, atTop.limsup (a k) ≤ b k) :
    atTop.limsup (fun j => ∑ k ∈ Finset.range M, g k (a k j)) ≤
      ∑ k ∈ Finset.range M, g k (b k) := by
  have hlim : Tendsto (fun i : ℕ => ∑ k ∈ Finset.range M, g k (b k + (i : ENNReal)⁻¹)) atTop
      (𝓝 (∑ k ∈ Finset.range M, g k (b k))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have h0 : Tendsto (fun i : ℕ => b k + (i : ENNReal)⁻¹) atTop (𝓝 (b k)) := by
      simpa using tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
    exact ((hgc k).tendsto (b k)).comp h0
  refine ge_of_tendsto' hlim fun i => ?_
  have hδ : (i : ENNReal)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top i)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  have hev : ∀ᶠ j in atTop, ∀ k ∈ Finset.range M, a k j ≤ b k + (i : ENNReal)⁻¹ := by
    refine (eventually_all_finset _).2 fun k hk => ?_
    by_cases hb : b k = ⊤
    · exact Eventually.of_forall fun j => by simp [hb]
    · exact (eventually_lt_of_limsup_lt ((h k hk).trans_lt
        (ENNReal.lt_add_right hb hδ))).mono fun j hj => hj.le
  exact hev.mono fun j hj => Finset.sum_le_sum fun k hk => hgm k (hj k hk)

/-- A bound `a j ≤ C (I' j + s j)` with `0 ≤ I' j ≤ I` passes to the limit of `a j`, with
`limsup s ≤ S`. -/
theorem WU2_le_of_tendsto (a : ℕ → EReal) (A I : EReal) (I' : ℕ → EReal) (s : ℕ → ENNReal)
    (S : ENNReal) (C : ℝ) (hC : 0 ≤ C) (hA : Tendsto a atTop (𝓝 A)) (hI' : ∀ j, 0 ≤ I' j)
    (hII : ∀ j, I' j ≤ I) (hs : atTop.limsup s ≤ S)
    (h : ∀ j, a j ≤ (C : EReal) * (I' j + (s j : EReal))) :
    A ≤ ((ENNReal.ofReal C * (I.toENNReal + S) : ENNReal) : EReal) := by
  have hI : 0 ≤ I := (hI' 0).trans (hII 0)
  set G : ENNReal → EReal := fun t => ((ENNReal.ofReal C * (I.toENNReal + t) : ENNReal) : EReal)
  have hG : Monotone G := fun s t hst =>
    EReal.coe_ennreal_le_coe_ennreal_iff.2 (by gcongr)
  have hGc : Continuous G :=
    continuous_coe_ennreal_ereal.comp
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
        (continuous_const.add continuous_id))
  have hle : ∀ j, a j ≤ G (s j) := by
    intro j
    refine (h j).trans ?_
    have hCe : (C : EReal) = ((ENNReal.ofReal C : ENNReal) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hC]
    rw [hCe, ← EReal.coe_toENNReal (hI' j), ← EReal.coe_ennreal_add, ← EReal.coe_ennreal_mul]
    have := EReal.toENNReal_le_toENNReal (hII j)
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (by gcongr)
  have h1 : A ≤ atTop.limsup (G ∘ s) := by
    rw [← hA.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall hle)
  rw [← hG.map_limsup_of_continuousAt s hGc.continuousAt] at h1
  exact h1.trans (hG hs)

end LimitEstimates

section ShellComparison

/-- The dyadic term at radius `r` is bounded by the outward shell `(r, 2r)` of the open-ball Wolff
integrand: the closed core `Bc(x, r)` lies in every `B(x, t)`, `t > r`. -/
theorem WU2_term_le_shell {n : ℕ} (p : ℝ) (hp : 1 < p) (hpn : p < (n : ℝ))
    (μ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) (r : ℝ) (hr : 0 < r) :
    WU2_term p μ x r ≤ ENNReal.ofReal (2 * ((2 : ℝ) ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) *
      ∫⁻ t in Set.Ioo r (2 * r), ((μ {y | len (y - x) < t} /
        ENNReal.ofReal t ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) / ENNReal.ofReal t := by
  set d : ℝ := (n : ℝ) - p with hd
  set e : ℝ := 1 / (p - 1) with he
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have he0 : 0 ≤ e := by
    have : 0 < p - 1 := by linarith
    rw [he]; positivity
  set A := μ {y | len (y - x) ≤ r} with hAdef
  set X : ENNReal := (A / ENNReal.ofReal (2 * r) ^ d) ^ e with hX
  set F : ℝ → ENNReal := fun t => ((μ {y | len (y - x) < t} /
    ENNReal.ofReal t ^ d) ^ e) / ENNReal.ofReal t with hF
  have h2r : ENNReal.ofReal (2 * r) = ENNReal.ofReal 2 * ENNReal.ofReal r :=
    ENNReal.ofReal_mul (by norm_num)
  have hpt : ∀ t ∈ Set.Ioo r (2 * r), X / ENNReal.ofReal (2 * r) ≤ F t := by
    intro t ht
    have hA : A ≤ μ {y | len (y - x) < t} :=
      measure_mono fun y (hy : len (y - x) ≤ r) => (show len (y - x) < t from hy.trans_lt ht.1)
    have hrt : ENNReal.ofReal t ^ d ≤ ENNReal.ofReal (2 * r) ^ d :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ht.2.le) hd0
    exact ENNReal.div_le_div (ENNReal.rpow_le_rpow (ENNReal.div_le_div hA hrt) he0)
      (ENNReal.ofReal_le_ofReal ht.2.le)
  have h2r0 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hint : X ≤ 2 * ∫⁻ t in Set.Ioo r (2 * r), F t := by
    have h1 : ∫⁻ _ in Set.Ioo r (2 * r), X / ENNReal.ofReal (2 * r) ≤
        ∫⁻ t in Set.Ioo r (2 * r), F t :=
      setLIntegral_mono' measurableSet_Ioo hpt
    rw [setLIntegral_const, Real.volume_Ioo, show 2 * r - r = r by ring] at h1
    calc X = X / ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) :=
          (ENNReal.div_mul_cancel h2r0 ENNReal.ofReal_ne_top).symm
      _ = 2 * (X / ENNReal.ofReal (2 * r) * ENNReal.ofReal r) := by
          rw [h2r, ENNReal.ofReal_ofNat]; ring
      _ ≤ 2 * ∫⁻ t in Set.Ioo r (2 * r), F t := by gcongr
  set c : ENNReal := ENNReal.ofReal 2 ^ d with hc
  have hc0 : c ≠ 0 := (ENNReal.rpow_pos (by norm_num) ENNReal.ofReal_ne_top).ne'
  have hctop : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd0 ENNReal.ofReal_ne_top
  have hterm : WU2_term p μ x r = c ^ e * X := by
    have h3 : A / ENNReal.ofReal r ^ d = c * (A / ENNReal.ofReal (2 * r) ^ d) := by
      rw [h2r, ENNReal.mul_rpow_of_nonneg _ _ hd0, ← mul_div_assoc,
        ENNReal.mul_div_mul_left _ _ hc0 hctop]
    change (A / ENNReal.ofReal r ^ d) ^ e = c ^ e * X
    rw [h3, ENNReal.mul_rpow_of_nonneg _ _ he0]
  have hce : c ^ e = ENNReal.ofReal (((2 : ℝ) ^ d) ^ e) := by
    rw [hc, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hd0,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) he0]
  rw [hterm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← hce]
  calc c ^ e * X ≤ c ^ e * (2 * ∫⁻ t in Set.Ioo r (2 * r), F t) := by gcongr
    _ = 2 * c ^ e * ∫⁻ t in Set.Ioo r (2 * r), F t := by ring

/-- The dyadic sum `∑_{k ≤ N} (μ(Bc(x, ρ/2^k)) / (ρ/2^k)^{n-p})^{1/(p-1)}` is bounded by
`k₀ W^μ(x, 2ρ)`, `k₀ = 2 (2^{n-p})^{1/(p-1)}`: the shells `(ρ/2^k, 2ρ/2^k)` are disjoint in
`(0, 2ρ)`. -/
theorem WU2_sum_le_wolff {n : ℕ} (p : ℝ) (hp : 1 < p) (hpn : p < (n : ℝ))
    (μ : Measure (Fin n → ℝ)) (x : Fin n → ℝ) (N : ℕ) :
    ∀ ρ : ℝ, 0 < ρ → ∑ k ∈ Finset.range (N + 1), WU2_term p μ x (ρ / 2 ^ k) ≤
      ENNReal.ofReal (2 * ((2 : ℝ) ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) * wolff p hp μ x (2 * ρ) := by
  set F : ℝ → ENNReal := fun t => ((μ {y | len (y - x) < t} /
    ENNReal.ofReal t ^ ((n : ℝ) - p)) ^ (1 / (p - 1))) / ENNReal.ofReal t with hF
  have hW : ∀ ρ : ℝ, wolff p hp μ x ρ = ∫⁻ t in Set.Ioo 0 ρ, F t := fun ρ => rfl
  induction N with
  | zero =>
    intro ρ hρ
    rw [Finset.sum_range_one, pow_zero, div_one, hW]
    refine (WU2_term_le_shell p hp hpn μ x ρ hρ).trans ?_
    gcongr
  | succ N ih =>
    intro ρ hρ
    rw [Finset.sum_range_succ']
    have hk : ∀ k : ℕ, ρ / 2 ^ (k + 1) = ρ / 2 / 2 ^ k := fun k => by
      rw [div_div, pow_succ']
    simp only [hk]
    have h1 := ih (ρ / 2) (by positivity)
    rw [show 2 * (ρ / 2) = ρ by ring] at h1
    have h0 := WU2_term_le_shell p hp hpn μ x ρ hρ
    rw [pow_zero, div_one]
    refine (add_le_add h1 h0).trans ?_
    rw [← mul_add, hW, hW, ← lintegral_union measurableSet_Ioo
      (show Disjoint (Set.Ioo (0 : ℝ) ρ) (Set.Ioo ρ (2 * ρ)) from
        Set.disjoint_left.2 fun t h1 h2 => lt_asymm h1.2 h2.1)]
    gcongr
    exact Set.union_subset (Set.Ioo_subset_Ioo_right (by linarith))
      (Set.Ioo_subset_Ioo_left hρ.le)

end ShellComparison

end PLaplace

end
