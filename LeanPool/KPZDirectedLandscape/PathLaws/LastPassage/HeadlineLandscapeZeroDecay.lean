/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicRealSlabLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicCompactEdgeRandomConstant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumZeroDecayUniformBox
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualOnePointTail
import Mathlib.Tactic

/-! # Headline landscape zero decay -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory
open PathLaws PathLaws.BrownianBridgeGibbs PathLaws.DL
noncomputable section
local notation "Sheet" => C(ℝ × ℝ, ℝ)
local notation "X" => {p : Fin 4 → ℝ // p 2 < p 3}
local notation "Field" => C(X, ℝ)
local notation "δ[" p "]" => (p.1 3 - p.1 2)
local notation "Center[" g "," p "]" => (g p + (p.1 0 - p.1 1)^2 / δ[p])
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
namespace PathLaws.DL

/-- DOV `P:zero-decay`, conditional on the one-point tail from
`DL-PROVE-HL-ONE-POINT` and nearby modulus from `DL-PROVE-HL-NEARBY`. -/
theorem continuumDyadicExtension_zero_decay_of_deps
    (h_one : ∀ (L : ProbabilityMeasure LineEnsemble) (_hL : Tendsto paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (_hσ : IsAirySheetLaw L σ),
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (d : ℝ) (hd : 0 < d) (x y m : ℝ), 0 < m →
        (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).real
          {q | m * d ^ ((1 : ℝ) / 3) < |q (x,y) + (x-y)^2 / d|} ≤
          C * Real.exp (-a * m ^ ((3 : ℝ) / 2)))
    (h_near :
    ∃ M : ℝ, 0 < M ∧ ∀ (B : CompactModulusDyadicBox) (K : ℤ)
        (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K),
      (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b →
      ∀ (f : DyadicLandscape) (g : Field), (∀ I : DyadicInterval, continuumLandscapeSlab I.val.1.val
        I.val.2.val I.property (g) = (f) I) →
      ∀ (A : ℝ), 0 ≤ A → (∀ (i : Fin 4) (n : ℕ) (e : compactEdgeFamily (B) (K) i n),
    compactEdgeIncrement (B) (K) (hK) i n e (f) ≤ (A) * (compactEdgeMesh (B) (K) i e.val.1 n) ^
        (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) *
        ((n : ℝ) + 1) ^ (1 / (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2))) →
      ∀ (n : ℕ), B.ε = ((2 : ℝ) ^ (n + 1))⁻¹ →
      ∀ p q : X, (∀ i, |p.val i| ≤ B.b) → (∀ i, |q.val i| ≤ B.b) → B.ε ≤ δ[p] → B.ε ≤ δ[q] →
        0 < ‖p.val - q.val‖ → ‖p.val - q.val‖ ≤ B.ε ^ 3 / B.b ^ 3 →
        |Center[g,p] - Center[g,q]| ≤ (M * A) * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
            (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3))
    (L : ProbabilityMeasure LineEnsemble) (hL : Tendsto paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheetLaw L σ)
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (G : DyadicLandscape → Field) (hG : Measurable G)
    (hAgree : ∀ᵐ f ∂P.toMeasure, (∀ I : DyadicInterval, continuumLandscapeSlab I.val.1.val
        I.val.2.val I.property
      (G f) = (f) I)) (hEdges : (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ B : CompactModulusDyadicBox,
    ∃ (K : ℤ) (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K),
      Real.sqrt B.H ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b ∧
      ∃ A : DyadicLandscape → ℝ, Measurable A ∧ (∀ f, 0 ≤ A f) ∧
        (∀ᵐ f ∂(P).toMeasure, (∀ (i : Fin 4) (n : ℕ) (e : compactEdgeFamily (B) (K) i n),
    compactEdgeIncrement (B) (K) (hK) i n e (f) ≤ (A (f)) * (compactEdgeMesh (B) (K) i e.val.1 n) ^
        (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) *
        ((n : ℝ) + 1) ^ (1 / (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2)))) ∧
        ∀ m : ℝ, 0 < m → (P).toMeasure.real {f | m < A f} ≤
          C * B.b ^ 10 * B.ε⁻¹ ^ 6 * Real.exp (-D * m ^ ((3 : ℝ) / 2)))) :
    (∃ A a : ℝ, 0 < A ∧ 0 < a ∧
    ∀ b : ℝ, 2 ≤ b → ∃ H : Field → ℝ, Measurable H ∧ (∀ g, 0 ≤ H g) ∧
      (∀ m : ℝ, 0 < m → ((P.map G)).toMeasure.real {g | m < H g} ≤
        A * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2))) ∧
      (∀ᵐ g ∂((P.map G)).toMeasure, ∀ p : X, ‖p.val‖ ≤ b →
        |Center[g,p]| ≤ H g * δ[p] ^ ((1 : ℝ) / 3) *
          (Real.log (4 * b / δ[p])) ^ ((4 : ℝ) / 3))) := by
  obtain ⟨C, a, hC, ha, hone⟩ := h_one L hL σ hσ
  obtain ⟨M, hM, hnear⟩ := h_near
  obtain ⟨D, d, hD, hd, hedges⟩ := hEdges
  -- Read the whole dyadic process measurably from the continuous field.
  let R : Field → DyadicLandscape := fun g I =>
    continuumLandscapeSlab I.val.1.val I.val.2.val I.property g
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro I
    dsimp [R, continuumLandscapeSlab]
    exact (ContinuousMap.continuous_precomp _).measurable
  have hRG : ∀ᵐ f ∂P.toMeasure, R (G f) = f := by
    filter_upwards [hAgree] with f hf
    funext I
    exact hf I
  -- Transfer the real-time marginals without using edge bounds.
  have hslab := continuumLandscapeSlab_map_of_dyadicLaw σ P hP G hG hAgree
  let A₀ := max C D
  let a₀ := min a (d / M ^ ((3 : ℝ) / 2))
  have hA₀ : 0 < A₀ := lt_of_lt_of_le hC (le_max_left _ _)
  have ha₀ : 0 < a₀ := lt_min ha (div_pos hd (Real.rpow_pos_of_pos hM _))
  obtain ⟨Q, q, hQ, hq, hbox⟩ := zeroDecay_uniform_box.{0} A₀ a₀ hA₀ ha₀
  refine ⟨Q, q, hQ, hq, ?_⟩
  intro b hb
  let μ := (P.map G).toMeasure
  have hprob : IsProbabilityMeasure μ := inferInstance
  let F : Field → X → ℝ := fun g p => Center[g,p]
  have hFmeas : ∀ p, Measurable (fun g => F g p) := by
    intro p
    exact (ContinuousMap.measurable_eval p).add measurable_const
  -- Transfer the scaled one-point tail through the real slab law.
  have hFtail : ∀ p, ∀ m : ℝ, 0 < m → μ.real {g | m * δ[p] ^ ((1 : ℝ) / 3) < |F g p|} ≤
        A₀ * Real.exp (-a₀ * m ^ ((3 : ℝ) / 2)) := by
    intro p m hm
    let T := continuumLandscapeSlab (p.val 2) (p.val 3) p.property
    let E : Set Sheet := {q | m * δ[p] ^ ((1 : ℝ) / 3) <
      |q (p.val 0, p.val 1) + (p.val 0 - p.val 1)^2 / δ[p]|}
    have hE : MeasurableSet E := by
      apply measurableSet_lt measurable_const
      exact (((ContinuousMap.measurable_eval _).add measurable_const).abs)
    have hT : Measurable T := by
      dsimp [T, continuumLandscapeSlab]
      exact (ContinuousMap.continuous_precomp _).measurable
    have htransfer : μ.real {g | m * δ[p] ^ ((1 : ℝ) / 3) < |F g p|} =
        (σ.toMeasure.map (continuumLandscapeScaleSheet δ[p] (sub_pos.mpr p.property))).real E := by
      rw [← hslab (p.val 2) (p.val 3) p.property]
      rw [Measure.real, Measure.real, Measure.map_apply hT hE]
      have hset : T ⁻¹' E = {g | m * δ[p] ^ ((1 : ℝ) / 3) < |F g p|} := by
        ext g
        have hp : (⟨![p.val 0, p.val 1, p.val 2, p.val 3], p.property⟩ : X) = p := by
          apply Subtype.ext
          funext i
          fin_cases i <;> rfl
        simp [E, T, F, continuumLandscapeSlab, continuumMetricPoint, hp]
      rw [hset]
    rw [htransfer]
    calc
      _ ≤ C * Real.exp (-a * m ^ ((3 : ℝ) / 2)) := hone _ (sub_pos.mpr p.property) _ _ _ hm
      _ ≤ A₀ * Real.exp (-a₀ * m ^ ((3 : ℝ) / 2)) := by
        apply mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hA₀.le
        exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg hm.le _)
  -- Select a box and the edge witness at each shifted dyadic level.
  have hscale (n : ℕ) : 0 < ((2 : ℝ) ^ (n + 1))⁻¹ ∧
      ((2 : ℝ) ^ (n + 1))⁻¹ ≤ 1 := by
    constructor
    · positivity
    · exact (inv_le_one₀ (by positivity)).2 (one_le_pow₀ (by norm_num))
  choose B hBb hBe using fun n : ℕ =>
    exists_compactModulusDyadicBox b (((2 : ℝ) ^ (n + 1))⁻¹) hb (hscale n).1 (hscale n).2
  choose K hK hlow hhigh A hAm hAn hAe hAt using fun n : ℕ => hedges (B n)
  let Ck : ℕ → Field → ℝ := fun n g => M * A n (R g)
  have hCmeas : ∀ n, Measurable (Ck n) := by
    intro n
    exact measurable_const.mul ((hAm n).comp hR)
  have hCnonneg : ∀ n g, 0 ≤ Ck n g := by
    intro n g
    exact mul_nonneg hM.le (hAn n (R g))
  -- The readout has the original dyadic law by almost-sure agreement.
  have hRlaw : μ.map R = P.toMeasure := by
    change (P.toMeasure.map G).map R = P.toMeasure
    rw [Measure.map_map hR hG]
    calc
      P.toMeasure.map (R ∘ G) = P.toMeasure.map id := Measure.map_congr hRG
      _ = P.toMeasure := Measure.map_id
  -- Rescale each edge tail by the universal nearby-modulus multiplier.
  have hCtail : ∀ n (m : ℝ), 0 < m →
      μ.real {g | m < Ck n g} ≤
        A₀ * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) *
          Real.exp (-a₀ * m ^ ((3 : ℝ) / 2)) := by
    intro n m hm
    have hmM : 0 < m / M := div_pos hm hM
    have hset : {g | m < Ck n g} = R ⁻¹' {f | m / M < A n f} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Ck]
      simpa only [mul_comm] using (div_lt_iff₀ hM).symm
    have hE : MeasurableSet {f | m / M < A n f} :=
      measurableSet_lt measurable_const (hAm n)
    have hmeasure : μ.real {g | m < Ck n g} = P.toMeasure.real {f | m / M < A n f} := by
      rw [hset, ← hRlaw, Measure.real, Measure.real, Measure.map_apply hR hE]
    rw [hmeasure]
    have hpow : (B n).ε⁻¹ ^ 6 = (2 : ℝ) ^ (6 * (n + 1)) := by
      rw [hBe n, inv_inv, ← pow_mul]
      congr 1
      omega
    calc
      _ ≤ D * (B n).b ^ 10 * (B n).ε⁻¹ ^ 6 *
          Real.exp (-d * (m / M) ^ ((3 : ℝ) / 2)) := hAt n _ hmM
      _ ≤ A₀ * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) *
          Real.exp (-a₀ * m ^ ((3 : ℝ) / 2)) := by
        rw [hBb n, hpow]
        have he : -d * (m / M) ^ ((3 : ℝ) / 2) ≤
            -a₀ * m ^ ((3 : ℝ) / 2) := by
          rw [Real.div_rpow hm.le hM.le]
          have hrate : a₀ ≤ d / M ^ ((3 : ℝ) / 2) := min_le_right _ _
          have hp := mul_le_mul_of_nonneg_right hrate (Real.rpow_nonneg hm.le ((3 : ℝ) / 2))
          calc
            -d * (m ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 2)) =
                -(d / M ^ ((3 : ℝ) / 2) * m ^ ((3 : ℝ) / 2)) := by ring
            _ ≤ -a₀ * m ^ ((3 : ℝ) / 2) := by linarith
        have hc : D * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) ≤
            A₀ * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) := by
          gcongr
          exact le_max_right _ _
        exact mul_le_mul hc (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by positivity)
  -- Transfer the edge event and apply the nearby estimate on the same field.
  have hmod : ∀ n, ∀ᵐ g ∂μ, ∀ p q,
      (∀ i, |p.val i| ≤ b) → (∀ i, |q.val i| ≤ b) →
      ((2 : ℝ) ^ (n + 1))⁻¹ ≤ δ[p] →
      ((2 : ℝ) ^ (n + 1))⁻¹ ≤ δ[q] →
      0 < ‖p.val - q.val‖ → ‖p.val - q.val‖ ≤ (((2 : ℝ) ^ (n + 1))⁻¹) ^ 3 / b ^ 3 →
      |F g p - F g q| ≤ Ck n g * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
        (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3) := by
    intro n
    have he : ∀ᵐ g ∂μ, ∀ (i : Fin 4) (k : ℕ) (e : compactEdgeFamily (B n) (K n) i k),
        compactEdgeIncrement (B n) (K n) (hK n) i k e (R g) ≤
          A n (R g) * (compactEdgeMesh (B n) (K n) i e.val.1 k) ^
            (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) *
          ((k : ℝ) + 1) ^ (1 / (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2)) := by
      have he' := hAe n
      rw [← hRlaw] at he'
      exact ae_of_ae_map hR.aemeasurable he'
    filter_upwards [he] with g hg
    intro p q hp hq hdp hdq hdist hclose
    have hh := hnear (B n) (K n) (hK n) (hhigh n) (R g) g
      (fun I => rfl) (A n (R g)) (hAn n (R g)) hg n (hBe n)
    apply hh p q
    · simpa only [hBb n] using hp
    · simpa only [hBb n] using hq
    · simpa only [hBe n] using hdp
    · simpa only [hBe n] using hdq
    · exact hdist
    · simpa only [hBb n, hBe n] using hclose
  -- Apply the uniform box estimate and convert the norm bound to coordinates.
  obtain ⟨H, hHm, hHn, hHt, hHb⟩ := hbox μ b hb F Ck hFmeas hFtail hCmeas hCnonneg hCtail hmod
  refine ⟨H, hHm, hHn, hHt, ?_⟩
  filter_upwards [hHb] with g hg
  intro p hp
  apply hg p
  intro i
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm p.val i).trans hp

end PathLaws.DL
