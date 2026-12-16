/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntChain.Event
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanPool.FPPFluctuations.Lattice.IntHyperspace.Laws
import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Measurable
import LeanPool.FPPFluctuations.Lattice.IntSupport.Geometry
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Metrizable.Urysohn

/-!
The low-cost chain bound for independent limiting strips. This formalizes the
closed-set passage in the proof of the deterministic zero in intrinsic.tex.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

private theorem int_chain_terminal_tendsto_zero
    (n : ℕ → ℕ) (t w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (hwidth : Tendsto w atTop atTop)
    (k : ℕ) :
    Tendsto (fun j => intSpace (t j) (w j) (hw j) ((k : ℤ) * n j)
      (round ((k : ℝ) * n j * t j))) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq, sub_zero]
  have hsmall : Tendsto (fun j => (1 / 2 : ℝ) * (w j)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp hwidth).const_mul
      (1 / 2 : ℝ)
  refine squeeze_zero (fun _ => abs_nonneg _) (fun j => ?_) hsmall
  let c : ℝ := (k : ℝ) * n j * t j
  change |((round c : ℝ) - t j * (((k : ℤ) * n j : ℤ) : ℝ)) / w j| ≤ _
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_comm (t j), abs_div,
    abs_of_pos (hw j), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((abs_sub_comm _ _).trans_le (abs_sub_round c))
    (inv_nonneg.mpr (hw j).le)

private theorem int_chain_measure_of_moving_endpoint {k : ℕ} (γ A D B : ℝ)
    (L : ProbabilityMeasure intEpiSpace)
    (ν : ℕ → ProbabilityMeasure (Fin k → intEpiSpace))
    (hν : Tendsto ν atTop (𝓝 (ProbabilityMeasure.pi fun _ : Fin k => L)))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hmass : ∀ᶠ j in atTop, ENNReal.ofReal (3 / 4 : ℝ) ≤
      (ν j : Measure (Fin k → intEpiSpace))
        {E | (r j, E) ∈ intEpiIntervalChain k γ (A * Real.sqrt k) (D * k) (-B) B})
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    ENNReal.ofReal (3 / 4 : ℝ) ≤
      Measure.pi (fun _ : Fin k => (L : Measure intEpiSpace)) (intEpiChainEvent k γ A D) := by
  let C := intEpiIntervalChain k γ (A * Real.sqrt k) (D * k) (-B) B
  let S : ℕ → Set (Fin k → intEpiSpace) := fun j => {E | (r j, E) ∈ C}
  let S₀ : Set (Fin k → intEpiSpace) := {E | (0, E) ∈ C}
  let M := Measure.pi (fun _ : Fin k => (L : Measure intEpiSpace))
  have hC : IsClosed C := int_isClosed_epiIntervalChain _ _ _ _ _ _
  have hS₀ : IsClosed S₀ := hC.preimage (continuous_const.prodMk continuous_id)
  have hcluster := int_limsup_measure_le_of_cluster ν _ hν S hS₀
    (fun φ E E₀ hφ hE hlim =>
      hC.mem_of_tendsto ((hr.comp hφ.tendsto_atTop).prodMk_nhds hlim) (Eventually.of_forall hE))
  have hlower : ENNReal.ofReal (3 / 4 : ℝ) ≤
      limsup (fun j => (ν j : Measure (Fin k → intEpiSpace)) (S j)) atTop := by
    refine le_limsup_of_le ⟨⊤, Eventually.of_forall fun _ => le_top⟩ ?_
    intro b hb
    obtain ⟨j, hj, hj'⟩ := (hmass.and hb).exists
    exact hj.trans hj'
  refine hlower.trans (hcluster.trans (measure_mono_ae ?_))
  have hall : ∀ᵐ E ∂M, ∀ i : Fin k, ∀ x y z : ℝ,
      intEpiReach (E i) x y z → γ * (y - x) ≤ z :=
    eventually_all.2 fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => (L : Measure intEpiSpace))
        (i := i)).eventually hsupport
  filter_upwards [hall] with E hE
  intro hS
  obtain ⟨x, z, a, hx, hx', ha, hcells, hvar, hstep, hsum⟩ := hS
  refine ⟨x, z, a, hx, hx', ha, hcells, hvar, fun i => ⟨?_, (hstep i).2⟩, hsum⟩
  have h := hE i _ _ _ (hstep i).2
  linarith only [h]

private noncomputable def intChainAdjacentEpi (μ : PtNorm 1) (n : ℕ) (t : ℝ)
    (hq : 0 < scaleR μ n t) {k : ℕ} (i : Fin k) (ω : Config 1) : intEpiSpace :=
  let q := scaleR μ n t
  let w := q ^ 2
  intGridEpi μ t (symmSecant μ t (w / n)) q w hq (sq_pos_of_pos hq)
    ((i : ℕ) * n) (((i : ℕ) + 1) * n) ω

private theorem int_chain_measurable_adjacentEpi (μ : PtNorm 1) (n : ℕ) (t : ℝ)
    (hq : 0 < scaleR μ n t) {k : ℕ} (i : Fin k) :
    Measurable (intChainAdjacentEpi μ n t hq i) :=
  int_measurable_gridEpi μ t _ _ _ hq (sq_pos_of_pos hq) _ _

private theorem int_chain_adjacent_disjoint (n k : ℕ) :
    Pairwise fun i j : Fin k =>
      (((i : ℕ) + 1) * n : ℤ) ≤ ((j : ℕ) * n : ℤ) ∨
      (((j : ℕ) + 1) * n : ℤ) ≤ ((i : ℕ) * n : ℤ) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt (show _ < _ from
    h)))
      (Int.natCast_nonneg n))
  · exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt (show _ < _ from
    h)))
      (Int.natCast_nonneg n))

/-- The probability lower bound for low-cost limiting chains from the discrete chain
estimate and the adjacent-strip law theorems. -/
theorem int_limit_low_cost_chains_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_discrete_low_cost_chains :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (K : ℝ) (_hK : 1 ≤ K)
        (_hcmp : ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
        (γ : ℝ) (_hγ : |γ| ≤ 1),
        ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → Even k →
          ∃ B : ℝ, 0 < B ∧ ∀ᶠ l in atTop,
            let q := scaleR μ (n l) (t l)
            let w := q ^ 2
            let hw := sq_pos_of_pos (hq l)
            let b := symmSecant μ (t l) (w / n l)
            ENNReal.ofReal (3 / 4 : ℝ) ≤ P {ω |
              ∃ (u : Fin (k + 1) → ℤ) (z : Fin k → ℝ) (a : Fin (k + 1) → ℤ),
                let x := fun i : Fin (k + 1) => intSpace (t l) w hw ((i : ℕ) * n l) (u i)
                u 0 = 0 ∧ u (Fin.last k) = round ((k : ℝ) * n l * t l) ∧
                a 0 = 0 ∧ intEpiChainInCells a x ∧ intVariation a ≤ D * k ∧
                (∀ i, |z i| ≤ B ∧ intEpiReach
                  (intGridEpi μ (t l) b q w (hq l) hw ((i : ℕ) * n l)
                    (((i : ℕ) + 1) * n l) ω)
                  (x i.castSucc) (x i.succ) (z i + γ * (x i.succ - x i.castSucc))) ∧
                ∑ i : Fin k, z i ≤ A * Real.sqrt k})
    (h_int_tendsto_translated_strip_law :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (n N : ℕ → ℕ) (t : ℕ → ℝ) (a : ℕ → ℤ)
        (hq : ∀ j, 0 < scaleR μ (n j) (t j))
        (_hwidth : Tendsto (fun j => scaleR μ (n j) (t j) ^ 2) atTop atTop)
        (L : ProbabilityMeasure intEpiSpace) (Ldisc Lshift : ℕ → ProbabilityMeasure intEpiSpace)
        (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n j) (t j) (hq j) (N j)))
        (_hshift : ∀ j, (Lshift j : Measure intEpiSpace) =
          let q := scaleR μ (n j) (t j)
          let w := q ^ 2
          P.map (intGridEpi μ (t j) (symmSecant μ (t j) (w / n j)) q w
            (hq j) (sq_pos_of_pos (hq j)) (a j) (a j + N j)))
        (_hlim : Tendsto Ldisc atTop (𝓝 L)),
        Tendsto Lshift atTop (𝓝 L))
    (h_int_gridEpi_joint_law :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (t b q w : ℝ) (hq : 0 < q) (hw : 0 < w)
        (k : ℕ) (a N : Fin k → ℤ)
        (_hdisj : Pairwise fun i j => N i ≤ a j ∨ N j ≤ a i),
        P.map (fun ω i => intGridEpi μ t b q w hq hw (a i) (N i) ω) =
          Measure.pi (fun i => P.map (intGridEpi μ t b q w hq hw (a i) (N i))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L)) (γ : ℝ) (hγ : |γ| ≤ 1)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Even k →
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        Measure.pi (fun _ : Fin k => (L : Measure intEpiSpace)) (intEpiChainEvent k γ A D) := by
  obtain ⟨A, D, hA, hD, k₀, _, hd⟩ :=
    h_int_discrete_low_cost_chains F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp γ hγ
  refine ⟨A, D, hA, hD, k₀, fun k hk heven => ?_⟩
  obtain ⟨B, _, hB⟩ := hd k hk heven
  let q (j : ℕ) := scaleR μ (n j) (t j)
  let w (j : ℕ) := q j ^ 2
  let hw (j : ℕ) := sq_pos_of_pos (hq j)
  have hqTop : Tendsto q atTop atTop := (int_support_scale_bounds μ K hK n t hn ht hcmp).1
  have hwidth : Tendsto w atTop atTop := by
    simpa only [w, pow_two] using hqTop.atTop_mul_atTop₀ hqTop
  let epi (j : ℕ) (i : Fin k) := intChainAdjacentEpi μ (n j) (t j) (hq j) i
  have hepi (j : ℕ) (i : Fin k) : Measurable (epi j i) :=
    int_chain_measurable_adjacentEpi μ (n j) (t j) (hq j) i
  let layer (j : ℕ) (i : Fin k) : ProbabilityMeasure intEpiSpace :=
    ⟨P.map (epi j i), (Measure.isProbabilityMeasure_map_iff (hepi j i).aemeasurable).2
    inferInstance⟩
  have hlayer (i : Fin k) : Tendsto (fun j => layer j i) atTop (𝓝 L) := by
    apply h_int_tendsto_translated_strip_law F P hP μ n n t
      (fun j => (i : ℕ) * n j) hq hwidth L Ldisc (fun j => layer j i) hmap _ hlim
    intro j
    change P.map (epi j i) = _
    unfold epi intChainAdjacentEpi
    rw [add_mul, one_mul]
  let ν (j : ℕ) := ProbabilityMeasure.pi (layer j)
  have hν : Tendsto ν atTop (𝓝 (ProbabilityMeasure.pi fun _ : Fin k => L)) := by
    let : MetricSpace intEpiSpace := TopologicalSpace.metrizableSpaceMetric _
    exact ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hlayer)
  have hjoint (j : ℕ) :
      P.map (fun ω i => epi j i ω) = (ν j : Measure (Fin k → intEpiSpace)) :=
    h_int_gridEpi_joint_law F P hP μ (t j) (symmSecant μ (t j) (w j / n j)) (q j) (w j)
      (hq j) (hw j) k (fun i => (i : ℕ) * n j) (fun i => ((i : ℕ) + 1) * n j)
      (int_chain_adjacent_disjoint (n j) k)
  let r (j : ℕ) := intSpace (t j) (w j) (hw j) ((k : ℤ) * n j)
    (round ((k : ℝ) * n j * t j))
  have hr : Tendsto r atTop (𝓝 0) := int_chain_terminal_tendsto_zero n t w hw hwidth k
  refine (ENNReal.ofReal_le_ofReal (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)).trans
    (int_chain_measure_of_moving_endpoint γ A D B L ν hν r hr ?_ hsupport)
  let S (j : ℕ) := {E : Fin k → intEpiSpace |
    (r j, E) ∈ intEpiIntervalChain k γ (A * Real.sqrt k) (D * k) (-B) B}
  have hS (j : ℕ) : IsClosed (S j) :=
    (int_isClosed_epiIntervalChain _ _ _ _ _ _).preimage (continuous_const.prodMk continuous_id)
  filter_upwards [hB] with j hj
  change _ ≤ (ν j : Measure (Fin k → intEpiSpace)) (S j)
  rw [← hjoint j, Measure.map_apply (Measurable.of_eval (hepi j)) (hS j).measurableSet]
  refine hj.trans (measure_mono ?_)
  rintro ω ⟨u, z, a, hu, hu', ha, hcells, hvar, hstep, hsum⟩
  let x (i : Fin (k + 1)) := intSpace (t j) (w j) (hw j) ((i : ℕ) * n j) (u i)
  have hx : x 0 = 0 := by
    simp [x, hu, intSpace, scCoordY, vtx]
  have hx' : x (Fin.last k) = r j := by
    simp only [x, r, Fin.val_last, hu']
  exact ⟨x, z, a, hx, hx', ha, hcells, hvar,
    fun i => ⟨abs_le.mp (hstep i).1, (hstep i).2⟩, hsum⟩

end FPPLattice
