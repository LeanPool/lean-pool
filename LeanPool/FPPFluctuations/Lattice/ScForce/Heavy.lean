/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ScForceCov
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.ScForce.Crossing
import LeanPool.FPPFluctuations.Lattice.ScForce.TubeGeometry
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The tube event supplies a linear number of distinct heavy coordinates (scales.tex 608–624). -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem scForce_heavyCount_le_sum {u y z : Vertex 1}
    (γ : (latticeGraph 1).Walk 0 z) (q : (latticeGraph 1).Walk u y)
    (hq : q.IsSubwalk γ) (hp : γ.IsPath) {ω : Config 1}
    (hc : walkCost ω γ = passageTime ω 0 z) (v : ℝ≥0) (E : Finset (Edge 1))
    (hE : ∀ e : Edge 1, (∀ x ∈ e.val, x ∈ q.support) → e ∈ E) :
    (heavyCount v ω q : ℝ) ≤
      ∑ e ∈ E, (scHeavyGeodesicEdge v z e).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  have hqp := SimpleGraph.Walk.isPath_of_isSubwalk hq hp
  have hh := walkCost_bumpConfig v ω q
  rw [walkCost_eq_sum_walkEdgeFinset _ q hqp, walkCost_eq_sum_walkEdgeFinset _ q hqp] at hh
  have he (e : Edge 1) :
      ((bumpConfig v ω e : ℝ≥0) : ℝ) = ω e + if v ≤ ω e then 1 else 0 := by
    by_cases h : v ≤ ω e <;> simp [bumpConfig, bumpWeight, h]
  simp_rw [he] at hh
  rw [Finset.sum_add_distrib] at hh
  have hsum : (heavyCount v ω q : ℝ) =
      ∑ e ∈ walkEdgeFinset q, (if v ≤ ω e then 1 else 0 : ℝ) := by linarith only [hh]
  rw [hsum]
  have hmem {e : Edge 1} (he' : e ∈ walkEdgeFinset q) : e.val ∈ q.edges := by
    rw [walkEdgeFinset, List.mem_toFinset, List.mem_map] at he'
    obtain ⟨d, hd, rfl⟩ := he'
    exact List.mem_map.mpr ⟨d, hd, rfl⟩
  have hsub : walkEdgeFinset q ⊆ E := by
    intro e he'
    apply hE e
    intro x hx
    exact SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr
      (Or.inr ⟨e.val, hmem he', hx⟩)
  calc
    _ ≤ ∑ e ∈ walkEdgeFinset q, (scHeavyGeodesicEdge v z e).indicator (fun _ => (1 : ℝ)) ω := by
      apply Finset.sum_le_sum
      intro e he'
      by_cases h : v ≤ ω e
      · have hw : ω ∈ scHeavyGeodesicEdge v z e := ⟨h, γ, hp, hc, hq.edges_subset (hmem he')⟩
        simp [h, Set.indicator_of_mem hw]
      · simp only [ite_eq_right h]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem scForce_eventually_quad_mul_exp_le (K c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * (n : ℝ) ^ 2 * Real.exp (-(c * n)) ≤ 1 / 4 := by
  have ht : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).const_mul (K / c ^ 2)
  have he : Tendsto (fun n : ℕ => K * (n : ℝ) ^ 2 * Real.exp (-(c * n))) atTop (𝓝 0) := by
    convert h using 1
    · ext n
      simp only [Function.comp_apply]
      field_simp
    · simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  exact ⟨N, fun n hn => (hN n hn).le⟩

private theorem scForce_tube_size_bounds (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ t : ℝ, |t| ≤ 2 →
      let w := scWidth μ n t (envelopeB μ ρ 1 n t)
      1 ≤ C₀ * w ∧ w ≤ D * n := by
  obtain ⟨a, ha, hW⟩ := scWidth_bounds μ hρ hρ'.le
  obtain ⟨_, D, _, hD, hQ⟩ := envelopeB_bounds μ hρ hρ'.le
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ρ) atTop atTop :=
    (tendsto_rpow_atTop hρ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hpow.const_mul_atTop (mul_pos hC₀ (mul_pos ha ha))).eventually_ge_atTop (1 : ℝ))
  refine ⟨D ^ 2, sq_pos_of_pos hD, max 1 N, le_max_left _ _, ?_⟩
  intro n hn t ht
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 N).trans hn
  have ht' : |t| ≤ 4 := ht.trans (by norm_num)
  let Q := envelopeB μ ρ 1 n t
  let w := scWidth μ n t Q
  obtain ⟨hl, hw, hsq, _⟩ := hW n 1 t (by exact_mod_cast hn₁) le_rfl ht'
  simp only [one_pow, mul_one, one_mul] at hl hsq
  change a * (n : ℝ) ^ ρ ≤ Q at hl
  change a * Q ≤ w at hw
  change w ≤ Q ^ 2 at hsq
  have hQ₀ : 0 ≤ Q := (mul_nonneg ha.le (Real.rpow_nonneg (by positivity) _)).trans hl
  have hQu : Q ≤ D * Real.sqrt n := by
    simpa only [one_pow, mul_one] using (hQ t ht' 1 n le_rfl hn₁).2
  constructor
  · have hsize := hN n ((le_max_right 1 N).trans hn)
    calc
      1 ≤ (C₀ * (a * a)) * (n : ℝ) ^ ρ := hsize
      _ = C₀ * (a * (a * (n : ℝ) ^ ρ)) := by ring
      _ ≤ C₀ * w := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hl ha.le).trans hw) hC₀.le
  · calc
      w ≤ Q ^ 2 := hsq
      _ ≤ (D * Real.sqrt n) ^ 2 := pow_le_pow_left₀ hQ₀ hQu 2
      _ = D ^ 2 * n := by rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- A deterministic tube captures a linear number of heavy geodesic coordinates with probability
at least one half. -/
theorem sc_exists_tube_heavy_edges_of_fewHeavy_of_inputs
    (h_sc_tube_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ)
        (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2),
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 →
          ENNReal.ofReal (3 / 4) ≤ P {ω | ∀ γ : (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) *
          t))),
            walkCost ω γ = passageTime ω 0 (vtx n (round ((n : ℝ) * t))) →
            ∀ q ∈ γ.support, 0 ≤ q.1 → q.1 ≤ n →
              |(q.2 0 : ℝ) - t * q.1| ≤ C₀ * scWidth μ n t (envelopeB μ ρ 1 n t)})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (v : ℝ≥0) (θ c₁ C₁ : ℝ) (hθ : 0 < θ) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hfew : ∀ (V : Finset (Vertex 1)) (m : ℕ), 1 ≤ m →
      P {ω | ∃ u ∈ V, ∃ (z : Vertex 1) (γ : (latticeGraph 1).Walk u z), γ.IsPath ∧
        m ≤ γ.length ∧ (heavyCount v ω γ : ℝ) < θ * γ.length} ≤
          ENNReal.ofReal (C₁ * V.card * Real.exp (-(c₁ * m)))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 2 →
      ∀ n : ℕ, n₀ ≤ n →
        let w := scWidth μ n t (envelopeB μ ρ 1 n t)
        let z := vtx n (round ((n : ℝ) * t))
        ∃ E : Finset (Edge 1), (E.card : ℝ) ≤ C * n * w ∧
          ENNReal.ofReal (1 / 2) ≤ P {ω | c * n ≤
            ∑ e ∈ E, (scHeavyGeodesicEdge v z e).indicator (fun _ => (1 : ℝ)) ω} := by
  classical
  obtain ⟨C₀, hC₀, Nt, htube⟩ := h_sc_tube_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨D, hD, Ns, _hNs, hsize⟩ := scForce_tube_size_bounds μ hρ hρ' C₀ hC₀
  obtain ⟨Ne, hNe⟩ := scForce_eventually_quad_mul_exp_le (C₁ * (6 * C₀ * D)) (c₁ / 4)
    (div_pos hc₁ (by norm_num))
  refine ⟨θ / 4, 24 * C₀, div_pos hθ (by norm_num), mul_pos (by norm_num) hC₀,
    max 12 (max Nt (max Ns Ne)), by omega, ?_⟩
  intro t ht n hn
  have hn12 : 12 ≤ n := by omega
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let w := scWidth μ n t (envelopeB μ ρ 1 n t)
  let z := vtx n (round ((n : ℝ) * t))
  obtain ⟨hr, hw⟩ := hsize n (by omega) t ht
  have hw₀ : 0 ≤ w := nonneg_of_mul_nonneg_right (zero_le_one.trans hr) hC₀
  obtain ⟨V, hV, hcardV⟩ := scForce_exists_tube_vertices n t (C₀ * w) (mul_nonneg hC₀.le hw₀)
  obtain ⟨E, hcardE, hE⟩ := scForce_exists_internal_edges V
  have hV' : (V.card : ℝ) ≤ 6 * C₀ * n * w := calc
    _ ≤ (n + 1) * (2 * (C₀ * w) + 1) := hcardV
    _ ≤ (2 * n) * (3 * (C₀ * w)) :=
      mul_le_mul (by linarith only [hn₁]) (by linarith only [hr]) (by positivity) (by positivity)
    _ = _ := by ring
  refine ⟨E, ?_, ?_⟩
  · have he : (E.card : ℝ) ≤ (V.card : ℝ) * 4 := by exact_mod_cast hcardE
    linarith only [he, hV']
  let m := n / 3
  have hm₁ : 1 ≤ m := by dsimp [m]; omega
  have hmn : (n : ℝ) / 4 ≤ (m : ℝ) := by
    have hh : n ≤ 4 * m := by dsimp [m]; omega
    have hh' : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hh
    linarith only [hh']
  let A : Set (Config 1) := {ω | ∀ γ : (latticeGraph 1).Walk 0 z,
    walkCost ω γ = passageTime ω 0 z →
    ∀ q ∈ γ.support, 0 ≤ q.1 → q.1 ≤ n → |(q.2 0 : ℝ) - t * q.1| ≤ C₀ * w}
  let B : Set (Config 1) := {ω | ∃ u ∈ V, ∃ (y : Vertex 1) (q : (latticeGraph 1).Walk u y),
    q.IsPath ∧ m ≤ q.length ∧ (heavyCount v ω q : ℝ) < θ * q.length}
  have hA : ENNReal.ofReal (3 / 4) ≤ P A := htube n (by omega) t ht
  have hB : P B ≤ ENNReal.ofReal (1 / 4) := by
    refine (hfew V m hm₁).trans (ENNReal.ofReal_le_ofReal ?_)
    have hvlim : (V.card : ℝ) ≤ (6 * C₀ * D) * (n : ℝ) ^ 2 := calc
      _ ≤ 6 * C₀ * n * w := hV'
      _ ≤ 6 * C₀ * n * (D * n) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
    have hexp' : Real.exp (-(c₁ * (m : ℝ))) ≤ Real.exp (-(c₁ / 4 * n)) := by
      apply Real.exp_le_exp.mpr
      calc
        -(c₁ * (m : ℝ)) ≤ -(c₁ * ((n : ℝ) / 4)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hmn hc₁.le)
        _ = _ := by ring
    calc
      _ ≤ (C₁ * (6 * C₀ * D)) * (n : ℝ) ^ 2 * Real.exp (-(c₁ / 4 * n)) := by
        rw [mul_assoc C₁ (6 * C₀ * D)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hvlim hC₁.le) hexp'
          (Real.exp_pos _).le (by positivity)
      _ ≤ _ := hNe n (by omega)
  have hdiff : ENNReal.ofReal (1 / 2) ≤ P (A \ B) := by
    rw [show (1 / 2 : ℝ) = 3 / 4 - 1 / 4 by norm_num, ENNReal.ofReal_sub _ (by norm_num)]
    exact (tsub_le_tsub hA hB).trans le_measure_sdiff
  refine hdiff.trans (measure_mono_ae ?_)
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  filter_upwards [CurvatureVariance.Infra.Geodesics.ae_exists_isPath_walkCost_eq_passageTime
    le_rfl F hW.2 P hP] with ω hgeo hω
  obtain ⟨γ, hp, hc⟩ := hgeo 0 z
  let a := (n : ℤ) / 4
  let b := 3 * (n : ℤ) / 4
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hab : a < b := by dsimp [a, b]; omega
  have hb : b ≤ (n : ℤ) := by dsimp [b]; omega
  obtain ⟨u, y, q, hq, hu, hy, hbox⟩ :=
    scForce_exists_column_subwalk γ (show (0 : Vertex 1).1 ≤ a from ha) hab
      (show b ≤ z.1 from hb)
  have hqV (x : Vertex 1) (hx : x ∈ q.support) : x ∈ V := by
    have h₀ := ha.trans (hbox x hx).1
    have h₁ := (hbox x hx).2.trans hb
    exact (hV x).2 ⟨h₀, h₁, hω.1 γ hc x (hq.support_subset hx) h₀ h₁⟩
  have hlength : m ≤ q.length := by
    have hl := l1Dist_le_length q
    unfold l1Dist at hl
    have hdist : m ≤ (u.1 - y.1).natAbs := by
      rw [hu, hy]
      dsimp [a, b, m]
      omega
    omega
  have hh : θ * q.length ≤ (heavyCount v ω q : ℝ) := by
    by_contra! h
    exact hω.2 ⟨u, hqV u q.start_mem_support, y, q,
      SimpleGraph.Walk.isPath_of_isSubwalk hq hp, hlength, h⟩
  have hlr : (m : ℝ) ≤ (q.length : ℝ) := by exact_mod_cast hlength
  calc
    _ = θ * ((n : ℝ) / 4) := by ring
    _ ≤ θ * q.length := mul_le_mul_of_nonneg_left (hmn.trans hlr) hθ.le
    _ ≤ (heavyCount v ω q : ℝ) := hh
    _ ≤ _ := scForce_heavyCount_le_sum γ q hq hp hc v E
      (fun e he => hE e fun x hx => hqV x (he x hx))

end FPPLattice

end
