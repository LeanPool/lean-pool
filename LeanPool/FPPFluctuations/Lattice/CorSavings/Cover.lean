/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCover
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A fixed cover of positive probability for walks carrying many heavy edges. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

/-- The event of a short cheap path with many heavy steps and edges in the given set. -/
def corSavingsPaths (w : Vertex 1) (v : ℝ≥0) (length heavy cost : ℝ)
    (A : Set (Edge 1)) : Set (Config 1) :=
  {ω | ∃ γ : (latticeGraph 1).Walk 0 w, γ.IsPath ∧ (γ.length : ℝ) ≤ length ∧
    heavy ≤ (heavyCount v ω γ : ℝ) ∧ (walkCost ω γ : ℝ) ≤ cost ∧ corWalkIn A γ}

theorem corSavingsPaths_measurable (w : Vertex 1) (v : ℝ≥0) (length heavy cost : ℝ)
    (A : Set (Edge 1)) : MeasurableSet (corSavingsPaths w v length heavy cost A) := by
  classical
  have he (γ : (latticeGraph 1).Walk 0 w) :
      Measurable (fun ω : Config 1 => (heavyCount v ω γ : ℝ)) := by
    have hh := ((measurable_walkCost γ).coe_nnreal_real.comp
      (measurable_bumpConfig v)).sub (measurable_walkCost γ).coe_nnreal_real
    convert hh using 1
    ext ω
    change (heavyCount v ω γ : ℝ) = (walkCost (bumpConfig v ω) γ : ℝ) - walkCost ω γ
    rw [walkCost_bumpConfig]
    ring
  have heq : corSavingsPaths w v length heavy cost A = ⋃ γ : (latticeGraph 1).Walk 0 w,
      {ω | γ.IsPath ∧ (γ.length : ℝ) ≤ length ∧ heavy ≤ (heavyCount v ω γ : ℝ) ∧
        (walkCost ω γ : ℝ) ≤ cost ∧ corWalkIn A γ} := by
    ext ω
    simp only [corSavingsPaths, mem_ofPred_eq, mem_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun γ => ?_
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_le measurable_const (he γ)).inter
      ((measurableSet_le (measurable_walkCost γ).coe_nnreal_real measurable_const).inter
        (MeasurableSet.const _))))

private theorem corSavings_finite_pigeonhole {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (I : Finset ι) (E : ι → Set Ω) {m : ℝ≥0∞}
    (hm : 0 < m) (hmt : m ≠ ⊤) (h : m ≤ P (⋃ i ∈ I, E i)) :
    ∃ i ∈ I, m / (I.card : ℝ≥0∞) ≤ P (E i) := by
  classical
  have hI : I.Nonempty := by
    by_contra! hI
    rw [hI] at h
    simp [not_le_of_gt hm] at h
  have hc : (I.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hI.card_pos.ne'
  by_contra! hn
  have hd : m / (I.card : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top hmt hc
  have hh (i : ι) (hi : i ∈ I) : P (E i) ≠ ⊤ := ne_top_of_lt (hn i hi)
  have hsum : (∑ i ∈ I, P (E i)).toReal < (∑ _i ∈ I, m / (I.card : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_sum hh, ENNReal.toReal_sum (fun _ _ => hd)]
    exact Finset.sum_lt_sum_of_nonempty hI fun i hi => (ENNReal.toReal_lt_toReal (hh i hi) hd).mpr
      (hn i hi)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ENNReal.div_mul_cancel hc (by simp)] at hsum
  have ht := h.trans (measure_biUnion_finset_le I E)
  exact (not_lt_of_ge (ENNReal.toReal_mono ((ENNReal.sum_ne_top.mpr hh)) ht)) hsum

theorem corSavings_exists_fixed_cover
    {P : Measure (Config 1)} {w : Vertex 1} {v : ℝ≥0} {length heavy cost C η : ℝ}
    (n : ℕ+) (cover : ℕ → Finset (Finset (Edge 1)))
    (hcover : ∀ j, let s : ℝ := n.val / (2 : ℝ) ^ j
      (n.val : ℝ) ^ (1 / 10 : ℝ) ≤ s → s ≤ (n.val : ℝ) ^ (1 / 5 : ℝ) →
      ((cover j).card : ℝ) ≤ Real.exp (C * (n.val / s) * Real.log (C / η)) ∧
        ∀ A ∈ cover j, (A.card : ℝ) ≤ C * n.val * η * s)
    (hpath : ∀ γ : (latticeGraph 1).Walk 0 w, (γ.length : ℝ) ≤ length →
      ∃ j, let s : ℝ := n.val / (2 : ℝ) ^ j
        (n.val : ℝ) ^ (1 / 10 : ℝ) ≤ s ∧ s ≤ (n.val : ℝ) ^ (1 / 5 : ℝ) ∧
          ∃ A ∈ cover j, corWalkIn (↑A) γ)
    (hm : (2 : ℝ≥0∞)⁻¹ ≤ P (corSavingsPaths w v length heavy cost univ)) :
    ∃ (s : ℝ) (A : Finset (Edge 1)),
      (n.val : ℝ) ^ (1 / 10 : ℝ) ≤ s ∧ s ≤ (n.val : ℝ) ^ (1 / 5 : ℝ) ∧
      (A.card : ℝ) ≤ C * n.val * η * s ∧
      ENNReal.ofReal (Real.exp (-(C * (n.val / s) * Real.log (C / η) +
        Real.log (2 * ((n.val : ℝ) + 1))))) ≤
        P (corSavingsPaths w v length heavy cost (↑A)) := by
  classical
  let s (j : ℕ) : ℝ := n.val / (2 : ℝ) ^ j
  let J := (Finset.range (n.val + 1)).filter fun j =>
    (n.val : ℝ) ^ (1 / 10 : ℝ) ≤ s j ∧ s j ≤ (n.val : ℝ) ^ (1 / 5 : ℝ)
  let E (A : Finset (Edge 1)) := corSavingsPaths w v length heavy cost (↑A)
  let D (j : ℕ) := ⋃ A ∈ cover j, E A
  have hn : (1 : ℝ) ≤ n.val := by exact_mod_cast n.pos
  have hle (j : ℕ) (hj : (n.val : ℝ) ^ (1 / 10 : ℝ) ≤ s j) : j < n.val + 1 := by
    have h₁ : 1 ≤ s j := (Real.one_le_rpow hn (by norm_num)).trans hj
    have h₂ : (2 : ℝ) ^ j ≤ n.val := by
      have hh := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mp h₁
      simpa only [one_mul] using hh
    have h₃ : (j : ℝ) < (2 : ℝ) ^ j := by
      exact_mod_cast (Nat.lt_two_pow_self (n := j))
    exact Nat.lt_succ_of_le (by exact_mod_cast (h₃.le.trans h₂))
  have hsub : corSavingsPaths w v length heavy cost univ ⊆ ⋃ j ∈ J, D j := by
    rintro ω ⟨γ, hγ, hlen, hv, hc, _⟩
    obtain ⟨j, hj₁, hj₂, A, hA, hin⟩ := hpath γ hlen
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle j hj₁), hj₁, hj₂⟩,
      mem_iUnion₂.mpr ⟨A, hA, γ, hγ, hlen, hv, hc, hin⟩⟩
  obtain ⟨j, hj, hjmass⟩ := corSavings_finite_pigeonhole P J D (by norm_num) (by norm_num)
    (hm.trans (measure_mono hsub))
  have hjc : J.card ≤ n.val + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hjmass' : (2 : ℝ≥0∞)⁻¹ / (n.val + 1 : ℝ≥0∞) ≤ P (D j) :=
    (ENNReal.div_le_div le_rfl (by exact_mod_cast hjc)).trans hjmass
  obtain ⟨A, hA, hmass⟩ := corSavings_finite_pigeonhole P (cover j) E
    (ENNReal.div_pos (by norm_num) (by simp)) (ENNReal.div_ne_top (by norm_num) (by positivity))
    hjmass'
  obtain ⟨_, hjlow, hjhigh⟩ := Finset.mem_filter.mp hj
  obtain ⟨hcard, hedge⟩ := hcover j hjlow hjhigh
  refine ⟨s j, A, hjlow, hjhigh, hedge A hA, ?_⟩
  refine le_trans ?_ hmass
  let B := C * (n.val / s j) * Real.log (C / η)
  have hnum : 0 < (2 : ℝ) * ((n.val : ℝ) + 1) := by positivity
  have hb : (↑(cover j).card : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp B) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  refine le_trans ?_ (ENNReal.div_le_div le_rfl hb)
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hnum,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ENNReal.ofReal_inv_of_pos hnum, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he : ENNReal.ofReal ((n.val : ℝ) + 1) = ((n.val : ℝ≥0∞) + 1) := by
    exact_mod_cast (ENNReal.ofReal_natCast (n.val + 1))
  rw [he, show ENNReal.ofReal 2 = 2 by norm_num]
  change ((ENNReal.ofReal (Real.exp B))⁻¹ * ((2 : ℝ≥0∞) * (n.val + 1))⁻¹) ≤ _
  apply le_of_eq
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  simp only [div_eq_mul_inv]
  exact mul_comm _ _

end FPPLattice
