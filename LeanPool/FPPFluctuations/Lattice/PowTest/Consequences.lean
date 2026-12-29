/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowTest.Certificate
import LeanPool.FPPFluctuations.Lattice.LocTest.Square
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! The shell test certifies free and strip comparisons in every field. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem pow_box_mono {x z : Vertex 1} {r R : ℕ} (h : r ≤ R)
    (hz : z ∈ stripCompareBox x r) : z ∈ stripCompareBox x R := by
  obtain ⟨hl, hr⟩ := pow_mem_box_iff.mp hz
  have hh : (r : ℤ) ≤ R := by exact_mod_cast h
  exact pow_mem_box_iff.mpr ⟨hl.trans hh, hr.trans hh⟩

private theorem pow_adj_mem_box_succ {x a b : Vertex 1} {R : ℕ}
    (h : (latticeGraph 1).Adj a b) (ha : a ∈ stripCompareBox x R) :
    b ∈ stripCompareBox x (R + 1) := by
  have hstep := (latticeGraph_adj_iff a b).mp h
  change |a.1 - b.1| + |a.2 0 - b.2 0| = 1 at hstep
  obtain ⟨ha₁, ha₂⟩ := pow_mem_box_iff.mp ha
  have h₁ : |b.1 - a.1| ≤ 1 := by rw [abs_sub_comm]; linarith [abs_nonneg (a.2 0 - b.2 0)]
  have h₂ : |b.2 0 - a.2 0| ≤ 1 := by rw [abs_sub_comm]; linarith [abs_nonneg (a.1 - b.1)]
  refine pow_mem_box_iff.mpr ⟨?_, ?_⟩
  · have hh := abs_sub_le b.1 a.1 x.1
    push_cast
    linarith
  · have hh := abs_sub_le (b.2 0) (a.2 0) (x.2 0)
    push_cast
    linarith

private theorem pow_shell_prefix {x u v : Vertex 1} {R : ℕ}
    (p : (latticeGraph 1).Walk u v) (hu : u ∈ stripCompareBox x R)
    (hex : ∃ z ∈ p.support, z ∉ stripCompareBox x R) :
    ∃ j : ℕ, p.getVert j ∉ stripCompareBox x R ∧
      ∀ z ∈ (p.take j).support, z ∈ stripCompareBox x (R + 1) := by
  classical
  have hhit : ∃ i : ℕ, i ≤ p.length ∧ p.getVert i ∉ stripCompareBox x R := by
    obtain ⟨z, hz, hout⟩ := hex
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    exact ⟨i, hi, hout⟩
  let j := Nat.find hhit
  obtain ⟨hj, hout⟩ : j ≤ p.length ∧ p.getVert j ∉ stripCompareBox x R := Nat.find_spec hhit
  have hbefore (i : ℕ) (hi : i < j) : p.getVert i ∈ stripCompareBox x R := by
    by_contra h
    exact Nat.find_min hhit hi ⟨hi.le.trans hj, h⟩
  have hjpos : 0 < j := by
    by_contra! h
    exact hout (by simpa [Nat.eq_zero_of_le_zero h] using hu)
  have hprev : j - 1 + 1 = j := by omega
  have hadj := p.adj_getVert_succ (i := j - 1) (show j - 1 < p.length by omega)
  rw [hprev] at hadj
  have houter := pow_adj_mem_box_succ hadj (hbefore (j - 1) (by omega))
  refine ⟨j, hout, ?_⟩
  intro z hz
  obtain ⟨i, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  rw [Walk.take_getVert]
  rcases (min_le_left j i).lt_or_eq with h | h
  · exact pow_box_mono (Nat.le_succ _) (hbefore _ h)
  · rwa [h]

theorem powLocalTest_squareTime_eq_passageTime {μ : PtNorm 1} {n r K : ℕ}
    {x u v : Vertex 1} {A δ : ℝ} {ω : Config 1}
    (hK : 1 ≤ K) (h : PowLocalTest μ n x r K A δ ω)
    (hu : u ∈ stripCompareBox x r) (hv : v ∈ stripCompareBox x r) :
    squareTime 1 x (K * r + 1) n false ω u v = passageTime ω u v := by
  apply le_antisymm _ (passageTime_le_squareTime 1 x (K * r + 1) n false ω u v)
  have hinside := (h.1 u hu v hv).2.1
  have hwalk (p : (latticeGraph 1).Walk u v) :
      squareTime 1 x (K * r + 1) n false ω u v ≤ (walkCost ω p : ℝ≥0∞) := by
    by_cases hp : ∀ z ∈ p.support, z ∈ stripCompareBox x (K * r + 1)
    · refine squareTime_le_walkCost ω p (fun z hz => ?_) (by simp)
      exact_mod_cast pow_mem_box_iff_inTestSquare.mp (hp z hz)
    · push Not at hp
      have hR : r ≤ K * r := by simpa using Nat.mul_le_mul_right r hK
      obtain ⟨j, hout, htake⟩ := pow_shell_prefix p (pow_box_mono hR hu)
        (let ⟨z, hz, hzout⟩ := hp
         ⟨z, hz, fun hz' => hzout (pow_box_mono (Nat.le_succ _) hz')⟩)
      have hs := h.2.1 u hu (p.getVert j) (htake _ (p.take j).end_mem_support) hout
      have hcost := squareTime_le_walkCost (strip := false) (N := (n : ℤ)) ω (p.take j)
        (fun z hz => pow_mem_box_iff_inTestSquare.mp (htake z hz)) (by simp)
      push_cast at hcost
      exact hinside.trans (hs.trans (hcost.trans (ENNReal.coe_le_coe.mpr
        (NNReal.coe_le_coe.mp (locTest_real_walkCost_take_le ω p j)))))
  by_contra! hlt
  obtain ⟨t, hpass, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hpass' := ENNReal.coe_lt_coe.mp hpass
  obtain ⟨p, hp⟩ := exists_walkCost_lt ω u v (tsub_pos_of_lt hpass')
  rw [add_tsub_cancel_of_le hpass'.le] at hp
  exact ht.not_ge ((hwalk p).trans (ENNReal.coe_le_coe.mpr hp.le))

theorem powLocalTest_passageTime_bounds {μ : PtNorm 1} {n r K : ℕ}
    {x u v : Vertex 1} {A δ : ℝ} {ω : Config 1}
    (hK : 1 ≤ K) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (h : PowLocalTest μ n x r K A δ ω)
    (hu : u ∈ stripCompareBox x r) (hv : v ∈ stripCompareBox x r) :
    |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤ A * δ * r ∧
      (InStrip 0 n u → InStrip 0 n v → 10 * δ * r ≤ n →
        |(stripTime 0 n ω u v).toReal - μ.val (point v - point u)| ≤ A * δ * r) := by
  have hf := (h.1 u hu v hv).2.2
  rw [powLocalTest_squareTime_eq_passageTime hK h hu hv, ENNReal.coe_toReal] at hf
  refine ⟨hf, fun hus hvs hn => ?_⟩
  have hupper := (stripTime_le_squareTime 1 x (K * r + 1) n ω u v).trans
    ((h.2.2 u hu v hv hus hvs).2 hn)
  have hfin := hupper.trans_lt ENNReal.ofReal_lt_top
  have hlow := ENNReal.toReal_mono hfin.ne (passageTime_le_stripTime 0 n ω u v)
  rw [ENNReal.coe_toReal] at hlow
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
  rw [ENNReal.toReal_ofReal (add_nonneg (apply_nonneg μ.val _) (by positivity))] at hreal
  exact abs_le.mpr ⟨(abs_le.mp hf).1.trans (sub_le_sub_right hlow _), by linarith only [hreal]⟩

end FPPLattice
