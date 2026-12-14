/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorContact.Routes
import LeanPool.FPPFluctuations.Lattice.CorContact.Axis
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorContact.Radius
import LeanPool.FPPFluctuations.Lattice.CorChart.Geodesic
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.Crude.ContactIntegral
import LeanPool.FPPFluctuations.Lattice.Crude.ContactMass
import LeanPool.FPPFluctuations.Lattice.ThmD
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Cubic preliminary growth of the contact mass at fixed width and finite starts. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem cor_contact_volume_le {k N : ℤ} {S T : Finset ℤ} {G H f : ℤ → ℝ}
    {ω : Config 1} {h u v : ℝ} (B : Finset (Vertex 1))
    (hB : ∀ c p, corContact k N S T G H f h c ω p → p ∈ B)
    (hband : ∀ c p, corContact k N S T G H f h c ω p → |u - v - c| ≤ 3 * h) :
    (∑' p : Vertex 1, volume {c : ℝ | corContact k N S T G H f h c ω p}) ≤
      (B.card : ℝ≥0∞) * ENNReal.ofReal (6 * h) := by
  classical
  have hv (p : Vertex 1) : volume {c : ℝ | corContact k N S T G H f h c ω p} ≤
      ENNReal.ofReal (6 * h) := by
    refine (measure_mono (t := Icc (u - v - 3 * h) (u - v + 3 * h)) ?_).trans ?_
    · intro c hc
      obtain ⟨hl, hr⟩ := abs_le.mp (hband c p hc)
      exact ⟨by linarith only [hr], by linarith only [hl]⟩
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  rw [tsum_eq_sum (s := B) (fun p hp => ?_)]
  · calc
      _ ≤ ∑ _p ∈ B, ENNReal.ofReal (6 * h) := Finset.sum_le_sum fun p _ => hv p
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · have he : {c : ℝ | corContact k N S T G H f h c ω p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun c hc => hp (hB c p hc)
    rw [he, measure_empty]

theorem corContactMass_le_poly (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (k N : ℤ) (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (hST : corOrderedOffers S T G H (corVertical μ k - κ))
    (hf : ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 1 ≤ h →
      corContactMass P k N S T G H f h ≤ ENNReal.ofReal (C * (1 + h) ^ 3) := by
  classical
  obtain ⟨hS, hT⟩ := corOrderedOffers_nonempty hST
  by_cases hk₀ : k = 0
  · subst k
    let K : StripCompetition := ⟨N, S, T, G, H, f⟩
    obtain ⟨C, hC, hbound⟩ := exists_contactMass_le_cubic_of_vertical_gap
      F hexp hzero P hP μ hμ κ hκ N hN (S.card + T.card)
    refine ⟨C, hC, fun h hh => ?_⟩
    have hm := corContactMass_zero_chart_eq F hexp hzero P hP μ hμ κ hκ K hN hS hT hf
      h (zero_le_one.trans hh)
    change corContactMass P 0 N S T G H f h = K.contactMass P h at hm
    rw [hm]
    exact hbound K rfl hS hT le_rfl (cor_contact_zero_vertical μ ▸ hf) h hh
  obtain ⟨R, _, hR, _, hrad⟩ := cor_contact_exists_radius F hexp hzero P hP μ hμ κ hκ k hk
  have hN₀ : 0 ≤ N := by omega
  have hNR : 0 ≤ (N : ℝ) := by exact_mod_cast hN₀
  let L := 2 * R * ((N : ℝ) + 4) + 3
  let C := 6 * L ^ 2 * R * ((S.card : ℝ) + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro h hh
  have hh₀ := zero_le_one.trans hh
  let A := L ^ 2 * (1 + h) ^ 2 * (6 * h)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  choose Y hYm hYone _ hYmom hYae using
    fun i : ℤ => hrad N hN (corVtx k 0 i) (cor_contact_inStrip_left hN₀ i)
  have hAll := ae_all_iff.mpr hYae
  have hg := ae_cor_cost_ball_finite_and_timeIn_attained F
    hzero P hP
  have ht := ae_corContact_exits F hexp hzero P hP μ hμ κ hκ k N hk hN f hf
  have hlags : ∀ᵐ ω ∂P, (∑' p : Vertex 1, volume {c : ℝ | corContact k N S T G H f h c ω p}) ≤
      ∑ i ∈ S, ENNReal.ofReal A * ENNReal.ofReal (Y i ω ^ 2) := by
    filter_upwards [hAll, hg, ht] with ω hrω hgω htω
    have hg' (x y : Vertex 1) (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y) :
        ∃ γ : (latticeGraph 1).Walk x y, corWalkIn (corStripEdges k 0 N) γ ∧
          (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω x y := by
      obtain ⟨γ, _, hs, hc⟩ := hgω.2 _ _ _ (corTime_lt_top hk (by simpa using hN) ω hx hy)
      exact ⟨γ, hs, hc⟩
    have ht' (x : Vertex 1) (hx : corInStrip k 0 N x) :
        ∃ (j : ℤ) (γ : (latticeGraph 1).Walk x (corVtx k N j)),
          corWalkIn (corStripEdges k 0 N) γ ∧
            corExit k N f ω x = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) := by
      obtain ⟨j, γ, _, hs, he⟩ := htω x hx
      exact ⟨j, γ, hs, he⟩
    have hne (z : Vertex 1) (hz : corInStrip k 0 N z) : corExit k N f ω z ≠ ⊥ := by
      obtain ⟨_, _, _, he⟩ := ht' z hz
      rw [he]
      exact EReal.coe_ne_bot _
    obtain ⟨_, _, _, _, _, _, h₁⟩ := exists_corFamilyBest_eq_route ω hS G f 0
      (fun i _ => htω _ (cor_contact_inStrip_left hN₀ i))
    obtain ⟨_, _, _, _, _, _, h₂⟩ := exists_corFamilyBest_eq_route ω hT H f 0
      (fun i _ => htω _ (cor_contact_inStrip_left hN₀ i))
    let B (i : ℤ) := stripCompareBox (corVtx k 0 i) ⌈R * ((N : ℝ) + 3 * h + Y i ω)⌉₊
    have hcover (c : ℝ) (p : Vertex 1) (hp : corContact k N S T G H f h c ω p) :
        p ∈ S.biUnion B := by
      obtain ⟨x, _, hx, _, hd, _, htype, _⟩ := hp.2.2
      obtain ⟨i, hi, j, γ, hs, hpγ, hnear⟩ := corContact_witness_route hN₀ ω hp hx hd
        (show corArrivalMin k N (↑S) (↑T) G H c ω x = _ from min_eq_left htype.le)
        (htype.trans_le le_top) hg' (ht' _ hp.1)
      obtain ⟨l, δ, hδ, he⟩ := ht' _ (cor_contact_inStrip_left hN₀ i)
      have htest : corBest k N (↑S) (↑T) G H f c ω ≤
          (((G i + 0) + (walkCost ω δ : ℝ) + f l : ℝ) : EReal) := by
        rw [corBest_eq_min_familyBest k N hN₀ S T G H f c ω hne]
        exact (min_le_left _ _).trans (corFamilyBest_le_route ω G f 0 hi hδ)
      have hcost : (((walkCost ω γ : ℝ) + f j : ℝ) : EReal) ≤
          corExit k N f ω (corVtx k 0 i) + ((3 * h : ℝ) : EReal) := by
        have hreal := hnear.trans (add_le_add_left htest _)
        rw [he, ← EReal.coe_add, EReal.coe_le_coe_iff]
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hreal
        linarith only [hreal]
      have hbound := ((hrω i f hf).2.2 (3 * h) (by linarith) j γ hs hcost).2 p hpγ
      exact Finset.mem_biUnion.mpr ⟨i, hi, stripCompare_mem_box (hbound.trans (Nat.le_ceil _))⟩
    refine (cor_contact_volume_le _ hcover (fun c p hp =>
      corContact_band_of_familyBest hN₀ ω h₁ h₂ hp hg' ht')).trans ?_
    have hcards : ((S.biUnion B).card : ℝ≥0∞) ≤ ∑ i ∈ S, ((B i).card : ℝ≥0∞) := by
      exact_mod_cast (Finset.card_biUnion_le : (S.biUnion B).card ≤ ∑ i ∈ S, (B i).card)
    refine (mul_le_mul_left hcards _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcard := crude_card_radius_box_le (corVtx k 0 i) hR.le hNR hh₀ (hYone i ω)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (L ^ 2 * (1 + h) ^ 2 * Y i ω ^ 2) * (6 * h) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by dsimp [A]; ring
  rw [corContactMass_eq_lintegral P k N S T G H f h]
  refine (lintegral_mono_ae hlags).trans ?_
  have hmeas (i : ℤ) : Measurable (fun ω => ENNReal.ofReal (Y i ω ^ 2)) :=
    (hYm i |>.pow_const 2).ennreal_ofReal
  rw [lintegral_finsetSum (f := fun i ω => ENNReal.ofReal A * ENNReal.ofReal (Y i ω ^ 2))
    _ (fun i _ => measurable_const.mul (hmeas i))]
  simp_rw [lintegral_const_mul _ (hmeas _)]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ S) => mul_le_mul_right (hYmom i) _)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((S.card : ℝ) + 1) * (A * R) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      zero_le_one) (by positivity)
    _ = C * ((1 + h) ^ 2 * h) := by dsimp [A, C]; ring
    _ ≤ _ := by
      rw [show (1 + h) ^ 3 = (1 + h) ^ 2 * (1 + h) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
        (by dsimp [C]; positivity)


end FPPLattice
