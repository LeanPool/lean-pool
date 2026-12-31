/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorCount.Mark
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
import LeanPool.FPPFluctuations.Lattice.CorErase.Geometry
import LeanPool.FPPFluctuations.Lattice.CorErase.Starts
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorContact.Routes
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorPlanar
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Regular contacts near the terminal face have bounded chart diameter. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem corCount_terminal_exit {μ : PtNorm 1} {k N : ℤ} {ε C₀ κ : ℝ} {K₀ R : ℕ}
    {ω : Config 1} {p : Vertex 1} {f : ℤ → ℝ}
    (hk : |k| ≤ 1) (hN : 2 ≤ N) (hK₀ : 2 ≤ K₀) (hε : 0 ≤ ε) (hC₀ : 0 ≤ C₀)
    (hκε : 2 * ε ≤ κ) (hR : 1 ≤ R)
    (hf : ∀ i j : ℤ, |f i - f j| ≤ (corVertical μ k - κ) * |(i : ℝ) - j|)
    (hp : corInStrip k 0 N p) (hnear : N - corColumn k p ≤ 4 * (R : ℤ))
    (hreg : corRegularAbove μ k N ε C₀ K₀ ω p R)
    (ht : ∃ (j : ℤ) (γ : (latticeGraph 1).Walk p (corVtx k N j)), corWalkIn (corStripEdges k 0 N) γ
      ∧
      corExit k N f ω p = (((walkCost ω γ : ℝ) + f j : ℝ) : EReal)) :
    ∃ v : ℝ, corExit k N f ω p = (v : EReal) ∧
      |v - f (p.2 0)| ≤ 8 * (C₀ + ε + μ.val (pt2 1 0)) * R := by
  obtain ⟨j, γ, hγ, hv⟩ := ht
  let v : ℝ := (walkCost ω γ : ℝ) + f j
  refine ⟨v, hv, abs_le.mpr ⟨?_, ?_⟩⟩
  all_goals have hN₀ : 0 ≤ N := by omega
  all_goals have hH : (0 : ℝ) ≤ μ.val (pt2 1 0) := apply_nonneg _ _
  all_goals have hpcol : corColumn k p ≤ N := hp.2
  · let t := (j - p.2 0).natAbs
    let s := max (4 * R) t
    let q := corVtx k N j
    have hrs : R ≤ s := (by omega : R ≤ 4 * R).trans (le_max_left _ _)
    have hq : q ∈ corBox k p s := by
      change corRadius k (corVtx k N j - p) ≤ s
      rw [corErase_radius_vtx]
      exact max_le ((by omega : (N - corColumn k p).natAbs ≤ 4 * R).trans (le_max_left _ _))
        (le_max_right _ _)
    have hqp : corInStrip k 0 N q := cor_contact_inStrip_right hN₀ _
    have hb : p ∈ corBox k p s := by
      change corRadius k (p - p) ≤ s
      rw [corErase_radius_self]
      exact Nat.zero_le _
    have hlo := (corRegularAbove_time_bounds hk hK₀ hε hC₀ hreg hrs (hR.trans hrs) hb hq hp hqp).1
    have hw := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hγ)
    have hc := hlo.trans hw
    rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_le_coe_iff] at hc
    have hhe : |(q.2 0 : ℝ) - p.2 0| = (t : ℝ) := by
      rw [corVtx_height, ← Int.cast_sub, ← corErase_cast_natAbs]
    have hhor : |(corColumn k q : ℝ) - corColumn k p| ≤ 4 * (R : ℝ) := by
      rw [corColumn_corVtx, abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hpcol)]
      exact_mod_cast hnear
    have hm := corErase_vertical_le_norm_add μ k p q
    rw [hhe] at hm
    have ht' : |(j : ℝ) - p.2 0| = (t : ℝ) := hhe
    have hLip := (abs_le.mp (hf j (p.2 0))).1
    rw [ht'] at hLip
    have hsr : (s : ℝ) ≤ 4 * (R : ℝ) + t := by
      exact_mod_cast (show s ≤ 4 * R + t from max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
    dsimp only [v]
    linarith only [hc, hm, hLip, mul_le_mul_of_nonneg_left hhor hH,
      mul_le_mul_of_nonneg_left hsr (show 0 ≤ 2 * ε by positivity),
      mul_le_mul_of_nonneg_right hκε (Nat.cast_nonneg t),
      mul_nonneg hH (Nat.cast_nonneg R), mul_nonneg hC₀ (Nat.cast_nonneg R)]
  · let q := corVtx k N (p.2 0)
    have hq : q ∈ corBox k p (4 * R) := by
      change corRadius k (corVtx k N (p.2 0) - p) ≤ 4 * R
      rw [corErase_radius_vtx, sub_self, Int.natAbs_zero, max_zero]
      omega
    have hb : p ∈ corBox k p (4 * R) := by
      change corRadius k (p - p) ≤ 4 * R
      rw [corErase_radius_self]
      omega
    have hu := (corRegularAbove_time_bounds hk hK₀ hε hC₀ hreg
      (by omega : R ≤ 4 * R) (by omega : 1 ≤ 4 * R) hb hq hp
      (cor_contact_inStrip_right hN₀ _)).2
    have hu' := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hu
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)] at hu'
    have hV := (iInf_le (fun i : ℤ => (corTime k 0 N ω p (corVtx k N i) : EReal) +
      (f i : EReal)) (p.2 0)).trans (add_le_add_left hu' (f (p.2 0) : EReal))
    rw [← EReal.coe_add] at hV
    change corExit k N f ω p ≤ _ at hV
    rw [hv, EReal.coe_le_coe_iff] at hV
    push_cast at hV
    linarith only [hV, mul_nonneg hε (Nat.cast_nonneg R), mul_nonneg hH (Nat.cast_nonneg R)]

theorem corCount_lintegral_terminal_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (ε C₀ : ℝ) (K₀ : ℕ)
    (hε : 0 ≤ ε) (hκε : 2 * ε ≤ κ / 2) (hC₀ : 0 ≤ C₀) (hK₀ : 2 ≤ K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ), corOrderedOffers S T G H (corVertical μ k - κ) →
      (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
      ∀ (h : ℝ) (R : ℕ), 1 ≤ h → h ≤ R →
        (∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | corContact k N S T G H f h c ω p ∧
          corRegularAbove μ k N ε C₀ K₀ ω p R ∧ N - corColumn k p ≤ 4 * (R : ℤ)}) ≤
          ENNReal.ofReal (C * h * (R : ℝ) ^ 2) := by
  classical
  let H₀ := μ.val (pt2 1 0)
  have hH : 0 ≤ H₀ := apply_nonneg _ _
  let B := 8 * (C₀ + ε + H₀)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * B + 11 + 4 * H₀ + 8 * ε) / (κ / 2))
  have hM' := (div_lt_iff₀ (by positivity : 0 < κ / 2)).mp hM
  let W := max 4 M
  refine ⟨6 * (2 * (W : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro k N hk hN S T G H f hST hf h R hh hhR
  have hR : 1 ≤ R := by exact_mod_cast hh.trans hhR
  let E (p : Vertex 1) := {z : ℝ × Config 1 | corContact k N S T G H f h z.1 z.2 p ∧
    corRegularAbove μ k N ε C₀ K₀ z.2 p R ∧ N - corColumn k p ≤ 4 * (R : ℤ)}
  have hE (p : Vertex 1) : MeasurableSet (E p) :=
    (measurable_prodMk_left (measurableSet_corContact k N S T G H f p)).inter
      (((measurableSet_corRegularAbove μ k N ε C₀ K₀ p R).preimage measurable_snd).inter
        measurable_const.setOf)
  change (∫⁻ c : ℝ, ∑' p, P {ω | (c, ω) ∈ E p}) ≤ _
  rw [cor_lintegral_count_swap E hE]
  let Z := (2 * (W * R) + 1) ^ 2
  refine (lintegral_mono_ae (g := fun _ => (Z : ℝ≥0∞) * ENNReal.ofReal (6 * h)) ?_).trans ?_
  · filter_upwards [ae_corTime_le_arrival_diff_add_of_contact F hexp hzero P hP μ hμ κ hκ
        k N hk hN S T G H f hST hf,
      ae_corContact_band F hexp hzero P hP μ hμ κ hκ k N hk hN S T G H f hST hf,
      ae_corBest_eq_route_min F hexp hzero P hP μ hμ κ hκ k N hk hN S T
        (.inl (corOrderedOffers_nonempty hST).1) G H f hf,
      ae_corContact_exits F hexp hzero P hP μ hμ κ hκ k N hk hN f hf]
      with ω hplan ⟨u, v, _, _, hband⟩ hbest hexit
    have hlag (c : ℝ) (p : Vertex 1) (hp : (c, ω) ∈ E p) :
        c ∈ Icc (u - v - 3 * h) (u - v + 3 * h) := by
      have hp' : corContact k N S T G H f h c ω p ∧ _ := hp
      obtain ⟨hl, hu⟩ := abs_le.mp (hband h c p (by positivity) hp'.1)
      exact ⟨by linarith only [hu], by linarith only [hl]⟩
    rw [← show u - v + 3 * h - (u - v - 3 * h) = 6 * h by ring]
    refine cor_lintegral_count_le_band hlag fun c => ?_
    by_cases hex : ∃ p, (c, ω) ∈ E p
    · obtain ⟨p, hp⟩ := hex
      let hBfin := corBox_finite k p (W * R)
      refine ⟨hBfin.toFinset, ?_, ?_⟩
      · rw [← Set.ncard_eq_toFinset_card _ hBfin]
        exact corBox_ncard_le k p (W * R)
      intro q hq
      obtain ⟨hpc, hpr, hpn⟩ := hp
      obtain ⟨hqc, hqr, hqn⟩ := hq
      obtain ⟨a, b, ha, hb, hd⟩ := hplan h c p q hh hpc hqc
      have he (z : Vertex 1) (hz : corInStrip k 0 N z)
          (hn : N - corColumn k z ≤ 4 * (R : ℤ))
          (hr : corRegularAbove μ k N ε C₀ K₀ ω z R) :=
        corCount_terminal_exit hk hN hK₀ hε hC₀ (by linarith only [hκε, hκ]) hR hf hz hn hr
          (by obtain ⟨i, γ, _, hg, he⟩ := hexit z hz; exact ⟨i, γ, hg, he⟩)
      obtain ⟨vp, hvp, hap⟩ := he p hpc.1 hpn hpr
      obtain ⟨vq, hvq, haq⟩ := he q hqc.1 hqn hqr
      obtain ⟨_, _, _, _, _, _, _, hU⟩ := hbest c
      let V := corBest k N (↑S) (↑T) G H f c ω
      have hV := hU
      change V = _ at hV
      have hUreal : (V.toReal : EReal) = V := EReal.coe_toReal
        (by rw [hV]; exact EReal.coe_ne_top _) (by rw [hV]; exact EReal.coe_ne_bot _)
      have hcost (z : Vertex 1) (hz : corContact k N S T G H f h c ω z) (d w : ℝ)
          (hd : corArrivalMin k N (↑S) (↑T) G H c ω z = (d : EReal))
          (hw : corExit k N f ω z = (w : EReal)) :
          V.toReal ≤ d + w ∧ d + w ≤ V.toReal + h := by
        have hl := iInf_le (fun x : {x : Vertex 1 // corInStrip k 0 N x} =>
          corArrivalMin k N (↑S) (↑T) G H c ω x + corExit k N f ω x) ⟨z, hz.1⟩
        change V ≤ corArrivalMin k N (↑S) (↑T) G H c ω z + corExit k N f ω z at hl
        have hu := hz.2.1
        change _ ≤ V + (h : EReal) at hu
        rw [hd, hw, ← hUreal, ← EReal.coe_add, EReal.coe_le_coe_iff] at hl
        rw [hd, hw, ← hUreal, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
        exact ⟨hl, hu⟩
      let t := (q.2 0 - p.2 0).natAbs
      have ht : |(q.2 0 : ℝ) - p.2 0| = (t : ℝ) := by
        rw [← Int.cast_sub, ← corErase_cast_natAbs]
      have hpv := hcost p hpc a vp ha hvp
      have hqv := hcost q hqc b vq hb hvq
      have hLip := abs_le.mp (hf (q.2 0) (p.2 0))
      rw [ht] at hLip
      have hab : |a - b| ≤ (corVertical μ k - κ) * t + 2 * B * R + h := by
        obtain ⟨hlp, hup⟩ := abs_le.mp hap
        obtain ⟨hlq, huq⟩ := abs_le.mp haq
        exact abs_le.mpr ⟨by linarith only [hlp, hup, hlq, huq, hpv.1, hpv.2, hqv.1, hqv.2,
          hLip.1, hLip.2], by linarith only [hlp, hup, hlq, huq, hpv.1, hpv.2, hqv.1, hqv.2,
          hLip.1, hLip.2]⟩
      let s := max (4 * R) t
      have hrs : R ≤ s := (by omega : R ≤ 4 * R).trans (le_max_left _ _)
      have hpcol : corColumn k p ≤ N := hpc.1.2
      have hqcol : corColumn k q ≤ N := hqc.1.2
      have hcols : (corColumn k q - corColumn k p).natAbs ≤ 4 * R := by omega
      have hhor : |(corColumn k q : ℝ) - corColumn k p| ≤ 4 * (R : ℝ) := by
        rw [← Int.cast_sub, ← corErase_cast_natAbs]
        exact_mod_cast hcols
      have hrad : corRadius k (q - p) ≤ s := by
        change max (corColumn k (q - p)).natAbs t ≤ s
        rw [corColumn_sub]
        exact max_le (hcols.trans (le_max_left _ _)) (le_max_right _ _)
      have hlo := (corRegularAbove_time_bounds hk hK₀ hε hC₀ hpr hrs (hR.trans hrs)
        (show p ∈ corBox k p s by change corRadius k (p - p) ≤ s; rw [corErase_radius_self]; omega)
        (show q ∈ corBox k p s from hrad) hpc.1 hqc.1).1
      have hdd := EReal.coe_le_coe_iff.mp (hlo.trans hd)
      have hnorm := corErase_vertical_le_norm_add μ k p q
      rw [ht] at hnorm
      have hsr : (s : ℝ) ≤ 4 * (R : ℝ) + t := by
        exact_mod_cast (show s ≤ 4 * R + t from max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
      have hsmall : κ / 2 * t ≤ (2 * B + 11 + 4 * H₀ + 8 * ε) * R := by
        linarith only [hdd, hnorm, hab, hhR, mul_le_mul_of_nonneg_left hhor hH,
          mul_le_mul_of_nonneg_left hsr (show 0 ≤ 2 * ε by positivity),
          mul_le_mul_of_nonneg_right hκε (Nat.cast_nonneg t)]
      have htM : t ≤ M * R := by
        have hm := mul_le_mul_of_nonneg_right hM'.le (Nat.cast_nonneg R)
        have hreal : (t : ℝ) ≤ (M : ℝ) * R := (le_of_mul_le_mul_left
          (by linarith only [hsmall, hm]) (by positivity : 0 < κ / 2))
        exact_mod_cast hreal
      apply (Set.Finite.mem_toFinset hBfin).mpr
      exact hrad.trans (max_le (Nat.mul_le_mul_right _ (le_max_left _ _))
        (htM.trans (Nat.mul_le_mul_right _ (le_max_right _ _))))
    · exact ⟨∅, Nat.zero_le _, fun p hp => (hex ⟨p, hp⟩).elim⟩
  · rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_natCast Z,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Z)]
    apply ENNReal.ofReal_le_ofReal
    have hZ : (Z : ℝ) ≤ (2 * (W : ℝ) + 1) ^ 2 * (R : ℝ) ^ 2 := by
      push_cast [Z]
      rw [← mul_pow]
      gcongr
      linarith only [hh.trans hhR]
    calc
      _ ≤ ((2 * (W : ℝ) + 1) ^ 2 * (R : ℝ) ^ 2) * (6 * h) :=
        mul_le_mul_of_nonneg_right hZ (by positivity)
      _ = _ := by ring

end FPPLattice
