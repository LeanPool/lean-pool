/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Certificate
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.CorErase.Conditioning
import LeanPool.FPPFluctuations.Lattice.CorErase.Lag
import LeanPool.FPPFluctuations.Lattice.CorErase.Replace
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import LeanPool.FPPFluctuations.Lattice.CorContact.Routes
import LeanPool.FPPFluctuations.Lattice.CorChart.Geodesic
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.MeasureTheory.Measure.Prod
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Erasing a lag-independent local event at regular corridor contacts
(corridors.tex, lines 375–403). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem corErase_sum_lag_bounds (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {k N : ℤ} {S T : Finset ℤ} {G H f : ℤ → ℝ} {b : ℝ} {D : Set (Vertex 1)}
    (hD : D.Finite) {A : Vertex 1 → Set (ℝ × Config 1)} (hm : ∀ p, MeasurableSet (A p))
    {m d : ℝ≥0∞}
    (hne : ∀ p ∈ D, (∫⁻ c : ℝ, P (Prod.mk c ⁻¹' A p)) ≤ m)
    (hfa : ∀ p ∉ D, ∀ c : ℝ, P (Prod.mk c ⁻¹' A p) ≤
      d * P {ω | corContact k N S T G H f b c ω p}) :
    (∫⁻ c : ℝ, ∑' p : Vertex 1, P (Prod.mk c ⁻¹' A p)) ≤
      (D.ncard : ℝ≥0∞) * m + d * corContactMass P k N S T G H f b := by
  classical
  have hc (p : Vertex 1) :
      Measurable (fun c : ℝ => P {ω | corContact k N S T G H f b c ω p}) :=
    measurable_measure_prodMk_left
      (measurable_prodMk_left (measurableSet_corContact k N S T G H f p))
  let mass : Vertex 1 → ℝ≥0∞ := fun p => ∫⁻ c : ℝ, P {ω | corContact k N S T G H f b c ω p}
  have hmass : (∑' p, mass p) = corContactMass P k N S T G H f b := by
    unfold corContactMass
    exact (lintegral_tsum (fun p => (hc p).aemeasurable)).symm
  have hsum : (∑' p : Vertex 1, if p ∈ D then m else 0) = (D.ncard : ℝ≥0∞) * m := by
    rw [tsum_eq_sum (s := hD.toFinset)]
    · rw [Set.ncard_eq_toFinset_card D hD]
      calc
        _ = ∑ _p ∈ hD.toFinset, m := Finset.sum_congr rfl fun p hp =>
          ite_eq_left ((Set.Finite.mem_toFinset _).mp hp)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · intro p hp
      rw [Set.Finite.mem_toFinset] at hp
      exact ite_eq_right hp
  rw [lintegral_tsum (fun p => (measurable_measure_prodMk_left (hm p)).aemeasurable)]
  calc
    _ ≤ ∑' p, ((if p ∈ D then m else 0) + d * mass p) := by
      apply tsum_le_tsum
      intro p
      dsimp only
      by_cases hp : p ∈ D
      · rw [ite_eq_left hp]
        exact (hne p hp).trans le_self_add
      · rw [ite_eq_right hp, zero_add, ← lintegral_const_mul _ (hc p)]
        exact lintegral_mono (hfa p hp)
    _ = _ := by rw [tsum_add, ENNReal.tsum_mul_left, hsum, hmass]

theorem cor_lintegral_erase_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε C₀ : ℝ), 0 < ε → ε ≤ ε₀ → 0 < C₀ →
      ∀ K₀ K : ℕ, 2 ≤ K₀ → 1 ≤ K →
      ∃ (C : ℝ) (r₀ : ℕ), 1 ≤ C ∧ 1 ≤ r₀ ∧
        ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
        ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
          corOrderedOffers S T G H (corVertical μ k - κ) →
          (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
          ∀ (j : ℕ) (h : ℝ), let r := 2 ^ j
          r₀ ≤ r → 1 ≤ h → h ≤ r →
          ∀ (A : Vertex 1 → Set (Config 1)) (δ : ℝ≥0∞),
            (∀ p, MeasurableSet (A p)) →
            (∀ p, ∀ ω ω' : Config 1,
              (∀ e ∈ corInternalEdges (corBox k p (K * r)), ω e = ω' e) →
              (ω ∈ A p ↔ ω' ∈ A p)) →
            (∀ p, P (A p) ≤ δ) →
            (∫⁻ c : ℝ, ∑' p : Vertex 1,
              P {ω | corContact k N S T G H f h c ω p ∧
                corRegularAbove μ k N ε C₀ K₀ ω p (2 * r) ∧ ω ∈ A p}) ≤
              ENNReal.ofReal C * δ *
                ((r : ℝ≥0∞) ^ 3 + corContactMass P k N S T G H f (C * r)) := by
  classical
  obtain ⟨l, _, hl, _, hμb⟩ := CurvatureVariance.Infra.FPP.PtNorm.exists_bounds μ
  let a := l / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let V := max (μ.1 (pt2 1 0)) (max (corVertical μ (-1)) (max (corVertical μ 0) (corVertical μ 1)))
  let ε₀ := min (a / 4) (κ / 12)
  refine ⟨ε₀, lt_min (by positivity) (by positivity), ?_⟩
  intro ε C₀ hε hε₀ hC₀ K₀ K hK₀ hK
  have hεa : 2 * ε ≤ a / 2 := by linarith only [hε₀.trans (min_le_left _ _)]
  have hεκ : 6 * ε ≤ κ / 2 := by linarith only [hε₀.trans (min_le_right _ _)]
  obtain ⟨M₁, r₀, hM₁, hr₀, hfresh⟩ := corErase_exists_measure_fresh_ge_half F hexp P hP
  let M := M₁ * K + 2 * C₀ * (max 2 K : ℕ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨w, hw⟩ := exists_nat_gt (1 / (a / 2))
  let W := max 2 w
  have hW : 2 ≤ W := le_max_left _ _
  have hWa : 1 < a / 2 * W := by
    have hh := hw.trans_le (show (w : ℝ) ≤ W by exact_mod_cast (le_max_right 2 w))
    exact (div_lt_iff₀' (by positivity : 0 < a / 2)).mp hh
  obtain ⟨b, hb⟩ := exists_nat_gt ((M + 1 + a * W) / (a / 2))
  let B := max W b
  have hBW : W ≤ B := le_max_left _ _
  have hBa : M + 1 + a * W < a / 2 * B := by
    have hh := hb.trans_le (show (b : ℝ) ≤ B by exact_mod_cast (le_max_right W b))
    exact (div_lt_iff₀' (by positivity : 0 < a / 2)).mp hh
  let J := 2 * C₀ * (B : ℝ) + 1 + V * (B + 2 * W) + 2 * ε * (2 + B + W)
  obtain ⟨A₀, hA₀⟩ := exists_nat_gt (J / (κ / 2))
  have hA₀ := (div_lt_iff₀' (by positivity : 0 < κ / 2)).mp hA₀ |>.le
  obtain ⟨m, hm⟩ := exists_nat_gt (M / (κ / 4))
  let L := max B (max (2 * A₀ + 1) m)
  have hBL : B ≤ L := le_max_left _ _
  have hLA : 2 * A₀ < L :=
    (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hML : M < κ / 4 * L := by
    have hm' : m ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    exact (div_lt_iff₀' (by positivity : 0 < κ / 4)).mp (hm.trans_le (by exact_mod_cast hm'))
  let C := max 2 (max (108 * (L : ℝ)^2) (max (1 + 4 * M) (2 * C₀ * L + M)))
  have hC2 : 2 ≤ C := le_max_left _ _
  have hCL : 108 * (L : ℝ)^2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCb : max (1 + 4 * M) (2 * C₀ * L + M) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, r₀, (by norm_num : (1 : ℝ) ≤ 2).trans hC2, hr₀, ?_⟩
  intro k N hk hN S T G H f hST hf j h
  dsimp only
  intro hr h₁ hhr A δ hA hlocal hδ
  let r : ℕ := 2 ^ j
  change r₀ ≤ r at hr
  have hr₁ := hr₀.trans hr
  have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hr₁
  have hL₁ : 1 ≤ L := by omega
  have hLr : 1 ≤ (L : ℝ) * r := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hL₁) hrR
  obtain ⟨hS, hT⟩ := corOrderedOffers_nonempty hST
  let i := S.min' hS
  let t := T.max' hT
  let D := corBox k (corVtx k 0 i) (L * r) ∪ corBox k (corVtx k 0 t) (L * r)
  have hD : D.Finite := (corBox_finite ..).union (corBox_finite ..)
  have hcard : D.ncard ≤ 2 * (2 * (L * r) + 1)^2 := by
    refine (Set.ncard_union_le _ _).trans ?_
    have h₁ := corBox_ncard_le k (corVtx k 0 i) (L * r)
    have h₂ := corBox_ncard_le k (corVtx k 0 t) (L * r)
    omega
  have hends {p : Vertex 1} (hp : p ∉ D) (u v : ℤ)
      (huv : (S = Finset.Icc u v ∧ T = S ∧ u ≤ v) ∨ (S = {u} ∧ T = {v})) :
      p ∉ corBox k (corVtx k 0 u) (L * r) ∧ p ∉ corBox k (corVtx k 0 v) (L * r) := by
    have hi : i = u := by
      rcases huv with ⟨hs, _, huv⟩ | ⟨hs, _⟩
      · have huS : u ∈ S := by rw [hs]; exact Finset.mem_Icc.mpr ⟨le_rfl, huv⟩
        have hiI : i ∈ Finset.Icc u v := by
          rw [← hs]
          exact Finset.min'_mem S hS
        exact le_antisymm (Finset.min'_le _ _ huS) (Finset.mem_Icc.mp hiI).1
      · exact Finset.mem_singleton.mp (hs ▸ Finset.min'_mem S hS)
    have ht : t = v := by
      rcases huv with ⟨hs, ht, huv⟩ | ⟨_, ht⟩
      · have hvT : v ∈ T := by rw [ht, hs]; exact Finset.mem_Icc.mpr ⟨huv, le_rfl⟩
        have htI : t ∈ Finset.Icc u v := by
          rw [← hs, ← ht]
          exact Finset.max'_mem T hT
        exact le_antisymm (Finset.mem_Icc.mp htI).2 (Finset.le_max' _ _ hvT)
      · exact Finset.mem_singleton.mp (ht ▸ Finset.max'_mem T hT)
    exact ⟨fun h => hp (Or.inl (hi ▸ h)), fun h => hp (Or.inr (ht ▸ h))⟩
  have haμ (z : Vertex 1) : a * (corRadius k z : ℝ) ≤ μ.1 (point z) := by
    have hh := mul_le_mul_of_nonneg_left (corErase_radius_le_norm hk z) ha.le
    dsimp [a] at hh ⊢
    linarith only [hh, (hμb (point z)).1]
  have hV : corVertical μ k ≤ V := by
    have hk' := abs_le.mp hk
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hgeod := (ae_cor_cost_ball_finite_and_timeIn_attained F
    hzero P hP).mono fun _ hw => hw.2
  have hband := ae_corContact_band F hexp hzero P hP μ hμ κ hκ k N hk hN S T G H f hST hf
  let E (p : Vertex 1) := {z : ℝ × Config 1 |
    corContact k N S T G H f h z.1 z.2 p ∧ corRegularAbove μ k N ε C₀ K₀ z.2 p (2 * r) ∧ z.2 ∈ A p}
  have hE (p) : MeasurableSet (E p) :=
    (measurable_prodMk_left (measurableSet_corContact k N S T G H f p)).inter
      ((measurable_snd (measurableSet_corRegularAbove μ k N ε C₀ K₀ p (2 * r))).inter
        (measurable_snd (hA p)))
  have hNear (p : Vertex 1) (_ : p ∈ D) :
      (∫⁻ c : ℝ, P (Prod.mk c ⁻¹' E p)) ≤ ENNReal.ofReal (6 * h) * δ := by
    have hsub (c : ℝ) : Prod.mk c ⁻¹' E p ⊆
        {ω | corContact k N S T G H f h c ω p ∧ ω ∈ A p} :=
      fun _ hω => ⟨hω.1, hω.2.2⟩
    refine (lintegral_mono (fun c => measure_mono (hsub c))).trans ?_
    refine (corErase_lintegral_measure_le (hband.mono fun ω ⟨u, v, _, _, hb⟩ =>
      ⟨u, v, fun c hc => hb h c p (by linarith) hc⟩) (hA p)).trans ?_
    exact mul_le_mul_right (hδ p) _
  have hFar (p : Vertex 1) (hp : p ∉ D) (c : ℝ) :
      P (Prod.mk c ⁻¹' E p) ≤ (2 * δ) * P {ω | corContact k N S T G H f (C * r) c ω p} := by
    by_cases hps : corInStrip k 0 N p
    · let E₀ := {ω | corContact k N S T G H f h c ω p ∧ corRegularAbove μ k N ε C₀ K₀ ω p (2 * r)}
      let E₁ := {ω | corContact k N S T G H f (C * r) c ω p}
      let U := corInternalEdges (corBox k p (K * r))
      let Q := {ω | corEraseFresh k N p (K * r) (ENNReal.ofReal (M * r)) ω}
      have he₀ : MeasurableSet E₀ := (measurable_prodMk_left
        (measurable_prodMk_left (measurableSet_corContact k N S T G H f p))).inter
          (measurableSet_corRegularAbove ..)
      have he₁ : MeasurableSet E₁ := measurable_prodMk_left
        (measurable_prodMk_left (measurableSet_corContact k N S T G H f p))
      have hQ : 1 / 2 ≤ P Q := by
        have hKr : r₀ ≤ K * r := hr.trans (by simpa only [one_mul] using Nat.mul_le_mul_right r hK)
        refine (hfresh hk hN hps hKr).trans (measure_mono ?_)
        intro ω hω x hx y hy hxs hys
        refine (hω x hx y hy hxs hys).trans (ENNReal.ofReal_le_ofReal ?_)
        push_cast
        dsimp [M]
        have hn : 0 ≤ 2 * C₀ * (max 2 K : ℕ) * (r : ℝ) := by positivity
        nlinarith only [hn]
      rw [show Prod.mk c ⁻¹' E p = E₀ ∩ A p by
        ext ω
        change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
        exact and_assoc.symm]
      change P (E₀ ∩ A p) ≤ (2 * δ) * P E₁
      apply corErase_measure_inter_le F P hP U (hA p) he₀ he₁ (hlocal p) hQ (hδ p) hgeod
      intro old hold hag fresh hfresh
      have hbound : 2 * C₀ * (max 2 K : ℕ) ≤ M := by
        exact le_add_of_nonneg_left (by positivity)
      exact corErase_contact_of_refill hk hN hr₁ hK₀ hW hBW hBL hLA hε.le hεa hεκ
        ha hκ hC₀.le hM haμ hV (le_max_left _ _) hWa hBa hbound hML hA₀ hCb hST hhr hold.1 hold.2
          hag
        (hends hp) (fun e he => (corRefill_apply_notMem old fresh he).symm)
        ((corEraseFresh_congr (fun e he => corRefill_apply_mem old fresh he)).mpr hfresh)
    · rw [show Prod.mk c ⁻¹' E p = ∅ from Set.eq_empty_iff_forall_notMem.mpr
        (fun ω hω => hps hω.1.1), measure_empty]
      exact zero_le
  have hmass := corErase_sum_lag_bounds P hD hE hNear hFar
  have hnear : (D.ncard : ℝ≥0∞) * ENNReal.ofReal (6 * h) ≤
      ENNReal.ofReal C * (r : ℝ≥0∞)^3 := by
    rw [← Nat.cast_pow, ← ENNReal.ofReal_natCast D.ncard, ← ENNReal.ofReal_natCast (r ^ 3),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ C)]
    apply ENNReal.ofReal_le_ofReal
    have hcard' : (D.ncard : ℝ) ≤ 2 * (2 * ((L : ℝ) * r) + 1)^2 := by exact_mod_cast hcard
    have hpow : (2 * ((L : ℝ) * r) + 1)^2 ≤ (3 * ((L : ℝ) * r))^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ (2 * (3 * ((L : ℝ) * r))^2) * (6 * (r : ℝ)) := by
        apply mul_le_mul (hcard'.trans (mul_le_mul_of_nonneg_left hpow (by norm_num)))
          (by linarith only [hhr]) (by positivity) (by positivity)
      _ = (108 * (L : ℝ)^2) * (r : ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCL (by positivity)
  have hCf : (2 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hC2
  change (∫⁻ c : ℝ, ∑' p : Vertex 1, P (Prod.mk c ⁻¹' E p)) ≤ _
  refine hmass.trans ?_
  rw [mul_add]
  apply add_le_add
  · calc
      _ = ((D.ncard : ℝ≥0∞) * ENNReal.ofReal (6 * h)) * δ := by rw [mul_assoc]
      _ ≤ (ENNReal.ofReal C * (r : ℝ≥0∞)^3) * δ := mul_le_mul_left hnear _
      _ = _ := mul_right_comm _ _ _
  · exact mul_le_mul_left (mul_le_mul_left hCf δ) _

end FPPLattice
