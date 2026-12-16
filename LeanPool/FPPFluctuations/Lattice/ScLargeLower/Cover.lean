/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Tests
public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Grid
public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Walks
import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Estimates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Linarith

/-! Cover of a cheap self-avoiding geodesic by the remainder test and the finite BK lists. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph Set
open scoped NNReal BigOperators

/-- Labels for all possible cut counts, cap flags and lists of cells. -/
@[expose] def ScLargeLowerList (K : ℕ) (B : ℤ) :=
  Σ m : Fin (K + 1), Bool × (Fin (m.val + 1) → ScLargeLowerCell B)

instance (K : ℕ) (B : ℤ) : Fintype (ScLargeLowerList K B) :=
  inferInstanceAs (Fintype (Σ m : Fin (K + 1), Bool × (Fin (m.val + 1) → ScLargeLowerCell B)))

/-- The selected short-piece tests at one labeled list of cuts. -/
@[expose] noncomputable def scLargeLowerListEvent (μ : PtNorm 1) (n t w Q h δ loss : ℝ)
    (k M : ℕ) (b : Bool → ℝ) {B : ℤ} (l : ScLargeLowerList (M * k) B) : Set (Config 1) :=
  scLargeLowerGridEvent k (M : ℝ) (1 / 8) fun i s =>
    scStepWitness (scLargeLowerCell n t w h (l.2.2 i.castSucc))
      (scLargeLowerCell n t w h (l.2.2 i.succ))
      (scLargeLowerStepThreshold μ n t w Q (b l.2.1) δ loss l.2.1 s)

private theorem scLargeLower_endpoint (μ : PtNorm 1) (n : ℕ) (y : ℤ) (w b : ℝ)
    (hn : 0 < (n : ℝ)) :
    let t := (y : ℝ) / n
    scCoordR n (vtx n y) = 1 ∧ scCoordY t w (vtx n y) = 0 ∧
      scLinear μ t b (vtx n y) = (n : ℝ) * slopeCost μ t := by
  intro t
  have ht : t * (n : ℝ) = y := div_mul_cancel₀ _ hn.ne'
  simp only [scCoordR, scCoordY, scLinear, vtx, Int.cast_natCast, div_self hn.ne', ht, sub_self,
    zero_div, mul_zero, add_zero, and_self]

theorem scLargeLower_cover (μ : PtNorm 1) {n : ℕ} {y : ℤ} {ω : Config 1}
    (γ : (latticeGraph 1).Walk 0 (vtx n y)) (hγ : γ.IsPath)
    {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) {w Q h loss D g L ε : ℝ}
    (hn : 0 < (n : ℝ)) (hw : 0 < w) (hQ : 0 < Q) (hh : 0 < h) (hloss : 0 ≤ loss)
    (hg : 0 < g) (hL : 0 ≤ L)
    (hw' : w ≤ ε * n) (hQ' : Q ≤ L * w)
    (hmass : (M : ℝ) * k * loss ≤ 1 / 8) (hMbig : 27 + D ≤ (M : ℝ) / 10)
    (b : Bool → ℝ) (hb : |b true| ≤ L)
    (hnstep : 1 ≤ (n : ℝ) * ((1 / (k : ℝ)) / 10))
    (hwstep : 2 ≤ w * ((1 / (k : ℝ)) / 10)) :
    let t := (y : ℝ) / n
    let H : ℝ := 2 * (M : ℝ) + 2
    let B : ℤ := ⌈H / h⌉ + 1
    let δ : ℝ := 1 / k
    |t| ≤ 2 → g ≤ slopeCost μ t →
    ε * (L * (H + (12 * (1 + H) + 1))) ≤ g →
    (walkCost ω γ : ℝ) < (n : ℝ) * slopeCost μ t - Q / 4 →
    (∃ i j : ScLargeLowerCell B, ω ∈ scLargeLowerRemainderBad μ n t w Q (b true) H D
      (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)) ∨
    ∃ l : ScLargeLowerList (M * k) B, ω ∈ scLargeLowerListEvent μ n t w Q h δ loss k M b l := by
  classical
  intro t H B δ ht htg hε hcheap
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcap : 1 ≤ M * k := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨m, cut, cap, hm, hzero, hmono, _, hlast, hpieces⟩ :=
    sc_exists_displacement_cuts hn hw hδ γ
      (fun i hi => scLargeLower_step_bound γ hi hn hw ht hnstep hwstep) (M * k) hcap
  let p (i : Fin (m + 1)) := γ.getVert (cut i)
  let pz := p (Fin.last m)
  have hp0 : p 0 = 0 := by simp [p, hzero]
  have hOK (i : Fin m) : scLargeLowerStepOK n t w δ cap (p i.castSucc) (p i.succ) := by
    refine ⟨(hpieces i).1, fun hc => ?_⟩
    exact (hpieces i).2.resolve_right fun h => Bool.noConfusion (hc.symm.trans h.1)
  have hm' : (m : ℝ) ≤ (M : ℝ) * k := by exact_mod_cast hm
  have hMδ : ((M : ℝ) * k) * δ = M := by
    dsimp only [δ]
    rw [mul_assoc, mul_one_div_cancel hkpos.ne', mul_one]
  have hpbox (i : Fin (m + 1)) : max |scCoordR n (p i)| |scCoordY t w (p i)| ≤ 11 * (M : ℝ) / 10 :=
    by
    have hh' := scLargeLower_cut_box p hp0 (fun i => (hOK i).1) i
    have hi : (i.val : ℝ) ≤ (M : ℝ) * k :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)).trans hm'
    refine hh'.trans ?_
    have h := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ δ + δ / 10)
    linarith only [h, hMδ, show (M : ℝ) * k * (δ + δ / 10) =
      ((M : ℝ) * k * δ) * (11 / 10) by ring]
  have hbox (i : Fin (m + 1)) : max |scCoordR n (p i)| |scCoordY t w (p i)| ≤ H :=
    (hpbox i).trans (by dsimp only [H]; linarith only [hMpos])
  have hend := scLargeLower_endpoint μ n y w (b cap) hn
  change scCoordR n (vtx n y) = 1 ∧ scCoordY t w (vtx n y) = 0 ∧ _ at hend
  have hendbox : max |scCoordR n (vtx n y)| |scCoordY t w (vtx n y)| ≤ H := by
    rw [hend.1, hend.2.1]
    dsimp only [H]
    norm_num
    linarith only [hMpos]
  choose labels hl using fun i => scLargeLower_exists_cell hh (p i) (hbox i)
  obtain ⟨lastLabel, hlastLabel⟩ := scLargeLower_exists_cell hh (vtx n y) hendbox
  let r := scCoordR n (vtx n y - pz)
  let E := ((walkCost ω (γ.drop (cut (Fin.last m))) : ℝ) - scLinear μ t (b cap) (vtx n y - pz)) / Q
  let seg (i : Fin m) := scLargeLowerSegment γ (hmono.monotone i.castSucc_le_succ)
  let B₀ (i : Fin m) := scLargeLowerStepBase n δ loss cap (p i.castSucc) (p i.succ)
  let z (i : Fin m) := B₀ i -
    ((walkCost ω (seg i) : ℝ) - scLinear μ t (b cap) (p i.succ - p i.castSucc)) / Q
  have hsum : ∑ i, B₀ i - ∑ i, z i + E =
      ((walkCost ω γ : ℝ) - (n : ℝ) * slopeCost μ t) / Q := by
    have hs := scLargeLower_cost_segments γ ω cut hzero hmono.monotone
    have ht' := scLargeLower_sum_sub (fun i => scLinear μ t (b cap) (p i))
    have hzero' : scLinear μ t (b cap) (p 0) = 0 := by simp [hp0, scLinear]
    rw [hzero', sub_zero] at ht'
    unfold z E
    rw [Finset.sum_sub_distrib, sub_sub_cancel, ← Finset.sum_div, ← add_div]
    simp only [Finset.sum_sub_distrib, scLargeLower_linear_sub]
    rw [Finset.sum_sub_distrib] at ht'
    rw [ht']
    have hv := hend.2.2
    have hc : (∑ i, (walkCost ω (seg i) : ℝ)) +
        (walkCost ω (γ.drop (cut (Fin.last m))) : ℝ) = walkCost ω γ := hs
    congr 1
    change scLinear μ t (b cap) (vtx n y) = (n : ℝ) * slopeCost μ t at hv
    change (_ - scLinear μ t (b cap) pz) + (_ - (_ - scLinear μ t (b cap) pz)) = _
    linarith only [hc, hv]
  have hcheap' : ((walkCost ω γ : ℝ) - (n : ℝ) * slopeCost μ t) / Q < -(1 / 4) :=
    (div_lt_iff₀ hQ).2 (by linarith only [hcheap])
  have hsumle : ∑ i, z i ≤ ∑ i, max 0 (z i) :=
    Finset.sum_le_sum (fun i _ => le_max_right _ _)
  have hlist (hs : 1 / 8 < ∑ i, max 0 (z i)) :
      ∃ l : ScLargeLowerList (M * k) B, ω ∈ scLargeLowerListEvent μ n t w Q h δ loss k M b l := by
    let l : ScLargeLowerList (M * k) B := ⟨⟨m, Nat.lt_succ_of_le hm⟩, cap, labels⟩
    refine ⟨l, scLargeLower_mem_gridEvent hk hMpos (by norm_num) hm' _ z hs
      (fun i => walkEdgeFinset (seg i)) ?_ ?_⟩
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hij' | hji'
      · exact scLargeLower_segment_disjoint hγ _ (hmono.monotone (by
          change i.val + 1 ≤ j.val
          exact hij')) _
      · exact (scLargeLower_segment_disjoint hγ _ (hmono.monotone (by
          change j.val + 1 ≤ i.val
          exact hji')) _).symm
    · intro i u hu
      let β := scLargeLowerStepThreshold μ n t w Q (b cap) δ loss cap u (p i.castSucc) (p i.succ)
      have hpath := scLargeLower_segment_isPath hγ (hmono.monotone i.castSucc_le_succ)
      refine ⟨β, ⟨p i.castSucc, hl _, p i.succ, hl _, seg i, hpath, rfl, rfl⟩, ?_⟩
      rw [← walkCost_eq_sum_walkEdgeFinset ω _ hpath]
      rw [show β = scLinear μ t (b cap) (p i.succ - p i.castSucc) + Q * (B₀ i - u) by
        simp only [β, scLargeLowerStepThreshold, ite_eq_left (hOK i), B₀]]
      have hc : ((walkCost ω (seg i) : ℝ) - scLinear μ t (b cap) (p i.succ - p i.castSucc)) / Q <
        B₀ i - u := by
        change u < B₀ i - _ at hu
        linarith only [hu]
      have hc' := (div_lt_iff₀ hQ).mp hc
      linarith only [hc', mul_comm (B₀ i - u) Q]
  cases cap
  · have hlast' : cut (Fin.last m) = γ.length := hlast
    have hpz : pz = vtx n y := by dsimp [pz, p]; rw [hlast', Walk.getVert_length]
    have hE : 0 ≤ E := by
      unfold E
      rw [hpz, sub_self]
      simp only [scLinear, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, zero_mul,
        mul_zero, sub_zero, add_zero]
      exact div_nonneg (NNReal.coe_nonneg _) hQ.le
    have hB : ∑ i, B₀ i = -(m : ℝ) * loss := by simp [B₀, scLargeLowerStepBase, nsmul_eq_mul]
    have hm' := mul_le_mul_of_nonneg_right hm' hloss
    right
    apply hlist
    linarith only [hsum, hcheap', hsumle, hE, hB, hm', hmass]
  · have hfull : m = M * k := hlast
    have hd : max |r| |scCoordY t w (vtx n y - pz)| ≤ H := by
      have hh' := hpbox (Fin.last m)
      rw [max_le_iff] at hh' ⊢
      rw [show r = scCoordR n (vtx n y - pz) from rfl, scLargeLower_coordR_sub,
        scLargeLower_coordY_sub, hend.1, hend.2.1, zero_sub, abs_neg]
      constructor
      · calc
          _ ≤ |(1 : ℝ)| + |scCoordR n pz| := abs_sub _ _
          _ ≤ H := by
            rw [abs_one]
            dsimp only [H]
            linarith only [hh'.1, hMpos]
      · exact hh'.2.trans (by dsimp only [H]; linarith only [hMpos])
    have hB : ∑ i, B₀ i = (M : ℝ) / 10 - 12 * (1 - r) := by
      have ht' := scLargeLower_sum_sub (fun i => scCoordR n (p i))
      have hz₀ : scCoordR n (p 0) = 0 := by simp [hp0, scCoordR]
      rw [hz₀, sub_zero] at ht'
      have hr : r = 1 - scCoordR n pz := by
        dsimp only [r]
        rw [scLargeLower_coordR_sub, hend.1]
      change (∑ i : Fin m, (δ / 10 - 12 * scCoordR n (p i.succ - p i.castSucc))) = _
      simp only [scLargeLower_coordR_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
      rw [Finset.sum_sub_distrib] at ht'
      rw [ht', show (m : ℝ) = (M : ℝ) * k by exact_mod_cast hfull]
      change ((M : ℝ) * k) * (δ / 10) - 12 * _ = _
      linarith only [hMδ, hr, show ((M : ℝ) * k) * (δ / 10) = ((M : ℝ) * k * δ) / 10 by ring]
    by_cases hr : -1 ≤ r
    · by_cases hbad : ω ∈ scLargeLowerRemainderBad μ n t w Q (b true) H D
          (scLargeLowerCell n t w h (labels (Fin.last m))) (scLargeLowerCell n t w h lastLabel)
      · exact Or.inl ⟨_, _, hbad⟩
      · have hh' : -(r + 3) - D ≤
            ((passageTime ω pz (vtx n y) : ℝ) - scLinear μ t (b true) (vtx n y - pz)) / Q :=
          le_of_not_gt fun hlt => hbad ⟨pz, hl _, vtx n y, hlastLabel, hr, hd, hlt⟩
        have hc := NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω (γ.drop (cut (Fin.last m))))
        have hE : -(r + 3) - D ≤ E := hh'.trans
          (div_le_div_of_nonneg_right (sub_le_sub_right hc _) hQ.le)
        right
        apply hlist
        linarith only [hsum, hcheap', hsumle, hB, hE, hMbig, hr]
    · have hlin := scLargeLower_negative_linear μ hn hw hQ hg (show 0 ≤ (1 : ℝ) by norm_num)
        (show 0 ≤ H by dsimp [H]; positivity) (show 0 ≤ 12 * (1 + H) + 1 by dsimp [H]; positivity)
        hL htg hb hw' hQ' (by rwa [one_mul]) (le_of_not_ge hr) ((le_max_right _ _).trans hd)
      have hE : 12 * (1 + H) + 1 ≤ E := (le_div_iff₀ hQ).2 (by
        linarith only [hlin, NNReal.coe_nonneg (walkCost ω (γ.drop (cut (Fin.last m)))),
          mul_comm (12 * (1 + H) + 1) Q])
      have hR := (abs_le.mp ((le_max_left _ _).trans hd)).1
      right
      apply hlist
      linarith only [hsum, hcheap', hsumle, hB, hE, hR, hMpos]

end FPPLattice
