/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEmpiricalIntervals
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalLaw
public import Mathlib.Tactic.Linarith

/-!
# Weighted normality from stage-prefix bounds

Rapidly growing stage endpoints make the already-painted prefix negligible at
successive endpoints.  Uniform discrepancy control at every prefix of the new
stage then propagates the endpoint limit to every physical cutoff.  This is the
all-prefix stage argument in the proof of Kamae (1973), Theorem 3, pp. 139–140.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

noncomputable section

/-- A strictly increasing natural sequence dominates the identity.  This is the
cofinality fact used to locate an arbitrary cutoff inside a unique painting
stage in Kamae (1973), Theorem 3, pp. 139–140. -/
private theorem index_le_strictMono_value
    (N : ℕ → ℕ) (hN : StrictMono N) (k : ℕ) :
    k ≤ N k := by
  induction k with
  | zero =>
      exact Nat.zero_le _
  | succ k ih =>
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt ih (hN (Nat.lt_succ_self k)))

/-- A one-word count is bounded by the number of permitted starting positions.
This is the elementary discrepancy bound used at old stage endpoints in Kamae
(1973), Theorem 3, pp. 139–140. -/
private theorem wordCount_cast_le_cutoff {b : ℕ}
    (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) :
    (wordCount x w n : ℝ) ≤ (n : ℝ) := by
  rw [wordCount_fin_eq_blockCount]
  exact_mod_cast blockCount_le x w n

/-- The discrepancy of an arbitrary prefix is at most twice its length.  This
coarse estimate is used only for the old prefix when proving convergence at the
next stage endpoint in Kamae (1973), Theorem 3, pp. 139–140. -/
private theorem wordCount_discrepancy_le_twice {b : ℕ}
    (P : LetterDistribution b) (x : ℕ → Fin b)
    (w : List (Fin b)) (n : ℕ) :
    |(wordCount x w n : ℝ) -
        (n : ℝ) * P.wordMass w| ≤
      2 * (n : ℝ) := by
  have hcountNonneg : 0 ≤ (wordCount x w n : ℝ) :=
    Nat.cast_nonneg _
  have hcountLe : (wordCount x w n : ℝ) ≤ (n : ℝ) :=
    wordCount_cast_le_cutoff x w n
  have hmassNonneg : 0 ≤ P.wordMass w :=
    P.wordMass_nonneg w
  have hmassLe : P.wordMass w ≤ 1 :=
    P.wordMass_le_one w
  have hprodNonneg :
      0 ≤ (n : ℝ) * P.wordMass w :=
    mul_nonneg (Nat.cast_nonneg _) hmassNonneg
  have hprodLe :
      (n : ℝ) * P.wordMass w ≤ (n : ℝ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hmassLe (Nat.cast_nonneg n)
  calc
    |(wordCount x w n : ℝ) -
        (n : ℝ) * P.wordMass w| ≤
        |(wordCount x w n : ℝ)| +
          |(n : ℝ) * P.wordMass w| := by
      simpa using
        (abs_sub_le (wordCount x w n : ℝ) 0
          ((n : ℝ) * P.wordMass w))
    _ = (wordCount x w n : ℝ) +
          (n : ℝ) * P.wordMass w := by
      rw [abs_of_nonneg hcountNonneg, abs_of_nonneg hprodNonneg]
    _ ≤ (n : ℝ) + (n : ℝ) :=
      add_le_add hcountLe hprodLe
    _ = 2 * (n : ℝ) := by ring

/-- Every positive-index endpoint of a strictly increasing natural sequence is
positive.  This supplies the denominators in the endpoint and stage estimates
of Kamae (1973), Theorem 3, pp. 139–140. -/
private theorem strictMono_value_pos_of_one_le
    (N : ℕ → ℕ) (hN : StrictMono N) {k : ℕ} (hk : 1 ≤ k) :
    0 < N k := by
  have hfirst : 0 < N 1 :=
    lt_of_le_of_lt (Nat.zero_le (N 0)) (hN Nat.zero_lt_one)
  exact hfirst.trans_le (hN.monotone hk)

/-- The normalized discrepancies at successive stage endpoints tend to zero.
The old prefix contributes the endpoint ratio, while the new stage contributes
its prescribed discrepancy and look-ahead terms.  This is the endpoint half of
paper lemma 20 in Kamae (1973), Theorem 3, pp. 139–140. -/
private theorem endpoint_discrepancy_tendsto {b : ℕ}
    (P : LetterDistribution b) (x : ℕ → Fin b)
    (N M : ℕ → ℕ) (hN : StrictMono N)
    (β : ℕ → ℝ) (hβ : Tendsto β atTop (𝓝 0))
    (hratio : Tendsto
      (fun k => (N k : ℝ) / (N (k + 1) : ℝ))
      atTop (𝓝 0))
    (hlook : Tendsto (fun k => (M k : ℝ) / (N k : ℝ))
      atTop (𝓝 0))
    (hprefix : ∀ k s, s ≤ N (k + 1) - N k →
      ∀ r, 1 ≤ r → r ≤ k + 1 →
        ∀ w : Fin r → Fin b,
          |(intervalWordCount x (N k) s (List.ofFn w) : ℝ) -
              (s : ℝ) * P.wordMass (List.ofFn w)| ≤
            4 * β k * (s : ℝ) + M k)
    (w : List (Fin b)) (hw : 0 < w.length) :
    Tendsto
      (fun k =>
        |(wordCount x w (N (k + 1)) : ℝ) -
            (N (k + 1) : ℝ) * P.wordMass w| /
          (N (k + 1) : ℝ))
      atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun k =>
    2 * ((N k : ℝ) / (N (k + 1) : ℝ)) +
      4 * |β k| + (M k : ℝ) / (N k : ℝ)
  have hβabs : Tendsto (fun k => |β k|) atTop (𝓝 0) := by
    simpa using hβ.abs
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using
      (((Filter.Tendsto.const_mul (2 : ℝ) hratio).add
          (Filter.Tendsto.const_mul (4 : ℝ) hβabs)).add hlook)
  have hBnonneg (k : ℕ) : 0 ≤ B k := by
    have htwo : (0 : ℝ) ≤ 2 := by linarith
    have hfour : (0 : ℝ) ≤ 4 := by linarith
    dsimp [B]
    exact add_nonneg
      (add_nonneg
        (mul_nonneg htwo
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (mul_nonneg hfour (abs_nonneg _)))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have herrorNonneg (k : ℕ) :
      0 ≤
        |(wordCount x w (N (k + 1)) : ℝ) -
            (N (k + 1) : ℝ) * P.wordMass w| /
          (N (k + 1) : ℝ) :=
    div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  rcases Metric.tendsto_atTop.mp hB ε hε with ⟨K, hK⟩
  let Kbase : ℕ := max K (max 1 w.length)
  refine ⟨Kbase, ?_⟩
  intro k hk
  have hKle : K ≤ Kbase := by
    dsimp [Kbase]
    exact le_max_left _ _
  have hstageLe : max 1 w.length ≤ Kbase := by
    dsimp [Kbase]
    exact le_max_right _ _
  have hkK : K ≤ k := hKle.trans hk
  have hkStage : max 1 w.length ≤ k := hstageLe.trans hk
  have hkOne : 1 ≤ k := (le_max_left _ _).trans hkStage
  have hwk : w.length ≤ k + 1 := by
    have : w.length ≤ k := (le_max_right _ _).trans hkStage
    omega
  have hNkPosNat : 0 < N k :=
    strictMono_value_pos_of_one_le N hN hkOne
  have hNkPos : (0 : ℝ) < (N k : ℝ) :=
    Nat.cast_pos.mpr hNkPosNat
  have hstep : N k < N (k + 1) :=
    hN (Nat.lt_succ_self k)
  have hnextPosNat : 0 < N (k + 1) :=
    hNkPosNat.trans hstep
  have hnextPos : (0 : ℝ) < (N (k + 1) : ℝ) :=
    Nat.cast_pos.mpr hnextPosNat
  let s : ℕ := N (k + 1) - N k
  have hadd : N k + s = N (k + 1) := by
    dsimp [s]
    exact Nat.add_sub_of_le hstep.le
  have hstageRaw :=
    hprefix k s (by simp [s]) w.length (by omega) hwk w.get
  have hstage :
      |(intervalWordCount x (N k) s w : ℝ) -
          (s : ℝ) * P.wordMass w| ≤
        4 * β k * (s : ℝ) + M k := by
    simpa using hstageRaw
  have hcoef :
      4 * β k * (s : ℝ) ≤
        4 * |β k| * (s : ℝ) := by
    have hfour : (0 : ℝ) ≤ 4 := by linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self (β k)) hfour)
      (Nat.cast_nonneg s)
  have hstageAbs :
      |(intervalWordCount x (N k) s w : ℝ) -
          (s : ℝ) * P.wordMass w| ≤
        4 * |β k| * (s : ℝ) + M k :=
    hstage.trans (add_le_add_left hcoef (M k : ℝ))
  have hold := wordCount_discrepancy_le_twice P x w (N k)
  have hsplitNat := wordCount_add_interval x w (N k) s
  rw [hadd] at hsplitNat
  have hsplit :
      (wordCount x w (N (k + 1)) : ℝ) =
        (wordCount x w (N k) : ℝ) +
          (intervalWordCount x (N k) s w : ℝ) := by
    exact_mod_cast hsplitNat
  have hcast :
      (N k : ℝ) + (s : ℝ) = (N (k + 1) : ℝ) := by
    exact_mod_cast hadd
  have hdisc :
      |(wordCount x w (N (k + 1)) : ℝ) -
          (N (k + 1) : ℝ) * P.wordMass w| ≤
        2 * (N k : ℝ) +
          4 * |β k| * (s : ℝ) + (M k : ℝ) := by
    calc
      |(wordCount x w (N (k + 1)) : ℝ) -
          (N (k + 1) : ℝ) * P.wordMass w| =
          |((wordCount x w (N k) : ℝ) -
              (N k : ℝ) * P.wordMass w) +
            ((intervalWordCount x (N k) s w : ℝ) -
              (s : ℝ) * P.wordMass w)| := by
        rw [hsplit, ← hcast]
        congr 1
        ring
      _ ≤ |(wordCount x w (N k) : ℝ) -
              (N k : ℝ) * P.wordMass w| +
            |(intervalWordCount x (N k) s w : ℝ) -
              (s : ℝ) * P.wordMass w| :=
        abs_add_le _ _
      _ ≤ 2 * (N k : ℝ) +
            (4 * |β k| * (s : ℝ) + (M k : ℝ)) :=
        add_le_add hold hstageAbs
      _ = 2 * (N k : ℝ) +
            4 * |β k| * (s : ℝ) + (M k : ℝ) := by
        ring
  have hsLeNext : s ≤ N (k + 1) := by
    dsimp [s]
    omega
  have hsRatio :
      (s : ℝ) / (N (k + 1) : ℝ) ≤ 1 :=
    (div_le_one hnextPos).2 (Nat.cast_le.mpr hsLeNext)
  have hbetaNonneg : 0 ≤ 4 * |β k| :=
    mul_nonneg (by linarith) (abs_nonneg _)
  have hbetaTerm :
      (4 * |β k|) *
          ((s : ℝ) / (N (k + 1) : ℝ)) ≤
        4 * |β k| := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hsRatio hbetaNonneg
  have hMterm :
      (M k : ℝ) / (N (k + 1) : ℝ) ≤
        (M k : ℝ) / (N k : ℝ) :=
    div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) hNkPos (Nat.cast_le.mpr hstep.le)
  have hdiv :=
    (div_le_div_iff_of_pos_right hnextPos).2 hdisc
  have hbound :
      |(wordCount x w (N (k + 1)) : ℝ) -
          (N (k + 1) : ℝ) * P.wordMass w| /
          (N (k + 1) : ℝ) ≤ B k := by
    calc
      |(wordCount x w (N (k + 1)) : ℝ) -
          (N (k + 1) : ℝ) * P.wordMass w| /
          (N (k + 1) : ℝ) ≤
        (2 * (N k : ℝ) +
            4 * |β k| * (s : ℝ) + (M k : ℝ)) /
          (N (k + 1) : ℝ) := hdiv
      _ = 2 * ((N k : ℝ) / (N (k + 1) : ℝ)) +
            (4 * |β k|) *
              ((s : ℝ) / (N (k + 1) : ℝ)) +
            (M k : ℝ) / (N (k + 1) : ℝ) := by
        ring
      _ ≤ 2 * ((N k : ℝ) / (N (k + 1) : ℝ)) +
            4 * |β k| +
            (M k : ℝ) / (N (k + 1) : ℝ) := by
        exact add_le_add_left
          (add_le_add_right hbetaTerm
            (2 * ((N k : ℝ) / (N (k + 1) : ℝ))))
          ((M k : ℝ) / (N (k + 1) : ℝ))
      _ ≤ 2 * ((N k : ℝ) / (N (k + 1) : ℝ)) +
            4 * |β k| +
            (M k : ℝ) / (N k : ℝ) :=
        add_le_add_right hMterm _
      _ = B k := by rfl
  have hBdist := hK k hkK
  have hBlt : B k < ε := by
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (hBnonneg k)] using hBdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (herrorNonneg k)]
  exact hbound.trans_lt hBlt

private theorem normalized_prefix_discrepancy_bound (error past rate tail stage start total : ℝ)
    (hpast : 0 ≤ past) (hrate : 0 ≤ rate) (htail : 0 ≤ tail)
    (hstart : 0 < start) (hstart_total : start ≤ total) (hstage_total : stage ≤ total)
    (herror : error ≤ past + (rate * stage + tail)) :
    error / total ≤ past / start + rate + tail / start := by
  have htotal := hstart.trans_le hstart_total
  have hstage : stage / total ≤ 1 := (div_le_one htotal).2 hstage_total
  have hrate' : rate * (stage / total) ≤ rate := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hstage hrate
  calc
    error / total ≤ (past + (rate * stage + tail)) / total :=
      (div_le_div_iff_of_pos_right htotal).2 herror
    _ = past / total + rate * (stage / total) + tail / total := by ring
    _ ≤ _ := add_le_add
      (add_le_add (div_le_div_of_nonneg_left hpast hstart hstart_total) hrate')
      (div_le_div_of_nonneg_left htail hstart hstart_total)

/-- If each stage obeys the prescribed prefix discrepancy estimate, the stage
endpoints grow rapidly, and the look-ahead term is negligible, then the painted
sequence is weighted normal.  This is paper lemma 20 in the proof of Kamae
(1973), Theorem 3, pp. 139–140. -/
theorem paintedStages_firstMarginal_allPrefixes {b : ℕ}
    (P : LetterDistribution b) (x : ℕ → Fin b)
    (N M : ℕ → ℕ) (hN : StrictMono N)
    (β : ℕ → ℝ) (hβ : Tendsto β atTop (𝓝 0))
    (hratio : Tendsto
      (fun k => (N k : ℝ) / (N (k + 1) : ℝ))
      atTop (𝓝 0))
    (hlook : Tendsto (fun k => (M k : ℝ) / (N k : ℝ))
      atTop (𝓝 0))
    (hprefix : ∀ k s, s ≤ N (k + 1) - N k →
      ∀ r, 1 ≤ r → r ≤ k + 1 →
        ∀ w : Fin r → Fin b,
          |(intervalWordCount x (N k) s (List.ofFn w) : ℝ) -
              (s : ℝ) * P.wordMass (List.ofFn w)| ≤
            4 * β k * (s : ℝ) + M k) :
    IsWeightedNormal P x := by
  intro w
  by_cases hempty : w = []
  · subst w
    apply tendsto_atTop_of_eventually_const (i₀ := 1)
    intro n hn
    have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
    have hnne : (n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnpos)
    simp [blockCount, prefixList, hnne]
  · have hw : 0 < w.length := List.length_pos_of_ne_nil hempty
    have hendpointShift :=
      endpoint_discrepancy_tendsto
        P x N M hN β hβ hratio hlook hprefix w hw
    let e : ℕ → ℝ := fun k =>
      |(wordCount x w (N k) : ℝ) -
          (N k : ℝ) * P.wordMass w| / (N k : ℝ)
    have heShift : Tendsto (fun k => e (k + 1)) atTop (𝓝 0) := by
      simpa [e] using hendpointShift
    have he : Tendsto e atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat (f := e) 1).mp heShift
    have hβabs : Tendsto (fun k => |β k|) atTop (𝓝 0) := by
      simpa using hβ.abs
    let G : ℕ → ℝ := fun k =>
      e k + 4 * |β k| + (M k : ℝ) / (N k : ℝ)
    have hG : Tendsto G atTop (𝓝 0) := by
      simpa [G] using
        ((he.add (Filter.Tendsto.const_mul (4 : ℝ) hβabs)).add hlook)
    have hGnonneg (k : ℕ) : 0 ≤ G k := by
      dsimp [G, e]
      exact add_nonneg
        (add_nonneg
          (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (by linarith) (abs_nonneg _)))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hword :
        Tendsto
          (fun n => (wordCount x w n : ℝ) / (n : ℝ))
          atTop (𝓝 (P.wordMass w)) := by
      refine Metric.tendsto_atTop.mpr ?_
      intro ε hε
      rcases Metric.tendsto_atTop.mp hG ε hε with ⟨K, hK⟩
      let Kbase : ℕ := max K (max w.length 1)
      refine ⟨N Kbase, ?_⟩
      intro n hn
      have hstageExists : ∃ j : ℕ, n < N (j + 1) := by
        refine ⟨n, ?_⟩
        exact lt_of_lt_of_le (Nat.lt_succ_self n)
          (index_le_strictMono_value N hN (n + 1))
      let k : ℕ := Nat.find hstageExists
      have hkFind : k = Nat.find hstageExists := rfl
      have hkUpper : n < N (k + 1) := by
        simpa [k] using Nat.find_spec hstageExists
      have hKbaseK : Kbase ≤ k := by
        by_contra hnot
        have hklt : k < Kbase := Nat.lt_of_not_ge hnot
        have hsuccLe : k + 1 ≤ Kbase := Nat.succ_le_iff.mpr hklt
        have hNle : N (k + 1) ≤ N Kbase := hN.monotone hsuccLe
        omega
      have hKleBase : K ≤ Kbase := by
        dsimp [Kbase]
        exact le_max_left _ _
      have hkK : K ≤ k := hKleBase.trans hKbaseK
      have hbaseStage : max w.length 1 ≤ Kbase := by
        dsimp [Kbase]
        exact le_max_right _ _
      have hkStage : max w.length 1 ≤ k :=
        hbaseStage.trans hKbaseK
      have hkOne : 1 ≤ k :=
        (le_max_right _ _).trans hkStage
      have hwk : w.length ≤ k + 1 := by
        have : w.length ≤ k := (le_max_left _ _).trans hkStage
        omega
      have hpredLt : k - 1 < Nat.find hstageExists := by
        rw [← hkFind]
        omega
      have hnotLower := Nat.find_min hstageExists hpredLt
      have hpredSucc : k - 1 + 1 = k := by
        exact Nat.sub_add_cancel hkOne
      rw [hpredSucc] at hnotLower
      have hkLower : N k ≤ n := Nat.le_of_not_gt hnotLower
      have hNkPosNat : 0 < N k :=
        strictMono_value_pos_of_one_le N hN hkOne
      have hNkPos : (0 : ℝ) < (N k : ℝ) :=
        Nat.cast_pos.mpr hNkPosNat
      have hnPosNat : 0 < n := hNkPosNat.trans_le hkLower
      have hnPos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr hnPosNat
      let s : ℕ := n - N k
      have hadd : N k + s = n := by
        dsimp [s]
        exact Nat.add_sub_of_le hkLower
      have hsBound : s ≤ N (k + 1) - N k := by
        dsimp [s]
        omega
      have hstageRaw :=
        hprefix k s hsBound w.length (by omega) hwk w.get
      have hstage :
          |(intervalWordCount x (N k) s w : ℝ) -
              (s : ℝ) * P.wordMass w| ≤
            4 * β k * (s : ℝ) + M k := by
        simpa using hstageRaw
      have hcoef :
          4 * β k * (s : ℝ) ≤
            4 * |β k| * (s : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_abs_self (β k)) (by linarith))
          (Nat.cast_nonneg s)
      have hstageAbs :
          |(intervalWordCount x (N k) s w : ℝ) -
              (s : ℝ) * P.wordMass w| ≤
            4 * |β k| * (s : ℝ) + M k :=
        hstage.trans (add_le_add_left hcoef (M k : ℝ))
      have hsplitNat := wordCount_add_interval x w (N k) s
      rw [hadd] at hsplitNat
      have hsplit :
          (wordCount x w n : ℝ) =
            (wordCount x w (N k) : ℝ) +
              (intervalWordCount x (N k) s w : ℝ) := by
        exact_mod_cast hsplitNat
      have hcast :
          (N k : ℝ) + (s : ℝ) = (n : ℝ) := by
        exact_mod_cast hadd
      have hdisc :
          |(wordCount x w n : ℝ) -
              (n : ℝ) * P.wordMass w| ≤
            |(wordCount x w (N k) : ℝ) -
              (N k : ℝ) * P.wordMass w| +
            (4 * |β k| * (s : ℝ) + (M k : ℝ)) := by
        calc
          |(wordCount x w n : ℝ) -
              (n : ℝ) * P.wordMass w| =
              |((wordCount x w (N k) : ℝ) -
                  (N k : ℝ) * P.wordMass w) +
                ((intervalWordCount x (N k) s w : ℝ) -
                  (s : ℝ) * P.wordMass w)| := by
            rw [hsplit, ← hcast]
            congr 1
            ring
          _ ≤ |(wordCount x w (N k) : ℝ) -
                  (N k : ℝ) * P.wordMass w| +
                |(intervalWordCount x (N k) s w : ℝ) -
                  (s : ℝ) * P.wordMass w| :=
            abs_add_le _ _
          _ ≤ |(wordCount x w (N k) : ℝ) -
                  (N k : ℝ) * P.wordMass w| +
                (4 * |β k| * (s : ℝ) + (M k : ℝ)) :=
            add_le_add_right hstageAbs _
      have hnorm :
          |(wordCount x w n : ℝ) - (n : ℝ) * P.wordMass w| / (n : ℝ) ≤ G k :=
        normalized_prefix_discrepancy_bound _ _ _ _ _ (N k : ℝ) (n : ℝ)
          (abs_nonneg _) (by positivity) (Nat.cast_nonneg _) hNkPos
          (Nat.cast_le.mpr hkLower) (Nat.cast_le.mpr (Nat.sub_le _ _)) hdisc
      have hGdist := hK k hkK
      have hGlt : G k < ε := by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg (hGnonneg k)] using hGdist
      have hdist :
          dist ((wordCount x w n : ℝ) / (n : ℝ))
              (P.wordMass w) =
            |(wordCount x w n : ℝ) -
                (n : ℝ) * P.wordMass w| / (n : ℝ) := by
        rw [Real.dist_eq]
        have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnPos
        have heq :
            (wordCount x w n : ℝ) / (n : ℝ) - P.wordMass w =
              ((wordCount x w n : ℝ) -
                (n : ℝ) * P.wordMass w) / (n : ℝ) := by
          field_simp [hnne]
        rw [heq, abs_div, abs_of_pos hnPos]
      rw [hdist]
      exact hnorm.trans_lt hGlt
    simpa only [wordCount_fin_eq_blockCount] using hword

end

end Agafonov.Kamae1973
