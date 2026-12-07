/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A2Statements
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Positive prefix codes and entropy in an arbitrary coding alphabet

Becher and Heiber, Normal numbers and finite automata, TCS 477
(2013), pp. 112–113, U4. Exact ceiling lengths, Kraft inequality,
finite prefix cancellation, maximal entropy and positive smoothing.
The greedy Kraft theorem and the natural-log entropy inequalities
are taken from the shared prefix-code development.
-/

@[expose] public section



namespace Agafonov.Becher.A2

open scoped BigOperators
noncomputable section

/-- U4: the shared Kraft sufficiency theorem already permits any
finite input index type and any output alphabet of size at least two. -/
theorem kraftStatement_holds : kraftStatement := by
  intro b d hb _hd l hl hK
  exact kraft_exists_prefix_free b hb l hl hK

/-- Every weight in a positive normalized law with at least two
indices is strictly smaller than one. -/
private theorem a2_weight_lt_one {ι : Type*} [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i ≤ 1) (i : ι) :
    p i < 1 := by
  classical
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card ι by omega) i
  let t := (Finset.univ : Finset ι).erase i
  have hmem : j ∈ t := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have htail : p j ≤ ∑ k ∈ t, p k :=
    Finset.single_le_sum (fun k _ => (hp k).le) hmem
  have he : (∑ k ∈ t, p k) + p i = ∑ k, p k :=
    Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)
  calc
    p i < p j + p i := lt_add_of_pos_left _ (hp j)
    _ ≤ (∑ k ∈ t, p k) + p i := add_le_add htail le_rfl
    _ = _ := he
    _ ≤ 1 := hs

/-- The exact ceiling lengths of a positive law satisfy Kraft and
are all positive. Unlike a strict overhead estimate alone, this
retains the exact prescribed length at each index (U4, E6). -/
theorem positiveWeights_exactCode {ι : Type*} [Fintype ι] (b : ℕ)
    (hb : 2 ≤ b) (hι : 2 ≤ Fintype.card ι) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i ≤ 1) :
    ∃ code : ι → List (Fin b), PrefixFree code ∧
      (∀ i, code i ≠ []) ∧
      (∀ i, (code i).length = ⌈-Real.logb (b : ℝ) (p i)⌉₊) ∧
      (∑ i, ((b : ℝ)⁻¹)^((code i).length)) ≤ 1 := by
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hbpos : 0 < (b : ℝ) := zero_lt_one.trans hbR
  let l (i : ι) := ⌈-Real.logb (b : ℝ) (p i)⌉₊
  have hx (i : ι) : 0 < -Real.logb (b : ℝ) (p i) :=
    neg_pos.mpr (Real.logb_neg hbR (hp i) (a2_weight_lt_one hι p hp hs i))
  have hl (i : ι) : 1 ≤ l i := Nat.one_le_ceil_iff.mpr (hx i)
  have hw (i : ι) : ((b : ℝ)⁻¹)^l i ≤ p i := by
    have hc : -Real.logb (b : ℝ) (p i) ≤ (l i : ℝ) := Nat.le_ceil _
    have he : -(l i : ℝ) ≤ Real.logb (b : ℝ) (p i) := by
      simpa only [neg_neg] using neg_le_neg hc
    calc
      ((b : ℝ)⁻¹)^l i = (b : ℝ)^(-(l i : ℝ)) := by
        rw [Real.rpow_neg hbpos.le, Real.rpow_natCast, inv_pow]
      _ ≤ (b : ℝ)^Real.logb (b : ℝ) (p i) :=
        Real.rpow_le_rpow_of_exponent_le hbR.le he
      _ = p i := Real.rpow_logb hbpos (ne_of_gt hbR) (hp i)
  have hK : (∑ i, ((b : ℝ)⁻¹)^l i) ≤ 1 :=
    (Finset.sum_le_sum (fun i _ => hw i)).trans hs
  obtain ⟨code, hfree, hlen⟩ := kraft_exists_prefix_free b hb l hl hK
  refine ⟨code, hfree, ?_, hlen, ?_⟩
  · intro i hnil
    have he := hlen i
    rw [hnil, List.length_nil] at he
    have hli := hl i
    omega
  · have he : (∑ i, ((b : ℝ)⁻¹)^((code i).length)) =
        ∑ i, ((b : ℝ)⁻¹)^l i :=
      Finset.sum_congr rfl (fun i _ => congrArg (fun n : ℕ => ((b : ℝ)⁻¹)^n) (hlen i))
    exact he.le.trans hK

/-- U4: positive probabilities give nonempty prefix codewords
of exactly the Shannon ceiling lengths. -/
theorem positivePrefixCodeStatement_holds : positivePrefixCodeStatement := by
  intro b d hb hd r hr
  exact positiveWeights_exactCode b hb (by simpa only [Fintype.card_fin] using hd)
    r.prob hr r.sum_eq_one.le

/-- U4: the same code construction on the complete product law. -/
theorem productPrefixCodeStatement_holds : productPrefixCodeStatement := by
  intro b d m hb hd hm r hr
  have hc : 2 ≤ Fintype.card (Fin m → Fin d) := groupedCard_ge_two d m hd hm
  have hpos (u : Fin m → Fin d) : 0 < r.wordMass (List.ofFn u) := by
    rw [LetterDistribution.wordMass_ofFn]
    exact Finset.prod_pos (fun i _ => hr (u i))
  exact positiveWeights_exactCode b hb hc
    (fun u : Fin m → Fin d => r.wordMass (List.ofFn u)) hpos (r.sum_wordMass m).le

/-- U4: nonempty prefix-free codewords allow cancellation of a
coded prefix, by the shared finite decoding theorem. -/
theorem prefixDecodingStatement_holds : prefixDecodingStatement := by
  intro b d _hb _hd code hp hne u v huv
  exact flatMap_cancel b code hp hne u v huv

/-- Change the normalization of the shared entropy sum from nats
to the prescribed output alphabet. -/
theorem entropyIn_eq_log_sum {d : ℕ} (b : ℕ) (hb : 2 ≤ b)
    (p : LetterDistribution d) :
    entropyIn b hb p = (∑ i, Real.negMulLog (p.prob i)) / Real.log (b : ℝ) := by
  unfold entropyIn LetterDistribution.entropyBits
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  congr 1
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]

/-- Cross-entropy uses the same positive normalization as entropy. -/
theorem crossEntropyIn_eq_log_sum {d : ℕ} (b : ℕ) (hb : 2 ≤ b)
    (p r : LetterDistribution d) (hr : ∀ i, 0 < r.prob i) :
    crossEntropyIn b hb p r hr =
      (∑ i, (p.prob i * (-Real.log (r.prob i)))) / Real.log (b : ℝ) := by
  unfold crossEntropyIn
  calc
    _ = ∑ i, (p.prob i * (-Real.log (r.prob i)) * (Real.log (b : ℝ))⁻¹) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold Real.logb
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [← Finset.sum_mul, div_eq_mul_inv]

private theorem uniform_entropy_sum {d : ℕ} (p : LetterDistribution d)
    (hu : ∀ i, p.prob i = (d : ℝ)⁻¹) :
    (∑ i, Real.negMulLog (p.prob i)) = Real.log (d : ℝ) := by
  calc
    _ = ∑ i, (p.prob i * Real.log (d : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold Real.negMulLog
      rw [hu i, Real.log_inv]
      ring
    _ = _ := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

/-- U4: the maximum entropy is attained exactly by the uniform law,
including the possibility of zero mass at some symbols in other laws. -/
theorem entropyMaximumStatement_holds : entropyMaximumStatement := by
  intro b d hb _hd p
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  rw [entropyIn_eq_log_sum]
  change (∑ i, Real.negMulLog (p.prob i)) / Real.log (b : ℝ) ≤
      Real.log (d : ℝ) / Real.log (b : ℝ) ∧
    ((∑ i, Real.negMulLog (p.prob i)) / Real.log (b : ℝ) =
      Real.log (d : ℝ) / Real.log (b : ℝ) ↔
      ∀ i, p.prob i = (d : ℝ)⁻¹)
  have hle := entropy_le_log_card p.prob p.nonneg p.sum_eq_one
  rw [Fintype.card_fin] at hle
  refine ⟨div_le_div_of_nonneg_right hle hlog.le, ?_⟩
  constructor
  · intro he
    by_contra hnu
    have hn : ∃ i : Fin d, p.prob i ≠ 1 / (Fintype.card (Fin d) : ℝ) := by
      by_contra hnone
      apply hnu
      intro i
      have hi : ¬ p.prob i ≠ 1 / (Fintype.card (Fin d) : ℝ) :=
        fun h => hnone ⟨i, h⟩
      simpa only [Fintype.card_fin, one_div] using not_not.mp hi
    have hlt := entropy_lt_log_card p.prob p.nonneg p.sum_eq_one hn
    rw [Fintype.card_fin] at hlt
    exact (ne_of_lt (div_lt_div_of_pos_right hlt hlog)) he
  · intro hu
    rw [uniform_entropy_sum p hu]

/-- U4, E6 and E20: smoothing includes every symbol of a possibly
zero-supported nonuniform law, while preserving a strict coding gap. -/
theorem positiveSmoothingStatement_holds : positiveSmoothingStatement := by
  intro b d hb hd p hne
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlog : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hn : ∃ i : Fin d, p.prob i ≠ 1 / (Fintype.card (Fin d) : ℝ) := by
    simpa only [Fintype.card_fin, one_div] using hne
  have hlt := entropy_lt_log_card p.prob p.nonneg p.sum_eq_one hn
  rw [Fintype.card_fin] at hlt
  let gap := Real.log (d : ℝ) - ∑ i, Real.negMulLog (p.prob i)
  have hgap : 0 < gap := sub_pos.mpr hlt
  let η := 1 - Real.exp (-gap / 2)
  have hη : 0 < η := by
    change 0 < 1 - Real.exp (-gap / 2)
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hηone : η < 1 := by
    change 1 - Real.exp (-gap / 2) < 1
    exact sub_lt_self _ (Real.exp_pos _)
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hr, hsum, hcross⟩ :=
    smoothing_bound p.prob p.nonneg p.sum_eq_one η hη hηone
  simp only [Fintype.card_fin] at hr hsum hcross
  let r : LetterDistribution d :=
    ⟨fun i => (1 - η) * p.prob i + η / (d : ℝ),
      fun i => (hr i).le, hsum⟩
  have hrpos : ∀ i, 0 < r.prob i := hr
  refine ⟨r, hrpos, ?_⟩
  rw [crossEntropyIn_eq_log_sum]
  change (∑ i, (p.prob i * (-Real.log (r.prob i)))) / Real.log (b : ℝ) <
    Real.log (d : ℝ) / Real.log (b : ℝ)
  apply div_lt_div_of_pos_right _ hlog
  have hkeep : 1 - η = Real.exp (-gap / 2) := by
    change 1 - (1 - Real.exp (-gap / 2)) = _
    ring
  have hcross' : (∑ i, (p.prob i * (-Real.log (r.prob i)))) ≤
      (∑ i, Real.negMulLog (p.prob i)) - Real.log (1 - η) := hcross
  have hlogkeep : Real.log (1 - η) = -gap / 2 := by
    rw [hkeep, Real.log_exp]
  rw [hlogkeep] at hcross'
  have hgapEq : gap = Real.log (d : ℝ) - ∑ i, Real.negMulLog (p.prob i) := rfl
  linarith only [hcross', hgapEq, hgap]

end
end Agafonov.Becher.A2
