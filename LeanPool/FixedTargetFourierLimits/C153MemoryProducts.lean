/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153MemoryCertificateAsymptotics
public import LeanPool.FixedTargetFourierLimits.C153MemoryInversion
public import Mathlib.Data.Int.Interval

/-!
# Minimum distance product in Appendix A

The product over the integer band and the multiplicity are literal versions of (A1).
The logarithmic deficit comes from at most two sites per positive distance.
-/

@[expose] public section

namespace C153.Memory

open Asymptotics Filter Finset
open scoped BigOperators ENNReal Topology

/-- The integer band for the Hermite interpolation in (A1). -/
def witnessBand (R q : ℕ) : Finset ℤ := Icc (-(R : ℤ) * q) ((R : ℤ) * q)

/-- Multiplicity `q + 1 - ceil (|s| / R)` from (A1). -/
noncomputable def witnessMultiplicity (R q : ℕ) (s : ℤ) : ℕ :=
  q + 1 - ⌈(s.natAbs : ℝ) / (R : ℝ)⌉₊

/-- The product at the center `r`, omitting that center. -/
noncomputable def witnessProductAt (R q : ℕ) (r : ℤ) : ℝ :=
  ∏ s ∈ (witnessBand R q).erase r, ((s - r).natAbs : ℝ) ^ witnessMultiplicity R q s

theorem band_nonempty (R q : ℕ) : (witnessBand R q).Nonempty := by
  refine ⟨0, ?_⟩
  simp only [witnessBand, mem_Icc, neg_mul]
  exact ⟨neg_nonpos.mpr (by positivity), by positivity⟩

/-- The minimum `W` in (A1). -/
noncomputable def witnessProduct (R q : ℕ) : ℝ :=
  (witnessBand R q).inf' (band_nonempty R q) (witnessProductAt R q)

private theorem sample_deficit (q : ℕ) :
    ∑ d ∈ Ioc 0 q, (Real.log (q : ℝ) - Real.log (d : ℝ)) ≤ q := by
  have hc : (Ioc (0 : ℕ) q).card = q := by simp
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
  linarith [Real.le_sum_log_nat q]

private theorem one_side_deficit {q : ℕ} (hq : 0 < q) {S : Finset ℤ}
    (d : ℤ → ℕ) (hinj : Set.InjOn d S) (hd : ∀ s ∈ S, 0 < d s) :
    ∑ s ∈ S, max 0 (Real.log (q : ℝ) - Real.log (d s : ℝ)) ≤ q := by
  let b : ℕ → ℝ := fun e => Real.log (q : ℝ) - Real.log (e : ℝ)
  let T : Finset ℤ := S.filter (fun s => d s ≤ q)
  have hT (s) (hs : s ∈ T) : 0 < d s ∧ d s ≤ q :=
    ⟨hd s (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩
  have hb (e : ℕ) (he : e ∈ Ioc 0 q) : 0 ≤ b e := by
    have he' := mem_Ioc.mp he
    exact sub_nonneg.2 (Real.log_le_log (by exact_mod_cast he'.1) (by exact_mod_cast he'.2))
  calc
    _ = ∑ s ∈ T, b (d s) := by
      rw [← sum_filter_add_sum_filter_not S (fun s => d s ≤ q)]
      have hnear : ∑ s ∈ T, max 0 (b (d s)) = ∑ s ∈ T, b (d s) := by
        refine sum_congr rfl fun s hs => max_eq_right (hb (d s) (mem_Ioc.2 (hT s hs)))
      have hfar : ∑ s ∈ S.filter (fun s => ¬d s ≤ q), max 0 (b (d s)) = 0 := by
        refine sum_eq_zero fun s hs => max_eq_left ?_
        have hqd := lt_of_not_ge (mem_filter.mp hs).2
        exact sub_nonpos.2 (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqd.le))
      change (∑ s ∈ T, max 0 (b (d s))) +
        (∑ s ∈ S.filter (fun s => ¬d s ≤ q), max 0 (b (d s))) = _
      rw [hnear, hfar, add_zero]
    _ ≤ ∑ e ∈ Ioc 0 q, b e := by
      refine sum_le_sum_of_injOn d (hinj.mono ?_) ?_ (fun _ _ => le_rfl) (fun e he _ => hb e he)
      · exact fun _ hs => (mem_filter.mp hs).1
      · intro e he
        obtain ⟨s, hs, rfl⟩ := mem_image.mp he
        exact mem_Ioc.2 (hT s hs)
    _ ≤ q := sample_deficit q

private theorem distance_deficit {q : ℕ} (hq : 0 < q) (S : Finset ℤ) (r : ℤ)
    (hr : r ∉ S) :
    ∑ s ∈ S, max 0 (Real.log (q : ℝ) - Real.log ((s - r).natAbs : ℝ)) ≤ 2 * q := by
  let d : ℤ → ℕ := fun s => (s - r).natAbs
  have hd (s) (hs : s ∈ S) : 0 < d s := by
    have hne : s ≠ r := by intro h; exact hr (h ▸ hs)
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  rw [← sum_filter_add_sum_filter_not S (fun s => r ≤ s)]
  have hlo : ∑ s ∈ S.filter (fun s => r ≤ s),
      max 0 (Real.log (q : ℝ) - Real.log (d s : ℝ)) ≤ q := by
    refine one_side_deficit hq d ?_ (fun s hs => hd s (mem_filter.mp hs).1)
    intro a ha b hb hab
    have h := congrArg (fun e : ℕ => (e : ℤ)) hab
    dsimp only [d] at h
    rw [Int.natAbs_of_nonneg (sub_nonneg.mpr (mem_filter.mp ha).2),
      Int.natAbs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hb).2)] at h
    omega
  have hhi : ∑ s ∈ S.filter (fun s => ¬r ≤ s),
      max 0 (Real.log (q : ℝ) - Real.log (d s : ℝ)) ≤ q := by
    refine one_side_deficit hq d ?_ (fun s hs => hd s (mem_filter.mp hs).1)
    intro a ha b hb hab
    have h := congrArg (fun e : ℕ => (e : ℤ)) hab
    dsimp only [d] at h
    rw [Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp ha).2)),
      Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp hb).2))] at h
    omega
  change (∑ s ∈ S.filter (fun s => r ≤ s), _) + (∑ s ∈ S.filter (fun s => ¬r ≤ s), _) ≤ _
  linarith

private theorem band_card (R j : ℕ) : (witnessBand R j).card = 2 * R * j + 1 := by
  have h : -(R : ℤ) * (j : ℤ) ≤ (R : ℤ) * (j : ℤ) + 1 := by
    rw [neg_mul]
    linarith [show 0 ≤ (R : ℤ) * (j : ℤ) by positivity]
  have hc := Int.card_Icc_of_le _ _ h
  unfold witnessBand
  exact_mod_cast (show ((Icc (-(R : ℤ) * j) ((R : ℤ) * j)).card : ℤ) =
    2 * (R : ℤ) * (j : ℤ) + 1 by rw [hc]; ring)

private theorem band_mem_iff_ceil {R j : ℕ} (hR : 0 < R) (s : ℤ) :
    s ∈ witnessBand R j ↔ ⌈(s.natAbs : ℝ) / (R : ℝ)⌉₊ ≤ j := by
  simp only [witnessBand, mem_Icc, Nat.ceil_le, div_le_iff₀ (show (0 : ℝ) < R by positivity)]
  rw [mul_comm (j : ℝ)]
  norm_cast
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le, neg_mul]
  push_cast
  rfl

private theorem sum_multiplicity {R q : ℕ} (hR : 0 < R) :
    ∑ s ∈ witnessBand R q, witnessMultiplicity R q s = witnessNodes R q := by
  let J := range (q + 1)
  have hflip : ∀ s : ℤ, witnessMultiplicity R q s =
      ∑ j ∈ J, if s ∈ witnessBand R j then 1 else 0 := by
    intro s
    simp_rw [band_mem_iff_ceil hR]
    rw [← sum_filter]
    simp only [J, sum_const, nsmul_eq_mul, mul_one]
    rw [show (range (q + 1)).filter (fun j => ⌈(s.natAbs : ℝ) / (R : ℝ)⌉₊ ≤ j) =
        Ico ⌈(s.natAbs : ℝ) / (R : ℝ)⌉₊ (q + 1) by ext; simp [and_comm]]
    simp [witnessMultiplicity]
  simp_rw [hflip]
  rw [sum_comm]
  have hslice : ∀ j ∈ J, (∑ s ∈ witnessBand R q, if s ∈ witnessBand R j then 1 else 0) =
      (witnessBand R j).card := by
    intro j hj
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    apply congrArg Finset.card
    ext s
    simp only [mem_filter, and_iff_right_iff_imp]
    intro hs
    exact (band_mem_iff_ceil hR s).2 ((band_mem_iff_ceil hR s).1 hs |>.trans
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [sum_congr rfl hslice]
  simp_rw [band_card, mul_assoc, sum_add_distrib, ← mul_sum]
  simp only [J, sum_const, card_range, nsmul_eq_mul, mul_one]
  have h := sum_range_id_mul_two (q + 1)
  rw [Nat.add_sub_cancel] at h
  rw [← mul_sum, ← mul_assoc, mul_comm 2 R, mul_assoc R, mul_comm 2, h]
  change R * ((q + 1) * q) + (q + 1) = (q + 1) * (R * q + 1)
  ring

private theorem product_at_pos (R q : ℕ) (r : ℤ) : 0 < witnessProductAt R q r := by
  unfold witnessProductAt
  refine prod_pos fun s hs => pow_pos ?_ _
  exact_mod_cast Int.natAbs_pos.mpr (sub_ne_zero.mpr (ne_of_mem_erase hs))

/-- Every factor in (A1) is positive, and the minimum is attained. -/
theorem witnessProduct_pos (R q : ℕ) : 0 < witnessProduct R q := by
  obtain ⟨r, _, hr⟩ := exists_mem_eq_inf' (band_nonempty R q) (witnessProductAt R q)
  rw [witnessProduct, hr]
  exact product_at_pos R q r

private theorem log_product_at (R q : ℕ) (r : ℤ) :
    Real.log (witnessProductAt R q r) = ∑ s ∈ (witnessBand R q).erase r,
      (witnessMultiplicity R q s : ℝ) * Real.log ((s - r).natAbs : ℝ) := by
  unfold witnessProductAt
  rw [Real.log_prod]
  · simp only [Real.log_pow]
  · intro s hs
    have hd : (0 : ℝ) < (s - r).natAbs := by
      exact_mod_cast Int.natAbs_pos.mpr (sub_ne_zero.mpr (ne_of_mem_erase hs))
    exact (pow_pos hd _).ne'

private theorem distance_upper {R q : ℕ} {s r : ℤ}
    (hs : s ∈ witnessBand R q) (hr : r ∈ witnessBand R q) :
    ((s - r).natAbs : ℝ) ≤ 2 * (R : ℝ) * (q : ℝ) := by
  simp only [witnessBand, mem_Icc, neg_mul] at hs hr
  exact_mod_cast (show ((s - r).natAbs : ℤ) ≤ 2 * (R : ℤ) * (q : ℤ) by
    rw [Int.natCast_natAbs, abs_le]
    constructor <;> linarith [hs.1, hs.2, hr.1, hr.2])

private theorem local_log_bounds {R q : ℕ} (hR : 0 < R) (hq : 0 < q) {r : ℤ}
    (hr : r ∈ witnessBand R q) :
    ((witnessNodes R q : ℝ) - (q + 1)) * Real.log q - 2 * (q : ℝ) * (q + 1) ≤
        Real.log (witnessProductAt R q r) ∧
      Real.log (witnessProductAt R q r) ≤ (witnessNodes R q : ℝ) *
        (Real.log (2 * (R : ℝ)) + Real.log q) := by
  let S := (witnessBand R q).erase r
  let d : ℤ → ℕ := fun s => (s - r).natAbs
  let w : ℤ → ℕ := witnessMultiplicity R q
  let N : ℕ := witnessNodes R q
  have hw (s : ℤ) : w s ≤ q + 1 := Nat.sub_le _ _
  have hmass : (∑ s ∈ S, (w s : ℝ)) + (w r : ℝ) = (N : ℝ) := by
    exact_mod_cast ((sum_erase_add _ w hr).trans (sum_multiplicity hR))
  have hq0 : (0 : ℝ) < q := by positivity
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hR2 : (1 : ℝ) ≤ 2 * (R : ℝ) := by
    linarith [show (1 : ℝ) ≤ R by exact_mod_cast hR]
  have hRc : 0 < (2 : ℝ) * R := by positivity
  have hlogR := Real.log_nonneg hR2
  have hd (s : ℤ) (hs : s ∈ S) : (0 : ℝ) < d s := by
    exact_mod_cast Int.natAbs_pos.mpr (sub_ne_zero.mpr (ne_of_mem_erase hs))
  rw [log_product_at]
  change _ ≤ ∑ s ∈ S, (w s : ℝ) * Real.log (d s : ℝ) ∧
    (∑ s ∈ S, (w s : ℝ) * Real.log (d s : ℝ)) ≤ _
  constructor
  · have hclip := distance_deficit hq S r (notMem_erase _ _)
    have hdef : ∑ s ∈ S, (w s : ℝ) * (Real.log (q : ℝ) - Real.log (d s : ℝ)) ≤
        (q + 1 : ℝ) * (2 * q) := calc
      _ ≤ ∑ s ∈ S, (q + 1 : ℝ) * max 0 (Real.log (q : ℝ) - Real.log (d s : ℝ)) := by
        refine sum_le_sum fun s _ => ?_
        exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hw s) (le_max_left _ _))
      _ = (q + 1 : ℝ) * (∑ s ∈ S, max 0 (Real.log (q : ℝ) - Real.log (d s : ℝ))) :=
        (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hclip (by positivity)
    simp_rw [mul_sub] at hdef
    rw [sum_sub_distrib, ← sum_mul] at hdef
    have hw' : (w r : ℝ) ≤ q + 1 := by exact_mod_cast hw r
    change ((N : ℝ) - (q + 1)) * Real.log q - 2 * (q : ℝ) * (q + 1) ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hw' hlq, congrArg (· * Real.log (q : ℝ)) hmass]
  · calc
      _ ≤ ∑ s ∈ S, (w s : ℝ) * (Real.log (2 * (R : ℝ)) + Real.log q) := by
        refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.log_mul hRc.ne' hq0.ne']
        exact Real.log_le_log (hd s hs) (distance_upper (mem_of_mem_erase hs) hr)
      _ = (∑ s ∈ S, (w s : ℝ)) * (Real.log (2 * (R : ℝ)) + Real.log q) := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by change _ ≤ (N : ℝ); linarith [show (0 : ℝ) ≤ w r by positivity])
        (add_nonneg hlogR hlq)

/-- The literal minimum `W` has logarithm `R q² log q + O(q²)` at fixed positive `R`. -/
theorem witness_product_log_expansion {R : ℕ} (hR : 0 < R) :
    (fun q : ℕ => Real.log (witnessProduct R q) - (R : ℝ) * (q : ℝ) ^ 2 * Real.log q)
      =O[atTop] (fun q : ℕ => (q : ℝ) ^ 2) := by
  let C : ℝ := 4 + ((R : ℝ) + 2) + 2 * ((R : ℝ) + 1) * Real.log (2 * (R : ℝ))
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by positivity
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hlq' : Real.log (q : ℝ) ≤ q := Real.log_le_self hq0.le
  have hR2 : (1 : ℝ) ≤ 2 * (R : ℝ) := by
    linarith [show (1 : ℝ) ≤ R by exact_mod_cast hR]
  have hlogR := Real.log_nonneg hR2
  obtain ⟨r, hr, heq⟩ := exists_mem_eq_inf' (band_nonempty R q) (witnessProductAt R q)
  obtain ⟨hlo, hhi⟩ := local_log_bounds hR hq hr
  have hN : (witnessNodes R q : ℝ) = (R : ℝ) * (q : ℝ) ^ 2 + ((R : ℝ) + 1) * q + 1 := by
    push_cast [witnessNodes]
    ring
  have hNlower : (R : ℝ) * (q : ℝ) ^ 2 ≤ (witnessNodes R q : ℝ) - (q + 1) := by
    rw [hN]
    nlinarith [show 0 ≤ (R : ℝ) * q by positivity]
  have hNupper : (witnessNodes R q : ℝ) ≤ (2 * ((R : ℝ) + 1)) * (q : ℝ) ^ 2 := by
    push_cast [witnessNodes]
    calc
      _ ≤ (2 * (q : ℝ)) * (((R : ℝ) + 1) * (q : ℝ)) := by gcongr <;> linarith
      _ = _ := by ring
  simp only [witnessProduct, heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (q : ℝ))]
  rw [abs_le]
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hNlower hlq
    have h2 : 2 * (q : ℝ) * (q + 1) ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
    have hC : 4 ≤ C := by
      dsimp only [C]
      linarith [show 0 ≤ 2 * ((R : ℝ) + 1) * Real.log (2 * (R : ℝ)) by positivity]
    linarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (q : ℝ))]
  · have hdiff : (witnessNodes R q : ℝ) - (R : ℝ) * (q : ℝ) ^ 2 ≤ ((R : ℝ) + 2) * q := by
      rw [hN]
      linarith
    have hterm := (mul_le_mul_of_nonneg_right hdiff hlq).trans
      (mul_le_mul_of_nonneg_left hlq' (by positivity))
    have hrest := mul_le_mul_of_nonneg_right hNupper hlogR
    dsimp only [C]
    nlinarith

/-- The log expansion in Theorem 2, using the literal (A1)–(A2) certificate. -/
theorem literal_error_log_expansion {R : ℕ} (hR : 0 < R) {D : ℝ} (hD : 0 < D) :
    (fun q : ℕ => Real.log (witnessError R D (witnessProduct R q) q)⁻¹ -
        4 * (R : ℝ) * (q : ℝ) ^ 2 * Real.log q)
      =O[atTop] (fun q : ℕ => (q : ℝ) ^ 2) :=
  witness_error_log_expansion hR hD (witnessProduct R)
    (Eventually.of_forall (witnessProduct_pos R)) (witness_product_log_expansion hR)

/-- The literal (A2) floor is strictly positive for every positive phase count. -/
theorem literal_error_pos (R : ℕ) {D : ℝ} (hD : 0 < D) {q : ℕ} (hq : 0 < q) :
    0 < witnessError R D (witnessProduct R q) q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN : 0 < (witnessNodes R q : ℝ) := by unfold witnessNodes; positivity
  have hm : 0 < (witnessModulus R D q : ℝ) := by
    unfold witnessModulus
    exact (by positivity : (0 : ℝ) < 128 * (1 + D) * (q : ℝ) *
      (witnessNodes R q : ℝ) ^ 2).trans_le (Nat.le_ceil _)
  have hW : 0 < witnessProduct R q := witnessProduct_pos R q
  have h2q : 0 < ((2 : ℕ) : ℝ) ^ q - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hq))
  have hK : 0 < witnessK R D (witnessProduct R q) q := by
    unfold witnessK
    exact div_pos (by positivity) hW
  unfold witnessError
  exact inv_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) hK)
    (pow_pos (by positivity) _)) h2q)

/-- Finite phase counts have a positive floor, so feasible counts tend to infinity. -/
private theorem literal_counts_tendsto {R : ℕ} {D : ℝ} (hD : 0 < D) (Q : ℝ → ℕ)
    (hfeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < Q ε ∧ witnessError R D (witnessProduct R (Q ε)) (Q ε) ≤ ε) :
    Tendsto Q (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop.2
  intro M
  let f : ℕ → ℝ := fun q => if q = 0 then 1 else witnessError R D (witnessProduct R q) q
  have hf (q : ℕ) : 0 < f q := by
    by_cases hq : q = 0
    · simp [f, hq]
    · simpa [f, hq] using literal_error_pos R hD (Nat.pos_of_ne_zero hq)
  have hn : (range (M + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  let δ : ℝ := (range (M + 1)).inf' hn f
  obtain ⟨q, _, heq⟩ := exists_mem_eq_inf' hn f
  have hδ : 0 < δ := by
    change 0 < (range (M + 1)).inf' hn f
    rw [heq]
    exact hf q
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < δ :=
    (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).eventually_lt_const hδ
  filter_upwards [hfeas, hsmall] with ε hε hsmallε
  by_contra! hq
  have hmem : Q ε ∈ range (M + 1) := mem_range.mpr (hq.trans (Nat.lt_succ_self M))
  have hle : δ ≤ f (Q ε) := inf'_le f hmem
  have hfe : f (Q ε) ≤ ε := by simpa [f, Nat.ne_of_gt hε.1] using hε.2
  exact (not_lt_of_ge (hle.trans hfe)) hsmallε

/-- The Eq. (11) constant after substituting the literal certificate of (A1)–(A2).

The feasible phase count is assumed positive. The conclusion requires no additional bound on `Q`.
-/
theorem literal_certificate_liminf {R : ℕ} (hR : 0 < R) {D : ℝ} (hD : 0 < D) (Q : ℝ → ℕ)
    (hfeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < Q ε ∧ witnessError R D (witnessProduct R (Q ε)) (Q ε) ≤ ε) :
    ENNReal.ofReal (1 / Real.sqrt (2 * R)) ≤
      liminf (fun ε => ENNReal.ofReal
        ((Q ε : ℝ) * Real.sqrt (Real.log (Real.log (1 / ε)) / Real.log (1 / ε))))
        (𝓝[>] (0 : ℝ)) := by
  refine certificate_liminf (by positivity) _ Q (literal_counts_tendsto hD Q hfeas) ?_
    (literal_error_log_expansion hR hD)
  exact hfeas.mono fun _ h => ⟨literal_error_pos R hD h.1, h.2⟩

end C153.Memory
