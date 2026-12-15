/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.StatementsDLLM
public import Mathlib.Data.Finset.Max

/-!
# Counting extensions of a binary gale

Dai, Lathrop, Lutz and Mayordomo (2004), Lemmas 3.1–3.4.
Discounting a gale by extension length turns each cylinder into a conserved
mass. A finite antichain can therefore be summed at a common depth.
-/

@[expose] public section



namespace Agafonov.FSD

open scoped BigOperators

open Classical in
private theorem two_pos : (0 : ℝ) < 2 := by norm_num

open Classical in
private theorem gale_children {s : ℝ} {d : Word → ℝ} (hd : IsGale s d) (w : Word) :
    d (w ++ [false]) + d (w ++ [true]) = (2 : ℝ) ^ s * d w := by
  calc
    _ = (2 : ℝ) ^ (0 : ℝ) * (d (w ++ [false]) + d (w ++ [true])) := by
      rw [Real.rpow_zero, one_mul]
    _ = (2 : ℝ) ^ s * d w := by
      rw [hd.2.2 w, ← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel]

open Classical in
/-- Total capital over extensions at a fixed depth (DLLM 3.1–3.2). -/
theorem gale_level_sum {s : ℝ} {d : Word → ℝ} (hd : IsGale s d)
    (w : Word) (l : ℕ) :
    (∑ u : Fin l → Bool, d (w ++ List.ofFn u)) = (2 : ℝ) ^ (s * l) * d w := by
  induction l generalizing w with
  | zero => simp
  | succ l ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (l + 1) => Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ]
    have hword (b : Bool) (u : Fin l → Bool) :
        w ++ b :: List.ofFn u = (w ++ [b]) ++ List.ofFn u := by
      rw [List.append_assoc]
      rfl
    simp_rw [hword, ih]
    rw [← Finset.mul_sum, Fintype.sum_bool, add_comm (d (w ++ [true])), gale_children hd]
    rw [← mul_assoc, ← Real.rpow_add two_pos, Nat.cast_succ, mul_add, mul_one]

open Classical in
private def wordLevel (n : ℕ) : Finset Word :=
  Finset.univ.image (List.ofFn : (Fin n → Bool) → Word)

open Classical in
private theorem mem_wordLevel {n : ℕ} {u : Word} : u ∈ wordLevel n ↔ u.length = n := by
  constructor
  · rintro h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h
    exact List.length_ofFn
  · intro h
    subst n
    exact Finset.mem_image.mpr ⟨u.get, Finset.mem_univ _, List.ofFn_get u⟩

open Classical in
private theorem sum_wordLevel {s : ℝ} {d : Word → ℝ} (hd : IsGale s d) (w : Word) (n : ℕ) :
    (∑ u ∈ wordLevel n, d (w ++ u)) = (2 : ℝ) ^ (s * n) * d w := by
  unfold wordLevel
  rw [Finset.sum_image (fun _ _ _ _ h => List.ofFn_injective h)]
  exact gale_level_sum hd w n

open Classical in
private theorem prefix_of_common_extension (u v a b : Word)
    (heq : u ++ a = v ++ b) (hle : u.length ≤ v.length) : ∃ t, v = u ++ t := by
  refine ⟨v.drop u.length, ?_⟩
  have ht := congrArg (List.take u.length) heq
  rw [List.take_left, List.take_append_of_le_length hle] at ht
  exact (List.take_append_drop u.length v).symm.trans (congrArg (· ++ v.drop u.length) ht.symm)

open Classical in
/-- Discounted capital over a finite prefix antichain is bounded by its parent (DLLM 3.1). -/
theorem prefixKraft_holds : prefixKraftStatement := by
  intro s d hd B hB w
  let n := (B.image List.length).sup id
  have hlen (u : Word) (hu : u ∈ B) : u.length ≤ n :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem List.length hu)
  let extensions (u : Word) : Finset Word :=
    (wordLevel (n - u.length)).image (fun v => u ++ v)
  have hsubset : B.biUnion extensions ⊆ wordLevel n := by
    intro z hz
    obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hzu
    have hvlen := mem_wordLevel.mp hv
    exact mem_wordLevel.mpr (by rw [List.length_append, hvlen]; have := hlen u hu; omega)
  have hdisjoint : (B : Set Word).PairwiseDisjoint extensions := by
    intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro z hzu hzv
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hzu
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hzv
    rcases le_total u.length v.length with h | h
    · exact huv (hB u hu v hv (prefix_of_common_extension u v a b (ha.trans hb.symm) h))
    · exact huv (hB v hv u hu (prefix_of_common_extension v u b a (hb.trans ha.symm) h)).symm
  have hsum (u : Word) (hu : u ∈ B) :
      (∑ v ∈ extensions u, d (w ++ v)) =
        (2 : ℝ) ^ (s * n) * ((2 : ℝ) ^ (-s * u.length) * d (w ++ u)) := by
    unfold extensions
    rw [Finset.sum_image (fun _ _ _ _ h => List.append_cancel_left h)]
    simp_rw [← List.append_assoc]
    rw [sum_wordLevel hd, ← mul_assoc, ← Real.rpow_add two_pos, Nat.cast_sub (hlen u hu)]
    ring_nf
  have hm : (∑ z ∈ B.biUnion extensions, d (w ++ z)) ≤
      ∑ z ∈ wordLevel n, d (w ++ z) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun z _ _ => hd.2.1 _)
  rw [Finset.sum_biUnion hdisjoint, sum_wordLevel hd] at hm
  have hs : (∑ u ∈ B, ∑ v ∈ extensions u, d (w ++ v)) =
      (2 : ℝ) ^ (s * n) * ∑ u ∈ B, ((2 : ℝ) ^ (-s * u.length) * d (w ++ u)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hsum
  rw [hs] at hm
  exact le_of_mul_le_mul_left hm (Real.rpow_pos_of_pos two_pos _)

open Classical in
/-- The capital at a single extension is bounded by its depth factor (DLLM 3.3). -/
theorem extensionBound_holds : extensionBoundStatement := by
  intro s d hd w u
  have h := prefixKraft_holds s d hd {u} (by simp) w
  rw [Finset.sum_singleton, neg_mul, Real.rpow_neg (le_of_lt two_pos)] at h
  rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos two_pos _)] at h
  exact h

open Classical in
/-- The strict level count includes the case of a zero-capital parent (DLLM 3.2). -/
theorem expensiveExtensions_holds : expensiveExtensionsStatement := by
  intro s d hd w l a ha
  let B := (Finset.univ : Finset (Fin l → Bool)).filter (fun u =>
    a * (2 : ℝ) ^ ((s - 1) * l) * d w < d (w ++ List.ofFn u))
  change (B.card : ℝ) < (2 : ℝ) ^ l / a
  by_cases hB : B.Nonempty
  · have hw : 0 < d w := by
      obtain ⟨u, hu⟩ := hB
      have hu := (Finset.mem_filter.mp hu).2
      have hb := extensionBound_holds s d hd w (List.ofFn u)
      rcases (hd.2.1 w).lt_or_eq with hp | hz
      · exact hp
      · rw [← hz, mul_zero] at hu hb
        exact (hu.not_ge hb).elim
    have hlt : (B.card : ℝ) * (a * (2 : ℝ) ^ ((s - 1) * l) * d w) <
        ∑ u ∈ B, d (w ++ List.ofFn u) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hB (fun u hu => (Finset.mem_filter.mp hu).2)
    have hle : (∑ u ∈ B, d (w ++ List.ofFn u)) ≤ (2 : ℝ) ^ (s * l) * d w := by
      rw [← gale_level_sum hd w l]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hd.2.1 _)
    have hm := hlt.trans_le hle
    have he : (2 : ℝ) ^ (s * l) = (2 : ℝ) ^ l * (2 : ℝ) ^ ((s - 1) * l) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      congr 1
      ring
    rw [he] at hm
    have hp : 0 < (2 : ℝ) ^ ((s - 1) * l) := Real.rpow_pos_of_pos two_pos _
    apply (lt_div_iff₀ ha).mpr
    apply lt_of_mul_lt_mul_right _ hp.le
    apply lt_of_mul_lt_mul_right _ hw.le
    simpa only [mul_assoc] using hm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty, Nat.cast_zero]
    exact div_pos (by positivity) ha

open Classical in
/-- Increasing the exponent preserves gale success (DLLM 3.4). -/
theorem rescaleGale_holds : rescaleGaleStatement := by
  intro s t d hd ht
  dsimp only
  refine ⟨⟨ht, fun w => mul_nonneg (Real.rpow_nonneg two_pos.le _) (hd.2.1 w), ?_⟩, ?_⟩
  · intro w
    have h (b : Bool) : (2 : ℝ) ^ ((t - s) * (w ++ [b]).length) =
        (2 : ℝ) ^ ((t - s) * w.length) * (2 : ℝ) ^ (t - s) := by
      rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, Real.rpow_add two_pos]
    simp_rw [h]
    calc
      _ = (2 : ℝ) ^ ((t - s) * w.length) *
          ((2 : ℝ) ^ (-s) * (d (w ++ [false]) + d (w ++ [true]))) :=
            congrArg (_ * ·) (hd.2.2 w)
      _ = _ := by
        have he : (2 : ℝ) ^ (-s) = (2 : ℝ) ^ (-t) * (2 : ℝ) ^ (t - s) := by
          rw [← Real.rpow_add two_pos, show -t + (t - s) = -s by ring]
        rw [he]
        ring
  · intro hst S hs M N
    obtain ⟨n, hn, hm⟩ := hs M N
    refine ⟨n, hn, hm.trans_le ?_⟩
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((t - s) * (pref S n).length) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (sub_nonneg.mpr hst) (by positivity))
    exact le_mul_of_one_le_left (hd.2.1 _) hpow


end Agafonov.FSD
