/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.AccountSimulation
public import LeanPool.FiniteStateNormality.Agafonov.FSD.FrequencyTypeClass

/-!
# An eventually periodic stream that defeats a gambler at a fixed frequency

Dai, Lathrop, Lutz and Mayordomo (2004), Theorem 5.5.
Each state chooses a block of the specified type that multiplies
the gale by at most one. Iterating those choices gives a rational
stream because the control orbit eventually cycles.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology
open scoped BigOperators

open Classical in
private theorem two_pos : (0 : ℝ) < 2 := by norm_num

open Classical in
private def rebase (G : Gambler) (q : Fin G.states) : Gambler :=
  { G with start := q, seed := fun _ => 1, seed_nonneg := fun _ => zero_le_one }

open Classical in
private theorem rebase_multiplier (G : Gambler) (q r : Fin G.states)
    (j : Fin G.accounts) (v : Word) :
    (rebase G q).multiplier j r v = G.multiplier j r v := by
  induction v generalizing r with
  | nil => rfl
  | cons b v ih =>
    simp only [Gambler.multiplier]
    have he := ih (G.step r b)
    exact congrArg ((2 * (if b then G.bet r j else 1-G.bet r j)) * ·) he

open Classical in
private theorem rebase_unit (G : Gambler) (hG : G.accounts = 1) (q : Fin G.states) :
    (rebase G q).capital [] = 1 := by
  rw [(rebase G q).capital_single hG]
  change (1 : ℚ) * 1 = 1
  exact one_mul _

open Classical in
private theorem gale_append (G : Gambler) (hG : G.accounts = 1) (s : ℝ) (w v : Word) :
    G.gale s (w ++ v) = G.gale s w * (rebase G (G.runFrom G.start w)).gale s v := by
  let q := G.runFrom G.start w
  rw [Gambler.gale, Gambler.gale, Gambler.gale, G.capital_single hG,
    G.capital_single hG, (rebase G q).capital_single hG, G.multiplier_append]
  have he : (rebase G q).sole hG = G.sole hG := rfl
  rw [he]
  erw [rebase_multiplier G q q (G.sole hG) v]
  change (2 : ℝ) ^ ((s-1) * (w ++ v).length) *
      ((G.seed (G.sole hG) * (G.multiplier (G.sole hG) G.start w *
        G.multiplier (G.sole hG) q v) : ℚ) : ℝ) =
    ((2 : ℝ) ^ ((s-1)*w.length) * ((G.seed (G.sole hG) *
       G.multiplier (G.sole hG) G.start w : ℚ) : ℝ)) *
    ((2 : ℝ) ^ ((s-1)*v.length) * ((1 * G.multiplier (G.sole hG) q v : ℚ) : ℝ))
  rw [List.length_append, Nat.cast_add, mul_add, Real.rpow_add two_pos, one_mul]
  push_cast
  ring

open Classical in
private theorem exists_block_le_one (G : Gambler) (hG : G.accounts = 1)
    {s : ℝ} (hs : 0 ≤ s) {n k : ℕ} (hcard : (2 : ℝ) ^ (s * n) < (frequencyType n k).card)
    (q : Fin G.states) :
    ∃ u ∈ frequencyType n k, (rebase G q).gale s (List.ofFn u) ≤ 1 := by
  let H := rebase G q
  have hGale := H.isGale hs
  have hsum := gale_level_sum hGale [] n
  have hunit : H.gale s [] = 1 := by
    simp only [Gambler.gale, List.length_nil, Nat.cast_zero, mul_zero, Real.rpow_zero,
      one_mul, show H.capital [] = 1 from rebase_unit G hG q, Rat.cast_one]
  simp only [List.nil_append, hunit, mul_one] at hsum
  by_contra! h
  have hc : ((frequencyType n k).card : ℝ) ≤
      ∑ u ∈ frequencyType n k, H.gale s (List.ofFn u) := by
    calc
      _ = ∑ _u ∈ frequencyType n k, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun u hu => (h u hu).le)
  have hle : (∑ u ∈ frequencyType n k, H.gale s (List.ofFn u)) ≤
      ∑ u : Fin n → Bool, H.gale s (List.ofFn u) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => hGale.2.1 (List.ofFn u))
  exact hcard.not_ge (hc.trans (hle.trans_eq hsum))

open Classical in
private def blockOrbit (G : Gambler) {n : ℕ} (pick : Fin G.states → Fin n → Bool) :
    ℕ → Fin G.states
  | 0 => G.start
  | i+1 => G.runFrom (blockOrbit G pick i) (List.ofFn (pick (blockOrbit G pick i)))

open Classical in
private def blockStream (G : Gambler) {n : ℕ} (hn : 0 < n)
    (pick : Fin G.states → Fin n → Bool) : Sequence :=
  fun t => pick (blockOrbit G pick (t/n)) ⟨t%n, Nat.mod_lt t hn⟩

open Classical in
private theorem blockOrbit_repeats (G : Gambler) {n : ℕ}
    (pick : Fin G.states → Fin n → Bool) :
    ∃ a b : ℕ, a < b ∧ blockOrbit G pick a = blockOrbit G pick b := by
  by_contra h
  have hinj : Function.Injective (fun i : Fin (G.states+1) => blockOrbit G pick i) := by
    intro i j he
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hj | hj
    · exact h ⟨i, j, hj, he⟩
    · exact h ⟨j, i, hj, he.symm⟩
  have hh := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hh
  omega

open Classical in
private theorem blockStream_rational (G : Gambler) {n : ℕ} (hn : 0 < n)
    (pick : Fin G.states → Fin n → Bool) : blockStream G hn pick ∈ RationalSequences := by
  obtain ⟨a,b,hab,he⟩ := blockOrbit_repeats G pick
  have horbit (i : ℕ) : blockOrbit G pick (a+i) = blockOrbit G pick (b+i) := by
    induction i with
    | zero => simpa only [Nat.add_zero] using he
    | succ i ih => rw [Nat.add_succ, Nat.add_succ, blockOrbit, blockOrbit, ih]
  have hp : 0 < b-a := Nat.sub_pos_of_lt hab
  refine ⟨n*(b-a), Nat.mul_pos hn hp, n*a, fun j hj => ?_⟩
  have hj' : a ≤ j/n := (Nat.le_div_iff_mul_le hn).2 (by simpa only [Nat.mul_comm] using hj)
  have heq : blockOrbit G pick (j/n+(b-a)) = blockOrbit G pick (j/n) := by
    rw [show j / n + (b-a) = b + (j/n-a) by omega,
      ← horbit, show a + (j/n-a) = j/n by omega]
  unfold blockStream
  simp only [Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, heq]

open Classical in
private theorem pref_add (S : Sequence) (n m : ℕ) :
    pref S (n + m) = pref S n ++ pref (fun i => S (n+i)) m := by
  exact prefix_add S n m

open Classical in
private theorem blockStream_split (G : Gambler) {n : ℕ} (hn : 0 < n)
    (pick : Fin G.states → Fin n → Bool) (i : ℕ) :
    pref (blockStream G hn pick) (n*(i+1)) =
      pref (blockStream G hn pick) (n*i) ++ List.ofFn (pick (blockOrbit G pick i)) := by
  rw [Nat.mul_succ, pref_add]
  congr 1
  unfold pref
  congr 1
  funext j
  have hdiv : (n*i+(j:ℕ))/n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, zero_add]
  have hmod : (n*i+(j:ℕ))%n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  change pick (blockOrbit G pick ((n*i+(j : ℕ))/n))
    ⟨(n*i+(j : ℕ))%n, Nat.mod_lt _ hn⟩ = _
  rw [hdiv]
  exact congrArg (pick (blockOrbit G pick i)) (Fin.ext hmod)

open Classical in
private theorem blockStream_state (G : Gambler) {n : ℕ} (hn : 0 < n)
    (pick : Fin G.states → Fin n → Bool) (i : ℕ) :
    G.runFrom G.start (pref (blockStream G hn pick) (n*i)) = blockOrbit G pick i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [blockStream_split, G.runFrom_append, ih, blockOrbit]

open Classical in
private theorem blockStream_count (G : Gambler) {n k : ℕ} (hn : 0 < n)
    (pick : Fin G.states → Fin n → Bool) (htype : ∀ q, pick q ∈ frequencyType n k) (i : ℕ) :
    (pref (blockStream G hn pick) (n*i)).count true = k*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [blockStream_split, List.count_append, ih, count_of_mem_frequencyType (htype _),
      Nat.mul_succ]

open Classical in
private theorem blockStream_frequency (G : Gambler) {n k : ℕ} (hn : 0 < n)
    (pick : Fin G.states → Fin n → Bool) (htype : ∀ q, pick q ∈ frequencyType n k)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : (k : ℝ) = a * n) :
    blockStream G hn pick ∈ ExactFrequency a := by
  let S := blockStream G hn pick
  change Tendsto (oneFrequency S) atTop (𝓝 a)
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).eventually (gt_mem_nhds hε))
  refine ⟨max N 1, fun t ht => ?_⟩
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  let r := t % n
  let i := t / n
  let z := pref (fun j => S (n*i+j)) r
  have hsplit : t = n*i + r := by
    exact (Nat.mod_add_div t n).symm.trans (Nat.add_comm _ _)
  have hr : r < n := Nat.mod_lt _ hn
  have hz : z.length = r := List.length_ofFn
  have hword : pref S t = pref S (n*i) ++ z := by
    rw [show pref S t = pref S (n*i+r) from congrArg (pref S) hsplit, pref_add]
  have hc := blockStream_count G hn pick htype i
  have hcount : ((pref S t).count true : ℝ) = a * (n * i) + z.count true := by
    rw [hword, List.count_append, show (pref S (n*i)).count true = k*i from hc]
    push_cast [hk]
    ring
  have hsR : (t : ℝ) = (n : ℝ)*i + r := by exact_mod_cast hsplit
  have hcz : (z.count true : ℝ) ≤ r := by
    exact_mod_cast (show z.count true ≤ r from List.count_le_length.trans_eq hz)
  have hrR : (r : ℝ) ≤ n := by exact_mod_cast hr.le
  have hzr : (0 : ℝ) ≤ z.count true := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have har : a * r ≤ r := mul_le_of_le_one_left hr0 ha'
  have h0r : 0 ≤ a * (r : ℝ) := mul_nonneg ha hr0
  have hbound : |(z.count true : ℝ) - a*r| ≤ n := by
    rw [abs_le]
    constructor <;> linarith
  have herror : oneFrequency S t - a = ((z.count true : ℝ)-a*r)/t := by
    unfold oneFrequency
    rw [hcount]
    apply (eq_div_iff ht0.ne').2
    field_simp [ht0.ne']
    rw [hsR]
    ring
  rw [Real.dist_eq, herror, abs_div, abs_of_pos ht0]
  exact (div_le_div_of_nonneg_right hbound ht0.le).trans_lt
    (hN t ((le_max_left _ _).trans ht))

open Classical in
private theorem blockStream_fails (G : Gambler) (hG : G.accounts = 1) {s : ℝ} (hs : 0 ≤ s)
    {n : ℕ} (hn : 0 < n) (pick : Fin G.states → Fin n → Bool)
    (hpick : ∀ q, (rebase G q).gale s (List.ofFn (pick q)) ≤ 1) :
    ¬ Succeeds (G.gale s) (blockStream G hn pick) := by
  let S := blockStream G hn pick
  have hGale := G.isGale hs
  have hbase (i : ℕ) : G.gale s (pref S (n*i)) ≤ G.gale s [] := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [show pref S (n*(i+1)) = pref S (n*i) ++ List.ofFn (pick (blockOrbit G pick i))
        from blockStream_split G hn pick i, gale_append G hG, blockStream_state G hn pick i]
      exact (mul_le_of_le_one_right (hGale.2.1 _) (hpick _)).trans ih
  intro h
  obtain ⟨t, _, ht⟩ := h ((2 : ℝ) ^ (s*n) * G.gale s []) 0
  let i := t/n
  let r := t%n
  have hsplit : t = n*i+r := (Nat.mod_add_div t n).symm.trans (Nat.add_comm _ _)
  let z := pref (fun j => S (n*i+j)) r
  have hword : pref S t = pref S (n*i) ++ z := by
    rw [show pref S t = pref S (n*i+r) from congrArg (pref S) hsplit, pref_add]
  have hz : z.length = r := List.length_ofFn
  have hr : (r : ℝ) ≤ n := by exact_mod_cast (Nat.mod_lt t hn).le
  have hpow : (2 : ℝ) ^ (s * z.length) ≤ 2 ^ (s*n) := by
    rw [hz]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hr hs)
  rw [show pref (blockStream G hn pick) t = pref S t from rfl, hword] at ht
  exact ht.not_ge ((extensionBound_holds s (G.gale s) hGale _ _).trans
    (mul_le_mul hpow (hbase i) (hGale.2.1 _) (Real.rpow_nonneg two_pos.le _)))

open Classical in
/-- At an interior rational frequency the eventually periodic streams alone give
the entropy lower bound (DLLM 5.5). -/
theorem rationalExactFrequency_dim_ge (a : ℚ) (ha : 0 < (a : ℝ)) (ha' : (a : ℝ) < 1) :
    binaryEntropy (a : ℝ) ≤ rationalDimension (ExactFrequency (a : ℝ)) := by
  apply le_of_not_gt
  intro h
  let s := (rationalDimension (ExactFrequency (a : ℝ)) + binaryEntropy (a : ℝ))/2
  have hs : rationalDimension (ExactFrequency (a : ℝ)) < s := by dsimp [s]; linarith
  have hs' : s < binaryEntropy (a : ℝ) := by dsimp [s]; linarith
  obtain ⟨hs0, G, hG, hsucc⟩ := mem_oneAccountExponents_of_dim_lt hs
  obtain ⟨n, k, hn, hk, hcard⟩ := exists_large_frequencyType a ha ha' hs'
  choose pick htype hbet using exists_block_le_one G hG hs0 hcard
  let S := blockStream G hn pick
  have hfreq : S ∈ ExactFrequency (a : ℝ) :=
    blockStream_frequency G hn pick htype ha.le ha'.le hk
  have hrat : S ∈ RationalSequences := blockStream_rational G hn pick
  exact (blockStream_fails G hG hs0 hn pick hbet) (hsucc S ⟨hfreq, hrat⟩)


end Agafonov.FSD
