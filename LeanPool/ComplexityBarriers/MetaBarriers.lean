/-
Copyright (c) 2026 Chaos EMB. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chaos EMB
-/
module

public import LeanPool.ComplexityBarriers.Enumeration
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finite Distinguishing, Oracle Trees, and Transcript Counting

Adapted from `lean/PvsNPBarriers.lean`.
The upstream MIT notice is in `LeanPool/ComplexityBarriers.lean`.

* `pnp_16a_natural_proofs_prf_barrier` formalizes the finite acceptance-rate comparison
  for one property and one truth-table length. See Razborov–Rudich,
  [Natural Proofs, §4](https://doi.org/10.1006/jcss.1997.1494), for the asymptotic argument.
* `pnp_17a_bgs_stratified_collapse` encodes bounded witness search for a fixed verifier family
  in an oracle accessed by one query. `pnp_17b_bgs_oracle_separation` diagonalizes against an
  enumeration whose tree at index `k` and length `n` has depth at most `n ^ k + k`.
  The background is Baker–Gill–Solovay, [Theorems 1 and 3](https://doi.org/10.1137/0204037).
* `mle_eq_on_cube_prefix` proves the interpolation property of the multilinear extension on
  Boolean inputs. The separate `pnp_18a_algebrization_low_degree_obstruction` counts possible
  fixed-length transcripts over a finite alphabet. For low-degree oracle access, see
  Aaronson–Wigderson, [Algebrization, §2 and Theorem 5.3](https://doi.org/10.1145/1490270.1490272).
-/

@[expose] public section

namespace ComplexityBarriers.MetaBarriers

export Enumeration (setBit allBoolTables allBoolTables_length allBoolTables_nodup)

/- ============================================================================
   SECTION 1 (`PNP-16`): FINITE ACCEPTANCE-RATE DISTINGUISHING
   ============================================================================ -/

/-- A combinatorial property `P : List Bool → Bool` is `(num/den)`-Large on `m`-bit
    truth tables if at least `num / den` of all `2^m` truth tables satisfy `P`. -/
def LargeProperty (m num den : Nat) (P : List Bool → Bool) : Prop :=
  0 < den ∧ ((allBoolTables m).filter P).length * den ≥ (allBoolTables m).length * num

/-- A property `P` is `UsefulAgainst C` if it rejects every function in `C`. -/
def UsefulAgainst (C : List (List Bool)) (P : List Bool → Bool) : Prop :=
  ∀ f ∈ C, P f = false

/-- The nonempty family `F` has an acceptance-rate gap of at most `errNum / errDen`
    for the specified test `P`, relative to uniform `m`-bit tables. -/
def IsPRFAgainst (m errNum errDen : Nat) (F : List (List Bool)) (P : List Bool → Bool) : Prop :=
  0 < errDen ∧
  0 < F.length ∧
  |(((F.filter P).length : ℝ) / (F.length : ℝ)) -
    (((allBoolTables m).filter P).length : ℝ) / ((allBoolTables m).length : ℝ)| ≤
    (errNum : ℝ) / (errDen : ℝ)

/-- The finite distinguishing inequality underlying the Natural Proofs argument.
    If `P` accepts a fraction at least `num / den` of uniform `m`-bit tables and rejects
    all tables in `C`, its acceptance-rate gap on a nonempty family `F ⊆ C` is at least
    `num / den`. In particular any assumed upper bound `errNum / errDen` is at least that large. -/
theorem pnp_16a_natural_proofs_prf_barrier (m num den errNum errDen : Nat)
    (C F : List (List Bool)) (P : List Bool → Bool)
    (hSub : ∀ f ∈ F, f ∈ C)
    (hLarge : LargeProperty m num den P)
    (hUseful : UsefulAgainst C P)
    (hPRF : IsPRFAgainst m errNum errDen F P) :
    (num : ℝ) / (den : ℝ) ≤ (errNum : ℝ) / (errDen : ℝ) := by
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hLarge.1
  have hlen_pos : (0 : ℝ) < ((allBoolTables m).length : ℝ) := by
    rw [allBoolTables_length]
    positivity
  have hF_false : ∀ f ∈ F, P f = false := fun f hf => hUseful f (hSub f hf)
  have hF_filter : F.filter P = [] :=
    List.filter_eq_nil_iff.2 (fun f hf => by simp [hF_false f hf])
  have h_rate_F : ((F.filter P).length : ℝ) / (F.length : ℝ) = 0 := by
    simp [hF_filter]
  have h_large_real :
      (num : ℝ) / (den : ℝ) ≤
        (((allBoolTables m).filter P).length : ℝ) / ((allBoolTables m).length : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hlen_pos]
    have hnat : (allBoolTables m).length * num ≤ ((allBoolTables m).filter P).length * den :=
      hLarge.2
    have hreal : ((allBoolTables m).length : ℝ) * (num : ℝ) ≤
        (((allBoolTables m).filter P).length : ℝ) * (den : ℝ) := by
      exact_mod_cast hnat
    linarith
  have h_prf_bound := hPRF.2.2
  rw [h_rate_F, zero_sub, abs_neg] at h_prf_bound
  have h_nonneg : (0 : ℝ) ≤
      (((allBoolTables m).filter P).length : ℝ) / ((allBoolTables m).length : ℝ) := by
    positivity
  rw [abs_of_nonneg h_nonneg] at h_prf_bound
  linarith

/- ============================================================================
   SECTION 2 (`PNP-17`): ONE-QUERY LOOKUP AND ORACLE TREE DIAGONALIZATION
   ============================================================================ -/

/-- A deterministic query-bounded oracle computation modeled as a causal decision tree
    over Boolean oracle queries `q : List Bool`. -/
inductive OracleTree where
  | ans (b : Bool)
  | ask (q : List Bool) (ifFalse ifTrue : OracleTree)

/-- Evaluate an `OracleTree` against an oracle `O : List Bool → Bool`. -/
def OracleTree.eval (O : List Bool → Bool) : OracleTree → Bool
  | .ans b => b
  | .ask q tF tT => if O q then tT.eval O else tF.eval O

/-- Worst-case query depth of an `OracleTree`. -/
def OracleTree.depth : OracleTree → Nat
  | .ans _ => 0
  | .ask _ tF tT => 1 + max tF.depth tT.depth

/-- Exact list of queries made by `t` when run against oracle `O`. -/
def OracleTree.queried (O : List Bool → Bool) : OracleTree → List (List Bool)
  | .ans _ => []
  | .ask q tF tT => q :: (if O q then tT.queried O else tF.queried O)

lemma OracleTree.queried_length_le_depth (O : List Bool → Bool) (t : OracleTree) :
    (t.queried O).length ≤ t.depth := by
  induction t with
  | ans _ => simp [OracleTree.queried, OracleTree.depth]
  | ask q tF tT ihF ihT =>
    simp only [OracleTree.queried, OracleTree.depth, List.length_cons]
    split_ifs <;> omega

lemma OracleTree.eval_eq_of_agree {O1 O2 : List Bool → Bool} (t : OracleTree)
    (hagree : ∀ q ∈ t.queried O1, O1 q = O2 q) :
    t.eval O1 = t.eval O2 := by
  induction t with
  | ans _ => rfl
  | ask q tF tT ihF ihT =>
    simp only [OracleTree.eval]
    have hq : O1 q = O2 q := hagree q (by simp [OracleTree.queried])
    rw [← hq]
    by_cases h : O1 q = true
    · simp only [h, ↓reduceIte]
      apply ihT
      intro q' hq'
      apply hagree q'
      simp [OracleTree.queried, h, hq']
    · have hf : O1 q = false := Bool.eq_false_of_not_eq_true h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      apply ihF
      intro q' hq'
      apply hagree q'
      simp [OracleTree.queried, hf, hq']

/-- All Boolean strings of length `n` (`2^n` strings). -/
abbrev allStrings : Nat → List (List Bool) := allBoolTables

lemma allStrings_length (n : Nat) : (allStrings n).length = 2 ^ n :=
  allBoolTables_length n

lemma allStrings_nodup (n : Nat) : (allStrings n).Nodup :=
  allBoolTables_nodup n

lemma mem_allStrings_length {n : Nat} {w : List Bool} (hw : w ∈ allStrings n) :
    w.length = n :=
  Enumeration.mem_allBoolTables_length hw

/-- Given a fixed verifier family `V` and an injective encoding of pairs `(k, n)`, one oracle
    query at that encoding answers whether a length-`n` string passes verifier `V k`.
    This illustrates the oracle encoding used in Baker–Gill–Solovay, Theorem 1. -/
theorem pnp_17a_bgs_stratified_collapse
    (V : Nat → List Bool → Bool) (encode : Nat → Nat → List Bool)
    (henc_inj : ∀ k1 n1 k2 n2, encode k1 n1 = encode k2 n2 → k1 = k2 ∧ n1 = n2) :
    ∃ A : List Bool → Bool,
      ∀ k n : Nat,
        let t := OracleTree.ask (encode k n) (.ans false) (.ans true)
        t.depth ≤ 1 ∧ (t.eval A = true ↔ ∃ w ∈ allStrings n, V k w = true) := by
  classical
  let A : List Bool → Bool := fun q =>
    if h : ∃ k n, q = encode k n then
      let k := Classical.choose h
      let n := Classical.choose (Classical.choose_spec h)
      decide (∃ w ∈ allStrings n, V k w = true)
    else false
  refine ⟨A, ?_⟩
  intro k n
  dsimp only
  refine ⟨by simp [OracleTree.depth], ?_⟩
  have hspec : ∃ k' n', encode k n = encode k' n' := ⟨k, n, rfl⟩
  have hA : A (encode k n) = decide (∃ w ∈ allStrings n, V k w = true) := by
    simp only [A, dite_eq_left hspec]
    have hkn := henc_inj k n
      (Classical.choose hspec) (Classical.choose (Classical.choose_spec hspec))
      (Classical.choose_spec (Classical.choose_spec hspec))
    have hiff : (∃ w ∈ allStrings (Classical.choose (Classical.choose_spec hspec)),
        V (Classical.choose hspec) w = true) ↔ (∃ w ∈ allStrings n, V k w = true) := by
      constructor
      · rintro ⟨w, hw, hV⟩
        refine ⟨w, ?_, ?_⟩
        · rwa [← hkn.2] at hw
        · rwa [← hkn.1] at hV
      · rintro ⟨w, hw, hV⟩
        refine ⟨w, ?_, ?_⟩
        · rwa [hkn.2] at hw
        · rwa [hkn.1] at hV
    by_cases hp : (∃ w ∈ allStrings n, V k w = true)
    · simp [hp, hiff.mpr hp]
    · simp [hp, mt hiff.mp hp]
  simp only [OracleTree.eval, hA]
  cases hdec : decide (∃ w ∈ allStrings n, V k w = true)
  · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
    intro hex
    have := of_decide_eq_false hdec
    exact this hex
  · simp only [↓reduceIte, true_iff]
    exact of_decide_eq_true hdec

/-- Maximum query length in an `OracleTree`. -/
def OracleTree.maxQueryLen : OracleTree → Nat
  | .ans _ => 0
  | .ask q tF tT => max q.length (max tF.maxQueryLen tT.maxQueryLen)

lemma OracleTree.mem_queried_length_le {O : List Bool → Bool} {t : OracleTree} {q : List Bool}
    (hq : q ∈ t.queried O) : q.length ≤ t.maxQueryLen := by
  induction t with
  | ans _ => simp [OracleTree.queried] at hq
  | ask q0 tF tT ihF ihT =>
    simp only [OracleTree.queried, List.mem_cons] at hq
    simp only [OracleTree.maxQueryLen]
    rcases hq with rfl | hrest
    · exact le_max_left _ _
    · split_ifs at hrest
      · exact le_trans (ihT hrest) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (ihF hrest) (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma lt_two_pow : ∀ k : Nat, k < 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have := lt_two_pow k
    rw [pow_succ']
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    omega

lemma exists_m_lin_lt_two_pow (c p : Nat) : ∃ m : Nat, p < m ∧ 1 ≤ m ∧ c * m + 1 < 2 ^ m := by
  have hbase : ∃ m0 : Nat, 1 ≤ m0 ∧ c * m0 + 1 < 2 ^ m0 := by
    induction c with
    | zero => exact ⟨2, by omega, by decide⟩
    | succ c ih =>
      obtain ⟨m, hm1, ihm⟩ := ih
      refine ⟨m + 2, by omega, ?_⟩
      have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
      have hm_lt : m < 2 ^ m := lt_two_pow m
      nlinarith
  obtain ⟨m0, hm0_1, hm0_lt⟩ := hbase
  -- Now step `m` up to `m0 + p + 1` preserving `c * m + 1 < 2 ^ m`!
  have hstep : ∀ d : Nat, c * (m0 + d) + 1 < 2 ^ (m0 + d) := by
    intro d
    induction d with
    | zero => simpa using hm0_lt
    | succ d ih =>
      have hpow : 2 ^ (m0 + (d + 1)) = 2 * 2 ^ (m0 + d) := by
        rw [show m0 + (d + 1) = (m0 + d) + 1 by omega, pow_succ']
      -- Need `c * (m0 + d + 1) + 1 < 2 * 2 ^ (m0 + d)`.
      -- Since `c * (m0 + d) + 1 < 2 ^ (m0 + d)` and `c ≤ c * (m0 + d) + 1` (because `m0 + d ≥ 1`):
      have hc_le : c ≤ c * (m0 + d) + 1 := by
        have : 1 ≤ m0 + d := by omega
        nlinarith
      nlinarith
  refine ⟨m0 + p + 1, by omega, by omega, hstep (p + 1)⟩

lemma exists_gt_poly_lt_two_pow (k p : Nat) : ∃ n : Nat, p < n ∧ n ^ k + k < 2 ^ n := by
  obtain ⟨m, hpm, hm1, hlin⟩ := exists_m_lin_lt_two_pow (k + 1) (p + k)
  refine ⟨2 ^ m, ?_, ?_⟩
  · exact lt_trans (by omega : p < m) (lt_two_pow m)
  · have hpow_k : (2 ^ m) ^ k = 2 ^ (m * k) := by rw [← pow_mul]
    rw [hpow_k]
    have h_k_le : k < 2 ^ (m * k + 1) := by
      have : k ≤ m * k + 1 := by
        have : 1 ≤ m := hm1
        nlinarith
      have h_pow_ge : m * k + 1 < 2 ^ (m * k + 1) := lt_two_pow (m * k + 1)
      omega
    have hsum_lt : 2 ^ (m * k) + k < 2 ^ (m * k + 2) := by
      have h2 : 2 ^ (m * k + 2) = 2 ^ (m * k) + 2 ^ (m * k) + 2 ^ (m * k + 1) := by
        rw [show m * k + 2 = (m * k + 1) + 1 by omega, pow_succ', pow_succ']
        ring
      have hpos : 0 < 2 ^ (m * k) := Nat.pow_pos (by omega)
      omega
    have hexp_le : m * k + 2 ≤ 2 ^ m := by
      have : m * k + 2 ≤ (k + 1) * m + 1 := by
        have : 1 ≤ m := hm1
        nlinarith
      omega
    exact lt_of_lt_of_le hsum_lt (Nat.pow_le_pow_right (by omega) hexp_le)

/-- Diagonalization length sequence `bgsLen M k` for an enumeration `M : Nat → Nat → OracleTree`
    satisfying `bgsLen M k < bgsLen M (k + 1)`, `(M k (bgsLen M k)).maxQueryLen < bgsLen M (k + 1)`,
    and `(bgsLen M k) ^ k + k < 2 ^ (bgsLen M k)`. -/
noncomputable def bgsLen (M : Nat → Nat → OracleTree) : Nat → Nat
  | 0 => Classical.choose (exists_gt_poly_lt_two_pow 0 0)
  | k + 1 =>
    Classical.choose
      (exists_gt_poly_lt_two_pow (k + 1) (max (bgsLen M k) (M k (bgsLen M k)).maxQueryLen))

lemma bgsLen_strict_mono (M : Nat → Nat → OracleTree) (k : Nat) :
    bgsLen M k < bgsLen M (k + 1) := by
  have h := (Classical.choose_spec
    (exists_gt_poly_lt_two_pow (k + 1) (max (bgsLen M k) (M k (bgsLen M k)).maxQueryLen))).1
  exact lt_of_le_of_lt (le_max_left _ _) h

lemma bgsLen_maxQueryLen_lt (M : Nat → Nat → OracleTree) (k : Nat) :
    (M k (bgsLen M k)).maxQueryLen < bgsLen M (k + 1) := by
  have h := (Classical.choose_spec
    (exists_gt_poly_lt_two_pow (k + 1) (max (bgsLen M k) (M k (bgsLen M k)).maxQueryLen))).1
  exact lt_of_le_of_lt (le_max_right _ _) h

lemma bgsLen_poly_lt (M : Nat → Nat → OracleTree) (k : Nat) :
    (bgsLen M k) ^ k + k < 2 ^ (bgsLen M k) := by
  cases k with
  | zero => exact (Classical.choose_spec (exists_gt_poly_lt_two_pow 0 0)).2
  | succ k =>
    exact (Classical.choose_spec
      (exists_gt_poly_lt_two_pow (k + 1) (max (bgsLen M k) (M k (bgsLen M k)).maxQueryLen))).2

lemma bgsLen_lt_of_lt (M : Nat → Nat → OracleTree) {j k : Nat} (h : j < k) :
    bgsLen M j < bgsLen M k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hjk : j = k
    · subst hjk; exact bgsLen_strict_mono M j
    · exact lt_trans (ih (by omega)) (bgsLen_strict_mono M k)

/-- Stage-`k` oracle in the Baker–Gill–Solovay diagonalization:
    handles all strings of length `< bgsLen M k`, preserving all earlier stages `< k`. -/
noncomputable def bgsStageOracle (M : Nat → Nat → OracleTree) : Nat → List Bool → Bool
  | 0, _ => false
  | k + 1, q =>
    if q.length < bgsLen M k then bgsStageOracle M k q
    else if q.length = bgsLen M k then
      let prevO := bgsStageOracle M k
      let t := M k (bgsLen M k)
      if t.eval prevO = true then false
      else if q ∈ t.queried prevO then false
      else true
    else false

lemma bgsStageOracle_agree_lt (M : Nat → Nat → OracleTree) (j k : Nat) (hjk : j ≤ k)
    (q : List Bool) (hq : q.length < bgsLen M j) :
    bgsStageOracle M k q = bgsStageOracle M j q := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj; rfl
  | succ k ih =>
    by_cases hjeq : j = k + 1
    · subst hjeq; rfl
    · have hjk' : j ≤ k := by omega
      have hq' : q.length < bgsLen M k := by
        by_cases hjk_eq : j = k
        · subst hjk_eq; exact hq
        · exact lt_trans hq (bgsLen_lt_of_lt M (by omega))
      simp only [bgsStageOracle, hq', ↓reduceIte]
      exact ih hjk'

lemma bgsStageOracle_false_ge (M : Nat → Nat → OracleTree) (k : Nat)
    (q : List Bool) (hq : bgsLen M k ≤ q.length) :
    bgsStageOracle M k q = false := by
  cases k with
  | zero => rfl
  | succ k =>
    have hlt : bgsLen M k < bgsLen M (k + 1) := bgsLen_strict_mono M k
    have h1 : ¬ (q.length < bgsLen M k) := by omega
    have h2 : ¬ (q.length = bgsLen M k) := by omega
    simp [bgsStageOracle, h1, h2]

lemma id_lt_bgsLen (M : Nat → Nat → OracleTree) (k : Nat) : k < bgsLen M k := by
  induction k with
  | zero => exact (Classical.choose_spec (exists_gt_poly_lt_two_pow 0 0)).1
  | succ k ih => exact lt_of_le_of_lt ih (bgsLen_strict_mono M k)

/-- Limit diagonalization oracle obtained from the staged BGS construction `bgsStageOracle`. -/
noncomputable def bgsLimitOracle (M : Nat → Nat → OracleTree) (q : List Bool) : Bool :=
  bgsStageOracle M (q.length + 1) q

lemma bgsLimitOracle_eq_stage (M : Nat → Nat → OracleTree) (k : Nat) (q : List Bool)
    (hq : q.length < bgsLen M k) :
    bgsLimitOracle M q = bgsStageOracle M k q := by
  unfold bgsLimitOracle
  have h1 : k ≤ q.length + 1 ∨ q.length + 1 ≤ k := Nat.le_total k (q.length + 1)
  rcases h1 with hk | hk
  · exact bgsStageOracle_agree_lt M k (q.length + 1) hk q hq
  · have hq2 : q.length < bgsLen M (q.length + 1) :=
      lt_trans (Nat.lt_succ_self q.length) (id_lt_bgsLen M (q.length + 1))
    exact (bgsStageOracle_agree_lt M (q.length + 1) k hk q hq2).symm

/-- Oracle tree diagonalization in the style of Baker–Gill–Solovay, Theorem 3.
    Given an enumeration `M` with `(M k n).depth ≤ n ^ k + k` at every index `k` and
    input length `n`, one Boolean oracle makes each indexed machine fail on some length
    for the predicate that there exists an accepted string of that length. -/
theorem pnp_17b_bgs_oracle_separation (M : Nat → Nat → OracleTree)
    (hdepth : ∀ k n : Nat, (M k n).depth ≤ n ^ k + k) :
    ∃ B : List Bool → Bool,
      ∀ k : Nat, ∃ n : Nat,
        (M k n).eval B ≠ decide (∃ w ∈ allStrings n, B w = true) := by
  let B := bgsLimitOracle M
  refine ⟨B, ?_⟩
  intro k
  let n := bgsLen M k
  refine ⟨n, ?_⟩
  let prevO := bgsStageOracle M k
  let nextO := bgsStageOracle M (k + 1)
  let t := M k n
  have h_agree_next : ∀ q ∈ t.queried prevO, nextO q = prevO q := by
    intro q hq
    by_cases hlt : q.length < n
    · exact bgsStageOracle_agree_lt M k (k + 1) (Nat.le_succ k) q hlt
    · have hge : n ≤ q.length := by omega
      have hprev_f : prevO q = false := bgsStageOracle_false_ge M k q hge
      rw [hprev_f]
      by_cases heq : q.length = n
      · have heq_len : q.length = bgsLen M k := heq
        simp only [nextO, bgsStageOracle, heq_len, lt_irrefl, ↓reduceIte]
        split_ifs <;> simp_all [prevO, t]
      · have hnot_lt : ¬ (q.length < bgsLen M k) := by omega
        have hne_len : q.length ≠ bgsLen M k := by omega
        simp only [nextO, bgsStageOracle, hnot_lt, hne_len, ↓reduceIte]
  have h_agree_B : ∀ q ∈ t.queried prevO, prevO q = B q := by
    intro q hq
    have hq_len : q.length < bgsLen M (k + 1) :=
      lt_of_le_of_lt (OracleTree.mem_queried_length_le hq) (bgsLen_maxQueryLen_lt M k)
    have hB : B q = nextO q := bgsLimitOracle_eq_stage M (k + 1) q hq_len
    rw [hB, h_agree_next q hq]
  have heval : t.eval prevO = t.eval B := OracleTree.eval_eq_of_agree t h_agree_B
  rw [← heval]
  by_cases hres : t.eval prevO = true
  · have h_all_false : ∀ w ∈ allStrings n, B w = false := by
      intro w hw
      have hw_len : w.length = n := mem_allStrings_length hw
      have hw_lt : w.length < bgsLen M (k + 1) := by
        rw [hw_len]; exact bgsLen_strict_mono M k
      dsimp only [B]
      rw [bgsLimitOracle_eq_stage M (k + 1) w hw_lt]
      have heq_len : w.length = bgsLen M k := hw_len
      simp only [bgsStageOracle, heq_len, lt_irrefl, ↓reduceIte]
      change (if t.eval prevO = true then false
        else if w ∈ t.queried prevO then false else true) = false
      simp [hres]
    have hdec_false : decide (∃ w ∈ allStrings n, B w = true) = false := by
      rw [decide_eq_false_iff_not]
      rintro ⟨w, hw, hBw⟩
      rw [h_all_false w hw] at hBw
      cases hBw
    rw [hres, hdec_false]
    decide
  · have hres_f : t.eval prevO = false := Bool.eq_false_of_not_eq_true hres
    have hq_lt : (t.queried prevO).length < (allStrings n).length := by
      rw [allStrings_length]
      have hd1 := OracleTree.queried_length_le_depth prevO t
      have hd2 := hdepth k n
      have hd3 := bgsLen_poly_lt M k
      dsimp only [n, t] at *
      omega
    obtain ⟨w, hw_mem, hw_not_q⟩ :=
      Enumeration.exists_mem_not_mem_of_nodup_lt (allStrings_nodup n) hq_lt
    have hw_len : w.length = n := mem_allStrings_length hw_mem
    have hw_lt : w.length < bgsLen M (k + 1) := by
      rw [hw_len]; exact bgsLen_strict_mono M k
    have hBw : B w = true := by
      dsimp only [B]
      rw [bgsLimitOracle_eq_stage M (k + 1) w hw_lt]
      have heq_len : w.length = bgsLen M k := hw_len
      simp only [bgsStageOracle, heq_len, lt_irrefl, ↓reduceIte]
      change (if t.eval prevO = true then false
        else if w ∈ t.queried prevO then false else true) = true
      simp [hres_f, hw_not_q]
    have hdec_true : decide (∃ w ∈ allStrings n, B w = true) = true :=
      decide_eq_true ⟨w, hw_mem, hBw⟩
    rw [hres_f, hdec_true]
    decide

/- ============================================================================
   SECTION 3 (`PNP-18`): MULTILINEAR INTERPOLATION AND TRANSCRIPT COUNTING
   ============================================================================ -/

/-- Multilinear extension `mle n f : (Nat → ℝ) → ℝ` of an `n`-bit Boolean table `f`. -/
def mle : Nat → ((Nat → Bool) → ℝ) → (Nat → ℝ) → ℝ
  | 0, f, _ => f (fun _ => false)
  | n + 1, f, x =>
    (1 - x n) * mle n (fun y => f (setBit y n false)) x +
    x n * mle n (fun y => f (setBit y n true)) x

/-- Canonical embedding of `{0, 1}^n` into `ℝ^n`. -/
def boolToReal (b : Nat → Bool) : Nat → ℝ :=
  fun i => if b i then 1 else 0

lemma mle_eq_on_cube_prefix (n : Nat) (f : (Nat → Bool) → ℝ) (b : Nat → Bool)
    (hf_ext : ∀ y z : Nat → Bool, (∀ i < n, y i = z i) → f y = f z) :
    mle n f (boolToReal b) = f b := by
  induction n generalizing f with
  | zero =>
    simp only [mle]
    exact hf_ext (fun _ => false) b (fun i hi => by omega)
  | succ n ih =>
    simp only [mle, boolToReal]
    have ih0 := ih (fun y => f (setBit y n false)) (fun y z hyz => by
      apply hf_ext
      intro i hi
      by_cases hin : i = n
      · subst hin; simp [setBit]
      · simp [setBit, hin, hyz i (by omega)])
    have ih1 := ih (fun y => f (setBit y n true)) (fun y z hyz => by
      apply hf_ext
      intro i hi
      by_cases hin : i = n
      · subst hin; simp [setBit]
      · simp [setBit, hin, hyz i (by omega)])
    rw [ih0, ih1]
    cases hb : b n
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
      apply hf_ext
      intro i hi
      by_cases hin : i = n
      · subst hin; simp [setBit, hb]
      · simp [setBit, hin]
    · simp only [↓reduceIte, sub_self, zero_mul, one_mul, zero_add]
      apply hf_ext
      intro i hi
      by_cases hin : i = n
      · subst hin; simp [setBit, hb]
      · simp [setBit, hin]

/-- The finite pigeonhole principle for a list domain and a possibly repeated list codomain. -/
lemma pigeonhole_list_map {α β : Type*}
    (A : List α) (B : List β) (g : α → β)
    (hA_nodup : A.Nodup) (hsub : ∀ a ∈ A, g a ∈ B) (hlt : B.length < A.length) :
    ∃ a1 ∈ A, ∃ a2 ∈ A, a1 ≠ a2 ∧ g a1 = g a2 := by
  classical
  have hcard : B.toFinset.card < A.toFinset.card := by
    rw [List.toFinset_card_of_nodup hA_nodup]
    exact lt_of_le_of_lt B.toFinset_card_le hlt
  have hmaps : Set.MapsTo g A.toFinset B.toFinset := fun _ ha =>
    List.mem_toFinset.2 (hsub _ (List.mem_toFinset.1 ha))
  simpa only [Finset.mem_coe, List.mem_toFinset] using
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps

/-- All length-`q` transcripts over the specified alphabet. -/
abbrev allTranscripts {α : Type*} (alphaList : List α) : Nat → List (List α) :=
  Enumeration.allListsOfLen alphaList

lemma allTranscripts_length {α : Type*} (alphaList : List α) (q : Nat) :
    (allTranscripts alphaList q).length = alphaList.length ^ q :=
  Enumeration.allListsOfLen_length alphaList q

lemma mem_allTranscripts {α : Type*} {alphaList : List α} {q : Nat} {L : List α}
    (hlen : L.length = q) (hmem : ∀ a ∈ L, a ∈ alphaList) : L ∈ allTranscripts alphaList q :=
  Enumeration.mem_allListsOfLen hlen hmem

/-- A map from `n`-input Boolean tables to length-`q` lists over `alphaList` identifies
    two distinct tables whenever `alphaList.length ^ q < 2 ^ (2 ^ n)`. Any Boolean decision
    function of the transcript then gives the same answer on those two tables. -/
theorem pnp_18a_algebrization_low_degree_obstruction {α : Type*}
    (n q : Nat) (alphaList : List α)
    (transcript : List Bool → List α)
    (decideOut : List α → Bool)
    (hlen : ∀ B ∈ allBoolTables (2 ^ n), (transcript B).length = q)
    (hmem : ∀ B ∈ allBoolTables (2 ^ n), ∀ a ∈ transcript B, a ∈ alphaList)
    (hcount : alphaList.length ^ q < 2 ^ (2 ^ n)) :
    ∃ B1 ∈ allBoolTables (2 ^ n), ∃ B2 ∈ allBoolTables (2 ^ n),
      B1 ≠ B2 ∧ transcript B1 = transcript B2 ∧
      decideOut (transcript B1) = decideOut (transcript B2) := by
  have hsub : ∀ B ∈ allBoolTables (2 ^ n), transcript B ∈ allTranscripts alphaList q :=
    fun B hB => mem_allTranscripts (hlen B hB) (hmem B hB)
  have hlt : (allTranscripts alphaList q).length < (allBoolTables (2 ^ n)).length := by
    rw [allTranscripts_length, allBoolTables_length]
    exact hcount
  obtain ⟨B1, hB1, B2, hB2, hne, heq⟩ :=
    pigeonhole_list_map (allBoolTables (2 ^ n)) (allTranscripts alphaList q) transcript
      (allBoolTables_nodup (2 ^ n)) hsub hlt
  exact ⟨B1, hB1, B2, hB2, hne, heq, congrArg decideOut heq⟩

end ComplexityBarriers.MetaBarriers
