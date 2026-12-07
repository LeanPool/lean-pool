/-
Copyright (c) 2026 Chaos EMB. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chaos EMB
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complexity Meta-Barriers: Natural Proofs, Relativization, and Algebrization

This module formalizes the three classical meta-barriers in computational complexity theory:

1. **Finite Acceptance-Rate Natural Proofs Barrier:**
   - Proves `pnp_16a_natural_proofs_prf_barrier`: on `m`-bit truth tables, no Boolean
     property `P` can simultaneously be `(num/den)`-Large, `UsefulAgainst C`, and have
     acceptance-rate gap at most `errNum/errDen < num/den` on a non-empty family `F ⊆ C`.
2. **Oracle Relativization Barrier (Adaptive Boolean Decision Trees):**
   - Models query-bounded oracle machines via causal `OracleTree`s (`ans b` / `ask q tF tT`).
   - Proves `pnp_17a_bgs_stratified_collapse` (for any fixed base verifier `V` and injective
     pairing `encode`, a single-query oracle answers bounded existential search over
     `allStrings n`) and `pnp_17b_bgs_oracle_separation` (for every countable enumeration of
     polynomial-depth oracle trees, there exists an oracle `B` separating the unary `NP^B`
     language from every machine in the enumeration).
3. **Multilinear Interpolation & Finite-Alphabet Transcript Counting Collision:**
   - Defines the multilinear extension `mle n f : (Nat → ℝ) → ℝ` of an `n`-bit Boolean table
     and proves the separate interpolation lemma `mle_eq_on_cube_prefix`.
   - Proves `pnp_18a_algebrization_low_degree_obstruction`: a finite counting collision
     showing that any length-`q` transcript map over a finite alphabet of size `p` with
     `p ^ q < 2 ^ (2 ^ n)` maps two distinct `n`-bit Boolean tables to identical transcripts
     and outputs.
-/

@[expose] public section

namespace ComplexityBarriers.MetaBarriers

/- ============================================================================
   SHARED UTILITIES
   ============================================================================ -/

/-- Update coordinate `k` of `x : Nat → Bool` to `b`. -/
def setBit (x : Nat → Bool) (k : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i = k then b else x i

lemma nodup_append_of {α : Type*} {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hdisj : ∀ x ∈ L1, x ∉ L2) :
    (L1 ++ L2).Nodup := by
  rw [List.Nodup, List.pairwise_append]
  exact ⟨h1, h2, fun x hx y hy heq => by subst heq; exact hdisj x hx hy⟩

lemma nodup_map_of_inj_on {α β : Type*} {f : α → β} {L : List α}
    (hL : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hL.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hba⟩
    have heq := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self) hba
    subst heq
    exact hL.1 hb

/-- All Boolean truth tables of length `m` (`2^m` lists). -/
def allBoolTables : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBoolTables m).map (false :: ·) ++ (allBoolTables m).map (true :: ·)

lemma allBoolTables_length (m : Nat) : (allBoolTables m).length = 2 ^ m := by
  induction m with
  | zero => simp [allBoolTables]
  | succ m ih =>
    simp only [allBoolTables, List.length_append, List.length_map, ih, pow_succ']
    omega

lemma allBoolTables_nodup (m : Nat) : (allBoolTables m).Nodup := by
  induction m with
  | zero => simp [allBoolTables]
  | succ m ih =>
    simp only [allBoolTables]
    apply nodup_append_of
    · exact nodup_map_of_inj_on ih (fun _ _ _ _ h => by injection h)
    · exact nodup_map_of_inj_on ih (fun _ _ _ _ h => by injection h)
    · intro a ha1 ha2
      rw [List.mem_map] at ha1 ha2
      rcases ha1 with ⟨_, _, rfl⟩
      rcases ha2 with ⟨_, _, heq⟩
      simp at heq

/- ============================================================================
   SECTION 1 (`PNP-16`): RAZBOROV–RUDICH NATURAL PROOFS BARRIER
   ============================================================================ -/

/-- A combinatorial property `P : List Bool → Bool` is `(num/den)`-Large on `m`-bit
    truth tables if at least `num / den` of all `2^m` truth tables satisfy `P`. -/
def LargeProperty (m num den : Nat) (P : List Bool → Bool) : Prop :=
  0 < den ∧ ((allBoolTables m).filter P).length * den ≥ (allBoolTables m).length * num

/-- A property `P` is `UsefulAgainst C` if it rejects every function in `C`. -/
def UsefulAgainst (C : List (List Bool)) (P : List Bool → Bool) : Prop :=
  ∀ f ∈ C, P f = false

/-- A family `F` is `(errNum / errDen)`-pseudorandom against `P` on `m`-bit tables if
    `P`'s acceptance rate on `F` differs from its acceptance rate on `allBoolTables m`
    by at most `errNum / errDen`. -/
def IsPRFAgainst (m errNum errDen : Nat) (F : List (List Bool)) (P : List Bool → Bool) : Prop :=
  0 < errDen ∧
  0 < F.length ∧
  |(((F.filter P).length : ℝ) / (F.length : ℝ)) -
    (((allBoolTables m).filter P).length : ℝ) / ((allBoolTables m).length : ℝ)| ≤
    (errNum : ℝ) / (errDen : ℝ)

lemma filter_eq_nil_of_all_false {α : Type*} (L : List α) (P : α → Bool)
    (h : ∀ x ∈ L, P x = false) : L.filter P = [] := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : P x = false := h x (List.mem_cons_self)
    have hxs : xs.filter P = [] := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [hx, hxs]

/-- Theorem PNP-16a (Razborov–Rudich Natural Proofs Barrier):
    If a non-empty family `F ⊆ C` is `(errNum / errDen)`-pseudorandom against `P`
    with `(errNum : ℝ) / errDen < (num : ℝ) / den`, then `P` CANNOT simultaneously
    be `(num / den)`-Large on `m`-bit truth tables and `UsefulAgainst C`. -/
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
  have hF_filter : F.filter P = [] := filter_eq_nil_of_all_false F P hF_false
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
   SECTION 2 (`PNP-17`): BAKER–GILL–SOLOVAY ORACLE RELATIVIZATION BARRIER
   ============================================================================ -/

/-- A deterministic query-bounded oracle computation modeled as a causal decision tree
    over Boolean oracle queries `q : List Bool`. -/
inductive OracleTree where
  | ans (b : Bool)
  | ask (q : List Bool) (ifFalse ifTrue : OracleTree)
  deriving DecidableEq, Repr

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
    w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [allStrings, allBoolTables, List.mem_singleton] at hw
    subst hw; rfl
  | succ n ih =>
    simp only [allStrings, allBoolTables, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨w0, hw0, rfl⟩ | ⟨w0, hw0, rfl⟩ <;> simp [ih hw0]

private lemma exists_mem_not_mem_of_nodup_lt {α : Type*} :
    ∀ (A B : List α), A.Nodup → B.length < A.length → ∃ x ∈ A, x ∉ B
  | [], _, _, hlt => by simp at hlt
  | x :: xs, B, hnodup, hlt => by
    classical
    by_cases hxB : x ∈ B
    · rw [List.nodup_cons] at hnodup
      have hlen_erase : (B.erase x).length + 1 = B.length := by
        have h1 := List.length_erase_of_mem hxB
        have h2 : 0 < B.length := List.length_pos_of_mem hxB
        omega
      have hlt' : (B.erase x).length < xs.length := by
        simp only [List.length_cons] at hlt
        omega
      obtain ⟨y, hy_xs, hy_not⟩ := exists_mem_not_mem_of_nodup_lt xs (B.erase x) hnodup.2 hlt'
      refine ⟨y, List.mem_cons_of_mem _ hy_xs, ?_⟩
      intro hyB
      apply hy_not
      rw [List.mem_erase_of_ne]
      · exact hyB
      · intro heq; subst heq; exact hnodup.1 hy_xs
    · exact ⟨x, List.mem_cons_self, hxB⟩

/-- Theorem PNP-17a (BGS Stratified Oracle Collapse):
    Given any base verifier family `V : Nat → List Bool → Bool` (a stratified
    verifier that does not self-referentially query the collapse oracle),
    the universal existential oracle `A_exist (k, n) ↔ ∃ w ∈ allStrings n, V k w = true`
    collapses `∃ w ∈ allStrings n, V k w = true` into a single `ask` query in `OracleTree`
    (depth `1`), modeling `NP^A ⊆ P^A` for stratified/PSPACE-style oracles. -/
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

/-- Theorem PNP-17b (Baker–Gill–Solovay Oracle Separation):
    For **every** countable enumeration `M : Nat → Nat → OracleTree` of polynomial-depth
    oracle machines (`∀ k n, (M k n).depth ≤ n ^ k + k`), there exists an oracle
    `B : List Bool → Bool` such that the unary `NP^B` language
    `U_B(n) ↔ ∃ w ∈ allStrings n, B w = true`
    is NOT decided by any machine `M k`
    (`∀ k, ∃ n, (M k n).eval B ≠ decide (∃ w ∈ allStrings n, B w = true)`). -/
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
      exists_mem_not_mem_of_nodup_lt (allStrings n) (t.queried prevO) (allStrings_nodup n) hq_lt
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
   SECTION 3 (`PNP-18`): AARONSON–WIGDERSON ALGEBRIZATION BARRIER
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

/-- An algebrizing `q`-query finite-field machine (`Fin p` responses) modeled as a
    total deterministic function from length-`q` response transcripts `List (Fin p)` to `Bool`,
    where each oracle `t ∈ allBoolTables (2 ^ n)` induces a transcript of length `≤ q`. -/
lemma pigeonhole_list_map {α β : Type*}
    (A : List α) (B : List β) (g : α → β)
    (hA_nodup : A.Nodup) (hsub : ∀ a ∈ A, g a ∈ B) (hlt : B.length < A.length) :
    ∃ a1 ∈ A, ∃ a2 ∈ A, a1 ≠ a2 ∧ g a1 = g a2 := by
  classical
  induction A generalizing B with
  | nil => simp at hlt
  | cons a as ih =>
    rw [List.nodup_cons] at hA_nodup
    by_cases hdup : ∃ b ∈ as, g a = g b
    · rcases hdup with ⟨b, hb, heq⟩
      refine ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, ?_, heq⟩
      intro hab; subst hab; exact hA_nodup.1 hb
    · push Not at hdup
      have ha_B : g a ∈ B := hsub a (List.mem_cons_self)
      have hsub' : ∀ x ∈ as, g x ∈ B.erase (g a) := by
        intro x hx
        rw [List.mem_erase_of_ne]
        · exact hsub x (List.mem_cons_of_mem _ hx)
        · exact Ne.symm (hdup x hx)
      have hlen_er : (B.erase (g a)).length + 1 = B.length := by
        have h1 := List.length_erase_of_mem ha_B
        have h2 : 0 < B.length := List.length_pos_of_mem ha_B
        omega
      have hlt' : (B.erase (g a)).length < as.length := by
        simp only [List.length_cons] at hlt
        omega
      obtain ⟨a1, ha1, a2, ha2, hne, heq⟩ := ih (B.erase (g a)) hA_nodup.2 hsub' hlt'
      exact ⟨a1, List.mem_cons_of_mem _ ha1, a2, List.mem_cons_of_mem _ ha2, hne, heq⟩

/-- Enumerate all transcripts of length `q` over a finite alphabet `alphaList : List α`
    (`alphaList.length ^ q` transcripts). -/
def allTranscripts {α : Type*} (alphaList : List α) : Nat → List (List α)
  | 0 => [[]]
  | q + 1 => alphaList.flatMap (fun a => (allTranscripts alphaList q).map (a :: ·))

private lemma length_flatMap_eq {α β : Type*} (L : List α) (f : α → List β) :
    (L.flatMap f).length = (L.map (fun x => (f x).length)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

lemma allTranscripts_length {α : Type*} (alphaList : List α) (q : Nat) :
    (allTranscripts alphaList q).length = alphaList.length ^ q := by
  induction q with
  | zero => simp [allTranscripts]
  | succ q ih =>
    simp only [allTranscripts, length_flatMap_eq, List.length_map, ih, pow_succ]
    have hsum : ∀ (L : List α) (m : Nat), (L.map (fun _ => m)).sum = L.length * m := by
      intro L m
      induction L with
      | nil => simp
      | cons _ _ ihL => simp [ihL, Nat.succ_mul]; omega
    rw [hsum alphaList (alphaList.length ^ q), Nat.mul_comm]

lemma mem_allTranscripts {α : Type*} {alphaList : List α} :
    ∀ {q : Nat} {L : List α}, L.length = q →
      (∀ x ∈ L, x ∈ alphaList) → L ∈ allTranscripts alphaList q
  | 0, [], _, _ => by simp [allTranscripts]
  | 0, _ :: _, h, _ => by simp at h
  | q + 1, [], h, _ => by simp at h
  | q + 1, x :: xs, h, hmem => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [allTranscripts, List.mem_flatMap, List.mem_map]
    refine ⟨x, hmem x (List.mem_cons_self), xs,
      mem_allTranscripts h (fun y hy => hmem y (List.mem_cons_of_mem _ hy)), rfl⟩

/-- Theorem PNP-18a (Aaronson–Wigderson Algebrization Low-Degree / Information Obstruction):
    For any `n, q : Nat` and finite field/alphabet `alphaList : List α` (`|alphaList| = p`),
    if `alphaList.length ^ q < 2 ^ (2 ^ n)`, then for any `q`-query algebrizing machine
    producing a length-`q` transcript `transcript : List Bool → List α` from an `n`-bit
    Boolean oracle `B ∈ allBoolTables (2 ^ n)` and deciding `decideOut (transcript B)`,
    there exist **two distinct** `n`-bit Boolean oracles `B₁ ≠ B₂` on which the machine
    receives the exact same algebraic transcript and outputs the exact same answer. -/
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
