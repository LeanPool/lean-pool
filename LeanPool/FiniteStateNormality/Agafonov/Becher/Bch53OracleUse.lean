/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch41Join
public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence
public import LeanPool.FiniteStateNormality.Agafonov.NivenCounts
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Uniform oracle use on accepting transducer runs

Becher, Carton and Heiber, *Finite-state independence*, Theory Comput.
Syst. 62 (2018), Lemmas 5.2 and 5.3.

The forward set below uses the repaired F⁺ convention: the first primary
read occurs while the oracle cursor is still strictly inside the candidate
word. The count estimate following from normal aligned-block frequencies is proved
here. The maximal-word replay-to-primary-read argument is not completed in
this module; the exact missing statement is recorded after the declarations.
-/

@[expose] public section



namespace Agafonov.Becher

open Filter Topology

/-- Run a transducer for a finite number of steps from an arbitrary
configuration, rather than necessarily from its distinguished start. -/
def runFrom {b l : ℕ} (M : Transducer b l)
    (x : Fin l → ℕ → Fin b) (c : Config M) : ℕ → Option (Config M)
  | 0 => some c
  | t + 1 => (runFrom M x c t).bind (M.next x)

/-- A finite run from the same configuration is unchanged when all cells
consumed by its endpoint have the same letters. -/
private theorem runFrom_congr {b l : ℕ} (M : Transducer b l)
    (x x' : Fin l → ℕ → Fin b) (z c : Config M) (t : ℕ)
    (hc : runFrom M x z t = some c)
    (hagree : ∀ j, ∀ i < c.pos j, x j i = x' j i) :
    runFrom M x' z t = some c := by
  induction t generalizing c with
  | zero =>
    simpa [runFrom] using hc
  | succ t ih =>
    cases hd : runFrom M x z t with
    | none =>
      simp [runFrom, hd] at hc
    | some d =>
      have hn : M.next x d = some c := by
        simpa [runFrom, hd] using hc
      cases hs : M.step d.state (fun i => x i.1 (d.pos i.1)) with
      | none =>
        simp [Transducer.next, hs] at hn
      | some r =>
        have he : (⟨r.1,
            fun j => if j ∈ M.mask d.state then d.pos j + 1 else d.pos j,
            d.out ++ r.2⟩ : Config M) = c := by
          apply Option.some.inj
          calc
            _ = M.next x d := by simp [Transducer.next, hs]
            _ = some c := hn
        have hpos (j : Fin l) : c.pos j =
            if j ∈ M.mask d.state then d.pos j + 1 else d.pos j :=
          (congrArg (fun e : Config M => e.pos j) he).symm
        have hmono (j : Fin l) : d.pos j ≤ c.pos j := by
          rw [hpos]
          split <;> omega
        have hd' : runFrom M x' z t = some d :=
          ih d hd (fun j i hi => hagree j i (hi.trans_le (hmono j)))
        have hletters :
            (fun i : ↥(M.mask d.state) => x' i.1 (d.pos i.1)) =
              fun i => x i.1 (d.pos i.1) := by
          funext i
          symm
          apply hagree i.1 (d.pos i.1)
          rw [hpos, ite_eq_left i.property]
          exact Nat.lt_succ_self _
        have hn' : M.next x' d = M.next x d := by
          unfold Transducer.next
          rw [hletters]
        calc
          runFrom M x' z (t + 1) = M.next x' d := by simp [runFrom, hd']
          _ = M.next x d := hn'
          _ = some c := hn

/-- Extend a finite word to a stream by using a fixed default letter
after the word. -/
def forwardWordStream {b : ℕ} (default : Fin b) (v : List (Fin b)) :
    ℕ → Fin b :=
  fun i => (v[i]?).getD default

/-- Prefix relation in a form convenient for extending a forward word. -/
def WordPrefix {α : Type} (u v : List α) : Prop :=
  ∃ tail, u ++ tail = v

private theorem forwardWordStream_prefix {b : ℕ} (a₀ : Fin b)
    (v v' : List (Fin b)) (hpre : WordPrefix v v') (i : ℕ)
    (hi : i < v.length) :
    forwardWordStream a₀ v i = forwardWordStream a₀ v' i := by
  rcases hpre with ⟨tail, rfl⟩
  unfold forwardWordStream
  rw [List.getElem?_append_left (by omega)]

/-- The repaired forward set F⁺. A pair (p,a) belongs when, from state p,
there is a finite run which has not yet read a primary letter, whose next
enabled transition reads the primary letter a, and whose oracle cursor
before that transition is strictly below the length of v. Thus a
simultaneous read of the last letter of v and the first primary letter is
allowed, but exhaustion of v before the first primary read is not. -/
def forwardPlus {b : ℕ} (M : Transducer b 2) (a₀ : Fin b)
    (v : List (Fin b)) (p : Fin M.size) (a : Fin b) : Prop :=
  ∃ x : ℕ → Fin b, x 0 = a ∧
    ∃ t, ∃ c : Config M,
      runFrom M (input2 x (forwardWordStream a₀ v))
        ⟨p, fun _ => 0, []⟩ t = some c ∧
      c.pos 0 = 0 ∧ c.pos 1 < v.length ∧
      (0 : Fin 2) ∈ M.mask c.state ∧
      (M.next (input2 x (forwardWordStream a₀ v)) c).isSome

/-- The number of pairs in F⁺ for a fixed finite oracle word. -/
noncomputable def forwardCard {b : ℕ} (M : Transducer b 2) (a₀ : Fin b)
    (v : List (Fin b)) : ℕ :=
  (by classical
    exact (Finset.univ.filter fun z : Fin M.size × Fin b =>
      forwardPlus M a₀ v z.1 z.2).card)

/-- Extending the candidate oracle word preserves every old forward pair. -/
theorem forwardPlus_prefix {b : ℕ} (M : Transducer b 2) (a₀ : Fin b)
    (v v' : List (Fin b)) (hpre : WordPrefix v v')
    (p : Fin M.size) (a : Fin b) :
    forwardPlus M a₀ v p a → forwardPlus M a₀ v' p a := by
  rintro ⟨x, hx, t, c, hc, hp, ho, hm, hn⟩
  have hvlen : v.length ≤ v'.length := by
    rcases hpre with ⟨tail, rfl⟩
    simp
  have hc' : runFrom M (input2 x (forwardWordStream a₀ v'))
      ⟨p, fun _ => 0, []⟩ t = some c := by
    apply runFrom_congr M (input2 x (forwardWordStream a₀ v))
      (input2 x (forwardWordStream a₀ v')) ⟨p, fun _ => 0, []⟩ c t hc
    intro j i hi
    by_cases hj : j = 0
    · subst j
      rw [hp] at hi
      omega
    · have hj' : j = 1 := by
        apply Fin.ext
        have hlt := j.isLt
        have hne : j.val ≠ 0 := by
          intro hzero
          apply hj
          exact Fin.ext hzero
        omega
      subst j
      exact forwardWordStream_prefix a₀ v v' hpre i (lt_trans hi ho)
  have hletters :
      (fun i : ↥(M.mask c.state) =>
        input2 x (forwardWordStream a₀ v') i.1 (c.pos i.1)) =
      fun i => input2 x (forwardWordStream a₀ v) i.1 (c.pos i.1) := by
    funext i
    have hcases : i.1 = (0 : Fin 2) ∨ i.1 = (1 : Fin 2) := by
      by_cases hzero : i.1 = 0
      · exact Or.inl hzero
      · right
        apply Fin.ext
        have hlt := i.1.isLt
        have hne : i.1.val ≠ 0 := by
          intro hval
          apply hzero
          exact Fin.ext hval
        omega
    rcases hcases with hzero | hone
    · rw [hzero]
      simp [input2]
    · rw [hone]
      simp [input2, forwardWordStream_prefix a₀ v v' hpre (c.pos 1) ho]
  have hnext : M.next (input2 x (forwardWordStream a₀ v')) c =
      M.next (input2 x (forwardWordStream a₀ v)) c := by
    unfold Transducer.next
    rw [hletters]
  refine ⟨x, hx, t, c, hc', hp, lt_of_lt_of_le ho hvlen, hm, ?_⟩
  rw [hnext]
  exact hn

private theorem forwardCard_le (b : ℕ) (M : Transducer b 2) (a₀ : Fin b)
    (v : List (Fin b)) : forwardCard M a₀ v ≤ M.size * b := by
  classical
  unfold forwardCard
  calc
    _ ≤ (Finset.univ : Finset (Fin M.size × Fin b)).card :=
      Finset.card_filter_le _ _
    _ = M.size * b := by simp

private theorem forwardCard_nil (b : ℕ) (M : Transducer b 2) (a₀ : Fin b) :
    forwardCard M a₀ [] = 0 := by
  classical
  unfold forwardCard
  apply Finset.card_filter_eq_zero_iff.mpr
  intro z _
  rintro ⟨x, hx, t, c, hc, hp, ho, hm, hn⟩
  exact absurd ho (by simp)

open Classical in
private noncomputable def forwardValues {b : ℕ} (M : Transducer b 2)
    (a₀ : Fin b) : Finset ℕ :=
  (Finset.range (M.size * b + 1)).filter
      (fun n => ∃ v : List (Fin b), forwardCard M a₀ v = n)

private theorem forwardValues_nonempty {b : ℕ} (M : Transducer b 2)
    (a₀ : Fin b) : (forwardValues M a₀).Nonempty := by
  classical
  refine ⟨0, Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
  exact ⟨[], forwardCard_nil b M a₀⟩

/-- Some word maximizes the cardinality of F⁺. -/
private theorem exists_maximal_forward_word {b : ℕ} (M : Transducer b 2)
    (a₀ : Fin b) :
    ∃ v : List (Fin b), ∀ v', forwardCard M a₀ v' ≤ forwardCard M a₀ v := by
  classical
  let S := forwardValues M a₀
  have hS : S.Nonempty := forwardValues_nonempty M a₀
  let n := S.max' hS
  have hn : n ∈ forwardValues M a₀ := by
    change n ∈ S
    dsimp [n]
    exact Finset.max'_mem S hS
  obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hn).2
  refine ⟨v, ?_⟩
  intro w
  have hbnd := forwardCard_le b M a₀ w
  have hrange : forwardCard M a₀ w ∈ Finset.range (M.size * b + 1) :=
    Finset.mem_range.mpr (by omega)
  have hmem : forwardCard M a₀ w ∈ S := by
    dsimp [S, forwardValues]
    exact Finset.mem_filter.mpr ⟨hrange, ⟨w, rfl⟩⟩
  rw [hv]
  exact Finset.le_max' _ _ hmem

/-- A nonempty word can be chosen among the cardinality maximizers of F⁺.
Indeed F⁺ of the empty word is empty, so if the maximum is zero any
one-letter word is also a maximizer. -/
theorem exists_nonempty_maximal_forward_word {b : ℕ} (M : Transducer b 2)
    (a₀ : Fin b) :
    ∃ v : List (Fin b), v ≠ [] ∧
      ∀ v', forwardCard M a₀ v' ≤ forwardCard M a₀ v := by
  obtain ⟨v, hmax⟩ := exists_maximal_forward_word M a₀
  by_cases hnil : v = []
  · subst v
    have hzero := forwardCard_nil b M a₀
    have hsingle : forwardCard M a₀ [a₀] = 0 := by
      have h := hmax [a₀]
      rw [hzero] at h
      omega
    refine ⟨[a₀], by simp, ?_⟩
    intro w
    have h := hmax w
    rw [hzero] at h
    rw [hsingle]
    exact h
  · exact ⟨v, hnil, hmax⟩

/-- Normality gives a uniform positive lower bound on the number of
occurrences among the first n aligned blocks. -/
theorem aligned_word_count_lower_bound {b : ℕ} (hb : 2 ≤ b)
    (y : ℕ → Fin b) (hy : IsNormal y) (v : List (Fin b))
    (hv : 0 < v.length) :
    ∃ N, ∀ n, N ≤ n →
      n ≤ 2 * b ^ v.length * stepBlockCount y v v.length 0 n := by
  have hb0 : 0 < b := by omega
  have hlim := hy.stepBlockFrequency_tendsto hb0 v hv 0
  let q : ℝ := (b : ℝ) ^ v.length
  have hq : 0 < q := by positivity
  let ε : ℝ := q⁻¹ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hclose := hN n hnN
  rw [Real.dist_eq, abs_lt] at hclose
  have hfreq :
      q⁻¹ / 2 < (stepBlockCount y v v.length 0 n : ℝ) / (n : ℝ) := by
    dsimp [ε] at hclose
    linarith
  have hmul :
      (q⁻¹ / 2) * (n : ℝ) < (stepBlockCount y v v.length 0 n : ℝ) :=
    (lt_div_iff₀ hnR).mp hfreq
  have hcancel : q * (q⁻¹ / 2) = (1 : ℝ) / 2 := by
    field_simp [ne_of_gt hq]
  have hreal :
      (n : ℝ) < 2 * q * (stepBlockCount y v v.length 0 n : ℝ) := by
    have hmul' := mul_lt_mul_of_pos_left hmul hq
    rw [← mul_assoc, hcancel] at hmul'
    nlinarith
  dsimp [q] at hreal
  have hnat :
      n < 2 * b ^ v.length * stepBlockCount y v v.length 0 n := by
    exact_mod_cast hreal
  omega

/-- The finite-prefix block-count consequence of the repaired forward-word
argument: every aligned occurrence of v in the oracle prefix has a
disjoint primary read assigned to it. This is the exact transition-level
obligation needed below. -/
def OracleBlockBound {b : ℕ} (C : Transducer b 2)
    (y : ℕ → Fin b) (v : List (Fin b)) : Prop :=
  ∀ x t c, C.Accepts (input2 x y) →
    C.config (input2 x y) t = some c →
    stepBlockCount y v v.length 0 (c.pos 1 / v.length) ≤ c.pos 0

/-- Once the aligned occurrences of a fixed nonempty word are charged to
distinct primary reads, Lemma 5.3 follows with a constant independent of
the primary stream. -/
theorem oracle_use_rate_of_block_bound {b : ℕ} (hb : 2 ≤ b)
    (C : Transducer b 2) (y : ℕ → Fin b) (hy : IsNormal y)
    (v : List (Fin b)) (hv : 0 < v.length)
    (hblock : OracleBlockBound C y v) :
    ∃ K M : ℕ, 1 ≤ K ∧ ∀ (x : ℕ → Fin b) (t : ℕ) (c : Config C),
      C.Accepts (input2 x y) → C.config (input2 x y) t = some c →
      M ≤ c.pos 0 → c.pos 1 ≤ K * c.pos 0 := by
  obtain ⟨N, hfreq⟩ := aligned_word_count_lower_bound hb y hy v hv
  let r := v.length
  let N' := max N 1
  have hr : 0 < r := by dsimp [r]; exact hv
  have hK : 1 ≤ 4 * r * b ^ r := by
    have hp : 0 < b ^ r := Nat.pow_pos (by omega)
    have hprod : 0 < 4 * r * b ^ r :=
      Nat.mul_pos (Nat.mul_pos (by decide) hr) hp
    omega
  refine ⟨4 * r * b ^ r, r * N', hK, ?_⟩
  intro x t c hacc hc hprimary
  let m := c.pos 1
  let n := m / r
  have hmod : m % r < r := Nat.mod_lt m hr
  have hdecomp : m % r + r * n = m := by
    dsimp [n]
    exact Nat.mod_add_div m r
  have hstep : m < r * (n + 1) := by
    have hmul : r * n + r = r * (n + 1) := by rw [Nat.mul_succ]
    omega
  by_cases hn : n < N'
  · have hmul : r * n + r ≤ r * N' := by
      have hle : n + 1 ≤ N' := Nat.succ_le_of_lt hn
      have h := Nat.mul_le_mul_left r hle
      simpa [Nat.mul_succ] using h
    have hm : m ≤ r * N' := le_of_lt (hstep.trans_le (by
      simpa [Nat.mul_succ] using hmul))
    have hsmall : c.pos 0 ≤ (4 * r * b ^ r) * c.pos 0 := by
      calc
        c.pos 0 = 1 * c.pos 0 := by omega
        _ ≤ (4 * r * b ^ r) * c.pos 0 := Nat.mul_le_mul_right _ hK
    change m ≤ (4 * r * b ^ r) * c.pos 0
    exact hm.trans (hprimary.trans hsmall)
  · have hnlarge : N' ≤ n := Nat.le_of_not_gt hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hnlarge
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hnlarge
    have hcnt := hfreq n hnN
    have hblock' := hblock x t c hacc hc
    have hcnt' : n ≤ 2 * b ^ r * c.pos 0 :=
      le_trans hcnt (Nat.mul_le_mul_left (2 * b ^ r) hblock')
    have hfac : r * (n + 1) ≤ 2 * r * n := by
      have hle : n + 1 ≤ 2 * n := by omega
      calc
        r * (n + 1) ≤ r * (2 * n) := Nat.mul_le_mul_left r hle
        _ = 2 * r * n := by ring
    have hm : m ≤ 2 * r * n := le_of_lt (hstep.trans_le hfac)
    have hmul : 2 * r * n ≤ 4 * r * b ^ r * c.pos 0 := by
      calc
        2 * r * n ≤ 2 * r * (2 * b ^ r * c.pos 0) :=
          Nat.mul_le_mul_left (2 * r) hcnt'
        _ = 4 * r * b ^ r * c.pos 0 := by ring
    change m ≤ (4 * r * b ^ r) * c.pos 0
    exact hm.trans hmul

/-- Conditional assembly of the counting estimate with the missing replay lemma. -/
theorem oracle_use_rate_of_maximal_forward_word {b : ℕ} (hb : 2 ≤ b)
    (C : Transducer b 2) (y : ℕ → Fin b) (hy : IsNormal y)
    (a₀ : Fin b)
    (hmax : ∀ v, v ≠ [] →
      (∀ v', forwardCard C a₀ v' ≤ forwardCard C a₀ v) →
      OracleBlockBound C y v) :
    ∃ K M : ℕ, 1 ≤ K ∧ ∀ (x : ℕ → Fin b) (t : ℕ) (c : Config C),
      C.Accepts (input2 x y) → C.config (input2 x y) t = some c →
      M ≤ c.pos 0 → c.pos 1 ≤ K * c.pos 0 := by
  obtain ⟨v, hv, hcard⟩ := exists_nonempty_maximal_forward_word C a₀
  exact oracle_use_rate_of_block_bound hb C y hy v
    (by
      cases v with
      | nil => contradiction
      | cons a rest => simp) (hmax v hv hcard)

end Agafonov.Becher


/-!
## Remaining replay obligation

The finite-state/counting part above does not establish the requested theorem.
The missing result is the following implication, for a nonempty word maximizing
`forwardCard`: every occurrence of that word among the complete aligned
oracle blocks consumed by an accepting prefix can be charged to a distinct
primary-read transition.

There is an important index correction in the proposed argument: the state
`p` in `forwardPlus M a₀ v p a` must be the state at the *beginning* of the
oracle block (the time `s` with oracle cursor `j * v.length`), not the
state at the first primary-reading time `s'`. The witness in `forwardPlus`
starts in state `p`; using the state at `s'` would omit the actual
oracle-only segment and cannot yield the claimed membership in `F⁺`.

With that correction, the intended proof still needs formal lemmas for:
1. translating a finite run from arbitrary cursor offsets to a run from
   zero offsets on shifted input streams;
2. the maximality contradiction showing the first primary read occurs
   before the end of the occurrence interval;
3. injectivity of the assignment from aligned occurrences to distinct
   primary-read times, and the bound of those times by the primary cursor.

These are not proved below. In particular, `OracleBlockBound` is not
derived from maximality, and `oracle_use_rate` is intentionally not declared.
-/
