/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54AcceptedRecords
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases

/-!
# Accepted-prefix records for conditional compression

Becher, Carton and Heiber, Finite-state independence,
Theory of Computing Systems 62 (2018), Theorem 5.4.

The record consists of the current state, the oracle cursor, and the
finite output. The key run lemma is suffix congruence: after two runs
reach the same configuration, identical unread primary tails and the
same oracle force all subsequent configurations to agree. These
finite-run facts yield the record injection used in Theorem 5.4.
-/

@[expose] public section



namespace Agafonov.Becher


open Classical in
/-- The length-n prefixes of primary streams on which C accepts (x, y) and has, at some
time, primary cursor exactly n and an output shorter than N. This is the accepted-prefix
family counted in the record argument of Theorem 5.4. -/
def acceptedPrefixes {b : ℕ} (C : Transducer b 2) (y : ℕ → Fin b) (n N : ℕ) :
    Set (Fin n → Fin b) :=
  {u | ∃ x : ℕ → Fin b, (∀ i : Fin n, x i = u i) ∧ C.Accepts (input2 x y) ∧
    ∃ (t : ℕ) (c : Config C), C.config (input2 x y) t = some c ∧
      c.pos 0 = n ∧ c.out.length < N}

open Classical in
/-- Replace a finite initial segment of a stream and retain the old tail. -/
def splicePrefix {b n : ℕ} (u : Fin n → Fin b) (x : ℕ → Fin b) : ℕ → Fin b :=
  fun i => if h : i < n then u ⟨i, h⟩ else x i

open Classical in
/-- The spliced stream has the prescribed letter below the cutoff. -/
@[simp] theorem splicePrefix_of_lt {b n : ℕ} (u : Fin n → Fin b)
    (x : ℕ → Fin b) {i : ℕ} (hi : i < n) :
    splicePrefix u x i = u ⟨i, hi⟩ := by
  simp [splicePrefix, hi]

open Classical in
/-- The spliced stream retains the old tail at and beyond the cutoff. -/
@[simp] theorem splicePrefix_of_ge {b n : ℕ} (u : Fin n → Fin b)
    (x : ℕ → Fin b) {i : ℕ} (hi : n ≤ i) :
    splicePrefix u x i = x i := by
  simp [splicePrefix, Nat.not_lt.mpr hi]

open Classical in
/-- A successful transition never decreases an input cursor. -/
theorem Transducer.next_pos_mono {b ℓ : ℕ} (M : Transducer b ℓ)
    {x : Fin ℓ → ℕ → Fin b} {c d : Config M}
    (h : M.next x c = some d) (j : Fin ℓ) :
    c.pos j ≤ d.pos j := by
  unfold Transducer.next at h
  cases hs : M.step c.state (fun i => x i.val (c.pos i.val)) with
  | none =>
      simp [hs] at h
  | some r =>
      have heq : (⟨r.1,
          fun k => if k ∈ M.mask c.state then c.pos k + 1 else c.pos k,
          c.out ++ r.2⟩ : Config M) = d := by
        simpa [hs] using h
      rw [← heq]
      by_cases hj : j ∈ M.mask c.state <;> simp [hj]

open Classical in
/-- Cursor positions are monotone between any two defined configurations of one run. -/
theorem Transducer.config_pos_mono {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) {t s : ℕ} {c d : Config M}
    (hc : M.config x t = some c) (hd : M.config x (t + s) = some d)
    (j : Fin ℓ) : c.pos j ≤ d.pos j := by
  induction s generalizing c d with
  | zero =>
      have heq : c = d := Option.some.inj (hc.symm.trans (by simpa using hd))
      subst d
      exact le_rfl
  | succ s ih =>
      rw [Nat.add_succ, Transducer.config] at hd
      cases hm : M.config x (t + s) with
      | none =>
          simp [hm] at hd
      | some e =>
          have hstep : M.next x e = some d := by
            simpa [hm] using hd
          exact (ih hc hm).trans (M.next_pos_mono hstep j)

open Classical in
/-- A transition extends the old output by the word written on that transition. -/
theorem Transducer.next_out_prefix {b ℓ : ℕ} (M : Transducer b ℓ)
    {x : Fin ℓ → ℕ → Fin b} {c d : Config M}
    (h : M.next x c = some d) : c.out <+: d.out := by
  unfold Transducer.next at h
  cases hs : M.step c.state (fun i => x i.val (c.pos i.val)) with
  | none =>
      simp [hs] at h
  | some r =>
      have heq : (⟨r.1,
          fun k => if k ∈ M.mask c.state then c.pos k + 1 else c.pos k,
          c.out ++ r.2⟩ : Config M) = d := by
        simpa [hs] using h
      rw [← heq]
      exact c.out.prefix_append r.2

open Classical in
/-- Outputs at an earlier time are prefixes of outputs at a later time. -/
theorem Transducer.config_out_prefix {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) {t s : ℕ} {c d : Config M}
    (ht : t ≤ s) (hc : M.config x t = some c) (hd : M.config x s = some d) :
    c.out <+: d.out := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k generalizing c d with
  | zero =>
      have heq : c = d := Option.some.inj (hc.symm.trans (by simpa using hd))
      subst d
      exact List.prefix_refl _
  | succ k ih =>
      rw [Nat.add_succ, Transducer.config] at hd
      cases hm : M.config x (t + k) with
      | none =>
          simp [hm] at hd
      | some e =>
          have hstep : M.next x e = some d := by
            simpa [hm] using hd
          exact (ih hc hm).trans (M.next_out_prefix hstep)

open Classical in
/-- The primary-tape transition data agree when the unread primary tails agree. -/
theorem Transducer.next_primary_suffix_congr {b : ℕ} (M : Transducer b 2)
    (x x' y : ℕ → Fin b) (c : Config M)
    (htail : ∀ i, c.pos 0 ≤ i → x i = x' i) :
    M.next (input2 x y) c = M.next (input2 x' y) c := by
  have hread :
      (fun i : ↥(M.mask c.state) => input2 x y i.val (c.pos i.val)) =
        (fun i => input2 x' y i.val (c.pos i.val)) := by
    funext i
    have hv : i.val.val = 0 ∨ i.val.val = 1 := by omega
    rcases hv with hv | hv
    · have hidx : i.val = (0 : Fin 2) := Fin.ext hv
      have hletter := htail (c.pos 0) le_rfl
      simp [input2, hidx, hletter]
    · have hidx : i.val = (1 : Fin 2) := Fin.ext hv
      simp [input2, hidx]
  unfold Transducer.next
  rw [hread]

open Classical in
/-- Equal configurations and equal unread primary tails force all later
configurations to agree, even when the two runs reach that configuration
at different times. This is the suffix-congruence step in Theorem 5.4. -/
theorem Transducer.config_primary_suffix_congr {b : ℕ} (M : Transducer b 2)
    (x x' y : ℕ → Fin b) {t t' : ℕ} {c : Config M}
    (hc : M.config (input2 x y) t = some c)
    (hc' : M.config (input2 x' y) t' = some c)
    (htail : ∀ i, c.pos 0 ≤ i → x i = x' i) :
    ∀ s, M.config (input2 x y) (t + s) =
      M.config (input2 x' y) (t' + s) := by
  intro s
  induction s with
  | zero =>
      simp [hc, hc']
  | succ s ih =>
      simp only [Transducer.config]
      cases hm : M.config (input2 x y) (t + s) with
      | none =>
          have hm' : M.config (input2 x' y) (t' + s) = none := by
            rw [← ih, hm]
          simp [hm']
      | some d =>
          have hm' : M.config (input2 x' y) (t' + s) = some d := by
            rw [← ih, hm]
          have hpos := M.config_pos_mono (input2 x y) hc hm (0 : Fin 2)
          have hnext := M.next_primary_suffix_congr x x' y d
            (fun i hi => htail i (le_trans hpos hi))
          simp [hm', hnext]

open Classical in
/-- Before a final configuration, changing only primary letters beyond its
primary cursor cannot change any earlier configuration. -/
theorem Transducer.config_primary_prefix_congr {b : ℕ} (M : Transducer b 2)
    (x x' y : ℕ → Fin b) (hacc : M.Accepts (input2 x y))
    {t t' : ℕ} {c : Config M} (ht : t ≤ t')
    (hc : M.config (input2 x y) t' = some c)
    (hpref : ∀ i, i < c.pos 0 → x i = x' i) :
    M.config (input2 x' y) t = M.config (input2 x y) t := by
  cases hrun : M.config (input2 x y) t with
  | none =>
      have hsome := hacc.1 t
      rw [hrun] at hsome
      simp at hsome
  | some d =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
      have hfinal : M.config (input2 x y) (t + k) = some c := by
        simpa [hk] using hc
      have hpos : d.pos (0 : Fin 2) ≤ c.pos (0 : Fin 2) :=
        M.config_pos_mono (input2 x y) hrun hfinal (0 : Fin 2)
      have hagree : ∀ j : Fin 2, ∀ i < d.pos j,
          input2 x y j i = input2 x' y j i := by
        intro j
        fin_cases j
        · intro i hi
          have hi' : i < c.pos (0 : Fin 2) := lt_of_lt_of_le hi hpos
          simpa [input2] using hpref i hi'
        · intro i hi
          rfl
      have hcong := M.config_congr (input2 x y) (input2 x' y) t d hrun hagree
      exact hcong

open Classical in
/-- Every accepted run has a well-defined infinite output stream whose
finite prefixes are exactly the finite outputs of the run. -/
noncomputable def acceptedOutputTime {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) (h : M.Accepts x) (N : ℕ) : ℕ :=
  Classical.choose (h.2.2 N)

open Classical in
/-- A configuration witnessing the requested output length in an accepted run. -/
noncomputable def acceptedOutputConfig {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) (h : M.Accepts x) (N : ℕ) : Config M :=
  Classical.choose (Classical.choose_spec (h.2.2 N))

open Classical in
/-- The selected output configuration is defined and has the required length. -/
theorem acceptedOutput_witness {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) (h : M.Accepts x) (N : ℕ) :
    M.config x (acceptedOutputTime M x h N) =
      some (acceptedOutputConfig M x h N) ∧
    N ≤ (acceptedOutputConfig M x h N).out.length :=
  Classical.choose_spec (Classical.choose_spec (h.2.2 N))

open Classical in
/-- The infinite output stream of an accepting run, defined by its
successively longer finite output words. -/
noncomputable def acceptedOutput {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) (h : M.Accepts x) : ℕ → Fin b :=
  fun i =>
    (acceptedOutputConfig M x h (i + 1)).out[i]'(by
      have hbnd := (acceptedOutput_witness M x h (i + 1)).2
      omega)

open Classical in
/-- A prefix relation preserves every letter in the shorter list. -/
theorem list_getElem_eq_of_prefix {α : Type*} {u v : List α}
    (hp : u <+: v) {i : ℕ} (hi : i < u.length) :
    u[i] = v[i]'(lt_of_lt_of_le hi hp.length_le) := by
  have htake : u = v.take u.length := List.prefix_iff_eq_take.mp hp
  have hlen : u.length ≤ v.length := hp.length_le
  have hopt : u[i]? = v[i]? := by
    have hget := congrArg (fun l : List α => l[i]?) htake
    simpa [hi] using hget
  have hleft : u[i]? = some u[i] := by simp [hi]
  have hright : v[i]? = some v[i] := by
    simp [lt_of_lt_of_le hi hlen]
  exact Option.some.inj (hleft.symm.trans (hopt.trans hright))

open Classical in
/-- The stream selected from an accepting run is computed by that run. -/
theorem Transducer.acceptedOutput_computes {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) (h : M.Accepts x) :
    M.Computes x (acceptedOutput M x h) := by
  refine ⟨h, ?_⟩
  intro t c hc
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    let t' := acceptedOutputTime M x h (i + 1)
    let c' := acceptedOutputConfig M x h (i + 1)
    have hw : M.config x t' = some c' ∧ i + 1 ≤ c'.out.length :=
      acceptedOutput_witness M x h (i + 1)
    have hi' : i < c'.out.length := by omega
    have hp : c.out <+: c'.out ∨ c'.out <+: c.out := by
      rcases le_total t t' with ht | ht
      · exact Or.inl (M.config_out_prefix x ht hc hw.1)
      · exact Or.inr (M.config_out_prefix x ht hw.1 hc)
    have hget : c.out[i] = c'.out[i] := by
      rcases hp with hp | hp
      · exact list_getElem_eq_of_prefix hp hi₁
      · exact (list_getElem_eq_of_prefix hp hi').symm
    simpa [prefixList, acceptedOutput, hi₂] using hget

open Classical in
/-- A computed output agrees with every letter already written by a
configuration of the run. -/
theorem Transducer.computes_output_get {b ℓ : ℕ} (M : Transducer b ℓ)
    (x : Fin ℓ → ℕ → Fin b) (z : ℕ → Fin b)
    (h : M.Computes x z) {t : ℕ} {c : Config M}
    (hc : M.config x t = some c) {i : ℕ} (hi : i < c.out.length) :
    z i = c.out[i] := by
  have heq := congrArg (fun w : List (Fin b) => w[i]?) (h.2 t c hc)
  have hleft : c.out[i]? = some c.out[i] := by simp [hi]
  have hright : (prefixList z c.out.length)[i]? = some (z i) := by
    simp [prefixList, hi]
  rw [hleft, hright] at heq
  exact (Option.some.inj heq).symm

open Classical in
/-- The output stream is determined by any common accepting suffix
starting at the same configuration. This is the output-uniqueness step
for the splicing argument in Theorem 5.4. -/
theorem Transducer.acceptedOutput_eq_of_common_suffix {b : ℕ}
    (M : Transducer b 2) (x x' y : ℕ → Fin b) {t t' : ℕ} {c : Config M}
    (hacc : M.Accepts (input2 x y)) (hacc' : M.Accepts (input2 x' y))
    (hc : M.config (input2 x y) t = some c)
    (hc' : M.config (input2 x' y) t' = some c)
    (htail : ∀ i, c.pos 0 ≤ i → x i = x' i) :
    acceptedOutput M (input2 x y) hacc =
      acceptedOutput M (input2 x' y) hacc' := by
  funext i
  obtain ⟨T, d, hd, hbound⟩ :=
    hacc.2.2 (max (i + 1) (c.out.length + 1))
  have htime : t ≤ T := by
    by_contra hnot
    have hle : T ≤ t := by omega
    have hp := M.config_out_prefix (input2 x y) hle hd hc
    have hlen : d.out.length ≤ c.out.length := hp.length_le
    have hbound' : c.out.length + 1 ≤ d.out.length :=
      (le_max_right _ _).trans hbound
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le htime
  have hcfg := M.config_primary_suffix_congr x x' y hc hc' htail k
  have hd' : M.config (input2 x' y) (t' + k) = some d := by
    have hd0 : M.config (input2 x y) (t + k) = some d := by
      simpa [hk] using hd
    rw [← hcfg]
    exact hd0
  have hcomp := M.acceptedOutput_computes (input2 x y) hacc
  have hcomp' := M.acceptedOutput_computes (input2 x' y) hacc'
  have hiD : i < d.out.length := by
    have hle : i + 1 ≤ d.out.length := (le_max_left _ _).trans hbound
    omega
  have hval := M.computes_output_get (input2 x y)
    (acceptedOutput M (input2 x y) hacc) hcomp hd hiD
  have hval' := M.computes_output_get (input2 x' y)
    (acceptedOutput M (input2 x' y) hacc') hcomp' hd' hiD
  exact hval.trans hval'.symm

open Classical in
/-- Splicing a new finite primary prefix onto an old accepted tail
preserves acceptance when the two runs meet at the same configuration. -/
theorem Transducer.accepts_of_primary_splice {b : ℕ} (M : Transducer b 2)
    (x x' x'' y : ℕ → Fin b) {t t' : ℕ} {c : Config M}
    (hacc : M.Accepts (input2 x y)) (hacc' : M.Accepts (input2 x' y))
    (hc : M.config (input2 x y) t = some c)
    (hc' : M.config (input2 x' y) t' = some c)
    (hpref : ∀ i, i < c.pos 0 → x' i = x'' i)
    (htail : ∀ i, c.pos 0 ≤ i → x i = x'' i) :
    M.Accepts (input2 x'' y) := by
  have hc'' : M.config (input2 x'' y) t' = some c := by
    have hsame := M.config_primary_prefix_congr x' x'' y hacc' le_rfl hc' hpref
    rw [hsame, hc']
  refine ⟨?_, ?_, ?_⟩
  · intro s
    by_cases hs : s ≤ t'
    · have hsame := M.config_primary_prefix_congr x' x'' y hacc' hs hc' hpref
      rw [hsame]
      exact hacc'.1 s
    · have hs' : t' ≤ s := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs'
      have hsame := M.config_primary_suffix_congr x x'' y hc hc'' htail k
      rw [hk, ← hsame]
      exact hacc.1 (t + k)
  · intro j N
    obtain ⟨T, d, hd, hbound⟩ := hacc.2.1 j (N + c.pos j + 1)
    have htime : t ≤ T := by
      by_contra hnot
      have hle : T ≤ t := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
      have hfinal : M.config (input2 x y) (T + k) = some c := by
        simpa [hk] using hc
      have hpos := M.config_pos_mono (input2 x y) hd hfinal j
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le htime
    have hsame := M.config_primary_suffix_congr x x'' y hc hc'' htail k
    have hd' : M.config (input2 x'' y) (t' + k) = some d := by
      have hd0 : M.config (input2 x y) (t + k) = some d := by
        simpa [hk] using hd
      rw [← hsame]
      exact hd0
    exact ⟨t' + k, d, hd', by omega⟩
  · intro N
    obtain ⟨T, d, hd, hbound⟩ := hacc.2.2 (N + c.out.length + 1)
    have htime : t ≤ T := by
      by_contra hnot
      have hle : T ≤ t := by omega
      have hp := M.config_out_prefix (input2 x y) hle hd hc
      have hlen : d.out.length ≤ c.out.length := hp.length_le
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le htime
    have hsame := M.config_primary_suffix_congr x x'' y hc hc'' htail k
    have hd' : M.config (input2 x'' y) (t' + k) = some d := by
      have hd0 : M.config (input2 x y) (t + k) = some d := by
        simpa [hk] using hd
      rw [← hsame]
      exact hd0
    exact ⟨t' + k, d, hd', by omega⟩

open Classical in
/-- A chosen accepting extension of a primary prefix, together with
the configuration witnessing its short output. -/
structure AcceptedPrefixData {b : ℕ} (C : Transducer b 2)
    (y : ℕ → Fin b) (n N : ℕ) (u : Fin n → Fin b) where
  /-- Infinite stream extending the supplied primary prefix. -/
  stream : ℕ → Fin b
  prefix_eq : ∀ i : Fin n, stream i = u i
  accepts : C.Accepts (input2 stream y)
  /-- Time at which the accepting prefix has been read. -/
  time : ℕ
  /-- Transducer configuration reached at that time. -/
  config : Config C
  run : C.config (input2 stream y) time = some config
  primary : config.pos 0 = n
  short : config.out.length < N

open Classical in
/-- Choose one accepted extension and one short-output configuration
for each member of the accepted-prefix set. -/
noncomputable def chooseAcceptedPrefixData {b : ℕ} (C : Transducer b 2)
    (y : ℕ → Fin b) (n N : ℕ) (u : Fin n → Fin b)
    (hu : u ∈ acceptedPrefixes C y n N) : AcceptedPrefixData C y n N u := by
  classical
  apply Classical.choice
  change ∃ x, (∀ i, x i = u i) ∧ C.Accepts (input2 x y) ∧
    ∃ t c, C.config (input2 x y) t = some c ∧ c.pos 0 = n ∧ c.out.length < N at hu
  rcases hu with ⟨x, hp, hacc, t, c, hc, hpos, hout⟩
  exact ⟨⟨x, hp, hacc, t, c, hc, hpos, hout⟩⟩

open Classical in
/-- The state, bounded oracle cursor, and short output associated
with a chosen accepted extension. -/
noncomputable def acceptedPrefixRecord {b : ℕ} (C : Transducer b 2)
    (y : ℕ → Fin b) (K M n N : ℕ) (hn : M ≤ n)
    (hrate : ∀ (x : ℕ → Fin b) (t : ℕ) (c : Config C),
      C.Accepts (input2 x y) → C.config (input2 x y) t = some c →
        M ≤ c.pos 0 → c.pos 1 ≤ K * c.pos 0)
    (u : Fin n → Fin b) (hu : u ∈ acceptedPrefixes C y n N) :
    Fin C.size × (Fin (K * n + 1) × ShortOutput b N) := by
  let w := chooseAcceptedPrefixData C y n N u hu
  have hpos : w.config.pos 1 ≤ K * n := by
    have hr := hrate w.stream w.time w.config w.accepts w.run
      (by simpa [w.primary] using hn)
    simpa [w.primary] using hr
  exact (w.config.state, (⟨w.config.pos 1, by omega⟩, ⟨w.config.out, w.short⟩))

open Classical in
/-- Equal finite records determine the same accepted primary prefix.
The proof splices one recorded prefix onto the other accepting tail and
uses the compressor property to identify the resulting streams. -/
theorem acceptedPrefixRecord_injective {b : ℕ} (C : Transducer b 2)
    (hC : Compressor C) (y : ℕ → Fin b) (K M n N : ℕ)
    (hrate : ∀ (x : ℕ → Fin b) (t : ℕ) (c : Config C),
      C.Accepts (input2 x y) → C.config (input2 x y) t = some c →
        M ≤ c.pos 0 → c.pos 1 ≤ K * c.pos 0)
    (hn : M ≤ n) :
    Function.Injective (fun u : {u // u ∈ acceptedPrefixes C y n N} =>
      acceptedPrefixRecord C y K M n N hn hrate u.val u.property) := by
  intro u v hrec
  let w := chooseAcceptedPrefixData C y n N u.val u.property
  let w' := chooseAcceptedPrefixData C y n N v.val v.property
  have hstate : w.config.state = w'.config.state := congrArg Prod.fst hrec
  have hpos₁ : w.config.pos 1 = w'.config.pos 1 :=
    congrArg (fun r => r.2.1.val) hrec
  have hout : w.config.out = w'.config.out :=
    congrArg (fun r => r.2.2.val) hrec
  have hpos₀ : w.config.pos 0 = w'.config.pos 0 :=
    w.primary.trans w'.primary.symm
  have hpos : w.config.pos = w'.config.pos := by
    funext j
    fin_cases j
    · exact hpos₀
    · exact hpos₁
  have hcfg : w.config = w'.config := by
    calc w.config = ⟨w.config.state, w.config.pos, w.config.out⟩ := rfl
      _ = ⟨w'.config.state, w'.config.pos, w'.config.out⟩ := by rw [hstate, hpos, hout]
      _ = w'.config := rfl
  let x'' := splicePrefix v.val w.stream
  have hpref : ∀ i, i < w.config.pos 0 → w'.stream i = x'' i := by
    intro i hi
    have hi' : i < n := by simpa [w.primary] using hi
    calc
      w'.stream i = v.val ⟨i, hi'⟩ := by
        simpa using w'.prefix_eq (⟨i, hi'⟩ : Fin n)
      _ = x'' i := by simp [x'', hi']
  have htail : ∀ i, w.config.pos 0 ≤ i → w.stream i = x'' i := by
    intro i hi
    have hi' : n ≤ i := by simpa [w.primary] using hi
    simp [x'', splicePrefix, Nat.not_lt.mpr hi']
  have hc' : C.config (input2 w'.stream y) w'.time = some w.config := by
    simpa [hcfg] using w'.run
  have hc'' : C.config (input2 x'' y) w'.time = some w.config := by
    have hsame := C.config_primary_prefix_congr w'.stream x'' y
      w'.accepts le_rfl hc' hpref
    rw [hsame, hc']
  have hacc'' := C.accepts_of_primary_splice w.stream w'.stream x'' y
    w.accepts w'.accepts w.run hc' hpref htail
  have houtEq := C.acceptedOutput_eq_of_common_suffix w.stream x'' y
    w.accepts hacc'' w.run hc'' htail
  let z := acceptedOutput C (input2 w.stream y) w.accepts
  have hcomp : C.Computes (input2 w.stream y) z :=
    C.acceptedOutput_computes (input2 w.stream y) w.accepts
  have hcomp'' : C.Computes (input2 x'' y)
      (acceptedOutput C (input2 x'' y) hacc'') :=
    C.acceptedOutput_computes (input2 x'' y) hacc''
  have hcomp' : C.Computes (input2 x'' y) z := by
    change C.Computes (input2 x'' y)
      (acceptedOutput C (input2 w.stream y) w.accepts)
    rw [houtEq]
    exact hcomp''
  have hstream : w.stream = x'' := hC w.stream x'' y z hcomp hcomp'
  apply Subtype.ext
  funext i
  calc
    u.val i = w.stream i := (w.prefix_eq i).symm
    _ = x'' i := congrFun hstream i
    _ = v.val i := by simp [x'', i.isLt]

open Classical in
/-- The accepted primary prefixes inject into the finite record set.
The resulting cardinality estimate is the finite-record bound in
Theorem 5.4 of Becher, Carton and Heiber. -/
theorem acceptedPrefixes_ncard_le {b : ℕ} (hb : 2 ≤ b) (C : Transducer b 2)
    (hC : Compressor C) (y : ℕ → Fin b) (K M : ℕ)
    (hrate : ∀ (x : ℕ → Fin b) (t : ℕ) (c : Config C),
      C.Accepts (input2 x y) → C.config (input2 x y) t = some c →
        M ≤ c.pos 0 → c.pos 1 ≤ K * c.pos 0)
    (n N : ℕ) (hn : M ≤ n) :
    (acceptedPrefixes C y n N).ncard ≤ C.size * (K * n + 1) * b ^ N := by
  classical
  let A : Finset (Fin n → Fin b) :=
    Finset.univ.filter (fun u => u ∈ acceptedPrefixes C y n N)
  let f : {u // u ∈ A} → {u // u ∈ acceptedPrefixes C y n N} :=
    fun u => ⟨u.val, (Finset.mem_filter.mp u.property).2⟩
  let components : {u // u ∈ A} →
      Fin C.size × (Fin (K * n + 1) × ShortOutput b N) :=
    fun u => acceptedPrefixRecord C y K M n N hn hrate (f u).val (f u).property
  have hrecinj := acceptedPrefixRecord_injective C hC y K M n N hrate hn
  have hcomp : Function.Injective components := by
    intro u v huv
    apply Subtype.ext
    have hrecord :
        acceptedPrefixRecord C y K M n N hn hrate (f u).val (f u).property =
          acceptedPrefixRecord C y K M n N hn hrate (f v).val (f v).property := by
      simpa [components] using huv
    have hval := congrArg Subtype.val (hrecinj hrecord)
    exact hval
  have hcard := finitePrefix_card_le_of_components hb A components hcomp
  let hfin : (acceptedPrefixes C y n N).Finite := Set.toFinite _
  have hto : hfin.toFinset = A := by
    ext u
    simp [A]
  calc
    (acceptedPrefixes C y n N).ncard = hfin.toFinset.card :=
      Set.ncard_eq_toFinset_card _ hfin
    _ = A.card := by rw [hto]
    _ ≤ C.size * (K * n + 1) * b ^ N := hcard

end Agafonov.Becher
