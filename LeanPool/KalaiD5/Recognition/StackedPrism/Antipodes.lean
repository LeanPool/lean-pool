/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SpanningCircuits
public import LeanPool.KalaiD5.LocalGeometry.StrictPairCount
public import LeanPool.KalaiD5.Recognition.StackedPrism.AntipodesSetup

/-!
# Strict pairs after stacking on a prism

* `PolytopeSet.le_natCard_isStrictlyAntipodal_of_stackedPrism_core`: a realization `F` of `F_h`
  with core point `0` has at least `2 (14 - h)` ordered strictly antipodal pairs.
* `le_natCard_isStrictlyAntipodal_of_stackedPrism`: the same for every realization, by
  `exists_core_of_stackedPrism` and `natCard_isStrictlyAntipodal_image`.

Labels as in `AntipodesSetup.lean` (from `IsStacking.exists_stackedPrism_labels`, at `p = 3 - h`,
`m = p + 1 = 4 - h`): vertices `none = w`, `some (inl s) = g_{s+1}`, `some (inr s) = b_{s+1}`;
facets `none = T`, `some (false, t) = R_{t+1}`, `some (true, t) = S_{t+1}`; incidence
`stackedPrismInc p`. So `Z_w = {T, R_1, …, R_4}`, `Z_{b_s} = {R_s, S_1, …, S_4}` and
`Z_{g_s} = {R_s, S_s}`, with `T` if `s ≤ m`. A label is *active* (`IsActive`) if it vanishes on
some facet of the dependency body `K`; `L` is the set of active labels.

**Step 5, the count.** `pairsOn p J` is the set of ordered pairs of distinct vertex labels whose
missing sets meet exactly in `J`; these sets are disjoint for distinct `J`. The candidate zero sets
are indexed by `Grp` (`grpSet`): `∅`, the singletons `{k}`, the sets `{T, R_s}` and `{R_s, S_s}`.
`grpCount` gives the size of each `pairsOn p (grpSet g)` in closed form, `2 ω_G` for `{G}` with the
singleton weights (checked by `decide` on the table, `card_pairsOn_grpSet`). If every set of a
family `G` is a realized exact zero set, the pairs of all groups are strictly antipodal through
`ev` (`card_le_natCard_isStrictlyAntipodal_of_labels`), so `∑ g ∈ G, grpCount p g` is a lower bound
(`sum_grpCount_le`). The realized sets: `∅` (`exists_pos_mem_depBody`), `{k}` for active `k`
(`exists_zeroSet_eq_singleton_of_active_stackedPrismInc`), `{T, R_s}` in case (C)
(`exists_zeroSet_eq_TR`) and `{R_s, S_s}` in case (D) (`exists_zeroSet_eq_RS`).

**Step 4, the cases** (`le_natCard_of_labels`). By `exists_missing_subset_active_stackedPrismInc`,
`L` is a union of missing sets. (A) Some `Z_{b_s} ⊆ L`: enough if `m ≤ 3` or another label is
active, and otherwise (D). (B) `Z_w ⊆ L`: enough with one `S_t`, `t > m`, or two labels `S_s`,
`S_t`; otherwise (C), `L = Z_w` or `L = Z_w ∪ {S_s}`, `s ≤ m`. (B') Neither: `L` is a union of sets
`Z_{g_a}`, and since the active normals span `K₀*`, `L` is not covered by two of them
(`not_forall_isActive_imp`); so three are active, and `T` with them. In each case the arithmetic
`2 (11 + p) ≤ ∑ grpCount` is checked by `decide` (`num_b`, …, `num_g`).

The linear algebra concerns positive circuits: `mem_of_isPosCircuit` (the relation
`γ_j ∈ span (γ_l : l ∈ S ∖ {j})` of a positive circuit `S`, giving `γ_{S_s} ∈ span (γ_T, γ_{R_s})`
and its variants) and `notMem_span_of_insert_ssubset` (independence of a proper subfamily of a
minimal positive circuit).
-/

@[expose] public section

open Module Set

namespace KalaiD5

/-! ### Positive circuits -/

section Circuits

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] {γ : ι → V}

/-- In the form used for the relations
`γ_{S_s} ∈ span (γ_T, γ_{R_s})`: if `S` is a positive circuit and `j ∈ S`, then `γ j` lies in every
submodule containing the `γ l`, `l ∈ S ∖ {j}`, since `μ_j γ_j = -∑_{l ≠ j} μ_l γ_l`, `μ_j ≠ 0`. -/
private theorem mem_of_isPosCircuit {S : Set ι} (hS : IsPosCircuit γ S) {j : ι} (hj : j ∈ S)
    {U : Submodule ℝ V} (hU : ∀ l ∈ S, l ≠ j → γ l ∈ U) : γ j ∈ U := by
  classical
  obtain ⟨μ, -, hμS, -, hμ⟩ := hS
  have hμj : μ j ≠ 0 := by
    rw [← hμS] at hj
    exact hj
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hμ
  have h : μ j • γ j ∈ U := by
    rw [eq_neg_of_add_eq_zero_left hμ]
    refine U.neg_mem (U.sum_mem fun l hl ↦ ?_)
    by_cases hl0 : μ l = 0
    · rw [hl0, zero_smul]
      exact U.zero_mem
    · refine U.smul_mem _ (hU l ?_ (Finset.ne_of_mem_erase hl))
      rw [← hμS]
      exact hl0
  have := U.smul_mem (μ j)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hμj, one_smul] at this

/-- If `Z` is a minimal positive circuit, `j ∉ J` and
`insert j J ⊊ Z`, then `γ j` is not in the span of the `γ l`, `l ∈ J`. -/
private theorem notMem_span_of_insert_ssubset {Z J : Set ι} (hZ : Minimal (IsPosCircuit γ) Z)
    {j : ι} (hj : j ∉ J) (hJZ : insert j J ⊂ Z) : γ j ∉ Submodule.span ℝ (γ '' J) :=
  ((linearIndepOn_insert hj).1 (linearIndepOn_of_minimal_isPosCircuit hZ hJZ)).2

end Circuits

/-! ### Step 5: ordered pairs grouped by the intersection of their missing sets -/

/-- The ordered pairs of distinct vertex labels whose missing sets
`{k | ¬ stackedPrismInc p u k}` meet exactly in `J`. -/
private def pairsOn (p : ℕ) (J : Finset (Option (Bool × Fin 4))) :
    Finset (Option (Fin 4 ⊕ Fin (p + 1)) × Option (Fin 4 ⊕ Fin (p + 1))) :=
  Finset.univ.filter fun q ↦ q.1 ≠ q.2 ∧
    ∀ k, (¬ stackedPrismInc p q.1 k ∧ ¬ stackedPrismInc p q.2 k ↔ k ∈ J)

/-- Indices of the candidate exact zero sets of the count: `none` is `∅`, `some (inl k)` is `{k}`,
`some (inr (inl s))` is `{T, R_{s+1}}` and `some (inr (inr s))` is `{R_{s+1}, S_{s+1}}`. -/
private abbrev Grp := Option (Option (Bool × Fin 4) ⊕ Fin 4 ⊕ Fin 4)

/-- The candidate exact zero set with index `g`. -/
private def grpSet : Grp → Finset (Option (Bool × Fin 4))
  | none => ∅
  | some (.inl k) => {k}
  | some (.inr (.inl s)) => {none, some (false, s)}
  | some (.inr (.inr s)) => {some (false, s), some (true, s)}

/-- Distinct indices give distinct candidate sets, so the groups `pairsOn p (grpSet g)` are
disjoint. -/
private theorem grpSet_injective : Function.Injective grpSet := by decide

/-- The number of ordered pairs whose missing sets meet in `grpSet g`, with `m = p + 1`:
`2 (6 - C(m, 2))` for `∅` (the pairs `g_s, g_t` with `s > m` or `t > m`), `2 ω_G` for `{G}`, where
`ω_T = C(m, 2)`, `ω_{R_t} = 1` and `ω_{S_t} = m - [t ≤ m]`, and `2` for `{T, R_s}` (the pair
`w, g_s`) and `{R_s, S_s}` (the pair `g_s, b_s`) if `s ≤ m`. -/
private def grpCount (p : ℕ) : Grp → ℕ
  | none => 2 * (6 - (p + 1).choose 2)
  | some (.inl none) => 2 * (p + 1).choose 2
  | some (.inl (some (false, _))) => 2
  | some (.inl (some (true, t))) => if (t : ℕ) ≤ p then 2 * p else 2 * (p + 1)
  | some (.inr (.inl s)) => if (s : ℕ) ≤ p then 2 else 0
  | some (.inr (.inr s)) => if (s : ℕ) ≤ p then 2 else 0

/-- `grpCount` counts `pairsOn`, checked on the table. -/
private theorem card_pairsOn_grpSet {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) :
    ∀ g, (pairsOn p (grpSet g)).card = grpCount p g := by
  interval_cases p <;> decide

/-- The candidate zero sets of one case of Step 4: `∅`, the singletons `{k}` with `P k`, the sets
`{T, R_{s+1}}` with `X s` and the sets `{R_{s+1}, S_{s+1}}` with `Y s`. -/
private def grps (P : Option (Bool × Fin 4) → Prop) [DecidablePred P] (X Y : Fin 4 → Prop)
    [DecidablePred X] [DecidablePred Y] : Finset Grp :=
  insert none (((Finset.univ.filter P).image fun k ↦ some (.inl k)) ∪
    ((Finset.univ.filter X).image fun s ↦ some (.inr (.inl s))) ∪
    ((Finset.univ.filter Y).image fun s ↦ some (.inr (.inr s))))

/-! ### Step 4: the arithmetic of the cases -/

/-- Case (A), `m ≤ 3`: `Z_{b_s}` is active. -/
private theorem num_b {p : ℕ} (hp : 1 ≤ p) (hp2 : p ≤ 2) : ∀ s : Fin (p + 1),
    2 * (11 + p) ≤ ∑ g ∈ grps (fun k ↦ ¬ stackedPrismInc p (some (.inr s)) k) (fun _ ↦ False)
      (fun _ ↦ False), grpCount p g := by
  interval_cases p <;> decide

/-- Case (A), `m = 4`: `Z_{b_s}` and one further label `k` are active. -/
private theorem num_b_add {p : ℕ} (hp : p = 3) : ∀ (s : Fin (p + 1)) k,
    stackedPrismInc p (some (.inr s)) k →
    2 * (11 + p) ≤ ∑ g ∈ grps (fun j ↦ ¬ stackedPrismInc p (some (.inr s)) j ∨ j = k)
      (fun _ ↦ False) (fun _ ↦ False), grpCount p g := by
  subst hp
  decide

/-- Case (D): `Z_{b_s}` is active and `{R_s, S_s}` is realized. -/
private theorem num_b_RS {p : ℕ} (hp : p = 3) : ∀ s : Fin (p + 1),
    2 * (11 + p) ≤ ∑ g ∈ grps (fun k ↦ ¬ stackedPrismInc p (some (.inr s)) k) (fun _ ↦ False)
      (fun x ↦ (x : ℕ) = s), grpCount p g := by
  subst hp
  decide

/-- Case (B): `Z_w` and one label `S_t`, `t > m`, are active. -/
private theorem num_w_S {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) : ∀ t : Fin 4, p < (t : ℕ) →
    2 * (11 + p) ≤ ∑ g ∈ grps (fun k ↦ ¬ stackedPrismInc p none k ∨ k = some (true, t))
      (fun _ ↦ False) (fun _ ↦ False), grpCount p g := by
  interval_cases p <;> decide

/-- Case (B): `Z_w` and two labels `S_s`, `S_t` are active. -/
private theorem num_w_SS {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) : ∀ s t : Fin 4, s ≠ t →
    2 * (11 + p) ≤ ∑ g ∈ grps (fun k ↦ ¬ stackedPrismInc p none k ∨ k = some (true, s) ∨
      k = some (true, t)) (fun _ ↦ False) (fun _ ↦ False), grpCount p g := by
  interval_cases p <;> decide

/-- Case (C), `L = Z_w ∪ {S_s}`: `{T, R_s}` is realized. -/
private theorem num_w_S_TR {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) : ∀ s : Fin 4, (s : ℕ) ≤ p →
    2 * (11 + p) ≤ ∑ g ∈ grps (fun k ↦ ¬ stackedPrismInc p none k ∨ k = some (true, s))
      (fun x ↦ x = s) (fun _ ↦ False), grpCount p g := by
  interval_cases p <;> decide

/-- Case (C), `L = Z_w`: every `{T, R_s}`, `s ≤ m`, is realized. -/
private theorem num_w_TR {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) :
    2 * (11 + p) ≤ ∑ g ∈ grps (fun k ↦ ¬ stackedPrismInc p none k) (fun x ↦ (x : ℕ) ≤ p)
      (fun _ ↦ False), grpCount p g := by
  interval_cases p <;> decide

/-- Case (B'): `T` and three missing sets `Z_{g_a}`, `Z_{g_b}`, `Z_{g_c}` are active. -/
private theorem num_g {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) : ∀ a b c : Fin 4, a ≠ b → a ≠ c →
    b ≠ c → 2 * (11 + p) ≤ ∑ g ∈ grps (fun k ↦ k = none ∨ ¬ stackedPrismInc p (some (.inl a)) k ∨
      ¬ stackedPrismInc p (some (.inl b)) k ∨ ¬ stackedPrismInc p (some (.inl c)) k)
      (fun _ ↦ False) (fun _ ↦ False), grpCount p g := by
  interval_cases p <;> decide

/-! ### Finite facts about the table -/

/-- The missing set of `w` has five labels. -/
private theorem card_missing_none {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) :
    (Finset.univ.filter fun j ↦ ¬ stackedPrismInc p none j).card = 5 := by
  interval_cases p <;> decide

/-- The missing set of each `b_s` has five labels. -/
private theorem card_missing_inr {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) : ∀ s : Fin (p + 1),
    (Finset.univ.filter fun j ↦ ¬ stackedPrismInc p (some (.inr s)) j).card = 5 := by
  interval_cases p <;> decide

/-- The missing set of `g_s` is `{R_s, S_s}`, with `T` if `s ≤ m`. -/
private theorem not_stackedPrismInc_inl_iff {p : ℕ} (s : Fin 4) (k : Option (Bool × Fin 4)) :
    ¬ stackedPrismInc p (some (.inl s)) k ↔
      k = none ∧ (s : ℕ) ≤ p ∨ k = some (false, s) ∨ k = some (true, s) := by
  rcases k with _ | ⟨_ | _, t⟩ <;> simp [stackedPrismInc, eq_comm]

/-- Some index of `Fin 4` differs from two given ones. -/
private theorem exists_ne_ne : ∀ s t : Fin 4, ∃ x, x ≠ s ∧ x ≠ t := by decide

/-- Some index of `Fin 4` differs from three given ones. -/
private theorem exists_ne_ne_ne : ∀ s t u : Fin 4, ∃ x, x ≠ s ∧ x ≠ t ∧ x ≠ u := by decide

/-- Of three distinct indices in `Fin 4`, one is at most `1`. -/
private theorem le_one_of_ne : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    (a : ℕ) ≤ 1 ∨ (b : ℕ) ≤ 1 ∨ (c : ℕ) ≤ 1 := by decide

/-! ### The geometry -/

/-- A label `k` is *active* for `K` (the dependency body) if it vanishes on some facet of `K`. -/
private def IsActive {ι : Type*} (K : Set (ι → ℝ)) (k : ι) : Prop :=
  ∃ L : Face K, L.rank = finrank ℝ (vectorSpan ℝ K) ∧ ∀ y ∈ (L : Set (ι → ℝ)), y k = 0

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W} {p : ℕ}
  (ev : Option (Fin 4 ⊕ Fin (p + 1)) ≃ extremePoints ℝ F)
  (e : Option (Bool × Fin 4) ≃ {G : Face F // G.rank = finrank ℝ W})

/-- The facet normals `ν i = facetNormal F (e i)`. -/
local notation "ν" => fun i ↦ facetNormal F ((e i : Face F) : Set W)

omit [FiniteDimensional ℝ W] in
/-- The missing set of the vertex `ev u` is the missing set of `u` in the table. -/
private theorem setOf_notMem_eq
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k) (u) :
    {j | (ev u : W) ∉ ((e j : Face F) : Set W)} = {j | ¬ stackedPrismInc p u j} :=
  Set.ext fun j ↦ (hinc u j).not

/-- Step 5: if every set `grpSet g`, `g ∈ G`, is a realized exact zero set, the ordered pairs
counted by `grpCount` are strictly antipodal pairs, through `ev`
(`card_le_natCard_isStrictlyAntipodal_of_labels`). Pairs in different groups are different, as
their missing sets meet in different sets. -/
private theorem sum_grpCount_le (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (hp : 1 ≤ p) (hp3 : p ≤ 3) (G : Finset Grp)
    (hG : ∀ g ∈ G, ∃ z ∈ depBody ν, {i | z i = 0} = (grpSet g : Set (Option (Bool × Fin 4)))) :
    ∑ g ∈ G, grpCount p g ≤ Nat.card {q : W × W // IsStrictlyAntipodal F q.1 q.2} := by
  classical
  rw [← Finset.sum_congr rfl fun g _ ↦ card_pairsOn_grpSet hp hp3 g, ← Finset.card_biUnion]
  · refine card_le_natCard_isStrictlyAntipodal_of_labels hF h0 ev e _ fun q hq ↦ ?_
    obtain ⟨g, hg, hq⟩ := Finset.mem_biUnion.1 hq
    simp only [pairsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨z, hz, hz0⟩ := hG g hg
    refine ⟨hq.1, z, hz, ?_⟩
    rw [hz0, setOf_notMem_eq ev e hinc, setOf_notMem_eq ev e hinc]
    ext k
    exact (hq.2 k).symm
  · intro g _ g' _ hne
    refine Finset.disjoint_left.2 fun q hq hq' ↦ hne (grpSet_injective (Finset.ext fun k ↦ ?_))
    simp only [pairsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
    exact (hq.2 k).symm.trans (hq'.2 k)

/-- Step 5 for the candidate sets `grps P X Y` of one case: `∅` is realized
(`exists_pos_mem_depBody`), every active label `k` gives the realized set `{k}`
(`exists_zeroSet_eq_singleton_of_active_stackedPrismInc`), and the sets `{T, R_s}`, `{R_s, S_s}`
are realized where `X s`, `Y s` (`hX`, `hY`). -/
private theorem sum_grpCount_grps_le (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (hd : finrank ℝ W = 4) (hp : 1 ≤ p) (hp3 : p ≤ 3) (P : Option (Bool × Fin 4) → Prop)
    [DecidablePred P] (X Y : Fin 4 → Prop) [DecidablePred X] [DecidablePred Y]
    (hP : ∀ k, P k → IsActive (depBody ν) k)
    (hX : ∀ s, X s → ∃ z ∈ depBody ν,
      {i | z i = 0} = ((({none, some (false, s)} : Finset _)) : Set (Option (Bool × Fin 4))))
    (hY : ∀ s, Y s → ∃ z ∈ depBody ν,
      {i | z i = 0} = ((({some (false, s), some (true, s)} : Finset _)) :
        Set (Option (Bool × Fin 4)))) :
    ∑ g ∈ grps P X Y, grpCount p g ≤ Nat.card {q : W × W // IsStrictlyAntipodal F q.1 q.2} := by
  refine sum_grpCount_le ev e hF h0 hinc hp hp3 _ fun g hg ↦ ?_
  simp only [grps, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hg
  rcases hg with rfl | ((⟨k, hk, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
  · obtain ⟨z, hz, hpos⟩ := exists_pos_mem_depBody e hF h0
    refine ⟨z, hz, ?_⟩
    simp only [grpSet, Finset.coe_empty]
    exact Set.eq_empty_of_forall_notMem fun i hi ↦ (hpos i).ne' hi
  · obtain ⟨z, hz, hz0⟩ :=
      exists_zeroSet_eq_singleton_of_active_stackedPrismInc hF h0 ev e hinc hd hp hp3 k (hP k hk)
    exact ⟨z, hz, by rw [hz0]; simp [grpSet]⟩
  · exact hX s hs
  · exact hY s hs

/-- The positivity of a spanning circuit, read on the table: if `Z_x ⊆ J ∪ {i}` with
`i ∉ J`, every point of the affine hull of `K` vanishing on `J` is positive at `i`. -/
private theorem pos_of_table (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (x : Option (Fin 4 ⊕ Fin (p + 1))) {J : Set (Option (Bool × Fin 4))}
    {i : Option (Bool × Fin 4)} (hi : i ∉ J) (hJ : {j | ¬ stackedPrismInc p x j} ⊆ insert i J)
    {z : Option (Bool × Fin 4) → ℝ} (hz : depMap ν z = (0, 1)) (hzJ : ∀ j ∈ J, z j = 0) :
    0 < z i :=
  pos_of_missing_subset e hF h0 (extremePoints_subset (ev x).property) hi
    (by rw [setOf_notMem_eq ev e hinc]; exact hJ) hz hzJ

/-- Read on the table: let `u` be a vertex label with
`|Z_u| = 5 = dim K₀ + 1`, and `J ⊊ Z_u`. If, for every `k ∈ Z_u ∖ J`, every point of the affine
hull of `K` vanishing on `Z_u ∖ {k}` is nonnegative on the active labels (`hK`), and every label
`i ∉ Z_u` satisfies one of the two criteria (`hcrit`), then `J` is a realized exact zero set. -/
private theorem exists_zeroSet_eq_of_criteria (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (hd : finrank ℝ W = 4) (u : Option (Fin 4 ⊕ Fin (p + 1)))
    (hu : (Finset.univ.filter fun j ↦ ¬ stackedPrismInc p u j).card = 5)
    (J : Finset (Option (Bool × Fin 4))) (hJ : (J : Set _) ⊂ {j | ¬ stackedPrismInc p u j})
    (hK : ∀ k, ¬ stackedPrismInc p u k → k ∉ J → ∀ z, depMap ν z = (0, 1) →
      (∀ j, ¬ stackedPrismInc p u j → j ≠ k → z j = 0) → ∀ i, IsActive (depBody ν) i → 0 ≤ z i)
    (hcrit : ∀ i, stackedPrismInc p u i →
      depCoord ν i ∉ Submodule.span ℝ (depCoord ν '' (J : Set _)) ∨
        ∃ u', {j | ¬ stackedPrismInc p u' j} ⊆ insert i (J : Set _)) :
    ∃ z ∈ depBody ν, {i | z i = 0} = (J : Set (Option (Bool × Fin 4))) := by
  have hZ := setOf_notMem_eq ev e hinc
  have hcard : ({j | (ev u : W) ∉ ((e j : Face F) : Set W)} : Set _).ncard + finrank ℝ W =
      Fintype.card (Option (Bool × Fin 4)) := by
    rw [hZ, hd, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, hu]
    rfl
  obtain ⟨z, hz, hzZ, hzi⟩ := exists_mem_depBody_zeroSet e hF h0 (ev u).property hcard (hZ u ▸ hJ)
    fun k hkJ hk z hz hz0 ↦ mem_depBody_of_active_nonneg e hF h0 hz
      (hK k ((hinc u k).not.1 hk) hkJ z hz fun j hj hjk ↦ hz0 j ((hinc u j).not.2 hj) hjk)
  refine ⟨z, hz, Set.ext fun i ↦ ?_⟩
  by_cases hi : stackedPrismInc p u i
  · have hiJ : i ∉ J := fun h ↦ hJ.subset h hi
    refine iff_of_false (hzi i ((hinc u i).2 hi) ?_) hiJ
    rcases hcrit i hi with h | ⟨u', hu'⟩
    · exact Or.inl h
    · exact Or.inr ⟨ev u', extremePoints_subset (ev u').property, by rw [hZ]; exact hu'⟩
  · exact hzZ i ((hinc u i).not.2 hi)

/-- Case (C) (spanning circuit at `v = w`, `J = {T, R_s}`): if every active label lies in
`Z_w ∪ {S_s}`, then `{T, R_s}` is a realized exact zero set (used for `s ≤ m`). The points
`λ^{(k)}`,
`k = R_t`, `t ≠ s`, are positive at `k` (circuit `Z_w`) and at `S_s` (circuit `Z_{g_s}`), so lie in
`K` (`mem_depBody_of_active_nonneg`). Their average is positive at `S_s` by the second criterion
(`u = g_s`), and at `S_t`, `t ≠ s`, by the first: `γ_{S_t} ∈ span (γ_T, γ_{R_s})` would put
`γ_{R_t}` there (circuit `Z_{g_t}`), against the independence of `γ_T, γ_{R_s}, γ_{R_t}`
(circuit `Z_w`). -/
private theorem exists_zeroSet_eq_TR (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (hd : finrank ℝ W = 4) (hp : 1 ≤ p) (hp3 : p ≤ 3) (s : Fin 4)
    (hact : ∀ i, IsActive (depBody ν) i → ¬ stackedPrismInc p none i ∨ i = some (true, s)) :
    ∃ z ∈ depBody ν,
      {i | z i = 0} = ((({none, some (false, s)} : Finset _)) : Set (Option (Bool × Fin 4))) := by
  classical
  have hmin := minimal_isPosCircuit_depCoord_iff_stackedPrismInc hF h0 ev e hinc
  refine exists_zeroSet_eq_of_criteria ev e hF h0 hinc hd none (card_missing_none hp hp3) _ ?_
    ?_ ?_
  · obtain ⟨x, hx, -⟩ := exists_ne_ne s s
    rw [Set.ssubset_iff_of_subset]
    · exact ⟨some (false, x), by simp [stackedPrismInc], by simp [hx]⟩
    · intro j hj
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hj
      rcases hj with rfl | rfl <;> simp [stackedPrismInc]
  · intro k hk hkJ z hz hz0 i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkJ
    rcases hact i hi with hiw | rfl
    · by_cases hik : i = k
      · subst hik
        refine (pos_of_table ev e hF h0 hinc none (J := {j | ¬ stackedPrismInc p none j ∧ j ≠ i})
          (by simp) (fun j hj ↦ ?_) hz fun j hj ↦ hz0 j hj.1 hj.2).le
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨hj, hji⟩
      · exact (hz0 i hiw hik).ge
    · refine (pos_of_table ev e hF h0 hinc (some (.inl s))
        (J := {j | ¬ stackedPrismInc p none j ∧ j ≠ k}) (by simp [stackedPrismInc])
        (fun j hj ↦ ?_) hz fun j hj ↦ hz0 j hj.1 hj.2).le
      rw [mem_ofPred_eq, not_stackedPrismInc_inl_iff] at hj
      rcases hj with ⟨rfl, -⟩ | rfl | rfl
      · exact Or.inr ⟨by simp [stackedPrismInc], Ne.symm hkJ.1⟩
      · exact Or.inr ⟨by simp [stackedPrismInc], Ne.symm hkJ.2⟩
      · exact Or.inl rfl
  · intro i hi
    rcases i with _ | ⟨_ | _, t⟩
    · simp [stackedPrismInc] at hi
    · simp [stackedPrismInc] at hi
    by_cases hts : t = s
    · subst hts
      refine Or.inr ⟨some (.inl t), fun j hj ↦ ?_⟩
      rw [mem_ofPred_eq, not_stackedPrismInc_inl_iff] at hj
      rcases hj with ⟨rfl, -⟩ | rfl | rfl <;> simp
    refine Or.inl fun hmem ↦ ?_
    have hR : depCoord ν (some (false, t)) ∈
        Submodule.span ℝ (depCoord ν '' ((({none, some (false, s)} : Finset _)) : Set _)) :=
      mem_of_isPosCircuit ((hmin _).2 ⟨some (.inl t), rfl⟩).prop (by simp [stackedPrismInc])
        fun l hl hlt ↦ by
          rw [mem_ofPred_eq, not_stackedPrismInc_inl_iff] at hl
          rcases hl with ⟨rfl, -⟩ | rfl | rfl
          · exact Submodule.subset_span ⟨none, by simp, rfl⟩
          · exact absurd rfl hlt
          · exact hmem
    obtain ⟨x, hxs, hxt⟩ := exists_ne_ne s t
    refine notMem_span_of_insert_ssubset ((hmin _).2 ⟨none, rfl⟩) (by simp [hts]) ?_ hR
    rw [Set.ssubset_iff_of_subset]
    · exact ⟨some (false, x), by simp [stackedPrismInc], by simp [hxs, hxt]⟩
    · intro j hj
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hj
      rcases hj with rfl | rfl | rfl <;> simp [stackedPrismInc]

/-- Case (D) (spanning circuit at `v = b_s`, `J = {R_s, S_s}`, with `x` the index `s` read
in `Fin 4`): if every active label lies in `Z_{b_s}`, then `{R_s, S_s}` is a realized exact zero
set. The average of the points `λ^{(k)}`, `k = S_t`, `t ≠ s`, is positive at `T` by the second
criterion (`u = g_s`), and at `R_t`, `t ≠ s`, by the first: `γ_T ∈ span (γ_{R_s}, γ_{S_s})`
(circuit `Z_{g_s}`), so `γ_{R_t}` there would put `γ_{S_t}` there (circuit `Z_{g_t}`), against the
independence of `γ_{R_s}, γ_{S_s}, γ_{S_t}` (circuit `Z_{b_s}`). -/
private theorem exists_zeroSet_eq_RS (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (hd : finrank ℝ W = 4) (hp : 1 ≤ p) (hp3 : p ≤ 3) (s : Fin (p + 1)) {x : Fin 4}
    (hx : (x : ℕ) = s)
    (hact : ∀ i, IsActive (depBody ν) i → ¬ stackedPrismInc p (some (.inr s)) i) :
    ∃ z ∈ depBody ν, {i | z i = 0} =
      ((({some (false, x), some (true, x)} : Finset _)) : Set (Option (Bool × Fin 4))) := by
  classical
  have hmin := minimal_isPosCircuit_depCoord_iff_stackedPrismInc hF h0 ev e hinc
  have hxp : (x : ℕ) ≤ p := by have := s.isLt; omega
  have hR : ∀ t : Fin 4, ¬ stackedPrismInc p (some (.inr s)) (some (false, t)) ↔ t = x := by
    intro t
    simp only [stackedPrismInc, ne_eq, not_not, Fin.ext_iff, hx]
    exact eq_comm
  refine exists_zeroSet_eq_of_criteria ev e hF h0 hinc hd _ (card_missing_inr hp hp3 s) _ ?_ ?_
    ?_
  · obtain ⟨y, hy, -⟩ := exists_ne_ne x x
    rw [Set.ssubset_iff_of_subset]
    · exact ⟨some (true, y), by simp [stackedPrismInc], by simp [hy]⟩
    · intro j hj
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hj
      rcases hj with rfl | rfl
      · exact (hR x).2 rfl
      · simp [stackedPrismInc]
  · intro k hk hkJ z hz hz0 i hi
    by_cases hik : i = k
    · subst hik
      refine (pos_of_table ev e hF h0 hinc (some (.inr s))
        (J := {j | ¬ stackedPrismInc p (some (.inr s)) j ∧ j ≠ i}) (by simp)
        (fun j hj ↦ ?_) hz fun j hj ↦ hz0 j hj.1 hj.2).le
      by_cases hji : j = i
      · exact Or.inl hji
      · exact Or.inr ⟨hj, hji⟩
    · exact (hz0 i (hact i hi) hik).ge
  · intro i hi
    rcases i with _ | ⟨_ | _, t⟩
    · refine Or.inr ⟨some (.inl x), fun j hj ↦ ?_⟩
      rw [mem_ofPred_eq, not_stackedPrismInc_inl_iff] at hj
      rcases hj with ⟨rfl, -⟩ | rfl | rfl <;> simp
    · have htx : t ≠ x := fun h ↦ (hR t).2 h hi
      refine Or.inl fun hmem ↦ ?_
      set U := Submodule.span ℝ
        (depCoord ν '' ((({some (false, x), some (true, x)} : Finset _)) : Set _)) with hU
      have hT : depCoord ν none ∈ U :=
        mem_of_isPosCircuit ((hmin _).2 ⟨some (.inl x), rfl⟩).prop
          (by simp [stackedPrismInc]; omega) fun l hl hlT ↦ by
            rw [mem_ofPred_eq, not_stackedPrismInc_inl_iff] at hl
            rcases hl with ⟨rfl, -⟩ | rfl | rfl
            · exact absurd rfl hlT
            · exact Submodule.subset_span ⟨_, by simp, rfl⟩
            · exact Submodule.subset_span ⟨_, by simp, rfl⟩
      have hS : depCoord ν (some (true, t)) ∈ U :=
        mem_of_isPosCircuit ((hmin _).2 ⟨some (.inl t), rfl⟩).prop (by simp [stackedPrismInc])
          fun l hl hlS ↦ by
            rw [mem_ofPred_eq, not_stackedPrismInc_inl_iff] at hl
            rcases hl with ⟨rfl, -⟩ | rfl | rfl
            · exact hT
            · exact hmem
            · exact absurd rfl hlS
      obtain ⟨y, hyx, hyt⟩ := exists_ne_ne x t
      refine notMem_span_of_insert_ssubset ((hmin _).2 ⟨some (.inr s), rfl⟩) (by simp [htx]) ?_ hS
      rw [Set.ssubset_iff_of_subset]
      · exact ⟨some (true, y), by simp [stackedPrismInc], by simp [hyx, hyt]⟩
      · intro j hj
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hj
        rcases hj with rfl | rfl | rfl
        · simp [stackedPrismInc]
        · exact (hR x).2 rfl
        · simp [stackedPrismInc]
    · simp [stackedPrismInc] at hi

/-- Case (B'): the active labels do not all lie in `Z_{g_a} ∪ Z_{g_b}`. Otherwise every active
normal lies in `U = span (γ_T, γ_{R_a}, γ_{R_b})`, as `γ_{S_a} ∈ span (γ_T, γ_{R_a})` (circuit
`Z_{g_a}`); the active normals positively span `K₀*` (`exists_nonneg_sum_depCoord_active`), so
`U = K₀*`; but `γ_{R_x}`, `x ≠ a, b`, is not in `U`, by the independence of
`γ_T, γ_{R_a}, γ_{R_b}, γ_{R_x}` (circuit `Z_w`). -/
private theorem not_forall_isActive_imp (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k) (a b : Fin 4) :
    ¬ ∀ k, IsActive (depBody ν) k →
      ¬ stackedPrismInc p (some (.inl a)) k ∨ ¬ stackedPrismInc p (some (.inl b)) k := by
  classical
  intro hall
  have hmin := minimal_isPosCircuit_depCoord_iff_stackedPrismInc hF h0 ev e hinc
  set U := Submodule.span ℝ
    (depCoord ν '' ({none, some (false, a), some (false, b)} : Set (Option (Bool × Fin 4))))
    with hU
  have hg : ∀ y, y = a ∨ y = b → ∀ k, ¬ stackedPrismInc p (some (.inl y)) k →
      depCoord ν k ∈ U := by
    intro y hy k hk
    have hR : depCoord ν (some (false, y)) ∈ U :=
      Submodule.subset_span ⟨_, by rcases hy with rfl | rfl <;> simp, rfl⟩
    have hT : depCoord ν none ∈ U := Submodule.subset_span ⟨none, by simp, rfl⟩
    rw [not_stackedPrismInc_inl_iff] at hk
    rcases hk with ⟨rfl, -⟩ | rfl | rfl
    · exact hT
    · exact hR
    · refine mem_of_isPosCircuit ((hmin _).2 ⟨some (.inl y), rfl⟩).prop
        (by simp [stackedPrismInc]) fun l hl hlS ↦ ?_
      rw [mem_ofPred_eq, not_stackedPrismInc_inl_iff] at hl
      rcases hl with ⟨rfl, -⟩ | rfl | rfl
      · exact hT
      · exact hR
      · exact absurd rfl hlS
  obtain ⟨x, hxa, hxb⟩ := exists_ne_ne a b
  obtain ⟨y, hya, hyb, hyx⟩ := exists_ne_ne_ne a b x
  have hx : depCoord ν (some (false, x)) ∈ U := by
    obtain ⟨c, -, hc, hφ⟩ :=
      exists_nonneg_sum_depCoord_active e hF h0 (depCoord ν (some (false, x)))
    rw [hφ]
    refine U.sum_mem fun i _ ↦ ?_
    by_cases hci : c i = 0
    · rw [hci, zero_smul]
      exact U.zero_mem
    · refine U.smul_mem _ ?_
      rcases hall i (hc i hci) with h | h
      · exact hg a (Or.inl rfl) i h
      · exact hg b (Or.inr rfl) i h
  refine notMem_span_of_insert_ssubset ((hmin _).2 ⟨none, rfl⟩) (by simp [hxa, hxb]) ?_ hx
  rw [Set.ssubset_iff_of_subset]
  · exact ⟨some (false, y), by simp [stackedPrismInc], by simp [hya, hyb, hyx]⟩
  · intro j hj
    simp only [mem_insert_iff, mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp [stackedPrismInc]

/-- For a labelled realization: if `dim W = 4` and the
vertices and facets of `F` are labelled by the table with `1 ≤ p ≤ 3` (`m = p + 1`), then `F` has
at least `2 (11 + p)` ordered strictly antipodal pairs. Case analysis on the active labels `L`,
which form a union of missing sets (`exists_missing_subset_active_stackedPrismInc`): (A) some
`Z_{b_s} ⊆ L`, with (D) if `m = 4` and `L = Z_{b_s}`; (B) `Z_w ⊆ L` with two labels `S_s, S_t`
or one `S_t`, `t > m`; (C) `L = Z_w` or `L = Z_w ∪ {S_s}`, `s ≤ m`; (B') otherwise, where
`not_forall_isActive_imp` gives three missing sets `Z_{g_a}, Z_{g_b}, Z_{g_c} ⊆ L`. -/
private theorem le_natCard_of_labels (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (hd : finrank ℝ W = 4) (hp : 1 ≤ p) (hp3 : p ≤ 3) :
    2 * (11 + p) ≤ Nat.card {q : W × W // IsStrictlyAntipodal F q.1 q.2} := by
  classical
  have hcount := sum_grpCount_grps_le ev e hF h0 hinc hd hp hp3
  have hTR := exists_zeroSet_eq_TR ev e hF h0 hinc hd hp hp3
  -- Case (A): some `Z_{b_s}` is active.
  by_cases hA : ∃ s : Fin (p + 1),
      ∀ j, ¬ stackedPrismInc p (some (.inr s)) j → IsActive (depBody ν) j
  · obtain ⟨s, hs⟩ := hA
    rcases Nat.lt_or_ge p 3 with hp2 | hp3'
    · exact (num_b hp (by omega) s).trans
        (hcount _ _ _ hs (fun _ h ↦ h.elim) fun _ h ↦ h.elim)
    by_cases hk : ∃ k, IsActive (depBody ν) k ∧ stackedPrismInc p (some (.inr s)) k
    · obtain ⟨k, hk, hks⟩ := hk
      exact (num_b_add (by omega) s k hks).trans
        (hcount _ _ _ (fun j hj ↦ hj.elim (hs j) fun h ↦ h ▸ hk) (fun _ h ↦ h.elim)
          fun _ h ↦ h.elim)
    -- Case (D): `m = 4` and `L = Z_{b_s}`.
    push Not at hk
    exact (num_b_RS (by omega) s).trans (hcount _ _ _ hs (fun _ h ↦ h.elim)
      fun x hx ↦ exists_zeroSet_eq_RS ev e hF h0 hinc hd hp hp3 s hx fun i hi h ↦ hk i hi h)
  -- Case (B): `Z_w` is active.
  by_cases hB : ∀ j, ¬ stackedPrismInc p none j → IsActive (depBody ν) j
  · by_cases hB1 : ∃ t : Fin 4, p < (t : ℕ) ∧ IsActive (depBody ν) (some (true, t))
    · obtain ⟨t, ht, hSt⟩ := hB1
      exact (num_w_S hp hp3 t ht).trans
        (hcount _ _ _ (fun j hj ↦ hj.elim (hB j) fun h ↦ h ▸ hSt) (fun _ h ↦ h.elim)
          fun _ h ↦ h.elim)
    by_cases hB2 : ∃ s t : Fin 4, s ≠ t ∧ IsActive (depBody ν) (some (true, s)) ∧
        IsActive (depBody ν) (some (true, t))
    · obtain ⟨s, t, hst, hSs, hSt⟩ := hB2
      exact (num_w_SS hp hp3 s t hst).trans
        (hcount _ _ _ (fun j hj ↦ hj.elim (hB j) fun h ↦ h.elim (· ▸ hSs) (· ▸ hSt))
          (fun _ h ↦ h.elim) fun _ h ↦ h.elim)
    -- Case (C): `L = Z_w ∪ {S_s}` with `s ≤ m`, or `L = Z_w`.
    push Not at hB1 hB2
    by_cases hC : ∃ s, IsActive (depBody ν) (some (true, s))
    · obtain ⟨s, hSs⟩ := hC
      have hsp : (s : ℕ) ≤ p := by
        by_contra h
        exact hB1 s (by omega) hSs
      have hact : ∀ i, IsActive (depBody ν) i →
          ¬ stackedPrismInc p none i ∨ i = some (true, s) := by
        intro i hi
        rcases i with _ | ⟨_ | _, t⟩
        · exact Or.inl id
        · exact Or.inl id
        · by_cases hts : t = s
          · exact Or.inr (hts ▸ rfl)
          · exact absurd hSs (hB2 t s hts hi)
      exact (num_w_S_TR hp hp3 s hsp).trans
        (hcount _ _ _ (fun j hj ↦ hj.elim (hB j) fun h ↦ h ▸ hSs)
          (fun x hx ↦ hx ▸ hTR s hact) fun _ h ↦ h.elim)
    · push Not at hC
      have hact : ∀ i, IsActive (depBody ν) i → ¬ stackedPrismInc p none i := by
        intro i hi
        rcases i with _ | ⟨_ | _, t⟩
        · exact id
        · exact id
        · exact absurd hi (hC t)
      exact (num_w_TR hp hp3).trans
        (hcount _ _ _ hB (fun x _ ↦ hTR x fun i hi ↦ Or.inl (hact i hi)) fun _ h ↦ h.elim)
  -- Case (B'): every active label lies in an active `Z_{g_a}`.
  have hg : ∀ k, IsActive (depBody ν) k → ∃ a : Fin 4, ¬ stackedPrismInc p (some (.inl a)) k ∧
      ∀ j, ¬ stackedPrismInc p (some (.inl a)) j → IsActive (depBody ν) j := by
    intro k hk
    obtain ⟨u, huk, hu⟩ := exists_missing_subset_active_stackedPrismInc hF h0 ev e hinc k hk
    rcases u with _ | a | s
    · exact absurd hu hB
    · exact ⟨a, huk, hu⟩
    · exact absurd ⟨s, hu⟩ hA
  -- Some label is active, so some `Z_{g_a}` is; an active label outside it gives `Z_{g_b}`, and
  -- one outside both gives `Z_{g_c}`.
  have hSp := not_forall_isActive_imp ev e hF h0 hinc
  have h₁ := hSp 0 0
  push Not at h₁
  obtain ⟨k₁, hk₁, -⟩ := h₁
  obtain ⟨a, -, ha⟩ := hg k₁ hk₁
  have h₂ := hSp a a
  push Not at h₂
  obtain ⟨k₂, hk₂, hk₂a, -⟩ := h₂
  obtain ⟨b, hbk, hb⟩ := hg k₂ hk₂
  have h₃ := hSp a b
  push Not at h₃
  obtain ⟨k₃, hk₃, hk₃a, hk₃b⟩ := h₃
  obtain ⟨c, hck, hc⟩ := hg k₃ hk₃
  have hab : a ≠ b := by
    rintro rfl
    exact hbk hk₂a
  have hac : a ≠ c := by
    rintro rfl
    exact hck hk₃a
  have hbc : b ≠ c := by
    rintro rfl
    exact hck hk₃b
  -- `T` is active: one of `a, b, c` is at most `m`.
  have hT : IsActive (depBody ν) none := by
    rcases le_one_of_ne a b c hab hac hbc with h | h | h
    · exact ha none (show ¬ p < (a : ℕ) by omega)
    · exact hb none (show ¬ p < (b : ℕ) by omega)
    · exact hc none (show ¬ p < (c : ℕ) by omega)
  exact (num_g hp hp3 a b c hab hac hbc).trans
    (hcount _ _ _ (fun k hk ↦ by
        rcases hk with rfl | h | h | h
        exacts [hT, ha k h, hb k h, hc k h])
      (fun _ h ↦ h.elim) fun _ h ↦ h.elim)

end PolytopeSet

/-! ### The two statements -/

/-- In the setting (S): a realization `F` of `F_h` (`h ≤ 2`,
`F` obtained by stacking on a polytope of type `pyr^h(Δ_{3-h} × Δ_1)`) with core point `0` has at
least `2 (14 - h)` ordered strictly antipodal pairs, that is `a(F) ≥ 14 - h`. -/
theorem PolytopeSet.le_natCard_isStrictlyAntipodal_of_stackedPrism_core {W : Type*}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W} (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set W) (w : W), IsStacking F Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    2 * (14 - (h : ℤ)) ≤ Nat.card {p : W × W // IsStrictlyAntipodal F p.1 p.2} := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  obtain ⟨hdF, ev, ef, -, -, hinc⟩ :=
    hs.exists_stackedPrism_labels (p := 3 - h) (by omega) (by omega) hM
  have hd : finrank ℝ W = 4 := by
    rw [← finrank_top ℝ W, ← vectorSpan_eq_top_of_core h0]
    exact hdF
  let e : Option (Bool × Fin 4) ≃ {K : Face F // K.rank = finrank ℝ W} :=
    ef.trans (Equiv.subtypeEquivRight fun K ↦ by rw [hd])
  have := PolytopeSet.le_natCard_of_labels ev e hF h0 hinc hd (by omega) (by omega)
  omega

/-- Every realization `X` of `F_h` (`h ≤ 2`) in a
finite-dimensional real vector space has at least `2 (14 - h)` ordered strictly antipodal pairs,
that is `a(X) ≥ 14 - h`. In intrinsic coordinates (`exists_core_of_stackedPrism`) `X` is the
injective affine image of a realization with core point `0`, and the count is unchanged
(`natCard_isStrictlyAntipodal_image`). -/
theorem le_natCard_isStrictlyAntipodal_of_stackedPrism {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {X : Set E} {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    2 * (14 - (h : ℤ)) ≤ Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  obtain ⟨T, hTi, himage, hX', hcore, -, hT'⟩ := exists_core_of_stackedPrism hh hT
  have := PolytopeSet.le_natCard_isStrictlyAntipodal_of_stackedPrism_core hX' hcore hh hT'
  rwa [← natCard_isStrictlyAntipodal_image T hTi, himage] at this

end KalaiD5
