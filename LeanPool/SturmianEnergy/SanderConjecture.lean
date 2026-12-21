/-
Copyright (c) 2026 Christian Rolando. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Rolando
-/
/- Modified for Lean Pool. The upstream source is MIT-licensed.
The original MIT copyright and permission notice is reproduced in LeanPool/SturmianEnergy.lean.
-/
module

public import LeanPool.SturmianEnergy.Classification
public import Mathlib.Data.Finset.Sort

/-!
# Sturmian energy — Proof of Sander & Sander (2012) Conjecture 6.1

Formalizes and proves **Conjecture 6.1** from J. W. Sander and T. Sander,
*The maximal energy of classes of integral circulant graphs*,
Discrete Applied Mathematics 160 (2012), 2015–2029 (`arXiv:1205.4603`, Section 6, p. 22):

- `deltaVec A`: the sequence of consecutive differences `(a_{i+1} - a_i)` of a finite set `A ⊆ ℕ`.
- `isFramed v`: first entry equals last entry (`v.head? = v.getLast?`).
- `Lambda v`: Sander–Sander's continued-balancing operator `Λ(v)` (pp. 13–14 of `arXiv:1205.4603`),
  defined for strictly bivalent separable vectors (with the tie-breaking rule `m < k` when
  neither value has consecutive occurrences).
- `lambdaIter j d`: the `j`-th iterate `Λ_j(d)`.
- `sander_sander_conjecture_6_1`: for every `3 ≤ r < s`, every real `p ≥ 2`, and every
  minimizer `A ∈ Admissible s r` of `H p`, if `Λ_j(δ(A))` exists and is unframed, then
  `Λ_0(δ(A)), ..., Λ_{j-1}(δ(A))` are all framed.
- `sander_sander_conjecture_6_1_strong`: moreover, an unframed term can occur at most once
  and only at the penultimate step (`Λ_{j+1}(δ(A))` is a singleton and `Λ_{j+2}(δ(A)) = none`).
-/

@[expose] public section

namespace SturmianEnergy

/-! ### 1. Sander–Sander definitions: `deltaVec`, `isFramed`, `Lambda`, `lambdaIter` -/

/-- Consecutive differences `δ(A) = (a_1 - a_0, ..., a_{r-1} - a_{r-2})` of `A` in
increasing order. -/
def deltaVec (A : Finset ℕ) : List ℕ :=
  let L := A.sort (· ≤ ·)
  List.zipWith (fun x y => y - x) L L.tail

/-- A vector is *framed* if its first and last entries coincide (vacuously true for length `≤
1`). -/
def isFramed (v : List ℕ) : Prop :=
  v.head? = v.getLast?

/-- `noConsec x v` is true iff `v` contains no two consecutive entries equal to `x`. -/
def noConsec (x : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => !(a == x && b == x) && noConsec x (b :: rest)

/-- Auxiliary accumulator for maximal run lengths of `k` in `v`. -/
def runLengthsAux (k cur : ℕ) : List ℕ → List ℕ
  | [] => if cur = 0 then [] else [cur]
  | a :: rest =>
    if a == k then runLengthsAux k (cur + 1) rest
    else if cur = 0 then runLengthsAux k 0 rest
    else cur :: runLengthsAux k 0 rest

/-- List of lengths of maximal consecutive runs of `k` in `v`. -/
def runLengths (k : ℕ) (v : List ℕ) : List ℕ :=
  runLengthsAux k 0 v

/-- Minimum entry of a nonempty list of natural numbers (0 on empty list). -/
def listMin : List ℕ → ℕ
  | [] => 0
  | a :: rest => rest.foldl min a

/-- Maximum entry of a nonempty list of natural numbers (0 on empty list). -/
def listMax : List ℕ → ℕ
  | [] => 0
  | a :: rest => rest.foldl max a

/-- Sander–Sander's operator `Λ(v)` (pp. 13–14 of `arXiv:1205.4603`):
defined when `v` is strictly bivalent (`listMax v = listMin v + 1`) and separable;
when neither `lo` nor `hi` has consecutive entries, tie-breaking selects `m = lo < hi = k`. -/
def Lambda (v : List ℕ) : Option (List ℕ) :=
  match v with
  | [] => none
  | _ :: _ =>
    let lo := listMin v
    let hi := listMax v
    if hi = lo + 1 then
      if noConsec lo v then
        some (runLengths hi v)
      else if noConsec hi v then
        some (runLengths lo v)
      else
        none
    else
      none

lemma Lambda_of_ne_nil {v : List ℕ} (hv : v ≠ []) :
    Lambda v =
      if listMax v = listMin v + 1 then
        if noConsec (listMin v) v then some (runLengths (listMax v) v)
        else if noConsec (listMax v) v then some (runLengths (listMin v) v)
        else none
      else none := by
  cases v with
  | nil => exact (hv rfl).elim
  | cons a rest => rfl

/-- The `n`-th iterate `Λ_n(d)` of `Lambda`. -/
def lambdaIter : ℕ → List ℕ → Option (List ℕ)
  | 0, d => some d
  | n + 1, d => (lambdaIter n d).bind Lambda

/-! ### 2. Arithmetic and list helpers -/

lemma nat_div_eq_of_mul_add {a q m r : ℕ} (h : a = q * m + r) (hr : r < m) : a / m = q := by
  have hm : 0 < m := by omega
  rw [h, add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, zero_add]

lemma nat_sub_one_mul_add {k n : ℕ} (hk : 1 ≤ k) : (k - 1) * n + n = k * n := by
  calc (k - 1) * n + n = (k - 1 + 1) * n := by ring
    _ = k * n := by rw [Nat.sub_add_cancel hk]

lemma foldl_min_le_init (a : ℕ) (l : List ℕ) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact le_refl a
  | cons b rest ih => exact (ih (min a b)).trans (min_le_left a b)

lemma foldl_min_le_mem (a : ℕ) (l : List ℕ) {x : ℕ} (hx : x ∈ l) : l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp at hx
  | cons b rest ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact (foldl_min_le_init (min a x) rest).trans (min_le_right a x)
    · exact ih (min a b) hmem

lemma le_foldl_min (a : ℕ) (l : List ℕ) {c : ℕ} (ha : c ≤ a) (hl : ∀ x ∈ l, c ≤ x) :
    c ≤ l.foldl min a := by
  induction l generalizing a with
  | nil => exact ha
  | cons b rest ih =>
    apply ih (min a b) (le_min ha (hl b (List.mem_cons_self ..)))
    intro x hx
    exact hl x (List.mem_cons_of_mem b hx)

lemma init_le_foldl_max (a : ℕ) (l : List ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_refl a
  | cons b rest ih => exact (le_max_left a b).trans (ih (max a b))

lemma mem_le_foldl_max (a : ℕ) (l : List ℕ) {x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons b rest ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact (le_max_right a x).trans (init_le_foldl_max (max a x) rest)
    · exact ih (max a b) hmem

lemma foldl_max_le (a : ℕ) (l : List ℕ) {c : ℕ} (ha : a ≤ c) (hl : ∀ x ∈ l, x ≤ c) :
    l.foldl max a ≤ c := by
  induction l generalizing a with
  | nil => exact ha
  | cons b rest ih =>
    apply ih (max a b) (max_le ha (hl b (List.mem_cons_self ..)))
    intro x hx
    exact hl x (List.mem_cons_of_mem b hx)

lemma listMin_eq_of_mem {v : List ℕ} {c : ℕ} (hmem : c ∈ v) (hle : ∀ x ∈ v, c ≤ x) :
    listMin v = c := by
  cases v with
  | nil => simp at hmem
  | cons a rest =>
    apply le_antisymm
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · exact foldl_min_le_init c rest
      · exact foldl_min_le_mem a rest hr
    · exact le_foldl_min a rest (hle a (List.mem_cons_self ..))
        (fun x hx => hle x (List.mem_cons_of_mem a hx))

lemma listMax_eq_of_mem {v : List ℕ} {c : ℕ} (hmem : c ∈ v) (hle : ∀ x ∈ v, x ≤ c) :
    listMax v = c := by
  cases v with
  | nil => simp at hmem
  | cons a rest =>
    apply le_antisymm
    · exact foldl_max_le a rest (hle a (List.mem_cons_self ..))
        (fun x hx => hle x (List.mem_cons_of_mem a hx))
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · exact init_le_foldl_max c rest
      · exact mem_le_foldl_max a rest hr

lemma foldl_min_mem (x : ℕ) (l : List ℕ) : l.foldl min x ∈ x :: l := by
  induction l generalizing x with
  | nil => simp
  | cons b tl ih =>
    have h := ih (min x b)
    simp only [List.foldl_cons, List.mem_cons] at h ⊢
    rcases le_total x b with hxb | hbx
    · rw [min_eq_left hxb] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
    · rw [min_eq_right hbx] at h ⊢
      rcases h with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)

lemma foldl_max_mem (x : ℕ) (l : List ℕ) : l.foldl max x ∈ x :: l := by
  induction l generalizing x with
  | nil => simp
  | cons b tl ih =>
    have h := ih (max x b)
    simp only [List.foldl_cons, List.mem_cons] at h ⊢
    rcases le_total x b with hxb | hbx
    · rw [max_eq_right hxb] at h ⊢
      rcases h with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rw [max_eq_left hbx] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)

lemma listMin_reverse (v : List ℕ) : listMin v.reverse = listMin v := by
  cases v with
  | nil => rfl
  | cons a rest =>
    apply listMin_eq_of_mem (List.mem_reverse.mpr (foldl_min_mem a rest))
    intro x hx
    rw [List.mem_reverse] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact foldl_min_le_init x rest
    · exact foldl_min_le_mem a rest htl

lemma listMax_reverse (v : List ℕ) : listMax v.reverse = listMax v := by
  cases v with
  | nil => rfl
  | cons a rest =>
    apply listMax_eq_of_mem (List.mem_reverse.mpr (foldl_max_mem a rest))
    intro x hx
    rw [List.mem_reverse] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact init_le_foldl_max x rest
    · exact mem_le_foldl_max a rest htl

lemma noConsec_iff (x : ℕ) (v : List ℕ) :
    noConsec x v = true ↔
      ∀ i (h : i + 1 < v.length), ¬ (v[i] = x ∧ v[i + 1] = x) := by
  induction v with
  | nil => simp [noConsec]
  | cons a rest ih =>
    cases rest with
    | nil => simp [noConsec]
    | cons b tl =>
      simp only [noConsec, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, ih]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero =>
          rintro ⟨ha, hb⟩
          rcases hab with hne | hne
          · exact hne ha
          · exact hne hb
        | succ i =>
          exact hrest i (by simpa using hi)
      · intro h
        refine ⟨?_, fun i hi => h (i + 1) (by simpa using hi)⟩
        have h0 := h 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
        by_cases ha : a = x
        · exact Or.inr (fun hb => h0 ⟨ha, hb⟩)
        · exact Or.inl ha

lemma noConsec_reverse (x : ℕ) (v : List ℕ) : noConsec x v.reverse = noConsec x v := by
  apply Bool.eq_iff_iff.mpr
  rw [noConsec_iff, noConsec_iff]
  constructor
  · intro h i hi
    have hrev := h (v.length - 2 - i) (by simp; omega)
    simp only [List.getElem_reverse] at hrev
    rintro ⟨ha, hb⟩
    apply hrev
    constructor
    · convert hb using 2; omega
    · convert ha using 2; omega
  · intro h i hi
    simp only [List.length_reverse] at hi
    simp only [List.getElem_reverse]
    have h0 := h (v.length - 2 - i) (by omega)
    rintro ⟨ha, hb⟩
    apply h0
    constructor
    · convert hb using 2; omega
    · convert ha using 2; omega

lemma runLengthsAux_append_nonmatch (k cur : ℕ) (l₁ l₂ : List ℕ) (a : ℕ) (ha : a ≠ k) :
    runLengthsAux k cur (l₁ ++ a :: l₂) =
      runLengthsAux k cur l₁ ++ runLengthsAux k 0 l₂ := by
  induction l₁ generalizing cur with
  | nil =>
    simp only [List.nil_append, runLengthsAux, beq_iff_eq, ha, ↓reduceIte]
    split_ifs <;> simp
  | cons b rest ih =>
    simp only [List.cons_append, runLengthsAux, beq_iff_eq]
    by_cases hb : b = k
    · simp only [hb, ↓reduceIte]; exact ih (cur + 1)
    · simp only [hb, ↓reduceIte]
      split_ifs
      · exact ih 0
      · simp only [List.cons_append]; congr 1; exact ih 0

lemma runLengthsAux_replicate (k cur n : ℕ) :
    runLengthsAux k cur (List.replicate n k) =
      if cur + n = 0 then [] else [cur + n] := by
  induction n generalizing cur with
  | zero => simp [runLengthsAux]
  | succ n ih =>
    simp only [List.replicate_succ, runLengthsAux, beq_self_eq_true, ↓reduceIte]
    rw [ih (cur + 1)]
    have : cur + 1 + n = cur + (n + 1) := by omega
    rw [this]

lemma runLengths_replicate_same (k n : ℕ) (hn : 0 < n) :
    runLengths k (List.replicate n k) = [n] := by
  unfold runLengths
  rw [runLengthsAux_replicate]
  simp [Nat.ne_of_gt hn]

lemma runLengths_append_sep (k a : ℕ) (ha : a ≠ k) (l₁ l₂ : List ℕ) :
    runLengths k (l₁ ++ a :: l₂) = runLengths k l₁ ++ runLengths k l₂ :=
  runLengthsAux_append_nonmatch k 0 l₁ l₂ a ha

lemma runLengths_cons_sep (k a : ℕ) (ha : a ≠ k) (l : List ℕ) :
    runLengths k (a :: l) = runLengths k l := by
  have := runLengths_append_sep k a ha [] l
  simpa [runLengths, runLengthsAux] using this

lemma runLengths_concat_sep (k a : ℕ) (ha : a ≠ k) (l : List ℕ) :
    runLengths k (l ++ [a]) = runLengths k l := by
  have := runLengths_append_sep k a ha l []
  simpa [runLengths, runLengthsAux] using this

lemma runLengths_reverse (k : ℕ) (v : List ℕ) :
    runLengths k v.reverse = (runLengths k v).reverse := by
  induction hn : v.length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hmem : ∃ a ∈ v, a ≠ k
    · have hsplit : ∀ l : List ℕ, (∃ a ∈ l, a ≠ k) →
          ∃ m a rest, a ≠ k ∧ l = List.replicate m k ++ a :: rest := by
        intro l
        induction l with
        | nil => rintro ⟨a, ha, _⟩; simp at ha
        | cons b tl ihl =>
          intro hex
          by_cases hb : b = k
          · have hex' : ∃ a ∈ tl, a ≠ k := by
              rcases hex with ⟨a, ha, hne⟩
              simp only [List.mem_cons] at ha
              exact ⟨a, ha.resolve_left (fun h => hne (h.trans hb)), hne⟩
            rcases ihl hex' with ⟨m, a, rest, hne, htl⟩
            exact ⟨m + 1, a, rest, hne, by simp [hb, List.replicate_succ, htl]⟩
          · exact ⟨0, b, tl, hb, by simp⟩
      rcases hsplit v hmem with ⟨m, a, rest, ha, rfl⟩
      rw [runLengths_append_sep k a ha]
      rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [runLengths_append_sep k a ha, List.reverse_append]
      have hlen : rest.length < n := by
        simp only [List.length_append, List.length_replicate, List.length_cons] at hn; omega
      rw [ih rest.length hlen rest rfl, List.reverse_replicate]
      cases m with
      | zero => simp [runLengths, runLengthsAux]
      | succ m => rw [runLengths_replicate_same k (m + 1) (by omega)]; simp
    · push Not at hmem
      have hv : v = List.replicate v.length k := by
        apply List.ext_getElem
        · simp
        · intro i h1 _
          simp only [List.getElem_replicate]
          exact hmem v[i] (List.getElem_mem h1)
      rw [hv, List.reverse_replicate]
      cases v.length with
      | zero => simp [runLengths, runLengthsAux]
      | succ m => rw [runLengths_replicate_same k (m + 1) (by omega)]; simp

lemma Lambda_reverse (v : List ℕ) : Lambda v.reverse = (Lambda v).map List.reverse := by
  by_cases hv : v = []
  · subst hv; rfl
  · have hrev : v.reverse ≠ [] := by simpa using hv
    rw [Lambda_of_ne_nil hrev, Lambda_of_ne_nil hv,
      listMin_reverse, listMax_reverse, noConsec_reverse, noConsec_reverse]
    split_ifs <;> simp [runLengths_reverse]

lemma isFramed_reverse (v : List ℕ) : isFramed v.reverse ↔ isFramed v := by
  unfold isFramed
  rw [List.head?_reverse, List.getLast?_reverse, eq_comm]

lemma lambdaIter_reverse (n : ℕ) (v : List ℕ) :
    lambdaIter n v.reverse = (lambdaIter n v).map List.reverse := by
  induction n with
  | zero => simp [lambdaIter]
  | succ n ih =>
    simp only [lambdaIter, ih]
    cases lambdaIter n v with
    | none => rfl
    | some u => simp [Lambda_reverse]

/-! ### 3. The Christoffel-step family `wVec` and the invariant `IsSanderVec` -/

/-- The Christoffel step word `c(m, u)` with its last `1` replaced by `0`:
for `0 ≤ i < m - 1`, `((i + 1) * u) / m - (i * u) / m`; for `i = m - 1`, `0`. -/
def wVec (m u : ℕ) : List ℕ :=
  (List.range m).map (fun i => if i + 1 < m then ((i + 1) * u) / m - (i * u) / m else 0)

lemma wVec_length (m u : ℕ) : (wVec m u).length = m := by simp [wVec]

private theorem wVec_ne_nil {m u : ℕ} (hm : 0 < m) : wVec m u ≠ [] :=
  List.ne_nil_of_length_pos (by simpa only [wVec_length] using hm)

lemma wVec_getElem {m u i : ℕ} (hi : i < m) :
    (wVec m u)[i]'(by rw [wVec_length]; exact hi) =
      if i + 1 < m then ((i + 1) * u) / m - (i * u) / m else 0 := by
  simp [wVec]

lemma wVec_le_one {m u : ℕ} (hu : u < m) {x : ℕ} (hx : x ∈ wVec m u) : x ≤ 1 := by
  simp only [wVec, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨i, _, rfl⟩
  split_ifs
  · have h2 : ((i + 1) * u) / m ≤ (i * u) / m + 1 := by
      have hlt : (i + 1) * u < ((i * u) / m + 2) * m := by
        have hdiv := Nat.div_add_mod' (i * u) m
        have hmod := Nat.mod_lt (i * u) (by omega : 0 < m)
        nlinarith
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hlt
      omega
    omega
  · omega

lemma wVec_head {m u : ℕ} (hm : 2 ≤ m) (hu : u < m) :
    (wVec m u).head? = some 0 := by
  have h0 : 0 < (wVec m u).length := by rw [wVec_length]; omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, wVec_getElem (by omega)]
  have h1 : 0 + 1 < m := by omega
  simp only [h1, ↓reduceIte, zero_add, one_mul, zero_mul, Nat.zero_div, Nat.sub_zero]
  exact congrArg some (Nat.div_eq_of_lt hu)

lemma wVec_last {m u : ℕ} (hm : 2 ≤ m) :
    (wVec m u).getLast? = some 0 := by
  have h0 : 0 < (wVec m u).length := by rw [wVec_length]; omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hidx : (wVec m u).length - 1 = m - 1 := by rw [wVec_length]
  have heq : (wVec m u)[(wVec m u).length - 1]'(by omega) =
      (wVec m u)[m - 1]'(by rw [wVec_length]; omega) := by congr 1
  rw [heq, wVec_getElem (by omega)]
  have h1 : ¬ (m - 1 + 1 < m) := by omega
  simp [h1]

lemma wVec_isFramed {m u : ℕ} (hm : 2 ≤ m) (hu : u < m) : isFramed (wVec m u) := by
  unfold isFramed
  rw [wVec_head hm hu, wVec_last hm]

lemma isFramed_map (f : ℕ → ℕ) {v : List ℕ} (hv : isFramed v) : isFramed (v.map f) := by
  unfold isFramed at hv ⊢
  rw [List.head?_map, List.getLast?_map, hv]

/-- Almost-constant tail vector `[a, ..., a, b]` of length `m ≥ 2` with `|a - b| = 1`. -/
def isAlmostConstTail (v : List ℕ) : Prop :=
  ∃ m a b : ℕ, 2 ≤ m ∧ (a = b + 1 ∨ b = a + 1) ∧ v = List.replicate (m - 1) a ++ [b]

/-- The closed invariant family for Sander–Sander's `Λ`-iteration. -/
def IsSanderVec (v : List ℕ) : Prop :=
  (∀ x ∈ v, ∀ y ∈ v, x = y) ∨
  isAlmostConstTail v ∨
  (∃ q m u : ℕ, 2 ≤ u ∧ u < m ∧ v = (wVec m u).map (fun x => q + x)) ∨
  (∃ q m u : ℕ, 1 ≤ q ∧ 2 ≤ u ∧ u < m ∧ v = (wVec m u).map (fun x => q - x))

lemma isFramed_of_const {v : List ℕ} (hc : ∀ x ∈ v, ∀ y ∈ v, x = y) : isFramed v := by
  unfold isFramed
  cases h1 : v.head? with
  | none =>
    have : v = [] := List.head?_eq_none_iff.mp h1
    subst this; rfl
  | some a =>
    cases h2 : v.getLast? with
    | none =>
      have : v = [] := List.getLast?_eq_none_iff.mp h2
      subst this; simp at h1
    | some b =>
      exact congrArg some (hc a (List.mem_of_head? h1) b (List.mem_of_getLast? h2))

lemma Lambda_of_const {v : List ℕ} (hc : ∀ x ∈ v, ∀ y ∈ v, x = y) : Lambda v = none := by
  cases v with
  | nil => rfl
  | cons a rest =>
    have hmin : listMin (a :: rest) = a :=
      listMin_eq_of_mem (List.mem_cons_self ..)
        (fun x hx => le_of_eq (hc a (List.mem_cons_self ..) x hx))
    have hmax : listMax (a :: rest) = a :=
      listMax_eq_of_mem (List.mem_cons_self ..)
        (fun x hx => le_of_eq (hc x hx a (List.mem_cons_self ..)))
    rw [Lambda_of_ne_nil (List.cons_ne_nil a rest), hmin, hmax]
    simp

lemma Lambda_of_almostConstTail {v : List ℕ} (h : isAlmostConstTail v) :
    ∃ m : ℕ, 2 ≤ m ∧ Lambda v = some [m - 1] := by
  rcases h with ⟨m, a, b, hm, hab, rfl⟩
  refine ⟨m, hm, ?_⟩
  have hne : List.replicate (m - 1) a ++ [b] ≠ [] := by simp
  have hmem_a : a ∈ List.replicate (m - 1) a ++ [b] := by
    simp; omega
  have hmem_b : b ∈ List.replicate (m - 1) a ++ [b] := by simp
  have hno_b : noConsec b (List.replicate (m - 1) a ++ [b]) = true := by
    rw [noConsec_iff]
    intro i hi
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hi
    rw [List.getElem_append_left (by simp; omega)]
    simp only [List.getElem_replicate]
    rintro ⟨ha, _⟩
    omega
  have hrun_a : runLengths a (List.replicate (m - 1) a ++ [b]) = [m - 1] := by
    rw [runLengths_concat_sep a b (by omega), runLengths_replicate_same a (m - 1) (by omega)]
  rw [Lambda_of_ne_nil hne]
  rcases hab with rfl | rfl
  · have hmin : listMin (List.replicate (m - 1) (b + 1) ++ [b]) = b := by
      apply listMin_eq_of_mem hmem_b
      intro y hy
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hy
      rcases hy with ⟨_, rfl⟩ | rfl <;> omega
    have hmax : listMax (List.replicate (m - 1) (b + 1) ++ [b]) = b + 1 := by
      apply listMax_eq_of_mem hmem_a
      intro y hy
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hy
      rcases hy with ⟨_, rfl⟩ | rfl <;> omega
    simp [hmin, hmax, hno_b, hrun_a]
  · have hmin : listMin (List.replicate (m - 1) a ++ [a + 1]) = a := by
      apply listMin_eq_of_mem hmem_a
      intro y hy
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hy
      rcases hy with ⟨_, rfl⟩ | rfl <;> omega
    have hmax : listMax (List.replicate (m - 1) a ++ [a + 1]) = a + 1 := by
      apply listMax_eq_of_mem hmem_b
      intro y hy
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hy
      rcases hy with ⟨_, rfl⟩ | rfl <;> omega
    by_cases hm2 : m = 2
    · subst hm2
      have hlist : List.replicate (2 - 1) a ++ [a + 1] = [a, a + 1] := rfl
      rw [hmin, hmax, hlist]
      simp [noConsec, runLengths, runLengthsAux]
    · have hno_a : noConsec a (List.replicate (m - 1) a ++ [a + 1]) = false := by
        apply Bool.eq_false_iff.mpr
        intro htrue
        rw [noConsec_iff] at htrue
        have h0 := htrue 0 (by simp; omega)
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega)] at h0
        simp at h0
      simp [hmin, hmax, hno_a, hno_b, hrun_a]

/-! ### 4. Run-length decomposition from separator positions -/

lemma mono_gap_lt {t : ℕ} {p : ℕ → ℕ}
    (hp_mono : ∀ j, j + 1 < t → p j + 1 < p (j + 1)) {a b : ℕ} (hab : a < b) (hb : b < t) :
    p a + 1 < p b := by
  have hdiff : ∀ d, 1 ≤ d → a + d < t → p a + 1 < p (a + d) := by
    intro d
    induction d with
    | zero => intro h; omega
    | succ d ih =>
      intro _ hd
      by_cases hd0 : d = 0
      · subst hd0; exact hp_mono a (by omega)
      · have h1 := ih (by omega) (by omega)
        have h2 := hp_mono (a + d) (by omega)
        rw [show a + (d + 1) = a + d + 1 by omega]
        omega
  have := hdiff (b - a) (by omega) (by omega)
  rwa [show a + (b - a) = b by omega] at this

/-- Run-length decomposition when separator positions `p 0 < ... < p (t - 1)` are strictly
interior (`0 < p 0`, `p (t - 1) + 1 < v.length`) and spaced by at least 2. -/
lemma runLengths_of_sep_positions {k s : ℕ} (hks : k ≠ s) {v : List ℕ} {t : ℕ}
    (p : ℕ → ℕ)
    (hp_lt : ∀ j < t, p j < v.length)
    (hp_mono : ∀ j, j + 1 < t → p j + 1 < p (j + 1))
    (hp_pos : 0 < t → 0 < p 0)
    (hp_end : 0 < t → p (t - 1) + 1 < v.length)
    (hv_val : ∀ i (hi : i < v.length),
      v[i] = if ∃ j < t, p j = i then s else k) :
    runLengths k v =
      if ht : t = 0 then (if v.length = 0 then [] else [v.length])
      else
        (List.range (t + 1)).map (fun j =>
          if j = 0 then p 0
          else if j < t then p j - p (j - 1) - 1
          else v.length - 1 - p (t - 1)) := by
  induction t generalizing v p with
  | zero =>
    simp only [↓reduceDIte]
    have hv_rep : v = List.replicate v.length k := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp only [List.getElem_replicate]
        simpa using hv_val i hi
    rw [hv_rep]
    cases hlen : v.length with
    | zero => simp [runLengths, runLengthsAux]
    | succ n => simp [runLengths_replicate_same k (n + 1) (by omega)]
  | succ t ih =>
    simp only [Nat.succ_ne_zero, ↓reduceDIte]
    have hp0_pos : 0 < p 0 := hp_pos (by omega)
    have hp0_lt : p 0 < v.length := hp_lt 0 (by omega)
    set v' := v.drop (p 0 + 1)
    have hv'_len : v'.length = v.length - (p 0 + 1) := List.length_drop ..
    have hp_ge : ∀ j < t, p 0 + 1 < p (j + 1) := fun j hj =>
      mono_gap_lt hp_mono (by omega) (by omega)
    have hv_split : v = List.replicate (p 0) k ++ s :: v' := by
      apply List.ext_getElem
      · simp [hv'_len]; omega
      · intro i hi _
        by_cases hlt : i < p 0
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_replicate]
          rw [hv_val i hi]
          have hnex : ¬ ∃ j < t + 1, p j = i := by
            rintro ⟨j, hj, rfl⟩
            cases j with
            | zero => omega
            | succ j => have := hp_ge j (by omega); omega
          simp [hnex]
        · by_cases heq : i = p 0
          · subst heq
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero]
            rw [hv_val (p 0) hi]
            have hex : ∃ j < t + 1, p j = p 0 := ⟨0, by omega, rfl⟩
            simp [hex]
          · rw [List.getElem_append_right (by simp; omega)]
            have hidx : i - (List.replicate (p 0) k).length = (i - (p 0 + 1)) + 1 := by simp; omega
            simp only [hidx, List.getElem_cons_succ, List.getElem_drop, v']
            congr 1; omega
    rw [hv_split, runLengths_append_sep k s (Ne.symm hks),
      runLengths_replicate_same k (p 0) hp0_pos]
    let p' : ℕ → ℕ := fun j => p (j + 1) - (p 0 + 1)
    have hih := ih (v := v') (p := p')
      (fun j hj => by
        rw [hv'_len]
        have := hp_lt (j + 1) (by omega)
        have := hp_ge j hj
        dsimp only [p']
        omega)
      (fun j hj => by
        have h1 := hp_mono (j + 1) (by omega)
        have h2 := hp_ge j (by omega)
        dsimp only [p']; omega)
      (fun ht' => by have := hp_ge 0 ht'; dsimp only [p']; omega)
      (fun ht' => by
        rw [hv'_len]
        have h1 : p t + 1 < v.length := by simpa using hp_end (by omega)
        have h2 : p 0 + 1 < p t := by
          have := hp_ge (t - 1) (by omega)
          rwa [show t - 1 + 1 = t by omega] at this
        dsimp only [p']; rw [show t - 1 + 1 = t by omega]; omega)
      (fun i hi => by
        simp only [v', List.getElem_drop]
        rw [hv_val (p 0 + 1 + i) (by rw [hv'_len] at hi; omega)]
        congr 1
        apply propext
        constructor
        · rintro ⟨j, hj, hpeq⟩
          cases j with
          | zero => omega
          | succ j =>
            refine ⟨j, by omega, ?_⟩
            dsimp only [p']; have := hp_ge j (by omega); omega
        · rintro ⟨j, hj, hpeq⟩
          refine ⟨j + 1, by omega, ?_⟩
          dsimp only [p'] at hpeq; have := hp_ge j hj; omega)
    rw [hih]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceDIte, List.singleton_append]
      have hv'_pos : v'.length ≠ 0 := by
        rw [hv'_len]
        have h1 : p 0 + 1 < v.length := by simpa using hp_end (by omega)
        omega
      rw [ite_eq_right hv'_pos]
      simp only [List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      simp [hv'_len]
    · simp only [ht0, ↓reduceDIte, List.singleton_append]
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.length_cons, List.length_map, List.length_range] at hj1
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          have hne0 : j + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          by_cases hj0 : j = 0
          · subst hj0
            simp only [↓reduceIte, show (1 : ℕ) < t + 1 by omega]
            dsimp only [p']
            have h0 := hp_ge 0 (by omega)
            simp only [zero_add, Nat.sub_self] at h0 ⊢
            omega
          · simp only [hj0, ↓reduceIte]
            by_cases hjt : j < t
            · simp only [hjt, ↓reduceIte, show j + 1 < t + 1 by omega]
              dsimp only [p']
              simp only [Nat.add_sub_cancel]
              have h1 := hp_ge j hjt
              have h2 : p 0 + 1 < p j := by
                have := hp_ge (j - 1) (by omega)
                rwa [show j - 1 + 1 = j by omega] at this
              have h3 := hp_mono j (by omega)
              rw [show j - 1 + 1 = j by omega]
              omega
            · have hjeq : j = t := by omega
              rw [hjeq]
              simp only [lt_irrefl, ↓reduceIte]
              dsimp only [p']
              simp only [Nat.add_sub_cancel]
              rw [hv'_len, ← hv_split]
              have h1 : p t + 1 < v.length := by simpa using hp_end (by omega)
              have h2 : p 0 + 1 < p t := by
                have := hp_ge (t - 1) (by omega)
                rwa [show t - 1 + 1 = t by omega] at this
              rw [show t - 1 + 1 = t by omega]
              omega

/-- Run-length decomposition when separators sit at both endpoints (`p 0 = 0`,
`p (t - 1) = v.length - 1`, `t ≥ 2`) and are spaced by at least 2. -/
lemma runLengths_of_framed_sep_positions {k s : ℕ} (hks : k ≠ s) {v : List ℕ} {t : ℕ}
    (ht : 2 ≤ t) (p : ℕ → ℕ)
    (hp0 : p 0 = 0)
    (hplast : p (t - 1) = v.length - 1)
    (hp_mono : ∀ j, j + 1 < t → p j + 1 < p (j + 1))
    (hv_val : ∀ i (hi : i < v.length),
      v[i] = if ∃ j < t, p j = i then s else k) :
    runLengths k v =
      (List.range (t - 1)).map (fun j => p (j + 1) - p j - 1) := by
  have hv_len : 2 ≤ v.length := by
    have := mono_gap_lt hp_mono (a := 0) (b := t - 1) (by omega) (by omega)
    omega
  set mid := (v.drop 1).take (v.length - 2)
  have hmid_len : mid.length = v.length - 2 := by simp [mid]; omega
  have hv_eq : v = s :: mid ++ [s] := by
    apply List.ext_getElem
    · simp [hmid_len]; omega
    · intro i hi _
      cases i with
      | zero =>
        simp only [List.cons_append, List.getElem_cons_zero]
        rw [hv_val 0 hi]
        have : ∃ j < t, p j = 0 := ⟨0, by omega, hp0⟩
        simp [this]
      | succ i' =>
        simp only [List.cons_append, List.getElem_cons_succ]
        by_cases hilast : i' + 1 = v.length - 1
        · rw [List.getElem_append_right (by simp [hmid_len]; omega)]
          have hsub : i' - mid.length = 0 := by omega
          simp only [hsub, List.getElem_singleton]
          rw [hv_val (i' + 1) hi]
          have : ∃ j < t, p j = i' + 1 := ⟨t - 1, by omega, by omega⟩
          simp [this]
        · rw [List.getElem_append_left (by omega)]
          simp only [mid, List.getElem_take, List.getElem_drop]
          congr 1; omega
  rw [hv_eq, List.cons_append, runLengths_cons_sep k s (Ne.symm hks),
    runLengths_concat_sep k s (Ne.symm hks)]
  let p' : ℕ → ℕ := fun j => p (j + 1) - 1
  have hp_pos' : ∀ j, j + 1 < t → 1 < p (j + 1) := fun j hj => by
    have := mono_gap_lt hp_mono (a := 0) (b := j + 1) (by omega) hj; omega
  have hp_lt_last : ∀ j, j + 1 < t - 1 → p (j + 1) + 1 < v.length - 1 := fun j hj => by
    have := mono_gap_lt hp_mono (a := j + 1) (b := t - 1) hj (by omega); omega
  have hmid_run := runLengths_of_sep_positions (k := k) (s := s) hks (v := mid) (t := t - 2)
    (p := p')
    (fun j hj => by
      rw [hmid_len]
      have h1 := hp_lt_last j (by omega)
      have h2 := hp_pos' j (by omega)
      dsimp only [p']; omega)
    (fun j hj => by
      have h1 := hp_mono (j + 1) (by omega)
      have h2 := hp_pos' j (by omega)
      dsimp only [p']; omega)
    (fun ht2 => by
      have := hp_mono 0 (by omega)
      dsimp only [p']; omega)
    (fun ht2 => by
      rw [hmid_len]
      have h1 := hp_lt_last (t - 2 - 1) (by omega)
      have h2 := hp_pos' (t - 2 - 1) (by omega)
      dsimp only [p']; omega)
    (fun i hi => by
      simp only [mid, List.getElem_take, List.getElem_drop]
      rw [hv_val (1 + i) (by rw [hmid_len] at hi; omega)]
      congr 1
      apply propext
      constructor
      · rintro ⟨j, hj, hpeq⟩
        have hj0 : j ≠ 0 := by intro h; subst h; omega
        have hjlast : j ≠ t - 1 := by intro h; subst h; rw [hmid_len] at hi; omega
        refine ⟨j - 1, by omega, ?_⟩
        dsimp only [p']
        rw [show j - 1 + 1 = j by omega]
        have := hp_pos' (j - 1) (by omega)
        rw [show j - 1 + 1 = j by omega] at this
        omega
      · rintro ⟨j, hj, hpeq⟩
        refine ⟨j + 1, by omega, ?_⟩
        dsimp only [p'] at hpeq
        have := hp_pos' j (by omega); omega)
  rw [hmid_run]
  by_cases ht2 : t - 2 = 0
  · simp only [ht2, ↓reduceDIte]
    have hteq : t = 2 := by omega
    subst hteq
    have hmid_ne : mid.length ≠ 0 := by
      rw [hmid_len]
      have h1 := hp_mono 0 (by omega)
      simp only [hp0, zero_add] at h1
      norm_num at hplast
      omega
    rw [ite_eq_right hmid_ne]
    simp [hmid_len, hp0, hplast]
    omega
  · simp only [ht2, ↓reduceDIte]
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte]
        have := hp_pos' 0 (by omega)
        dsimp only [p']; omega
      · simp only [hj0, ↓reduceIte]
        by_cases hjt : j < t - 2
        · simp only [hjt, ↓reduceIte]
          dsimp only [p']
          have h1 := hp_pos' (j - 1) (by omega)
          have h2 := hp_pos' j (by omega)
          have h3 := hp_mono j (by omega)
          rw [show j - 1 + 1 = j by omega] at h1 ⊢
          omega
        · have hjeq : j = t - 2 := by omega
          rw [hjeq]
          simp only [lt_irrefl, ↓reduceIte]
          dsimp only [p']
          have h1 := hp_pos' (t - 2 - 1) (by omega)
          have h2 := hp_lt_last (t - 2 - 1) (by omega)
          rw [show t - 2 - 1 + 1 = t - 2 by omega] at h1 h2 ⊢
          rw [hmid_len, show t - 2 + 1 = t - 1 by omega]
          omega

/-! ### 5. Exact characterization of separator positions in `wVec m u` -/

lemma wVec_eq_one_iff_small {m u : ℕ} (hu : 2 ≤ u) (h2u : 2 * u ≤ m)
    {i : ℕ} (hi : i < m) :
    (wVec m u)[i]'(by rw [wVec_length]; exact hi) =
      if ∃ j < u - 1, ((j + 1) * m - 1) / u = i then 1 else 0 := by
  rw [wVec_getElem hi]
  by_cases hilast : i + 1 < m
  · simp only [hilast, ↓reduceIte]
    have hle1 : ((i + 1) * u) / m - (i * u) / m ≤ 1 := by
      have h1 := wVec_le_one (by omega : u < m) (x := (wVec m u)[i]'(by rw [wVec_length]; exact hi))
        (List.getElem_mem _)
      rw [wVec_getElem hi, ite_eq_left hilast] at h1
      exact h1
    have hiff : ((i + 1) * u) / m - (i * u) / m = 1 ↔
        ∃ j < u - 1, ((j + 1) * m - 1) / u = i := by
      have hmono : (i * u) / m ≤ ((i + 1) * u) / m :=
        Nat.div_le_div_right (by nlinarith)
      constructor
      · intro h1
        set k := ((i + 1) * u) / m
        have hk_pos : 1 ≤ k := by
          have hk_eq : k = 1 + (i * u) / m := Nat.eq_add_of_sub_eq hmono h1
          rw [hk_eq]; exact Nat.le_add_right 1 _
        have hk_lt : k < u :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by nlinarith)
        have hle_right : k * m ≤ (i + 1) * u := Nat.div_mul_le_self _ _
        have hlt_left : i * u < k * m := by
          have hlt_div : (i * u) / m < k := by omega
          have := Nat.lt_mul_of_div_lt hlt_div (by omega : 0 < m)
          linarith
        refine ⟨k - 1, by omega, ?_⟩
        rw [show k - 1 + 1 = k by omega]
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      · rintro ⟨j, hj, rfl⟩
        set k := j + 1
        have hk_pos : 1 ≤ k := by omega
        have hk_lt : k < u := by omega
        have hkm_pos : 1 ≤ k * m := by nlinarith
        have hlo : ((k * m - 1) / u) * u ≤ k * m - 1 := Nat.div_mul_le_self _ _
        have hhi : k * m - 1 < ((k * m - 1) / u + 1) * u := by
          have h1 := Nat.div_add_mod' (k * m - 1) u
          have h2 := Nat.mod_lt (k * m - 1) (by omega : 0 < u)
          nlinarith
        have hdiv1 : (((k * m - 1) / u) * u) / m < k :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by omega)
        have hdiv2 : k ≤ (((k * m - 1) / u + 1) * u) / m :=
          (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by omega)
        omega
    split_ifs with hex
    · exact hiff.mpr hex
    · have : ((i + 1) * u) / m - (i * u) / m ≠ 1 := fun h => hex (hiff.mp h)
      omega
  · simp only [hilast, ↓reduceIte]
    have hnex : ¬ ∃ j < u - 1, ((j + 1) * m - 1) / u = i := by
      rintro ⟨j, hj, rfl⟩
      have hlt : (j + 1) * m - 1 < (m - 1) * u := by
        have hle : j + 1 ≤ u - 1 := by omega
        have h1 : (j + 1) * m ≤ (u - 1) * m := Nat.mul_le_mul_right m hle
        have h2 : (u - 1) * m + m = u * m := nat_sub_one_mul_add (by omega)
        have h3 : (m - 1) * u + u = m * u := nat_sub_one_mul_add (by omega)
        have h4 : u * m = m * u := mul_comm u m
        omega
      have hdiv := (Nat.div_lt_iff_lt_mul (by omega : 0 < u)).mpr hlt
      omega
    simp [hnex]

lemma wVec_eq_zero_iff_large {m u : ℕ} (hu : u < m) (h2u : m + 1 < 2 * u)
    {i : ℕ} (hi : i < m) :
    (wVec m u)[i]'(by rw [wVec_length]; exact hi) =
      if ∃ j < m - u + 1, (if j < m - u then (j * m) / (m - u) else m - 1) = i then 0 else 1 := by
  set z := m - u
  have hz_pos : 1 ≤ z := by omega
  have h2z : 2 * z + 1 < m := by omega
  rw [wVec_getElem hi]
  by_cases hilast : i + 1 < m
  · simp only [hilast, ↓reduceIte]
    have hle1 : ((i + 1) * u) / m - (i * u) / m ≤ 1 := by
      have h1 := wVec_le_one hu (x := (wVec m u)[i]'(by rw [wVec_length]; exact hi))
        (List.getElem_mem _)
      rw [wVec_getElem hi, ite_eq_left hilast] at h1
      exact h1
    have hiff : ((i + 1) * u) / m - (i * u) / m = 0 ↔
        ∃ j < z, (j * m) / z = i := by
      have hmono : (i * u) / m ≤ ((i + 1) * u) / m :=
        Nat.div_le_div_right (by nlinarith)
      constructor
      · intro h0
        set a := (i * u) / m
        have ha_le : a ≤ i := by
          have : i * u < (i + 1) * m := by nlinarith
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr this
          omega
        set j := i - a
        have h1 : a * m ≤ i * u := Nat.div_mul_le_self _ _
        have h2 : (i + 1) * u < (a + 1) * m := by
          have := Nat.lt_mul_of_div_lt (show ((i + 1) * u) / m < a + 1 by omega) (by omega : 0 < m)
          linarith
        have hzu : z + u = m := by omega
        have hj_add : j + a = i := by omega
        have hj_lo : i * z ≤ j * m := by nlinarith
        have hj_hi : j * m < (i + 1) * z := by nlinarith
        have hj_lt : j < z := by nlinarith
        refine ⟨j, hj_lt, Nat.div_eq_of_lt_le hj_lo hj_hi⟩
      · rintro ⟨j, hj, rfl⟩
        have hj_lo : ((j * m) / z) * z ≤ j * m := Nat.div_mul_le_self _ _
        have hj_hi : j * m < ((j * m) / z + 1) * z := by
          have h1 := Nat.div_add_mod' (j * m) z
          have h2 := Nat.mod_lt (j * m) (by omega : 0 < z)
          nlinarith
        have hzu : z + u = m := by omega
        set idx := (j * m) / z
        have hj_le_idx : j ≤ idx := by nlinarith
        have hsub_add : (idx - j) + j = idx := by omega
        have ha1 : (idx - j) * m ≤ idx * u := by nlinarith
        have ha2 : (idx + 1) * u < (idx - j + 1) * m := by nlinarith
        have hd1 : idx - j ≤ (idx * u) / m :=
          (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr ha1
        have hd2 : ((idx + 1) * u) / m < idx - j + 1 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr ha2
        omega
    have hiff' : (∃ j < z + 1, (if j < z then (j * m) / z else m - 1) = i) ↔
        ∃ j < z, (j * m) / z = i := by
      constructor
      · rintro ⟨j, hj, hjeq⟩
        by_cases hjz : j < z
        · rw [ite_eq_left hjz] at hjeq; exact ⟨j, hjz, hjeq⟩
        · rw [ite_eq_right hjz] at hjeq; omega
      · rintro ⟨j, hj, hjeq⟩
        exact ⟨j, by omega, by rw [ite_eq_left hj]; exact hjeq⟩
    simp_rw [hiff']
    split_ifs with hex
    · exact hiff.mpr hex
    · have : ((i + 1) * u) / m - (i * u) / m ≠ 0 := fun h => hex (hiff.mp h)
      omega
  · simp only [hilast, ↓reduceIte]
    have hex : ∃ j < z + 1, (if j < z then (j * m) / z else m - 1) = i :=
      ⟨z, by omega, by simp; omega⟩
    simp [hex]

/-! ### 6. Modular Euclidean steps of `Lambda` on `wVec` -/

lemma Lambda_map_add (q : ℕ) (v : List ℕ) :
    Lambda (v.map (fun x => q + x)) = Lambda v := by
  by_cases hv : v = []
  · subst hv; rfl
  · have hne : v.map (fun x => q + x) ≠ [] := by simpa using hv
    cases v with
    | nil => exact (hv rfl).elim
    | cons a rest =>
      have hmin : listMin ((a :: rest).map (fun x => q + x)) = q + listMin (a :: rest) := by
        have hfold : ∀ (x : ℕ) (l : List ℕ),
            (l.map (fun y => q + y)).foldl min (q + x) = q + l.foldl min x := by
          intro x l
          induction l generalizing x with
          | nil => rfl
          | cons b tl ih =>
            simp only [List.map_cons, List.foldl_cons]
            rw [show min (q + x) (q + b) = q + min x b by omega, ih (min x b)]
        exact hfold a rest
      have hmax : listMax ((a :: rest).map (fun x => q + x)) = q + listMax (a :: rest) := by
        have hfold : ∀ (x : ℕ) (l : List ℕ),
            (l.map (fun y => q + y)).foldl max (q + x) = q + l.foldl max x := by
          intro x l
          induction l generalizing x with
          | nil => rfl
          | cons b tl ih =>
            simp only [List.map_cons, List.foldl_cons]
            rw [show max (q + x) (q + b) = q + max x b by omega, ih (max x b)]
        exact hfold a rest
      have hnc : ∀ x : ℕ,
          noConsec (q + x) ((a :: rest).map (fun y => q + y)) = noConsec x (a :: rest) := by
        intro x
        apply Bool.eq_iff_iff.mpr
        rw [noConsec_iff, noConsec_iff]
        simp only [List.length_map, List.getElem_map, Nat.add_left_cancel_iff]
      have hrl : ∀ x : ℕ,
          runLengths (q + x) ((a :: rest).map (fun y => q + y)) = runLengths x (a :: rest) := by
        intro x
        have haux : ∀ (cur : ℕ) (l : List ℕ),
            runLengthsAux (q + x) cur (l.map (fun y => q + y)) = runLengthsAux x cur l := by
          intro cur l
          induction l generalizing cur with
          | nil => rfl
          | cons b tl ih =>
            simp only [List.map_cons, runLengthsAux, beq_iff_eq, Nat.add_left_cancel_iff]
            split_ifs <;> simp [ih]
        exact haux 0 (a :: rest)
      rw [Lambda_of_ne_nil hne, Lambda_of_ne_nil hv, hmin, hmax]
      have hadd_eq : q + listMax (a :: rest) = q + listMin (a :: rest) + 1 ↔
          listMax (a :: rest) = listMin (a :: rest) + 1 := by omega
      by_cases h1 : listMax (a :: rest) = listMin (a :: rest) + 1
      · simp only [h1, Nat.add_assoc, ↓reduceIte, hnc, hrl]
      · simp only [show ¬ (q + listMax (a :: rest) = q + listMin (a :: rest) + 1) from
          fun h => h1 (hadd_eq.mp h), h1, ↓reduceIte]

lemma wVec_min_max {m u : ℕ} (hu : 2 ≤ u) (hum : u < m) :
    listMin (wVec m u) = 0 ∧ listMax (wVec m u) = 1 := by
  have hm : 3 ≤ m := by omega
  have hmem0 : 0 ∈ wVec m u := List.mem_of_head? (wVec_head (by omega) hum)
  have hmem1 : 1 ∈ wVec m u := by
    by_cases h2u : 2 * u ≤ m
    · have hi : (m - 1) / u < m := by
        have : (m - 1) / u ≤ m - 1 := Nat.div_le_self _ _; omega
      have hval := wVec_eq_one_iff_small hu h2u hi
      have hex : ∃ j < u - 1, ((j + 1) * m - 1) / u = (m - 1) / u := ⟨0, by omega, by simp⟩
      rw [ite_eq_left hex] at hval; rw [← hval]; exact List.getElem_mem _
    · have hval : (wVec m u)[1]'(by rw [wVec_length]; omega) = 1 := by
        rw [wVec_getElem (by omega), ite_eq_left (by omega : 1 + 1 < m)]
        rw [Nat.div_eq_of_lt (by omega : 1 * u < m),
            nat_div_eq_of_mul_add (q := 1) (r := 2 * u - m) (by omega) (by omega)]
      rw [← hval]; exact List.getElem_mem _
  exact ⟨listMin_eq_of_mem hmem0 (fun _ _ => Nat.zero_le _),
         listMax_eq_of_mem hmem1 (fun x hx => wVec_le_one hum hx)⟩

private theorem scaled_quotient {m d q r : ℕ} (hd : 0 < d) (h : m = q * d + r) (k : ℕ) :
    (k * m) / d = k * q + (k * r) / d := by
  have hprod : k * m = k * r + (k * q) * d := by rw [h]; ring
  rw [hprod, Nat.add_mul_div_right _ _ hd, add_comm]

/-- With nonzero remainder, each zero-run length is a quotient minus the corresponding
entry of the complementary gap vector. -/
private theorem small_gap_remainder {m u q r : ℕ} (hu : 2 ≤ u)
    (hr_pos : 1 ≤ r) (hr_lt : r < u) (hq_ge2 : 2 ≤ q) (hqr : m = q * u + r) :
    let p : ℕ → ℕ := fun j => ((j + 1) * m - 1) / u
    ∀ j (hj : j < u),
      (if j = 0 then p 0 else if j < u - 1 then p j - p (j - 1) - 1 else m - 1 - p (u - 1 - 1)) =
      q - (wVec u (u - r))[j]'(by rw [wVec_length]; exact hj) := by
  intro p j hj
  rw [wVec_getElem hj]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, show 0 + 1 < u by omega, zero_add, one_mul, zero_mul,
      Nat.zero_div, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (by omega : u - r < u), Nat.sub_zero]
    dsimp only [p]
    exact nat_div_eq_of_mul_add (r := r - 1) (by omega) (by omega)
  · by_cases hjlast : j < u - 1
    · simp only [hj0, hjlast, ↓reduceIte, show j + 1 < u by omega]
      dsimp only [p]
      rw [show j - 1 + 1 = j by omega]
      have hdual : ∀ k, 1 ≤ k → (k * (u - r)) / u + (k * r - 1) / u + 1 = k := by
        intro k hk
        have hkr_pos : 1 ≤ k * r := Nat.mul_pos (by omega) hr_pos
        set d := (k * r - 1) / u
        have hd_lo : d * u ≤ k * r - 1 := Nat.div_mul_le_self _ _
        have hd_hi : k * r - 1 < (d + 1) * u := by
          have h1 : d * u + (k * r - 1) % u = k * r - 1 := Nat.div_add_mod' (k * r - 1) u
          have h2 := Nat.mod_lt (k * r - 1) (by omega : 0 < u)
          have h3 : (d + 1) * u = d * u + u := by ring
          omega
        have hd_lt : d < k := by
          have : k * r < k * u := Nat.mul_lt_mul_of_pos_left hr_lt (by omega)
          have : d * u < k * u := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hku : k * (u - r) + k * r = k * u := by
          calc k * (u - r) + k * r = k * (u - r + r) := by ring
            _ = k * u := by rw [Nat.sub_add_cancel (by omega)]
        have h1 : (k - 1 - d) * u + (d + 1) * u = k * u := by
          calc (k - 1 - d) * u + (d + 1) * u = ((k - 1 - d) + (d + 1)) * u := by ring
            _ = k * u := by rw [show (k - 1 - d) + (d + 1) = k by omega]
        have h2 : (k - 1 - d + 1) * u + d * u = k * u := by
          calc (k - 1 - d + 1) * u + d * u = ((k - 1 - d + 1) + d) * u := by ring
            _ = k * u := by rw [show (k - 1 - d + 1) + d = k by omega]
        have hdiv_eq : (k * (u - r)) / u = k - 1 - d :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        omega
      have h1 : ((j + 1) * m - 1) / u = (j + 1) * q + ((j + 1) * r - 1) / u := by
        have hkr : 1 ≤ (j + 1) * r := Nat.mul_pos (by omega) hr_pos
        have hm_exp : (j + 1) * m = (j + 1) * r + (j + 1) * q * u := by rw [hqr]; ring
        have hsub_eq : (j + 1) * m - 1 = ((j + 1) * r - 1) + (j + 1) * q * u := by omega
        rw [hsub_eq, Nat.add_mul_div_right _ _ (by omega)]; ring
      have h2 : (j * m - 1) / u = j * q + (j * r - 1) / u := by
        have hkr : 1 ≤ j * r := Nat.mul_pos (by omega) hr_pos
        have hm_exp : j * m = j * r + j * q * u := by rw [hqr]; ring
        have hsub_eq : j * m - 1 = (j * r - 1) + j * q * u := by omega
        rw [hsub_eq, Nat.add_mul_div_right _ _ (by omega)]; ring
      have hd1 := hdual (j + 1) (by omega)
      have hd2 := hdual j (by omega)
      have hle_j : (j * r - 1) / u ≤ ((j + 1) * r - 1) / u := by
        apply Nat.div_le_div_right
        have : (j + 1) * r = j * r + r := by ring
        omega
      have hle_ur : (j * (u - r)) / u ≤ ((j + 1) * (u - r)) / u := by
        apply Nat.div_le_div_right
        have : (j + 1) * (u - r) = j * (u - r) + (u - r) := by ring
        omega
      rw [h1, h2]
      have : (j + 1) * q = j * q + q := by ring
      have hdiff_le : ((j + 1) * r - 1) / u - (j * r - 1) / u ≤ 1 := by omega
      omega
    · have hjeq : j = u - 1 := by omega
      subst hjeq
      simp only [show u - 1 ≠ 0 by omega, lt_irrefl, show ¬ (u - 1 + 1 < u) by omega,
        ↓reduceIte, Nat.sub_zero]
      dsimp only [p]
      rw [show u - 1 - 1 + 1 = u - 1 by omega]
      have hdiv : ((u - 1) * m - 1) / u = (u - 1) * q + (r - 1) := by
        apply nat_div_eq_of_mul_add (r := u - r - 1) _ (by omega)
        have h2 : (u - 1) * r + r = u * r := nat_sub_one_mul_add (by omega)
        have h3 : (r - 1) * u + u = r * u := nat_sub_one_mul_add hr_pos
        have h4 : (u - 1) * r - 1 = (r - 1) * u + (u - r - 1) := by
          have : u * r = r * u := mul_comm u r; omega
        have hkr : 1 ≤ (u - 1) * r := Nat.mul_pos (by omega) hr_pos
        have hm_exp : (u - 1) * m = (u - 1) * q * u + (u - 1) * r := by rw [hqr]; ring
        have hmul_exp : ((u - 1) * q + (r - 1)) * u = (u - 1) * q * u + (r - 1) * u := by ring
        omega
      rw [hdiv]
      have hmq : (u - 1) * q + q = q * u := by
        rw [nat_sub_one_mul_add (by omega), mul_comm]
      omega

lemma Lambda_wVec_step_small {m u : ℕ} (hu : 2 ≤ u) (h2u : 2 * u ≤ m) :
    ∃ v', Lambda (wVec m u) = some v' ∧ IsSanderVec v' := by
  have hum : u < m := by omega
  have hm : 4 ≤ m := by omega
  rcases wVec_min_max hu hum with ⟨hmin, hmax⟩
  let p : ℕ → ℕ := fun j => ((j + 1) * m - 1) / u
  have hp_lt : ∀ j < u - 1, p j < (wVec m u).length := by
    intro j hj
    rw [wVec_length]
    have hle : (j + 1) * m ≤ (u - 1) * m := Nat.mul_le_mul_right m (by omega)
    have h2 : (u - 1) * m + m = u * m := nat_sub_one_mul_add (by omega)
    have h3 : (m - 1) * u + u = m * u := nat_sub_one_mul_add (by omega)
    have hmu : u * m = m * u := mul_comm u m
    have hdiv := (Nat.div_lt_iff_lt_mul (by omega : 0 < u)).mpr
      (show (j + 1) * m - 1 < (m - 1) * u by omega)
    change ((j + 1) * m - 1) / u < m
    omega
  have hp_mono : ∀ j, j + 1 < u - 1 → p j + 1 < p (j + 1) := by
    intro j hj
    dsimp only [p]
    have h1 : 1 ≤ (j + 1) * m := Nat.mul_pos (Nat.succ_pos _) (by omega)
    have hadd : ((j + 1) * m - 1) + 2 * u ≤ (j + 1 + 1) * m - 1 := by
      have : (j + 1 + 1) * m = (j + 1) * m + m := by ring
      omega
    have hdiv : (((j + 1) * m - 1) + 2 * u) / u = ((j + 1) * m - 1) / u + 2 :=
      Nat.add_mul_div_right _ _ (by omega)
    have hle := Nat.div_le_div_right (c := u) hadd
    omega
  have hp_pos : 0 < u - 1 → 0 < p 0 := by
    intro _
    dsimp only [p]
    have h1 : 1 ≤ ((0 + 1) * m - 1) / u :=
      (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr (by omega)
    omega
  have hp_end : 0 < u - 1 → p (u - 1 - 1) + 1 < (wVec m u).length := by
    intro _
    rw [wVec_length]
    dsimp only [p]
    rw [show u - 1 - 1 + 1 = u - 1 by omega]
    have h2 : (u - 1) * m + m = u * m := nat_sub_one_mul_add (by omega)
    have h3 : (m - 1) * u + u = m * u := nat_sub_one_mul_add (by omega)
    have hmu : u * m = m * u := mul_comm u m
    have hdiv := (Nat.div_lt_iff_lt_mul (by omega : 0 < u)).mpr
      (show (u - 1) * m - 1 < (m - 1) * u by omega)
    omega
  have hno1 : noConsec 1 (wVec m u) = true := by
    rw [noConsec_iff]
    intro i hi
    rw [wVec_eq_one_iff_small hu h2u (by rw [wVec_length] at hi; omega),
        wVec_eq_one_iff_small hu h2u (by rw [wVec_length] at hi; omega)]
    rintro ⟨h1, h2⟩
    have hex1 : ∃ j < u - 1, p j = i := by
      by_contra hnex; rw [ite_eq_right hnex] at h1; omega
    have hex2 : ∃ j < u - 1, p j = i + 1 := by
      by_contra hnex; rw [ite_eq_right hnex] at h2; omega
    rcases hex1 with ⟨j1, hj1, hpeq1⟩
    rcases hex2 with ⟨j2, hj2, hpeq2⟩
    rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
    · have := mono_gap_lt hp_mono hlt hj2; omega
    · omega
    · have := mono_gap_lt hp_mono hgt hj1; omega
  have hno0 : noConsec 0 (wVec m u) = false := by
    apply Bool.eq_false_iff.mpr
    intro htrue
    rw [noConsec_iff] at htrue
    by_cases hgt2 : 2 * u < m
    · have h0 := htrue 0 (by rw [wVec_length]; omega)
      rw [wVec_getElem (by omega), wVec_getElem (by omega),
          ite_eq_left (by omega : 0 + 1 < m), ite_eq_left (by omega : 1 + 1 < m)] at h0
      rw [Nat.div_eq_of_lt (by omega : 1 * u < m), Nat.div_eq_of_lt (by omega : 2 * u < m)] at h0
      simp at h0
    · have hmeq : m = 2 * u := by omega
      have hlast := htrue (m - 2) (by rw [wVec_length]; omega)
      rw [wVec_getElem (by omega), wVec_getElem (by omega),
          ite_eq_left (by omega : m - 2 + 1 < m),
          ite_eq_right (by omega : ¬ (m - 2 + 1 + 1 < m))] at hlast
      have hd1 : ((m - 2 + 1) * u) / m = u - 1 := by
        apply nat_div_eq_of_mul_add (r := u) _ (by omega)
        have h1 : (u - 1) * m + m = u * m := nat_sub_one_mul_add (by omega)
        have h2 : (m - 2 + 1) * u + u = m * u := by
          have : m - 2 + 1 + 1 = m := by omega
          calc (m - 2 + 1) * u + u = (m - 2 + 1 + 1) * u := by ring
            _ = m * u := by rw [this]
        have hmu : u * m = m * u := mul_comm u m
        omega
      have hd2 : ((m - 2) * u) / m = u - 1 := by
        apply nat_div_eq_of_mul_add (r := 0) _ (by omega)
        have : m - 2 = 2 * (u - 1) := by omega
        rw [this, hmeq]; ring
      simp [hd1, hd2] at hlast
  have hne : wVec m u ≠ [] := wVec_ne_nil (by omega)
  have hLam : Lambda (wVec m u) = some (runLengths 0 (wVec m u)) := by
    rw [Lambda_of_ne_nil hne, hmin, hmax, hno0, hno1]; simp
  refine ⟨runLengths 0 (wVec m u), hLam, ?_⟩
  have hrun := runLengths_of_sep_positions (k := 0) (s := 1) (by omega) (v := wVec m u) (t := u - 1)
    (p := p) hp_lt hp_mono hp_pos hp_end
    (fun i hi => wVec_eq_one_iff_small hu h2u (by rw [wVec_length] at hi; exact hi))
  rw [hrun, dite_eq_right (by omega : u - 1 ≠ 0), show u - 1 + 1 = u by omega, wVec_length]
  set q := m / u
  set r := m % u
  have hqr : m = q * u + r := (Nat.div_add_mod' m u).symm
  have hr_lt : r < u := Nat.mod_lt m (by omega)
  have hq_ge2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr (by linarith)
  by_cases hr0 : r = 0
  · right; left
    refine ⟨u, q - 1, q, hu, Or.inr (by omega), ?_⟩
    have hm_eq : m = q * u := by omega
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hp_eval : ∀ k, 1 ≤ k → (k * m - 1) / u = k * q - 1 := by
        intro k hk
        apply nat_div_eq_of_mul_add (r := u - 1) _ (by omega)
        have h1 : (k * q - 1) * u + u = k * q * u := nat_sub_one_mul_add (Nat.mul_pos hk (by omega))
        have h2 : k * m = k * q * u := by rw [hm_eq]; ring
        omega
      by_cases hjlast : j < u - 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte]
          dsimp only [p]; rw [hp_eval 1 (by omega), one_mul]
        · simp only [hj0, hjlast, ↓reduceIte]
          dsimp only [p]
          rw [show j - 1 + 1 = j by omega, hp_eval (j + 1) (by omega), hp_eval j (by omega)]
          have : (j + 1) * q = j * q + q := by ring
          have : 1 ≤ j * q := Nat.mul_pos (by omega) (by omega)
          omega
      · have hjeq : j = u - 1 := by omega
        subst hjeq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_replicate, Nat.sub_self, List.getElem_singleton,
          show u - 1 ≠ 0 by omega, lt_irrefl, ↓reduceIte]
        dsimp only [p]
        rw [show u - 1 - 1 + 1 = u - 1 by omega, hp_eval (u - 1) (by omega)]
        have h1 : (u - 1) * q + q = q * u := by
          rw [nat_sub_one_mul_add (by omega), mul_comm]
        have : 1 ≤ (u - 1) * q := Nat.mul_pos (by omega) (by omega)
        omega
  · have hr_pos : 1 ≤ r := by omega
    have hval_eq := small_gap_remainder hu hr_pos hr_lt hq_ge2 hqr
    by_cases hur1 : u - r = 1
    · left
      intro x hx y hy
      simp only [List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨j1, hj1, rfl⟩
      rcases hy with ⟨j2, hj2, rfl⟩
      rw [hval_eq j1 hj1, hval_eq j2 hj2, hur1]
      have hzero : ∀ j (hj : j < u), (wVec u 1)[j]'(by rw [wVec_length]; exact hj) = 0 := by
        intro j hj; rw [wVec_getElem hj]
        split_ifs with hlt
        · rw [mul_one, mul_one, Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hj]
        · rfl
      rw [hzero j1 hj1, hzero j2 hj2]
    · right; right; right
      refine ⟨q, u, u - r, by omega, by omega, by omega, ?_⟩
      apply List.ext_getElem
      · simp [wVec_length]
      · intro j hj1 _
        simp only [List.length_map, List.length_range] at hj1
        simp only [List.getElem_map, List.getElem_range]
        exact hval_eq j hj1

lemma Lambda_wVec_step_mid {m u : ℕ} (hu : 2 ≤ u) (h2u1 : 2 * u = m + 1) :
    ∃ v', Lambda (wVec m u) = some v' ∧ IsSanderVec v' := by
  have hum : u < m := by omega
  rcases wVec_min_max hu hum with ⟨hmin, hmax⟩
  have halt : ∀ i (hi : i < m),
      (wVec m u)[i]'(by rw [wVec_length]; exact hi) = i % 2 := by
    intro i hi
    rw [wVec_getElem hi]
    by_cases hilast : i + 1 < m
    · simp only [hilast, ↓reduceIte]
      have hdiv_even : ∀ k, 2 * k < m → (2 * k * u) / m = k := by
        intro k hk
        apply nat_div_eq_of_mul_add (r := k) _ (by omega)
        calc
          2 * k * u = k * (2 * u) := by ac_rfl
          _ = k * m + k := by rw [h2u1, Nat.mul_succ]
      have hdiv_odd : ∀ k, 2 * k + 1 < m → ((2 * k + 1) * u) / m = k := by
        intro k hk
        apply nat_div_eq_of_mul_add (r := u + k) _ (by omega)
        calc
          (2 * k + 1) * u = k * (2 * u) + u := by ring
          _ = k * m + (u + k) := by rw [h2u1, Nat.mul_succ]; ac_rfl
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 := hdiv_even k (by omega)
        have h2 := hdiv_odd k (by omega)
        rw [show k + k = 2 * k by ring, h1, h2]; omega
      · have h1 := hdiv_odd k (by omega)
        have h2 := hdiv_even (k + 1) (by omega)
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h1, h2]; omega
    · simp only [hilast, ↓reduceIte]; omega
  have hno0 : noConsec 0 (wVec m u) = true := by
    rw [noConsec_iff]
    intro i hi
    rw [halt i (by rw [wVec_length] at hi; omega), halt (i + 1) (by rw [wVec_length] at hi; omega)]
    omega
  have hne : wVec m u ≠ [] := wVec_ne_nil (by omega)
  have hLam : Lambda (wVec m u) = some (runLengths 1 (wVec m u)) := by
    rw [Lambda_of_ne_nil hne, hmin, hmax, hno0]; simp
  refine ⟨runLengths 1 (wVec m u), hLam, ?_⟩
  left
  have hrun := runLengths_of_framed_sep_positions (k := 1) (s := 0) (by omega) (v := wVec m u)
    (t := u) hu (p := fun j => 2 * j) rfl (by rw [wVec_length]; omega)
    (fun j _ => by omega)
    (fun i hi => by
      rw [halt i (by rw [wVec_length] at hi; exact hi)]
      by_cases heven : i % 2 = 0
      · have hex : ∃ j < u, 2 * j = i := ⟨i / 2, by rw [wVec_length] at hi; omega, by omega⟩
        simp [heven, hex]
      · have hnex : ¬ ∃ j < u, 2 * j = i := by rintro ⟨j, _, rfl⟩; omega
        simp [hnex]; omega)
  rw [hrun]
  intro x hx y hy
  simp only [List.mem_map, List.mem_range] at hx hy
  rcases hx with ⟨j1, _, rfl⟩
  rcases hy with ⟨j2, _, rfl⟩
  omega

lemma Lambda_wVec_step_large {m u : ℕ} (hu : 2 ≤ u) (hum : u < m) (h2u_gt : m + 1 < 2 * u) :
    ∃ v', Lambda (wVec m u) = some v' ∧ IsSanderVec v' := by
  rcases wVec_min_max hu hum with ⟨hmin, hmax⟩
  set z := m - u
  have hz_pos : 1 ≤ z := by omega
  have h2z : 2 * z + 1 < m := by omega
  let p : ℕ → ℕ := fun j => if j < z then (j * m) / z else m - 1
  have hp0 : p 0 = 0 := by simp [p, show 0 < z by omega]
  have hplast : p z = (wVec m u).length - 1 := by simp [p, wVec_length]
  have hp_mono : ∀ j, j + 1 < z + 1 → p j + 1 < p (j + 1) := by
    intro j hj
    dsimp only [p]
    by_cases hj1 : j + 1 < z
    · rw [ite_eq_left (by omega : j < z), ite_eq_left hj1]
      have hadd : j * m + 2 * z ≤ (j + 1) * m := by
        have : (j + 1) * m = j * m + m := by ring
        omega
      have hdiv : (j * m + 2 * z) / z = (j * m) / z + 2 :=
        Nat.add_mul_div_right _ _ (by omega)
      have hle := Nat.div_le_div_right (c := z) hadd
      omega
    · have hjeq : j = z - 1 := by omega
      subst hjeq
      rw [ite_eq_left (by omega : z - 1 < z), ite_eq_right (by omega : ¬ (z - 1 + 1 < z))]
      have h1 : (z - 1) * m + m = z * m := nat_sub_one_mul_add hz_pos
      have h2 : (m - 2) * z + 2 * z = m * z := by
        calc (m - 2) * z + 2 * z = (m - 2 + 2) * z := by ring
          _ = m * z := by rw [Nat.sub_add_cancel (by omega)]
      have hdiv := (Nat.div_lt_iff_lt_mul (by omega : 0 < z)).mpr
        (show (z - 1) * m < (m - 2) * z by nlinarith)
      omega
  have hno0 : noConsec 0 (wVec m u) = true := by
    rw [noConsec_iff]
    intro i hi
    rw [wVec_eq_zero_iff_large hum h2u_gt (by rw [wVec_length] at hi; omega),
        wVec_eq_zero_iff_large hum h2u_gt (by rw [wVec_length] at hi; omega)]
    rintro ⟨h1, h2⟩
    have hex1 : ∃ j < z + 1, p j = i := by
      split at h1
      · assumption
      · omega
    have hex2 : ∃ j < z + 1, p j = i + 1 := by
      split at h2
      · assumption
      · omega
    rcases hex1 with ⟨j1, hj1, hpeq1⟩
    rcases hex2 with ⟨j2, hj2, hpeq2⟩
    rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
    · have := mono_gap_lt hp_mono hlt hj2; omega
    · omega
    · have := mono_gap_lt hp_mono hgt hj1; omega
  have hne : wVec m u ≠ [] := wVec_ne_nil (by omega)
  have hLam : Lambda (wVec m u) = some (runLengths 1 (wVec m u)) := by
    rw [Lambda_of_ne_nil hne, hmin, hmax, hno0]; simp
  refine ⟨runLengths 1 (wVec m u), hLam, ?_⟩
  have hrun := runLengths_of_framed_sep_positions (k := 1) (s := 0) (by omega) (v := wVec m u)
    (t := z + 1) (by omega) (p := p) hp0 (by simpa using hplast) hp_mono
    (fun i hi => wVec_eq_zero_iff_large hum h2u_gt (by rw [wVec_length] at hi; exact hi))
  rw [hrun, show z + 1 - 1 = z by omega]
  set q := m / z
  set r := m % z
  have hqr : m = q * z + r := (Nat.div_add_mod' m z).symm
  have hr_lt : r < z := Nat.mod_lt m (by omega)
  have hq_ge2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < z)).mpr (by omega)
  by_cases hz1 : z = 1
  · left
    intro x hx y hy
    simp only [hz1, List.range_one, List.map_cons, List.map_nil, List.mem_singleton] at hx hy
    rw [hx, hy]
  · have hz2 : 2 ≤ z := by omega
    by_cases hr0 : r = 0
    · have hq3 : 3 ≤ q := by nlinarith
      have hm_eq : m = q * z := by omega
      right; left
      refine ⟨z, q - 1, q - 2, hz2, Or.inl (by omega), ?_⟩
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 _
        simp only [List.length_map, List.length_range] at hj1
        simp only [List.getElem_map, List.getElem_range]
        by_cases hjlast : j + 1 < z
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          dsimp only [p]
          rw [ite_eq_left hjlast, ite_eq_left (by omega : j < z), hm_eq]
          rw [show (j + 1) * (q * z) = (j + 1) * q * z by ring,
              show j * (q * z) = j * q * z by ring,
              Nat.mul_div_cancel _ (by omega), Nat.mul_div_cancel _ (by omega)]
          have : (j + 1) * q = j * q + q := by ring
          omega
        · have hjeq : j = z - 1 := by omega
          subst hjeq
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_replicate, Nat.sub_self, List.getElem_singleton]
          dsimp only [p]
          rw [ite_eq_right (by omega : ¬ (z - 1 + 1 < z)),
            ite_eq_left (by omega : z - 1 < z), hm_eq]
          rw [show (z - 1) * (q * z) = (z - 1) * q * z by ring, Nat.mul_div_cancel _ (by omega)]
          have hzq : (z - 1) * q + q = q * z := by
            rw [nat_sub_one_mul_add hz_pos, mul_comm]
          omega
    · have hr_pos : 1 ≤ r := by omega
      have hval_eq : ∀ j (hj : j < z),
          p (j + 1) - p j - 1 = (q - 1) + (wVec z r)[j]'(by rw [wVec_length]; exact hj) := by
        intro j hj
        rw [wVec_getElem hj]
        dsimp only [p]
        by_cases hjlast : j + 1 < z
        · simp only [hjlast, hj, ↓reduceIte]
          rw [scaled_quotient hz_pos hqr (j + 1), scaled_quotient hz_pos hqr j]
          have : (j + 1) * q = j * q + q := by ring
          have : (j * r) / z ≤ ((j + 1) * r) / z :=
            Nat.div_le_div_right (Nat.mul_le_mul_right r (Nat.le_succ j))
          omega
        · have hjeq : j = z - 1 := by omega
          subst hjeq
          simp only [show ¬ (z - 1 + 1 < z) by omega, show z - 1 < z by omega, ↓reduceIte, add_zero]
          have hdiv : ((z - 1) * m) / z = (z - 1) * q + (r - 1) := by
            apply nat_div_eq_of_mul_add (r := z - r) _ (by omega)
            have h2 : (z - 1) * r + r = z * r := nat_sub_one_mul_add hz_pos
            have h3 : (r - 1) * z + z = r * z := nat_sub_one_mul_add hr_pos
            have h1 : (z - 1) * r = (r - 1) * z + (z - r) := by
              have : z * r = r * z := mul_comm z r; omega
            rw [hqr, Nat.mul_add, ← Nat.mul_assoc, h1, Nat.add_mul]
            ac_rfl
          rw [hdiv]
          have hzq : (z - 1) * q + q = q * z := by
            rw [nat_sub_one_mul_add hz_pos, mul_comm]
          omega
      by_cases hr1 : r = 1
      · left
        intro x hx y hy
        simp only [List.mem_map, List.mem_range] at hx hy
        rcases hx with ⟨j1, hj1, rfl⟩
        rcases hy with ⟨j2, hj2, rfl⟩
        rw [hval_eq j1 hj1, hval_eq j2 hj2, hr1]
        have hzero : ∀ j (hj : j < z), (wVec z 1)[j]'(by rw [wVec_length]; exact hj) = 0 := by
          intro j hj; rw [wVec_getElem hj]
          split_ifs with hlt
          · rw [mul_one, mul_one, Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hj]
          · rfl
        rw [hzero j1 hj1, hzero j2 hj2]
      · right; right; left
        refine ⟨q - 1, z, r, by omega, hr_lt, ?_⟩
        apply List.ext_getElem
        · simp [wVec_length]
        · intro j hj1 _
          simp only [List.length_map, List.length_range] at hj1
          simp only [List.getElem_map, List.getElem_range]
          exact hval_eq j hj1

lemma Lambda_wVec_step {m u : ℕ} (hu : 2 ≤ u) (hum : u < m) :
    ∃ v', Lambda (wVec m u) = some v' ∧ IsSanderVec v' := by
  by_cases h2u : 2 * u ≤ m
  · exact Lambda_wVec_step_small hu h2u
  · by_cases h2u1 : 2 * u = m + 1
    · exact Lambda_wVec_step_mid hu h2u1
    · exact Lambda_wVec_step_large hu hum (by omega)

lemma Lambda_wVec_sub_step {q m u : ℕ} (hq : 1 ≤ q) (hu : 2 ≤ u) (hum : u < m) :
    ∃ v', Lambda ((wVec m u).map (fun x => q - x)) = some v' ∧ IsSanderVec v' := by
  rcases wVec_min_max hu hum with ⟨hmin_w, hmax_w⟩
  have hmem0 : 0 ∈ wVec m u := List.mem_of_head? (wVec_head (by omega) hum)
  have hmem1 : 1 ∈ wVec m u := by
    cases hw : wVec m u with
    | nil => have := congrArg List.length hw; simp [wVec_length] at this; omega
    | cons a tl =>
      have hmax_mem : listMax (a :: tl) ∈ a :: tl := foldl_max_mem a tl
      rw [← hw, hmax_w] at hmax_mem
      rw [← hw]
      exact hmax_mem
  set v := (wVec m u).map (fun x => q - x)
  have hmin : listMin v = q - 1 := by
    apply listMin_eq_of_mem (List.mem_map.mpr ⟨1, hmem1, rfl⟩)
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have := wVec_le_one hum hx; omega
  have hmax : listMax v = q := by
    apply listMax_eq_of_mem (List.mem_map.mpr ⟨0, hmem0, rfl⟩)
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    omega
  have hnc0 : noConsec q v = noConsec 0 (wVec m u) := by
    apply Bool.eq_iff_iff.mpr
    rw [noConsec_iff, noConsec_iff]
    constructor <;> intro h i hi <;> intro ⟨h1, h2⟩
    · apply h i (by simpa [v] using hi)
      simp only [v, List.getElem_map]; rw [h1, h2]; exact ⟨rfl, rfl⟩
    · apply h i (by simpa [v] using hi)
      simp only [v, List.getElem_map] at h1 h2
      have hi' : i + 1 < (wVec m u).length := by simpa [v] using hi
      have hx1 := wVec_le_one hum (List.getElem_mem (show i < (wVec m u).length by omega))
      have hx2 := wVec_le_one hum (List.getElem_mem hi')
      omega
  have hnc1 : noConsec (q - 1) v = noConsec 1 (wVec m u) := by
    apply Bool.eq_iff_iff.mpr
    rw [noConsec_iff, noConsec_iff]
    constructor <;> intro h i hi <;> intro ⟨h1, h2⟩
    · apply h i (by simpa [v] using hi)
      simp only [v, List.getElem_map]; rw [h1, h2]; exact ⟨rfl, rfl⟩
    · apply h i (by simpa [v] using hi)
      simp only [v, List.getElem_map] at h1 h2
      have hi' : i + 1 < (wVec m u).length := by simpa [v] using hi
      have hx1 := wVec_le_one hum (List.getElem_mem (show i < (wVec m u).length by omega))
      have hx2 := wVec_le_one hum (List.getElem_mem hi')
      omega
  have hrl0 : runLengths q v = runLengths 0 (wVec m u) := by
    have haux : ∀ (cur : ℕ) (l : List ℕ), (∀ x ∈ l, x ≤ 1) →
        runLengthsAux q cur (l.map (fun x => q - x)) = runLengthsAux 0 cur l := by
      intro cur l hl
      induction l generalizing cur with
      | nil => rfl
      | cons b tl ih =>
        simp only [List.map_cons, runLengthsAux, beq_iff_eq]
        have hb := hl b (List.mem_cons_self ..)
        have htl : ∀ x ∈ tl, x ≤ 1 := fun x hx => hl x (List.mem_cons_of_mem b hx)
        have hiff : q - b = q ↔ b = 0 := by omega
        by_cases hb0 : b = 0
        · subst hb0; simp only [Nat.sub_zero, ↓reduceIte]; exact ih (cur + 1) htl
        · simp only [show ¬ (q - b = q) from fun h => hb0 (hiff.mp h), hb0, ↓reduceIte]
          split_ifs <;> simp [ih 0 htl]
    exact haux 0 (wVec m u) (fun x hx => wVec_le_one hum hx)
  have hrl1 : runLengths (q - 1) v = runLengths 1 (wVec m u) := by
    have haux : ∀ (cur : ℕ) (l : List ℕ), (∀ x ∈ l, x ≤ 1) →
        runLengthsAux (q - 1) cur (l.map (fun x => q - x)) = runLengthsAux 1 cur l := by
      intro cur l hl
      induction l generalizing cur with
      | nil => rfl
      | cons b tl ih =>
        simp only [List.map_cons, runLengthsAux, beq_iff_eq]
        have hb := hl b (List.mem_cons_self ..)
        have htl : ∀ x ∈ tl, x ≤ 1 := fun x hx => hl x (List.mem_cons_of_mem b hx)
        have hiff : q - b = q - 1 ↔ b = 1 := by omega
        by_cases hb1 : b = 1
        · subst hb1; simp only [↓reduceIte]; exact ih (cur + 1) htl
        · simp only [show ¬ (q - b = q - 1) from fun h => hb1 (hiff.mp h), hb1, ↓reduceIte]
          split_ifs <;> simp [ih 0 htl]
    exact haux 0 (wVec m u) (fun x hx => wVec_le_one hum hx)
  have hne_w : wVec m u ≠ [] := wVec_ne_nil (by omega)
  have hne_v : v ≠ [] := fun hv => hne_w (List.map_eq_nil_iff.mp hv)
  have hq1 : q = q - 1 + 1 := by omega
  by_cases hboth : noConsec 0 (wVec m u) = true ∧ noConsec 1 (wVec m u) = true
  · have hLam : Lambda v = some (runLengths q v) := by
      rw [Lambda_of_ne_nil hne_v, hmin, hmax, hnc1, hboth.2, ite_eq_left hq1]
      simp
    refine ⟨runLengths q v, hLam, ?_⟩
    rw [hrl0]
    left
    have hrun1 : ∀ l : List ℕ, noConsec 0 l = true → ∀ x ∈ runLengths 0 l, x = 1 := by
      intro l hl
      have haux : ∀ (cur : ℕ) (l : List ℕ), cur ≤ 1 →
          (cur = 1 → l.head? ≠ some 0) → noConsec 0 l = true →
          ∀ x ∈ runLengthsAux 0 cur l, x = 1 := by
        intro cur l hcur hhd hnc
        induction l generalizing cur with
        | nil =>
          simp only [runLengthsAux]
          split_ifs
          · simp
          · intro x hx; simp at hx; omega
        | cons a rest ih =>
          simp only [runLengthsAux, beq_iff_eq]
          by_cases ha : a = 0
          · subst ha
            simp only [↓reduceIte]
            have hcur0 : cur = 0 := by by_contra h; exact hhd (by omega) rfl
            subst hcur0
            apply ih 1 (le_refl 1)
            · intro _
              cases rest with
              | nil => simp
              | cons b tl =>
                simp only [noConsec, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnc
                have hb : b ≠ 0 := hnc.1.resolve_left (by simp)
                simp [hb]
            · cases rest with
              | nil => rfl
              | cons b tl =>
                simp only [noConsec, Bool.and_eq_true] at hnc
                exact hnc.2
          · simp only [ha, ↓reduceIte]
            have hnc' : noConsec 0 rest = true := by
              cases rest with
              | nil => rfl
              | cons b tl =>
                simp only [noConsec, Bool.and_eq_true] at hnc
                exact hnc.2
            split_ifs
            · exact ih 0 (Nat.zero_le 1) (fun h => by omega) hnc'
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hmem
              · omega
              · exact ih 0 (Nat.zero_le 1) (fun h => by omega) hnc' x hmem
      exact haux 0 l (Nat.zero_le 1) (fun h => by omega) hl
    intro x hx y hy
    rw [hrun1 (wVec m u) hboth.1 x hx, hrun1 (wVec m u) hboth.1 y hy]
  · have hLam_eq : Lambda v = Lambda (wVec m u) := by
      rw [Lambda_of_ne_nil hne_v, Lambda_of_ne_nil hne_w,
          hmin, hmax, hmin_w, hmax_w, hnc0, hnc1, hrl0, hrl1, ite_eq_left hq1,
          ite_eq_left (rfl : (1 : ℕ) = 0 + 1)]
      cases h0 : noConsec 0 (wVec m u) <;> cases h1 : noConsec 1 (wVec m u)
      · simp
      · simp
      · simp
      · exact (hboth ⟨h0, h1⟩).elim
    rw [hLam_eq]
    exact Lambda_wVec_step hu hum

/-! ### 7. Preservation of `IsSanderVec` and proof of Conjecture 6.1 -/

lemma IsSanderVec_step {v v' : List ℕ} (hv : IsSanderVec v) (hLam : Lambda v = some v') :
    IsSanderVec v' := by
  rcases hv with hconst | halmost | ⟨q, m, u, hu, hum, rfl⟩ | ⟨q, m, u, hq, hu, hum, rfl⟩
  · rw [Lambda_of_const hconst] at hLam; cases hLam
  · rcases Lambda_of_almostConstTail halmost with ⟨m, _, h⟩
    rw [h] at hLam; injection hLam with hv'; subst hv'
    left
    intro x hx y hy
    exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm
  · rw [Lambda_map_add] at hLam
    rcases Lambda_wVec_step hu hum with ⟨w, hw, hS⟩
    rw [hw] at hLam; injection hLam with h; subst h; exact hS
  · rcases Lambda_wVec_sub_step hq hu hum with ⟨w, hw, hS⟩
    rw [hw] at hLam; injection hLam with h; subst h; exact hS

lemma IsSanderVec_unframed_terminates {v : List ℕ} (hv : IsSanderVec v) (hunf : ¬ isFramed v) :
    ∃ x : ℕ, Lambda v = some [x] := by
  rcases hv with hconst | halmost | ⟨q, m, u, hu, hum, rfl⟩ | ⟨q, m, u, hq, hu, hum, rfl⟩
  · exact (hunf (isFramed_of_const hconst)).elim
  · rcases Lambda_of_almostConstTail halmost with ⟨m, _, h⟩
    exact ⟨m - 1, h⟩
  · exact (hunf (isFramed_map (fun x => q + x) (wVec_isFramed (by omega) hum))).elim
  · exact (hunf (isFramed_map (fun x => q - x) (wVec_isFramed (by omega) hum))).elim

lemma IsSanderVec_iter {n : ℕ} {v vn : List ℕ} (hv : IsSanderVec v)
    (hn : lambdaIter n v = some vn) : IsSanderVec vn := by
  induction n generalizing vn with
  | zero =>
    have heq : v = vn := Option.some.inj hn
    subst vn
    exact hv
  | succ n ih =>
    simp only [lambdaIter] at hn
    cases hprev : lambdaIter n v with
    | none => rw [hprev] at hn; cases hn
    | some u => rw [hprev] at hn; exact IsSanderVec_step (ih hprev) hn

lemma IsSanderVec_conjecture_6_1 {v : List ℕ} (hv : IsSanderVec v)
    {j : ℕ} {vj : List ℕ} (hj : lambdaIter j v = some vj) (hunf : ¬ isFramed vj) :
    (∀ i < j, ∃ vi, lambdaIter i v = some vi ∧ isFramed vi) ∧
    (∃ x : ℕ, lambdaIter (j + 1) v = some [x]) ∧
    lambdaIter (j + 2) v = none := by
  have hvj : IsSanderVec vj := IsSanderVec_iter hv hj
  rcases IsSanderVec_unframed_terminates hvj hunf with ⟨x, hx⟩
  refine ⟨?_, ⟨x, by simp [lambdaIter, hj, hx]⟩, ?_⟩
  · intro i hij
    have hex : ∃ vi, lambdaIter i v = some vi := by
      have hgen : ∀ k d, lambdaIter (i + k) v = some d → ∃ vi, lambdaIter i v = some vi := by
        intro k
        induction k with
        | zero => intro d hd; exact ⟨d, by simpa using hd⟩
        | succ k ihk =>
          intro d hd
          rw [show i + (k + 1) = (i + k) + 1 by omega] at hd
          simp only [lambdaIter] at hd
          cases hprev : lambdaIter (i + k) v with
          | none => rw [hprev] at hd; cases hd
          | some u => exact ihk u hprev
      exact hgen (j - i) vj (by rwa [show i + (j - i) = j by omega])
    rcases hex with ⟨vi, hvi⟩
    refine ⟨vi, hvi, ?_⟩
    by_contra hunf_i
    have hS_i : IsSanderVec vi := IsSanderVec_iter hv hvi
    rcases IsSanderVec_unframed_terminates hS_i hunf_i with ⟨y, hy⟩
    have hi1 : lambdaIter (i + 1) v = some [y] := by simp [lambdaIter, hvi, hy]
    have hi2 : lambdaIter (i + 2) v = none := by
      change (lambdaIter (i + 1) v).bind Lambda = none
      rw [hi1, Option.bind_some]
      exact Lambda_of_const
        (fun _ ha _ hb => (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)
    have hnone_ge : ∀ k, lambdaIter (i + 2 + k) v = none := by
      intro k
      induction k with
      | zero => exact hi2
      | succ k ihk =>
        rw [show i + 2 + (k + 1) = (i + 2 + k) + 1 by omega]
        simp [lambdaIter, ihk]
    by_cases hj1 : j = i + 1
    · subst hj1
      rw [hi1] at hj; injection hj with heq; subst heq
      exact hunf (by simp [isFramed])
    · have := hnone_ge (j - (i + 2))
      rw [show i + 2 + (j - (i + 2)) = j by omega, hj] at this
      cases this
  · change (lambdaIter (j + 1) v).bind Lambda = none
    rw [show lambdaIter (j + 1) v = some [x] by simp [lambdaIter, hj, hx], Option.bind_some]
    exact Lambda_of_const
      (fun _ ha _ hb => (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)

/-! ### 8. Connecting `deltaVec (AStar s r)` and `deltaVec (R s A)` to `IsSanderVec` -/

lemma list_eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ => have := (hmem b).mpr (List.mem_cons_self ..); simp at this
  | cons a t₁ ih =>
    cases l₂ with
    | nil => have := (hmem a).mp (List.mem_cons_self ..); simp at this
    | cons b t₂ =>
      rw [List.pairwise_cons] at h1 h2
      have ha_in : a ∈ b :: t₂ := (hmem a).mp (List.mem_cons_self ..)
      have hb_in : b ∈ a :: t₁ := (hmem b).mpr (List.mem_cons_self ..)
      have hab : a = b := by
        simp only [List.mem_cons] at ha_in hb_in
        rcases ha_in with rfl | ha_t2
        · rfl
        · rcases hb_in with rfl | hb_t1
          · rfl
          · have := h2.1 a ha_t2; have := h1.1 b hb_t1; omega
      subst hab
      congr 1
      apply ih h1.2 h2.2
      intro x
      constructor
      · intro hx
        have hx' := (hmem x).mp (List.mem_cons_of_mem a hx)
        simp only [List.mem_cons] at hx'
        exact hx'.resolve_left (fun h => lt_irrefl a (h ▸ h1.1 x hx))
      · intro hx
        have hx' := (hmem x).mpr (List.mem_cons_of_mem a hx)
        simp only [List.mem_cons] at hx'
        exact hx'.resolve_left (fun h => lt_irrefl a (h ▸ h2.1 x hx))

lemma finset_sort_eq_of_pairwise_lt {A : Finset ℕ} {L : List ℕ}
    (hstrict : L.Pairwise (· < ·)) (hmem : ∀ x, x ∈ L ↔ x ∈ A) :
    A.sort (· ≤ ·) = L := by
  have hA_sorted : (A.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort A (· ≤ ·)
  have hA_nodup : (A.sort (· ≤ ·)).Nodup := Finset.sort_nodup A (· ≤ ·)
  have hA_strict : (A.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hA_sorted ⊢
    intro i j hi hj hij
    have hle := hA_sorted i j hi hj hij
    have hne : (A.sort (· ≤ ·))[i] ≠ (A.sort (· ≤ ·))[j] := fun h => by
      have := (List.Nodup.getElem_inj_iff hA_nodup).mp h; omega
    omega
  apply list_eq_of_pairwise_lt_of_mem_iff hA_strict hstrict
  intro x
  rw [Finset.mem_sort, hmem]

lemma AStar_sort_eq {s r : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    (AStar s r).sort (· ≤ ·) =
      (List.range (r - 1)).map (fun i => i * s / (r - 1)) ++ [s - 1] := by
  set L := (List.range (r - 1)).map (fun i => i * s / (r - 1)) ++ [s - 1]
  have hstrict : L.Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
      intro a b _ _ hab
      have hadd : b * s ≥ a * s + (r - 1) := by
        have : b * s ≥ (a + 1) * s := Nat.mul_le_mul_right s (by omega)
        have : (a + 1) * s = a * s + s := by ring
        omega
      have hdiv : (a * s + (r - 1)) / (r - 1) = a * s / (r - 1) + 1 :=
        Nat.add_div_right _ (by omega)
      have hle := Nat.div_le_div_right (c := r - 1) hadd
      omega
    · intro x hx y hy
      simp only [List.mem_singleton] at hy; subst hy
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have hlt : i * s < (s - 1) * (r - 1) := by
        have h1 : i * s ≤ (r - 2) * s := Nat.mul_le_mul_right s (by omega)
        have h2 : (r - 2) * s + 2 * s = r * s := by
          calc (r - 2) * s + 2 * s = (r - 2 + 2) * s := by ring
            _ = r * s := by rw [Nat.sub_add_cancel hr]
        have h3 : (s - 1) * (r - 1) + (r - 1) = s * (r - 1) := nat_sub_one_mul_add (by omega)
        have h4 : s * (r - 1) + s = s * r := by
          calc s * (r - 1) + s = s * (r - 1 + 1) := by ring
            _ = s * r := by rw [Nat.sub_add_cancel (by omega)]
        have h5 : r * s = s * r := mul_comm r s
        omega
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < r - 1)).mpr hlt
  apply finset_sort_eq_of_pairwise_lt hstrict
  intro x
  simp only [L, AStar, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]

lemma deltaVec_AStar_isSanderVec {s r : ℕ} (hr : 3 ≤ r) (hrs : r < s) :
    IsSanderVec (deltaVec (AStar s r)) := by
  set m := r - 1
  have hm : 2 ≤ m := by omega
  have hsort := AStar_sort_eq (by omega : 2 ≤ r) (by omega : r ≤ s)
  have hlen : (deltaVec (AStar s r)).length = m := by simp [deltaVec, hsort, m]
  have hget : ∀ i (hi : i < m),
      (deltaVec (AStar s r))[i]'(by rw [hlen]; exact hi) =
        if i + 1 < m then ((i + 1) * s) / m - (i * s) / m
        else (s - 1) - ((m - 1) * s) / m := by
    intro i hi
    unfold deltaVec
    simp only [hsort, List.getElem_zipWith]
    have hL : ∀ j (hj : j ≤ m),
        ((List.range m).map (fun k => k * s / m) ++ [s - 1])[j]'(by simp; omega) =
        if j < m then j * s / m else s - 1 := by
      intro j hj
      by_cases hjm : j < m
      · rw [List.getElem_append_left (by simp; omega)]; simp [hjm]
      · have hjeq : j = m := by omega
        subst hjeq
        rw [List.getElem_append_right (by simp)]; simp
    have htail : ∀ j (hj : j < m),
        (((List.range m).map (fun k => k * s / m) ++ [s - 1]).tail)[j]'(by simp; omega) =
        ((List.range m).map (fun k => k * s / m) ++ [s - 1])[j + 1]'(by simp; omega) := by
      intro j hj; simp [List.getElem_tail]
    rw [htail i hi, hL (i + 1) (by omega), hL i (by omega), ite_eq_left hi]
    split_ifs with hilast
    · rfl
    · rw [show i = m - 1 by omega]
  set q := s / m
  set u := s % m
  have hqu : s = q * m + u := (Nat.div_add_mod' s m).symm
  have hu_lt : u < m := Nat.mod_lt s (by omega)
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by omega)
  by_cases hu0 : u = 0
  · have hq2 : 2 ≤ q := by
      have : s = q * m := by omega
      have : m + 1 < q * m := by omega
      nlinarith
    right; left
    refine ⟨m, q, q - 1, hm, Or.inl (by omega), ?_⟩
    apply List.ext_getElem
    · rw [hlen]; simp; omega
    · intro i hi1 _
      rw [hlen] at hi1
      rw [hget i hi1]
      have hs_eq : s = q * m := by omega
      by_cases hilast : i + 1 < m
      · rw [ite_eq_left hilast, List.getElem_append_left (by simp; omega),
          List.getElem_replicate, hs_eq]
        rw [show (i + 1) * (q * m) = (i + 1) * q * m by ring,
            show i * (q * m) = i * q * m by ring,
            Nat.mul_div_cancel _ (by omega), Nat.mul_div_cancel _ (by omega)]
        have : (i + 1) * q = i * q + q := by ring
        omega
      · have hieq : i = m - 1 := by omega
        subst hieq
        rw [ite_eq_right (by omega : ¬ (m - 1 + 1 < m)), List.getElem_append_right (by simp)]
        simp only [List.length_replicate, Nat.sub_self, List.getElem_singleton]
        rw [hs_eq, show (m - 1) * (q * m) = (m - 1) * q * m by ring,
          Nat.mul_div_cancel _ (by omega)]
        have hmq : (m - 1) * q + q = q * m := by rw [nat_sub_one_mul_add (by omega), mul_comm]
        omega
  · by_cases hu1 : u = 1
    · left
      have hall : ∀ i (hi : i < m), (deltaVec (AStar s r))[i]'(by rw [hlen]; exact hi) = q := by
        intro i hi
        rw [hget i hi]
        have hs_eq : s = q * m + 1 := by omega
        have divide (k : ℕ) (hk : k < m) : (k * s) / m = k * q := by
          simpa only [mul_one, Nat.div_eq_of_lt hk, add_zero] using
            scaled_quotient (by omega : 0 < m) hs_eq k
        by_cases hilast : i + 1 < m
        · rw [ite_eq_left hilast, divide (i + 1) hilast, divide i hi, Nat.succ_mul]
          omega
        · rw [ite_eq_right hilast, divide (m - 1) (by omega)]
          have hmq : (m - 1) * q + q = q * m := by rw [nat_sub_one_mul_add (by omega), mul_comm]
          omega
      intro x hx y hy
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
      rw [hall i (by rwa [← hlen]), hall j (by rwa [← hlen])]
    · right; right; left
      refine ⟨q, m, u, by omega, hu_lt, ?_⟩
      apply List.ext_getElem
      · rw [hlen, List.length_map, wVec_length]
      · intro i hi1 _
        rw [hlen] at hi1
        rw [hget i hi1, List.getElem_map, wVec_getElem hi1]
        by_cases hilast : i + 1 < m
        · simp only [hilast, ↓reduceIte]
          rw [scaled_quotient (by omega : 0 < m) hqu (i + 1),
            scaled_quotient (by omega : 0 < m) hqu i]
          have : (i + 1) * q = i * q + q := by ring
          have : (i * u) / m ≤ ((i + 1) * u) / m :=
            Nat.div_le_div_right (Nat.mul_le_mul_right u (Nat.le_succ i))
          omega
        · simp only [hilast, ↓reduceIte, add_zero]
          have hdiv : ((m - 1) * s) / m = (m - 1) * q + (u - 1) := by
            apply nat_div_eq_of_mul_add (r := m - u) _ (by omega)
            have h2 : (m - 1) * u + u = m * u := nat_sub_one_mul_add (by omega)
            have h3 : (u - 1) * m + m = u * m := nat_sub_one_mul_add (by omega)
            have h1 : (m - 1) * u = (u - 1) * m + (m - u) := by
              have : m * u = u * m := mul_comm m u; omega
            rw [hqu, Nat.mul_add, ← Nat.mul_assoc, h1, Nat.add_mul]
            ac_rfl
          rw [hdiv]
          have hmq : (m - 1) * q + q = q * m := by rw [nat_sub_one_mul_add (by omega), mul_comm]
          omega

lemma deltaVec_R {s : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range s) :
    deltaVec (R s A) = (deltaVec A).reverse := by
  set L := A.sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort A (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup A (· ≤ ·)
  have hL_strict : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_sorted ⊢
    intro i j hi hj hij
    have hle := hL_sorted i j hi hj hij
    have hne : L[i] ≠ L[j] := fun h => by
      have := (List.Nodup.getElem_inj_iff hL_nodup).mp h; omega
    omega
  have hL_lt : ∀ x ∈ L, x < s := fun x hx =>
    Finset.mem_range.mp (hA ((Finset.mem_sort (· ≤ ·)).mp hx))
  have hsortR : (R s A).sort (· ≤ ·) = (L.map (fun i => s - 1 - i)).reverse := by
    have hrev_strict : ((L.map (fun i => s - 1 - i)).reverse).Pairwise (· < ·) := by
      rw [List.pairwise_reverse, List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ hL_strict
      intro a b ha hb hab
      have has := hL_lt a ha
      have hbs := hL_lt b hb
      omega
    apply finset_sort_eq_of_pairwise_lt hrev_strict
    intro x
    simp only [List.mem_reverse, List.mem_map, Finset.mem_sort, L]
    rw [mem_R_iff hA]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have his := Finset.mem_range.mp (hA hi)
      refine ⟨by omega, ?_⟩
      rwa [show s - 1 - (s - 1 - i) = i by omega]
    · rintro ⟨hxs, hmem⟩
      exact ⟨s - 1 - x, hmem, by omega⟩
  unfold deltaVec
  rw [hsortR]
  change List.zipWith (fun x y => y - x) (L.map (fun i => s - 1 - i)).reverse
      (L.map (fun i => s - 1 - i)).reverse.tail =
    (List.zipWith (fun x y => y - x) L L.tail).reverse
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_zipWith, List.length_reverse, List.length_map, List.length_tail,
      Nat.min_eq_right (Nat.sub_le _ _)] at hi1
    simp only [List.getElem_zipWith, List.getElem_reverse, List.getElem_tail, List.getElem_map,
      List.length_zipWith, List.length_tail, List.length_map,
      Nat.min_eq_right (Nat.sub_le _ _)]
    have h1 : L.length - 1 - (i + 1) = L.length - 1 - 1 - i := by omega
    have h2 : L.length - 1 - i = L.length - 1 - 1 - i + 1 := by omega
    have ha := hL_lt L[L.length - 1 - 1 - i] (List.getElem_mem _)
    have hb := hL_lt L[L.length - 1 - 1 - i + 1] (List.getElem_mem _)
    have hle : L[L.length - 1 - 1 - i]'(by omega) ≤ L[L.length - 1 - 1 - i + 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hL_sorted _ _ _ _ (by omega)
    have hc1 : L[L.length - 1 - (i + 1)]'(by omega) = L[L.length - 1 - 1 - i]'(by omega) := by
      congr 1
    have hc2 : L[L.length - 1 - i]'(by omega) = L[L.length - 1 - 1 - i + 1]'(by omega) := by
      congr 1
    rw [hc1, hc2]
    omega

/-! ### 9. Main theorems: Sander & Sander (2012) Conjecture 6.1 -/

/-- **Strengthened Sander & Sander (2012) Conjecture 6.1**:
For every `3 ≤ r < s`, every real `p ≥ 2`, and every minimizer `A ∈ Admissible s r` of `H p`,
if `Λ_j(δ(A))` exists and is unframed, then:
1. all earlier iterates `Λ_0(δ(A)), ..., Λ_{j-1}(δ(A))` are framed;
2. `Λ_{j+1}(δ(A))` is a singleton `[x]` (hence framed) and `Λ_{j+2}(δ(A)) = none`. -/
theorem sander_sander_conjecture_6_1_strong {s r : ℕ} (hr : 3 ≤ r) (hrs : r < s)
    {p : ℝ} (hp : 2 ≤ p) {A : Finset ℕ} (hA : Admissible s r A)
    (hmin : ∀ B : Finset ℕ, Admissible s r B → H p A ≤ H p B)
    {j : ℕ} {vj : List ℕ} (hj : lambdaIter j (deltaVec A) = some vj)
    (hunframed : ¬ isFramed vj) :
    (∀ i < j, ∃ vi, lambdaIter i (deltaVec A) = some vi ∧ isFramed vi) ∧
    (∃ x : ℕ, lambdaIter (j + 1) (deltaVec A) = some [x]) ∧
    lambdaIter (j + 2) (deltaVec A) = none := by
  have hclass := (theorem_T1 (by omega : 2 ≤ r) (by omega : r ≤ s) hp hA).mp hmin
  rcases hclass with rfl | rfl
  · exact IsSanderVec_conjecture_6_1 (deltaVec_AStar_isSanderVec hr hrs) hj hunframed
  · rw [deltaVec_R (AStar_admissible (by omega) (by omega)).1] at hj ⊢
    rw [lambdaIter_reverse] at hj
    cases h0 : lambdaIter j (deltaVec (AStar s r)) with
    | none => rw [h0] at hj; cases hj
    | some u =>
      rw [h0] at hj
      simp only [Option.map_some, Option.some.injEq] at hj
      subst hj
      have hunf_u : ¬ isFramed u := fun hu => hunframed ((isFramed_reverse u).mpr hu)
      rcases IsSanderVec_conjecture_6_1 (deltaVec_AStar_isSanderVec hr hrs) h0 hunf_u with
        ⟨hprev, ⟨x, hx⟩, hnone⟩
      refine ⟨?_, ⟨x, by simp [lambdaIter_reverse, hx]⟩, by simp [lambdaIter_reverse, hnone]⟩
      intro i hij
      rcases hprev i hij with ⟨vi, hvi, hfr⟩
      exact ⟨vi.reverse, by simp [lambdaIter_reverse, hvi], (isFramed_reverse vi).mpr hfr⟩

/-- **Sander & Sander (2012) Conjecture 6.1** (`arXiv:1205.4603`, Section 6, p. 22):
For every `3 ≤ r < s`, every real `p ≥ 2` (in particular every prime `p`), and every
energy-maximal exponent set `A ∈ Admissible s r`, if `Λ_j(δ(A))` exists and is unframed,
then `Λ_0(δ(A)), ..., Λ_{j-1}(δ(A))` are all framed. -/
theorem sander_sander_conjecture_6_1 {s r : ℕ} (hr : 3 ≤ r) (hrs : r < s)
    {p : ℝ} (hp : 2 ≤ p) {A : Finset ℕ} (hA : Admissible s r A)
    (hmin : ∀ B : Finset ℕ, Admissible s r B → H p A ≤ H p B)
    {j : ℕ} {vj : List ℕ} (hj : lambdaIter j (deltaVec A) = some vj)
    (hunframed : ¬ isFramed vj) :
    ∀ i < j, ∃ vi, lambdaIter i (deltaVec A) = some vi ∧ isFramed vi :=
  (sander_sander_conjecture_6_1_strong hr hrs hp hA hmin hj hunframed).1

end SturmianEnergy
