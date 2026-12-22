/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import LeanPool.KalaiD5.Rigidity.SignChanges

/-!
# The local sign lemma: linear-algebra core

* `even_cyclicSignChanges`: the number of cyclic sign changes is even.
* `four_le_cyclicSignChanges`: vectors `r` in convex cyclic position (hypothesis (a) below, for an
  alternating trilinear form `Ω`) carrying an equilibrium `c` that is not supported in one "face"
  have at least four cyclic sign changes, for every sign pattern `s` that agrees with `c` where `c ≠
  0`.

The proof: `n ≥ 3`; hypothesis (a) for permuted triples
(`exists_face_of_omega_eq_zero`); the symmetry `(c, s) ↦ (-c, !s)` (in `false_of_sign_pattern`);
and the cases of zero and of two sign changes, both via a functional `Ω(r_u, r_w, ·)`
(`false_of_forall_nonneg`).
-/

@[expose] public section

namespace KalaiD5

open Finset

/-! ### Parity -/

/-- The number of cyclic sign changes of `s : Fin n → Bool` is even: modulo `2`, the indicator of
`s i ≠ s (i + 1)` is the sum of the indicators of `s i` and `s (i + 1)`, and summing over the cycle
counts every `s i` twice. -/
theorem even_cyclicSignChanges {n : ℕ} [NeZero n] (s : Fin n → Bool) :
    Even (cyclicSignChanges s) := by
  rw [← ZMod.natCast_eq_zero_iff_even, cyclicSignChanges, Finset.card_filter]
  push_cast
  set f : Fin n → ZMod 2 := fun i => if s i then 1 else 0 with hf
  have hind : ∀ a b : Bool, ((if a ≠ b then 1 else 0 : ZMod 2)) =
      (if a then 1 else 0) + (if b then 1 else 0) := by decide
  have hshift : ∑ i : Fin n, f (i + 1) = ∑ i : Fin n, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f
  simp_rw [hind]
  rw [Finset.sum_add_distrib]
  change ∑ i, f i + ∑ i, f (i + 1) = 0
  rw [hshift, ← two_mul]
  exact zero_mul _

/-! ### Alternating trilinear forms on three explicit vectors -/

section Alternating

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Ω : V [⋀^Fin 3]→ₗ[ℝ] ℝ)

private lemma omega_swap01 (a b c : V) : Ω ![a, b, c] = -Ω ![b, a, c] := by
  rw [← Ω.map_swap ![b, a, c] (show (0 : Fin 3) ≠ 1 by decide)]
  congr 1
  ext k
  fin_cases k <;> rfl

private lemma omega_swap12 (a b c : V) : Ω ![a, b, c] = -Ω ![a, c, b] := by
  rw [← Ω.map_swap ![a, c, b] (show (1 : Fin 3) ≠ 2 by decide)]
  congr 1
  ext k
  fin_cases k <;> rfl

/-- A cyclic rotation is an even permutation and does not change `Ω`. -/
private lemma omega_rotate (a b c : V) : Ω ![a, b, c] = Ω ![b, c, a] := by
  rw [omega_swap01, omega_swap12, neg_neg]

private lemma omega_eq_zero_left (a b : V) : Ω ![a, b, a] = 0 :=
  Ω.map_eq_zero_of_eq ![a, b, a] (i := 0) (j := 2) rfl (by decide)

private lemma omega_eq_zero_right (a b : V) : Ω ![a, b, b] = 0 :=
  Ω.map_eq_zero_of_eq ![a, b, b] (i := 1) (j := 2) rfl (by decide)

/-- `Ω(a, b, ·)` is linear. -/
private lemma omega_sum {ι : Type*} (a b : V) (t : Finset ι) (c : ι → ℝ) (r : ι → V) :
    Ω ![a, b, ∑ i ∈ t, c i • r i] = ∑ i ∈ t, c i * Ω ![a, b, r i] := by
  have hL : ∀ x, Ω.toMultilinearMap.toLinearMap ![a, b, 0] 2 x = Ω ![a, b, x] := fun x => by
    simp only [MultilinearMap.toLinearMap_apply, AlternatingMap.coe_multilinearMap]
    congr 1
    ext k
    fin_cases k <;> rfl
  simp only [← hL, map_sum, map_smul, smul_eq_mul]

end Alternating

/-! ### The core argument -/

section Core

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} [NeZero n]
  {r : Fin n → V} {Ω : V [⋀^Fin 3]→ₗ[ℝ] ℝ} {faces : Set (Set (Fin n))}

omit [NeZero n] in
/-- Hypothesis (a) of the local sign lemma for an arbitrary triple of distinct indices: if
`Ω(r_i, r_j, r_k) = 0` then some face contains `i, j, k` (sort the triple; a permutation changes
`Ω` at most by a sign). -/
private lemma exists_face_of_omega_eq_zero
    (hpos : ∀ i j k : Fin n, i < j → j < k → 0 ≤ Ω ![r i, r j, r k] ∧
      (Ω ![r i, r j, r k] = 0 → ∃ F ∈ faces, i ∈ F ∧ j ∈ F ∧ k ∈ F))
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h0 : Ω ![r i, r j, r k] = 0) :
    ∃ F ∈ faces, i ∈ F ∧ j ∈ F ∧ k ∈ F := by
  have h1 := omega_swap01 Ω (r i) (r j) (r k)
  have h2 := omega_swap12 Ω (r i) (r j) (r k)
  have h3 := omega_rotate Ω (r i) (r j) (r k)
  have h4 := omega_rotate Ω (r j) (r k) (r i)
  have h5 := omega_swap01 Ω (r j) (r k) (r i)
  rcases lt_or_gt_of_ne hij with hij' | hij' <;> rcases lt_or_gt_of_ne hik with hik' | hik' <;>
    rcases lt_or_gt_of_ne hjk with hjk' | hjk'
  · exact (hpos i j k hij' hjk').2 h0
  · obtain ⟨F, hF, hi, hk, hj⟩ := (hpos i k j hik' hjk').2 (by linarith)
    exact ⟨F, hF, hi, hj, hk⟩
  · exact absurd (hij'.trans hjk') (not_lt.2 hik'.le)
  · obtain ⟨F, hF, hk, hi, hj⟩ := (hpos k i j hik' hij').2 (by linarith)
    exact ⟨F, hF, hi, hj, hk⟩
  · obtain ⟨F, hF, hj, hi, hk⟩ := (hpos j i k hij' hik').2 (by linarith)
    exact ⟨F, hF, hi, hj, hk⟩
  · exact absurd (hik'.trans hjk') (not_lt.2 hij'.le)
  · obtain ⟨F, hF, hj, hk, hi⟩ := (hpos j k i hjk' hik').2 (by linarith)
    exact ⟨F, hF, hi, hj, hk⟩
  · obtain ⟨F, hF, hk, hj, hi⟩ := (hpos k j i hjk' hij').2 (by linarith)
    exact ⟨F, hF, hi, hj, hk⟩

/-- The common step of the zero- and two-change cases: if every term `c_j Ω(r_u, r_w, r_j)` is
nonnegative, the hypotheses are contradictory. The terms sum to `Ω(r_u, r_w, ∑ c_j r_j) = 0`, so
each vanishes; a stressed `j ∉ {u, w}` then puts the whole support in the unique face through
`u, w`, and otherwise `c_u r_u + c_w r_w = 0` forces `c = 0`. -/
private lemma false_of_forall_nonneg (c : Fin n → ℝ) (hc : ∑ i, c i • r i = 0)
    (h3 : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → Ω ![r i, r j, r k] = 0 →
      ∃ F ∈ faces, i ∈ F ∧ j ∈ F ∧ k ∈ F)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![r i, r j])
    (huniq : ∀ F ∈ faces, ∀ G ∈ faces, ∀ i j, i ≠ j → i ∈ F → j ∈ F → i ∈ G → j ∈ G → F = G)
    (hcons : ∀ i, ∃ F ∈ faces, i ∈ F ∧ i + 1 ∈ F)
    (hnotflat : ¬ ∃ F ∈ faces, ∀ i, c i ≠ 0 → i ∈ F)
    {u w : Fin n} (huw : u ≠ w) (hnn : ∀ j, 0 ≤ c j * Ω ![r u, r w, r j]) : False := by
  have hsum : ∑ j, c j * Ω ![r u, r w, r j] = 0 := by
    rw [← omega_sum, hc]
    exact Ω.map_coord_zero (2 : Fin 3) rfl
  have hzero : ∀ j, c j ≠ 0 → Ω ![r u, r w, r j] = 0 := fun j hj =>
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1 hsum j
      (mem_univ j))).resolve_left hj
  by_cases hex : ∃ j, j ≠ u ∧ j ≠ w ∧ c j ≠ 0
  · obtain ⟨j, hju, hjw, hcj⟩ := hex
    obtain ⟨F, hF, huF, hwF, -⟩ := h3 u w j huw hju.symm hjw.symm (hzero j hcj)
    refine hnotflat ⟨F, hF, fun i hi => ?_⟩
    by_cases hiu : i = u
    · exact hiu ▸ huF
    by_cases hiw : i = w
    · exact hiw ▸ hwF
    obtain ⟨G, hG, huG, hwG, hiG⟩ :=
      h3 u w i huw (Ne.symm hiu) (Ne.symm hiw) (hzero i hi)
    rwa [huniq F hF G hG u w huw huF hwF huG hwG]
  · push Not at hex
    have h2 : c u • r u + c w • r w = 0 := by
      rw [← hc, Fintype.sum_eq_add u w huw fun x hx => by rw [hex x hx.1 hx.2, zero_smul]]
    obtain ⟨hu0, hw0⟩ := LinearIndependent.pair_iff.1 (hind u w huw) _ _ h2
    obtain ⟨F, hF, -⟩ := hcons u
    refine hnotflat ⟨F, hF, fun i hi => absurd ?_ hi⟩
    by_cases hiu : i = u
    · rwa [hiu]
    by_cases hiw : i = w
    · rwa [hiw]
    exact hex i hiu hiw

/-- The sign step, with the symmetry `(c, s) ↦ (-c, !s)`: if `Ω(r_u, r_w, r_j)` is `≥ 0` where
`s j = b` and `≤ 0` where `s j ≠ b`, the hypotheses are contradictory. For `b = true` every term
`c_j Ω(r_u, r_w, r_j)` is nonnegative; for `b = false` the same holds for `-c`. -/
private lemma false_of_sign_pattern (c : Fin n → ℝ) (hc : ∑ i, c i • r i = 0)
    (h3 : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → Ω ![r i, r j, r k] = 0 →
      ∃ F ∈ faces, i ∈ F ∧ j ∈ F ∧ k ∈ F)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![r i, r j])
    (huniq : ∀ F ∈ faces, ∀ G ∈ faces, ∀ i j, i ≠ j → i ∈ F → j ∈ F → i ∈ G → j ∈ G → F = G)
    (hcons : ∀ i, ∃ F ∈ faces, i ∈ F ∧ i + 1 ∈ F)
    (hnotflat : ¬ ∃ F ∈ faces, ∀ i, c i ≠ 0 → i ∈ F)
    (s : Fin n → Bool) (hs : ∀ i, c i ≠ 0 → s i = decide (0 < c i)) (b : Bool)
    {u w : Fin n} (huw : u ≠ w)
    (hℓ : ∀ j, (s j = b → 0 ≤ Ω ![r u, r w, r j]) ∧ (s j ≠ b → Ω ![r u, r w, r j] ≤ 0)) :
    False := by
  have hT : ∀ j, s j = true → 0 ≤ c j := fun j hj => by
    by_contra hneg
    have := hs j (by linarith [not_le.1 hneg])
    rw [hj, eq_comm, decide_eq_true_iff] at this
    linarith
  have hF : ∀ j, s j = false → c j ≤ 0 := fun j hj => by
    by_contra hpos
    have := hs j (by linarith [not_le.1 hpos])
    rw [hj, eq_comm, decide_eq_false_iff_not] at this
    exact this (not_le.1 hpos)
  cases b
  · refine false_of_forall_nonneg (-c) (by simp [neg_smul, hc]) h3 hind huniq hcons
      (by simpa using hnotflat) huw fun j => ?_
    rw [Pi.neg_apply]
    cases hsj : s j
    · have := (hℓ j).1 hsj
      nlinarith [hF j hsj]
    · have := (hℓ j).2 (by simp [hsj])
      nlinarith [hT j hsj]
  · refine false_of_forall_nonneg c hc h3 hind huniq hcons hnotflat huw fun j => ?_
    cases hsj : s j
    · have := (hℓ j).2 (by simp [hsj])
      nlinarith [hF j hsj]
    · have := (hℓ j).1 hsj
      nlinarith [hT j hsj]

end Core

/-! ### Sign patterns with at most two cyclic changes -/

section Cyclic

/-- A Boolean sequence that does not change on `[a, b]` is constant there. -/
private lemma bool_eq_of_steps {g : ℕ → Bool} {a b : ℕ}
    (h : ∀ k, a ≤ k → k < b → g k = g (k + 1)) {k : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    g k = g a := by
  induction k, hak using Nat.le_induction with
  | base => rfl
  | succ k hak ih => rw [← h k hak (by omega), ih (by omega)]

open Fin.NatCast in
/-- A cyclic sequence without sign changes is constant. -/
private lemma eq_zero_of_forall_eq_succ {n : ℕ} [NeZero n] {s : Fin n → Bool}
    (h : ∀ i, s i = s (i + 1)) (j : Fin n) : s j = s 0 := by
  have := bool_eq_of_steps (g := fun k : ℕ => s (k : Fin n)) (a := 0) (b := j)
    (fun k _ _ => by simp only [Nat.cast_succ]; exact h _) (Nat.zero_le _) le_rfl
  simpa only [Fin.cast_val_eq_self, Nat.cast_zero] using this

open Fin.NatCast in
/-- A cyclic sequence whose only sign changes are at `u < w`, and which changes at `u`, takes its
value at `0` exactly outside the cyclic interval `(u, w]`. -/
private lemma eq_zero_iff_of_two_changes {n : ℕ} [NeZero n] {s : Fin n → Bool} {u w : Fin n}
    (huw : u < w) (h : ∀ i, i ≠ u → i ≠ w → s i = s (i + 1)) (hu : s u ≠ s (u + 1))
    (j : Fin n) : s j = s 0 ↔ j ≤ u ∨ w < j := by
  set g : ℕ → Bool := fun k => s (k : Fin n) with hg
  have huw' : u.val < w.val := huw
  have hw := w.isLt
  have hstep : ∀ k, k < n → k ≠ u.val → k ≠ w.val → g k = g (k + 1) := fun k hk hku hkw => by
    have hku' : (k : Fin n) ≠ u := fun e => hku (by rw [← e, Fin.val_cast_of_lt hk])
    have hkw' : (k : Fin n) ≠ w := fun e => hkw (by rw [← e, Fin.val_cast_of_lt hk])
    simp only [hg, Nat.cast_succ]
    exact h _ hku' hkw'
  have hA : ∀ k, k ≤ u.val → g k = g 0 := fun k hk =>
    bool_eq_of_steps (fun k _ hk' => hstep k (by omega) (by omega) (by omega)) (Nat.zero_le k) hk
  have hB : ∀ k, u.val + 1 ≤ k → k ≤ w.val → g k = g (u.val + 1) := fun k hk1 hk2 =>
    bool_eq_of_steps (fun k h1 h2 => hstep k (by omega) (by omega) (by omega)) hk1 hk2
  have hC : ∀ k, w.val + 1 ≤ k → k ≤ n → g k = g (w.val + 1) := fun k hk1 hk2 =>
    bool_eq_of_steps (fun k h1 h2 => hstep k h2 (by omega) (by omega)) hk1 hk2
  have hgj : g j.val = s j := by simp only [hg, Fin.cast_val_eq_self]
  have hg0 : g 0 = s 0 := by simp only [hg, Nat.cast_zero]
  have hgn : g n = s 0 := by simp only [hg, Fin.natCast_self]
  have hgu : g (u.val + 1) ≠ g 0 := by
    rw [← hA u.val le_rfl]
    simpa only [hg, Nat.cast_succ, Fin.cast_val_eq_self] using hu.symm
  rw [Fin.le_def, Fin.lt_def]
  constructor
  · intro hj
    by_contra hcon
    push Not at hcon
    rw [← hgj, ← hg0, hB _ (by omega) hcon.2] at hj
    exact hgu hj
  · rintro (hj | hj)
    · rw [← hgj, ← hg0, hA _ hj]
    · rw [← hgj, ← hgn, hC _ (by omega) (by omega), hC n (by omega) le_rfl]

end Cyclic

/-! ### The local sign lemma -/

/-- **The local sign lemma.** Let `r : Fin n → V` and `c : Fin n → ℝ` with
`∑ i, c i • r i = 0`, `Ω` an alternating trilinear form and `faces` a family of index sets, such
that (a) `Ω(r_i, r_j, r_k) ≥ 0` for `i < j < k`, with equality only if some face contains `i, j, k`;
(b) `r_i, r_j` are linearly independent for `i ≠ j`; (c) two distinct indices lie in at most one
face; (d) each cyclically consecutive pair `i, i + 1` lies in some face; (e) no face contains every
index `i` with `c i ≠ 0`. Then every `s : Fin n → Bool` with `s i = [0 < c i]` whenever `c i ≠ 0`
has at least four cyclic sign changes. -/
theorem four_le_cyclicSignChanges {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} [NeZero n]
    (r : Fin n → V) (c : Fin n → ℝ) (hc : ∑ i, c i • r i = 0)
    (Ω : V [⋀^Fin 3]→ₗ[ℝ] ℝ) (faces : Set (Set (Fin n)))
    (hpos : ∀ i j k : Fin n, i < j → j < k → 0 ≤ Ω ![r i, r j, r k] ∧
      (Ω ![r i, r j, r k] = 0 → ∃ F ∈ faces, i ∈ F ∧ j ∈ F ∧ k ∈ F))
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![r i, r j])
    (huniq : ∀ F ∈ faces, ∀ G ∈ faces, ∀ i j, i ≠ j → i ∈ F → j ∈ F → i ∈ G → j ∈ G → F = G)
    (hcons : ∀ i, ∃ F ∈ faces, i ∈ F ∧ i + 1 ∈ F)
    (hnotflat : ¬ ∃ F ∈ faces, ∀ i, c i ≠ 0 → i ∈ F)
    (s : Fin n → Bool) (hs : ∀ i, c i ≠ 0 → s i = decide (0 < c i)) :
    4 ≤ cyclicSignChanges s := by
  -- (1) `n ≥ 3`: otherwise the face through `0, 0 + 1` given by (d) contains every index.
  have hn : 3 ≤ n := by
    by_contra hn
    obtain ⟨F, hF, h0, h1⟩ := hcons 0
    refine hnotflat ⟨F, hF, fun i _ => ?_⟩
    have : i = 0 ∨ i = 0 + 1 := by
      rw [zero_add]
      rcases (by have := NeZero.pos n; omega : n = 1 ∨ n = 2) with rfl | rfl <;>
        fin_cases i <;> simp
    rcases this with rfl | rfl <;> assumption
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  -- (2) Hypothesis (a), with its equality clause, for permuted triples.
  have h3 := fun i j k hij hik hjk h0 =>
    exists_face_of_omega_eq_zero (Ω := Ω) (faces := faces) hpos (i := i) (j := j) (k := k)
      hij hik hjk h0
  have hsign := false_of_sign_pattern c hc h3 hind huniq hcons hnotflat s hs
  -- (3) By parity it suffices to exclude zero and two sign changes.
  by_contra hlt
  have h02 : cyclicSignChanges s = 0 ∨ cyclicSignChanges s = 2 := by
    obtain ⟨k, hk⟩ := even_cyclicSignChanges s
    omega
  have hmem : ∀ i, i ∈ univ.filter (fun i : Fin (m + 3) => s i ≠ s (i + 1)) ↔
      s i ≠ s (i + 1) := fun i => by simp
  rcases h02 with h0 | h2
  · -- (4) No change: `s` is constant; use `Ω(r_0, r_1, ·)`.
    rw [cyclicSignChanges, Finset.card_eq_zero] at h0
    have hall : ∀ i, s i = s (i + 1) := fun i => by
      by_contra hi
      simpa [h0] using (hmem i).2 hi
    refine hsign (s 0) (u := 0) (w := 1) (by simp) fun j =>
      ⟨fun _ => ?_, fun hj => absurd (eq_zero_of_forall_eq_succ hall j) hj⟩
    by_cases hj0 : j = 0
    · rw [hj0]
      exact (omega_eq_zero_left Ω _ _).ge
    by_cases hj1 : j = 1
    · rw [hj1]
      exact (omega_eq_zero_right Ω _ _).ge
    refine (hpos 0 1 j (by simp) ?_).1
    rw [Fin.lt_def]
    rw [Fin.ext_iff] at hj0 hj1
    simp only [Fin.val_zero, Fin.val_one] at hj0 hj1 ⊢
    omega
  · -- (5) Two changes, at `u < w`: use `Ω(r_u, r_w, ·)`.
    rw [cyclicSignChanges, Finset.card_eq_two] at h2
    obtain ⟨x, y, hxy, hxy'⟩ := h2
    have hch : ∀ i, s i ≠ s (i + 1) ↔ i = x ∨ i = y := fun i => by
      rw [← hmem, hxy']
      simp
    have key : ∀ u w : Fin (m + 3), u < w → (∀ i, s i ≠ s (i + 1) ↔ i = u ∨ i = w) → False := by
      intro u w huw hch
      have hsw := eq_zero_iff_of_two_changes huw
        (fun i hiu hiw => by by_contra hi; rcases (hch i).1 hi with h | h <;> contradiction)
        ((hch u).2 (Or.inl rfl))
      refine hsign (s 0) huw.ne fun j => ⟨fun hj => ?_, fun hj => ?_⟩
      · rcases (hsw j).1 hj with hju | hwj
        · rcases hju.lt_or_eq with hju | rfl
          · rw [← omega_rotate Ω (r j) (r u) (r w)]
            exact (hpos j u w hju huw).1
          · exact (omega_eq_zero_left Ω _ _).ge
        · exact (hpos u w j huw hwj).1
      · have hj' : u < j ∧ j ≤ w := by
          rw [Ne, hsw] at hj
          push Not at hj
          exact hj
        rcases hj'.2.lt_or_eq with hjw | rfl
        · rw [omega_swap12]
          exact neg_nonpos.2 (hpos u j w hj'.1 hjw).1
        · exact (omega_eq_zero_right Ω _ _).le
    rcases lt_or_gt_of_ne hxy with hlt' | hlt'
    · exact key x y hlt' hch
    · exact key y x hlt' fun i => (hch i).trans or_comm

end KalaiD5
