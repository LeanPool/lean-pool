/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Helpers for `marks_cuts_geometry`: the statement for `1 ≤ H`

The statement of `AhlbergHoffman.Strict.Improvement.marks_cuts_geometry` without the hypothesis `1 ≤
H` is false at `H = 0`:
the second conjunct
`‖ξ (c i) - ξ (mk i)‖ < H + 1` fails for `H = 0` when the last step of the walk before the mark has
length exactly `1`.
This file proves the statement with the hypothesis `1 ≤ H`, as `marks_cuts_geometry_of_one_le`.

The argument is deterministic and uses only the triangle inequality for the maximum norm together
with the minimality of
the marks and the maximality of the last preceding visits `e i`:

* a mark `mk (i + 1)` is at distance in `[K, K + 1)` from the preceding mark, and every earlier
vertex after `mk i`
  is within `K` of it (`norm_lt_before_mark`, `norm_mark_lt_add_one`, `norm_lt_between_marks`);
* the last preceding visit `e` of the boundary of the `H`-square of the mark `M` is within `H + 1`
of it, and every vertex
  of the terminal arc `e ≤ k ≤ M` is within `H + 1` of `M` (`norm_last_lt`, `norm_lt_near_mark`).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.MarksCutsGeometryAux

/-- The triangle inequality for the displacements of a walk. -/
theorem norm_sub_triangle (ξ : ℕ → Fin 2 → ℝ) (a b c : ℕ) :
    ‖ξ a - ξ c‖ ≤ ‖ξ a - ξ b‖ + ‖ξ b - ξ c‖ :=
  norm_sub_le_norm_sub_add_norm_sub (ξ a) (ξ b) (ξ c)

/-- Every vertex from a mark up to (but excluding) the next mark is within `R` of the mark. -/
theorem norm_lt_before_mark {ξ : ℕ → Fin 2 → ℝ} {len m n : ℕ} {R : ℝ} (hR : 0 < R)
    (hn : IsLeast {k | m < k ∧ k ≤ len ∧ R ≤ ‖ξ k - ξ m‖} n) {k : ℕ} (hmk : m ≤ k) (hkn : k < n) :
    ‖ξ k - ξ m‖ < R := by
  rcases hmk.eq_or_lt with h | hlt
  · subst h
    simpa using hR
  · by_contra hge
    rw [not_lt] at hge
    have := hn.2 ⟨hlt, hkn.le.trans hn.1.2.1, hge⟩
    omega

/-- The next mark is at distance less than `R + 1` from the mark, as the steps have length at most
`1`.
-/
theorem norm_mark_lt_add_one {ξ : ℕ → Fin 2 → ℝ} {len m n : ℕ} {R : ℝ}
    (hstep : ∀ k, k < len → ‖ξ (k + 1) - ξ k‖ ≤ 1) (hR : 0 < R)
    (hn : IsLeast {k | m < k ∧ k ≤ len ∧ R ≤ ‖ξ k - ξ m‖} n) :
    ‖ξ n - ξ m‖ < R + 1 := by
  have hmn : m < n := hn.1.1
  have hnl : n ≤ len := hn.1.2.1
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h1 := hstep j (by omega)
  have h2 := norm_lt_before_mark hR hn (k := j) (by omega) (by omega)
  have h3 := norm_sub_triangle ξ (j + 1) j m
  linarith

/-- Every vertex from a mark up to and including the next mark is within `R + 1` of the mark. -/
theorem norm_lt_between_marks {ξ : ℕ → Fin 2 → ℝ} {len m n : ℕ} {R : ℝ}
    (hstep : ∀ k, k < len → ‖ξ (k + 1) - ξ k‖ ≤ 1) (hR : 0 < R)
    (hn : IsLeast {k | m < k ∧ k ≤ len ∧ R ≤ ‖ξ k - ξ m‖} n) {k : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    ‖ξ k - ξ m‖ < R + 1 := by
  rcases hkn.eq_or_lt with h | hlt
  · subst h
    exact norm_mark_lt_add_one hstep hR hn
  · have := norm_lt_before_mark hR hn hmk hlt
    linarith

/-- A vertex after the last preceding visit `e` and before the mark `M` is within `H` of the mark.
-/
theorem norm_lt_after_last {ξ : ℕ → Fin 2 → ℝ} {M e : ℕ} {H : ℝ}
    (he : IsGreatest {k | k < M ∧ H ≤ ‖ξ k - ξ M‖} e) {k : ℕ} (hek : e < k) (hkM : k < M) :
    ‖ξ k - ξ M‖ < H := by
  by_contra hge
  rw [not_lt] at hge
  have := he.2 ⟨hkM, hge⟩
  omega

/-- The last preceding visit `e` is within `H + 1` of the mark `M`, as the step after it is short
and the next vertex
(if it is not `M`) is within `H` of `M`. -/
theorem norm_last_lt {ξ : ℕ → Fin 2 → ℝ} {len M e : ℕ} {H : ℝ}
    (hstep : ∀ k, k < len → ‖ξ (k + 1) - ξ k‖ ≤ 1) (hH : 0 < H) (hMl : M ≤ len)
    (he : IsGreatest {k | k < M ∧ H ≤ ‖ξ k - ξ M‖} e) :
    ‖ξ e - ξ M‖ < 1 + H := by
  have heM : e < M := he.1.1
  have h1 : ‖ξ e - ξ (e + 1)‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact hstep e (by omega)
  have h3 := norm_sub_triangle ξ e (e + 1) M
  have hsucc : e + 1 ≤ M := heM
  rcases hsucc.eq_or_lt with h | h
  · have h4 : ‖ξ (e + 1) - ξ M‖ = 0 := by
      rw [h]
      simp
    linarith
  · have h4 := norm_lt_after_last he (k := e + 1) (by omega) h
    linarith

/-- Every vertex of the terminal arc `e ≤ k ≤ M` is within `H + 1` of the mark `M`, if `0 < H`. -/
theorem norm_lt_near_mark {ξ : ℕ → Fin 2 → ℝ} {len M e : ℕ} {H : ℝ}
    (hstep : ∀ k, k < len → ‖ξ (k + 1) - ξ k‖ ≤ 1) (hH : 0 < H) (hMl : M ≤ len)
    (he : IsGreatest {k | k < M ∧ H ≤ ‖ξ k - ξ M‖} e) {k : ℕ} (hek : e ≤ k) (hkM : k ≤ M) :
    ‖ξ k - ξ M‖ < H + 1 := by
  rcases hkM.eq_or_lt with h | hlt
  · subst h
    simp only [sub_self, norm_zero]
    linarith
  · rcases hek.eq_or_lt with h' | hgt
    · subst h'
      have := norm_last_lt hstep hH hMl he
      linarith
    · have := norm_lt_after_last he hgt hlt
      linarith

/-- Marks at first exits and cuts in the terminal arcs: displacement and diameter bounds (Part V,
Section 7.3), for `1 ≤ H`.

This is the statement of `AhlbergHoffman.Strict.Improvement.marks_cuts_geometry`, which needs the
  hypothesis `1 ≤ H`
(without it the statement is false at `H = 0`). -/
theorem marks_cuts_geometry_of_one_le (K H : ℕ) (hHK : 4 * H + 8 ≤ K) (hH : 1 ≤ H)
    (ξ : ℕ → Fin 2 → ℝ) (len : ℕ) (hstep : ∀ k, k < len → ‖ξ (k + 1) - ξ k‖ ≤ 1)
    (r : ℕ) (mk : ℕ → ℕ) (hm0 : mk 0 = 0)
    (hmk : ∀ i, i < r →
      IsLeast {k | mk i < k ∧ k ≤ len ∧ (K : ℝ) ≤ ‖ξ k - ξ (mk i)‖} (mk (i + 1)))
    (e c : ℕ → ℕ)
    (he : ∀ i, 1 ≤ i → i ≤ r →
      IsGreatest {k | k < mk i ∧ (H : ℝ) ≤ ‖ξ k - ξ (mk i)‖} (e i))
    (hc : ∀ i, 1 ≤ i → i ≤ r → e i ≤ c i ∧ c i ≤ mk i) :
    (∀ i, 1 ≤ i → i ≤ r → mk (i - 1) < e i) ∧
    (∀ i, 1 ≤ i → i ≤ r → ‖ξ (c i) - ξ (mk i)‖ < (H : ℝ) + 1) ∧
    (∀ i, 1 ≤ i → i < r →
      (K : ℝ) / 2 ≤ ‖ξ (c (i + 1)) - ξ (c i)‖ ∧ ‖ξ (c (i + 1)) - ξ (c i)‖ ≤ 2 * (K : ℝ)) ∧
    (∀ i, 1 ≤ i → i < r → ∀ k, c i ≤ k → k ≤ c (i + 1) →
      ‖ξ k - ξ (c i)‖ ≤ (K : ℝ) + 2 * (H : ℝ) + 2) := by
  have hKpos : (0 : ℝ) < K := by
    have : 0 < K := by omega
    exact_mod_cast this
  have hHpos : (0 : ℝ) < H := by
    have : 0 < H := by omega
    exact_mod_cast this
  have hHK' : 4 * (H : ℝ) + 8 ≤ K := by exact_mod_cast hHK
  -- the marks up to `mk r` lie below `len`
  have hmk_le : ∀ i, i ≤ r → mk i ≤ len := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | hpos
    · subst h
      rw [hm0]
      exact Nat.zero_le _
    · have := (hmk (i - 1) (by omega)).1.2.1
      rwa [show i - 1 + 1 = i by omega] at this
  -- conjunct 2: the cuts are within `H + 1` of their marks
  have h2 : ∀ i, 1 ≤ i → i ≤ r → ‖ξ (c i) - ξ (mk i)‖ < (H : ℝ) + 1 := by
    intro i hi1 hir
    exact norm_lt_near_mark hstep hHpos (hmk_le i hir) (he i hi1 hir) (hc i hi1 hir).1 (hc i hi1
    hir).2
  -- conjunct 1: the terminal arcs follow the preceding marks
  have h1 : ∀ i, 1 ≤ i → i ≤ r → mk (i - 1) < e i := by
    intro i hi1 hi2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hleast := hmk j (by omega)
    have hge : (K : ℝ) ≤ ‖ξ (mk (j + 1)) - ξ (mk j)‖ := hleast.1.2.2
    have hlt : mk j < mk (j + 1) := hleast.1.1
    have heG := he (j + 1) hi1 hi2
    have hmem : mk j ∈ {k | k < mk (j + 1) ∧ (H : ℝ) ≤ ‖ξ k - ξ (mk (j + 1))‖} := by
      refine ⟨hlt, ?_⟩
      rw [norm_sub_rev]
      linarith
    have hle : mk j ≤ e (j + 1) := heG.2 hmem
    rcases hle.eq_or_lt with heq | hlt'
    · exfalso
      have := norm_last_lt hstep hHpos (hmk_le (j + 1) hi2) heG
      rw [← heq, norm_sub_rev] at this
      linarith
    · exact hlt'
  -- conjunct 3: displacement between consecutive cuts
  have h3 : ∀ i, 1 ≤ i → i < r →
      (K : ℝ) / 2 ≤ ‖ξ (c (i + 1)) - ξ (c i)‖ ∧ ‖ξ (c (i + 1)) - ξ (c i)‖ ≤ 2 * (K : ℝ) := by
    intro i hi1 hir
    have hleast := hmk i hir
    have hgeK : (K : ℝ) ≤ ‖ξ (mk (i + 1)) - ξ (mk i)‖ := hleast.1.2.2
    have hltK := norm_mark_lt_add_one hstep hKpos hleast
    have hA := h2 i hi1 hir.le
    have hB := h2 (i + 1) (by omega) hir
    have hA' : ‖ξ (mk i) - ξ (c i)‖ < (H : ℝ) + 1 := by
      rw [norm_sub_rev]
      exact hA
    have hB' : ‖ξ (mk (i + 1)) - ξ (c (i + 1))‖ < (H : ℝ) + 1 := by
      rw [norm_sub_rev]
      exact hB
    have T1 := norm_sub_triangle ξ (mk (i + 1)) (c i) (mk i)
    have T2 := norm_sub_triangle ξ (mk (i + 1)) (c (i + 1)) (c i)
    have T3 := norm_sub_triangle ξ (c (i + 1)) (mk (i + 1)) (c i)
    have T4 := norm_sub_triangle ξ (mk (i + 1)) (mk i) (c i)
    constructor
    · linarith
    · linarith
  -- conjunct 4: the piece between consecutive cuts stays within `K + 2H + 2` of the first cut
  have h4 : ∀ i, 1 ≤ i → i < r → ∀ k, c i ≤ k → k ≤ c (i + 1) →
      ‖ξ k - ξ (c i)‖ ≤ (K : ℝ) + 2 * (H : ℝ) + 2 := by
    intro i hi1 hir k hk1 hk2
    have hleast := hmk i hir
    have hA := h2 i hi1 hir.le
    have hA' : ‖ξ (mk i) - ξ (c i)‖ < (H : ℝ) + 1 := by
      rw [norm_sub_rev]
      exact hA
    have hci := hc i hi1 hir.le
    have hci1 := hc (i + 1) (by omega) hir
    have T := norm_sub_triangle ξ k (mk i) (c i)
    rcases le_total k (mk i) with hkm | hkm
    · have := norm_lt_near_mark hstep hHpos (hmk_le i hir.le) (he i hi1 hir.le)
        (hci.1.trans hk1) hkm
      linarith
    · have hk3 : k ≤ mk (i + 1) := hk2.trans hci1.2
      have := norm_lt_between_marks hstep hKpos hleast hkm hk3
      linarith
  exact ⟨h1, h2, h3, h4⟩

end AhlbergHoffman.Strict.Improvement.MarksCutsGeometryAux
