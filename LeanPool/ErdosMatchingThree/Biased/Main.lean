/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Biased.Induction

/-!
Main.lean — THE MAIN THEOREM: the p-biased Erdős Matching Conjecture for three sets and all p ≤
    1/3, with the cases of equality.
  No hypotheses beyond the statement, no external verifier.

  * `emc_p_le_third`      ∅ ∉ A, no three pairwise disjoint members, 0 < p ≤ 1/3  ⟹  μ_p(A) ≤ 1 -
    (1-p)²
  * `emc_p_le_third_nu`   the same with the matching number: ν(A) ≤ 2
  * `emc_third_eq_iff`    p = 1/3: equality if and only if A is a 2-star {S : u ∈ S or v ∈ S}
  * `emc_eq_iff`          the same for every p ∈ (0, 1/3]
  * `muP_starOn`          μ_p(2-star) = 1 - (1-p)² for every p
  * `muP_eq_setBernoulli`, `emc_setBernoulli`   the statement for Mathlib's random set
    `setBer(univ, p)`
-/

@[expose] public section

open Finset

namespace FullEMC

open MatchingCertificate

variable {m : ℕ}

/-! ### The bound -/

/-- The bound for a family without pairwise disjoint (possibly equal) members `X, Y, Z`. -/
theorem crossDep_third {A : Finset (Finset (Fin m))} (h : CrossDep A A A) : muP (1 / 3) A ≤ 5 / 9
    := by
  obtain ⟨B, hB, hup, hs, hAB⟩ := exists_shifted third_nonneg third_le_one h
  exact hAB.trans (shifted_third hup hs hB)

theorem crossDep_bound {A : Finset (Finset (Fin m))} (h : CrossDep A A A) {p : ℝ} (hp : p ∈ Set.Ioc
    (0 : ℝ) (1 / 3)) :
    muP p A ≤ 1 - (1 - p) ^ 2 := by
  have h1 : muP (1 / 3) (upClosure A) ≤ 1 - (1 - 1 / 3) ^ 2 := (crossDep_third h.upClosure).trans
    (by norm_num)
  exact (muP_mono hp.1.le (by linarith [hp.2]) (subset_upClosure A)).trans
    (muP_le_star hp.1 hp.2 (by norm_num) _ (isUpperSet_upClosure A) 2 h1)

/-- `∅ ∉ A` and no three pairwise disjoint members: then `(A, A, A)` is cross-dependent. -/
lemma crossDep_of_noThreeDisjoint {A : Finset (Finset (Fin m))} (h0 : ∅ ∉ A) (h : NoThreeDisjoint
    A) : CrossDep A A A :=
  fun X hX Y hY Z hZ hd => crossDep_upClosure h0 h X (subset_upClosure A hX) Y (subset_upClosure A
    hY) Z (subset_upClosure A hZ) hd

/-- **Main Theorem (the p-biased Erdős Matching Conjecture for three sets, `p ≤ 1/3`).**
Let `A` be a family of subsets of `[m]` with `∅ ∉ A` and without three pairwise disjoint members.
    Then
`μ_p(A) ≤ 1 - (1-p)²` for every `p ∈ (0, 1/3]`. -/
theorem emc_p_le_third : ∀ (m : ℕ) (A : Finset (Finset (Fin m))), ∅ ∉ A → NoThreeDisjoint A →
    ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 3), muP p A ≤ 1 - (1 - p) ^ 2 :=
  fun _ _ h0 h _ hp => crossDep_bound (crossDep_of_noThreeDisjoint h0 h) hp

/-- **Main Theorem, with the matching number**: `∅ ∉ A` and `ν(A) ≤ 2` imply `μ_p(A) ≤ 1 - (1-p)²`
  for `0 < p ≤ 1/3`. -/
theorem emc_p_le_third_nu (A : Finset (Finset (Fin m))) (h0 : ∅ ∉ A) (h : nu A ≤ 2) {p : ℝ} (hp : p
    ∈ Set.Ioc (0 : ℝ) (1 / 3)) :
    muP p A ≤ 1 - (1 - p) ^ 2 :=
  emc_p_le_third m A h0 ((noThreeDisjoint_iff_nu A).mpr h) p hp

/-! ### The 2-star -/

/-- The 2-star with centres `u` and `v`: all sets that contain `u` or `v`. -/
def starOn (u v : Fin m) : Finset (Finset (Fin m)) := univ.filter fun S => u ∈ S ∨ v ∈ S

lemma mem_starOn {u v : Fin m} {S : Finset (Fin m)} : S ∈ starOn u v ↔ u ∈ S ∨ v ∈ S
    := by simp [starOn]

/-- The measure of the 2-star, for every `p`. -/
theorem muP_starOn (p : ℝ) {u v : Fin m} (huv : u ≠ v) : muP p (starOn u v) = 1 - (1 - p) ^ 2 := by
  have hc : #({u, v} : Finset (Fin m)) = 2 := card_pair huv
  have hm : 2 ≤ m := by
    have := card_le_univ ({u, v} : Finset (Fin m))
    rwa [hc, Fintype.card_fin] at this
  have e : (starOn u v)ᶜ = (({u, v} : Finset (Fin m))ᶜ).powerset := by
    ext S
    rw [mem_compl, mem_starOn, mem_powerset, subset_compl_comm, insert_subset_iff,
      singleton_subset_iff, mem_compl, mem_compl, not_or]
  have h1 : muP p (starOn u v)ᶜ = (1 - p) ^ 2 := by
    have h2 := Finset.sum_pow_mul_eq_add_pow p (1 - p) (({u, v} : Finset (Fin m))ᶜ)
    rw [card_compl, hc, Fintype.card_fin, add_sub_cancel, one_pow] at h2
    have h3 : muP p (starOn u v)ᶜ =
        (1 - p) ^ 2 * ∑ S ∈ (({u, v} : Finset (Fin m))ᶜ).powerset, p ^ #S * (1 - p) ^ (m - 2 - #S)
          := by
      rw [e, muP, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hS' : #S ≤ m - 2 := by
        have := card_le_card (mem_powerset.mp hS)
        rwa [card_compl, hc, Fintype.card_fin] at this
      rw [show m - #S = 2 + (m - 2 - #S) by omega, pow_add]
      ring
    rw [h3, h2, mul_one]
  linarith [muP_add_compl p (starOn u v)]

lemma starOn_spec (u v : Fin m) : ∅ ∉ starOn u v ∧ NoThreeDisjoint (starOn u v) := by
  refine ⟨by simp [starOn], ?_⟩
  rintro ⟨X, hX, Y, hY, Z, hZ, -, -, -, dXY, dXZ, dYZ⟩
  rw [mem_starOn] at hX hY hZ
  rw [disjoint_left] at dXY dXZ dYZ
  rcases hX with hX | hX <;> rcases hY with hY | hY <;> rcases hZ with hZ | hZ <;>
    first | exact dXY hX hY | exact dXZ hX hZ | exact dYZ hY hZ

/-! ### The diagonal: three equal families

If `μ(B) = 5/9`, then the potential `s` of the deletion is `0` or `-1/2`; the second value belongs
to the 2-star. -/

lemma plain_diag {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) : G (2 * t) + 2 * G (-t) < 5 / 3 := by
  have e : 15000000 - 9000000 * (G (2 * t) + 2 * G (-t)) = t ^ 2 * (21246 + t * (8979714 - 11470140
    * t ^ 2 - 1201068 * t ^ 3) +
      118584 * t ^ 2 + 7998102 * t ^ 5 + 3568914 * t ^ 6) := by
    unfold G Gh
    ring
  have h2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have h3 : t ^ 3 ≤ 1 / 8 := by nlinarith
  have h4 : 0 ≤ t * (8979714 - 11470140 * t ^ 2 - 1201068 * t ^ 3) := mul_nonneg h0.le (by linarith)
  have h5 : 0 < t ^ 2 * (21246 + t * (8979714 - 11470140 * t ^ 2 - 1201068 * t ^ 3) + 118584 * t ^
    2 + 7998102 * t ^ 5 +
      3568914 * t ^ 6) := by positivity
  linarith

lemma chkEq_sound {d : ℤ × ℤ × ℤ} (h : chkEq d = true) {t : ℝ} (h0 : 1 / 8 ≤ t) (h1 : t ≤ 1 / 2) :
    (4 - 8 * t) / 3 / 262144 ≤ d.1 * 9000000 * G (2 * t) + d.2.1 * 9000000 * G (-t) +
      (384000000000000 + d.2.2) := by
  have h := chkT_sound (l := (4 - 8 * t) / 3) (n := 0) (m := (8 * t - 1) / 3) (by linarith) le_rfl
    (by linarith) h
  have e : (4 - 8 * t) / 3 + (8 * t - 1) / 3 + 0 = 1 := by ring
  rw [eT_pw e, eT_gf (u := 2 * t) e (by rw [cast_sc, cast_sc]; push_cast; ring),
    eT_gf (u := -t) e (by rw [cast_sc, cast_sc]; push_cast; ring),
    (tri_mulT_nil 1 0 0 (tri_powT (l := (4 - 8 * t) / 3) (n := 0) (m :=
      (8 * t - 1) / 3) 262144 262144 262144 7).1).2,
    (tri_powT 262144 262144 262144 7).2] at h
  push_cast at h
  rw [show (262144 : ℝ) * ((4 - 8 * t) / 3) + 262144 * ((8 * t - 1) / 3) + 262144 * 0 = 262144 by
    ring] at h
  have h' : (0 : ℝ) ≤ 262144 ^ 8 * (d.1 * 9000000 * G (2 * t) + d.2.1 * 9000000 * G (-t) +
    (384000000000000 + d.2.2) -
      (4 - 8 * t) / 3 / 262144) := by linarith
  linarith [nonneg_of_mul_nonneg_right h' (by positivity)]

/-- One kind of special children. -/
lemma diag_special {d : ℤ × ℤ × ℤ} (h : chkEq d = true) (hB : d.2.1 < 0) {s : ℝ} (hs : -2 ≤ s) (h1
    : s ≤ -1 / 8) (h2 : s ≠ -1 / 2)
    (hb : Bd d (min 1 (s + -(3 * s))) s (5 / 9)) : False := by
  unfold Bd at hb
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · -- `s < -1/2`
    rw [min_eq_left (by linarith)] at hb
    have k1 := chkEq_sound h (t := 1 / 2) (by norm_num) le_rfl
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at k1
    have k2 : G s < G (-1 / 2) := G_strictMono ⟨hs, by linarith⟩ ⟨by norm_num, by norm_num⟩ h3
    have hB' : (d.2.1 : ℝ) < 0 := by exact_mod_cast hB
    have k3 := mul_lt_mul_of_neg_left k2 (by linarith : (d.2.1 : ℝ) * 9000000 < 0)
    linarith
  · -- `-1/2 < s ≤ -1/8`
    rw [min_eq_right (by linarith)] at hb
    have k1 := chkEq_sound h (t := -s) (by linarith) (by linarith)
    rw [neg_neg, show 2 * -s = s + -(3 * s) by ring] at k1
    have k2 : 0 < (4 - 8 * -s) / 3 / 262144 := by
      have : 0 < 4 - 8 * -s := by linarith
      positivity
    linarith

/-- **The diagonal.** -/
theorem diag {s : ℝ} (hs : -2 ≤ s) (hs0 : s ≤ 0) (h : Slot (min 1 (s + -(3 * s))) s (5 / 9)) : s =
    0 ∨ s = -1 / 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨hc0, hc1⟩ := hc
  have hs1 : s < 0 := lt_of_le_of_ne hs0 hc0
  -- plain children
  have plain : 3 * (5 / 9 : ℝ) ≤ G (min 1 (s + -(3 * s))) + 2 * G s → False := by
    intro h3
    rcases le_total (-1 / 2) s with h4 | h4
    · rw [min_eq_right (by linarith)] at h3
      have := plain_diag (t := -s) (by linarith) (by linarith)
      rw [neg_neg, show 2 * -s = s + -(3 * s) by ring] at this
      linarith
    · rw [min_eq_left (by linarith), G_one] at h3
      have := G_mono hs h4 (by norm_num)
      rw [G_neg_half] at this
      linarith
  rcases le_total s (-1 / 8) with h8 | h8
  · have hE := runEq
    simp only [Bool.and_eq_true, and_assoc] at hE
    obtain ⟨e1, e2, e3, e4⟩ := hE
    rcases h with h | h | h | h | h
    · have : Bd (-25600000, -51200000, 0) (min 1 (s + -(3 * s))) s (5 / 9) := h 0
      simp only [Bd] at this
      push_cast at this
      exact plain (by linarith)
    · exact diag_special e1 (by decide) hs h8 hc1 (h 1)
    · exact diag_special e2 (by decide) hs h8 hc1 (h 1)
    · exact diag_special e3 (by decide) hs h8 hc1 (h 0)
    · exact diag_special e4 (by decide) hs h8 hc1 (h 0)
  · refine plain (slot_small hs ?_ (min_le_left _ _) ((min_le_right _ _).trans (by linarith)) h)
    exact le_min (by linarith) (by linarith)

/-- If the measure is `5/9`, the plane `Y₀` is the lowest one. -/
lemma Y_of_eq {a b : ℝ} (h : St a b) (he : (a + 2 * b) / 3 = 5 / 9) : Y a b = 5 / 9 := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold Y Y₀ Y₁ Y₂
  rw [he, min_eq_left]
  exact le_min (by linarith) (by linarith)

/-- The 2-star is the only possibility for `s = -1/2`: the link is everything,
  and the deletion has state `(1, 0)`. -/
lemma star_state {a₁ b₁ a₀ b₀ : ℝ} (h : Chain a₁ b₁ a₀ b₀) (hY : Y a₀ b₀ = G (-1 / 2))
    (he : ((a₁ + 2 * b₁) / 3 + 2 * ((a₀ + 2 * b₀) / 3)) / 3 = 5 / 9) : a₁ = 1 ∧ b₁ = 1 ∧ a₀ = 1 ∧
      b₀ = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [G_neg_half] at hY
  rcases Y_cases a₀ b₀ with e | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hY
  · unfold Y₀ at hY
    exfalso
    linarith
  · unfold Y₁ at hY
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · unfold Y₂ at hY
    exfalso
    linarith

lemma empty_mem_of_muP {L : Finset (Finset (Fin m))} (h : muP (1 / 3) L = 1) : ∅ ∈ L := by
  rw [eq_of_subset_of_muP (p := 1 / 3) (by norm_num) (by norm_num) (subset_univ L) (by rw
    [muP_univ, h])]
  exact mem_univ _

/-- **Equality for shifted up-sets**: the link of the first point is everything and the deletion
  has measure `1/3`; moreover two
singletons are members. -/
theorem shifted_eq : ∀ {m : ℕ} (A : Finset (Finset (Fin m))), IsUpperSet (A : Set (Finset (Fin m)))
    → Shifted A → CrossDep A A A →
    muP (1 / 3) A = 5 / 9 → stA A = 1 ∧ ∃ u v : Fin m, u ≠ v ∧ {u} ∈ A ∧ {v} ∈ A := by
  intro m
  induction m with
  | zero =>
    intro A _ _ h he
    have hA : A = ∅ := by
      by_contra hne
      obtain ⟨X, hX⟩ := nonempty_iff_ne_empty.mpr hne
      refine h X hX X hX X hX ?_
      rw [Subsingleton.elim X ∅]
      simp
    rw [hA, muP_empty] at he
    norm_num at he
  | succ m ih =>
    intro A hA hs h he
    have u0 := isUpperSet_sec0 hA
    have u1 := isUpperSet_sec1 hA
    have hC := state_chain hA hs
    have l0 : pot (sec0 A) + pot (sec0 A) + pot (sec0 A) ≤ 0 := lemma1 _ _ _ u0 u0 u0 hs.sec0
      hs.sec0 hs.sec0 h.del
    have l1 : pot (sec1 A) + pot (sec0 A) + pot (sec0 A) ≤ 0 := lemma1 _ _ _ u1 u0 u0 hs.sec1
      hs.sec0 hs.sec0 h.sec
    have hslot := slot_of_chain hC (r := -(3 * pot (sec0 A))) (by linarith) (by
      change pot (sec1 A) ≤ pot (sec0 A) + _
      linarith)
    have he' : ((stA (sec1 A) + 2 * stB (sec1 A)) / 3 + 2 * ((stA (sec0 A) + 2 * stB (sec0 A)) /
      3)) / 3 = 5 / 9 := by
      rw [← muP_eq_state, ← muP_eq_state, ← he, muP_succ]
      ring
    rw [Y_of_eq hC.parent he'] at hslot
    have hmem := (Set.mem_Icc.mp (Ψ_mem (state_mem u0))).1
    rcases diag (s := pot (sec0 A)) hmem (by linarith) hslot with hz | hz
    · -- `s = 0`: both the link and the deletion have measure 5/9, and the induction hypothesis
      -- contradicts the chain
      exfalso
      have y0 : Y (stA (sec0 A)) (stB (sec0 A)) ≤ 5 / 9 := by
        rw [← G_zero, ← Ψ_le_iff (state_mem u0) ⟨by norm_num, by norm_num⟩]
        exact hz.le
      have y1 : Y (stA (sec1 A)) (stB (sec1 A)) ≤ 5 / 9 := by
        rw [← G_zero, ← Ψ_le_iff (state_mem u1) ⟨by norm_num, by norm_num⟩]
        change pot (sec1 A) ≤ 0
        linarith
      have r0 := root (state_mem u0) y0
      have r1 := root (state_mem u1) y1
      have e0 : muP (1 / 3) (sec0 A) = 5 / 9 := by
        rw [muP_eq_state]
        linarith
      have i0 := (ih (sec0 A) u0 hs.sec0 h.del e0).1
      obtain ⟨c1, c2, c3, c4, c5⟩ := hC
      linarith
    · -- `s = -1/2`: the 2-star
      have y0 : Y (stA (sec0 A)) (stB (sec0 A)) = G (-1 / 2) := by
        rw [← G_Ψ (state_mem u0)]
        exact congrArg G hz
      obtain ⟨e1, e2, e3, e4⟩ := star_state hC y0 he'
      have f1 : muP (1 / 3) (sec1 A) = 1 := by rw [muP_eq_state, e1, e2]; norm_num
      refine ⟨f1, ?_⟩
      have g1 : ({0} : Finset (Fin (m + 1))) ∈ A := by
        have := mem_sec1.mp (empty_mem_of_muP f1)
        rwa [map_empty] at this
      cases m with
      | zero =>
        -- on one point the state of the deletion is (z, z)
        exfalso
        have : stA (sec0 A) = stB (sec0 A) := rfl
        rw [e3, e4] at this
        norm_num at this
      | succ m =>
        refine ⟨0, Fin.succ 0, (Fin.succ_ne_zero 0).symm, g1, ?_⟩
        have := mem_sec0.mp (mem_sec1.mp (empty_mem_of_muP (L := sec1 (sec0 A)) e3))
        rwa [map_empty, insert_empty_eq, map_singleton] at this

/-! ### Equality -/

/-- Two singletons in a shift of `A` come from two singletons in `A`. -/
lemma singletons_of_shift {i j u v : Fin m} {A : Finset (Finset (Fin m))} (huv : u ≠ v) (hu : {u} ∈
    shift i j A)
    (hv : {v} ∈ shift i j A) : ∃ u' v' : Fin m, u' ≠ v' ∧ {u'} ∈ A ∧ {v'} ∈ A := by
  -- the case `{u} ∉ A`
  have key : ∀ u v : Fin m, u ≠ v → {u} ∈ shift i j A → {v} ∈ shift i j A → {u} ∉ A → ∃ u' v' : Fin
    m, u' ≠ v' ∧ {u'} ∈ A ∧ {v'} ∈ A := by
    intro u v huv hu hv hA
    obtain ⟨a1, a2, a3⟩ := new_member hu hA
    have hi : i = u := mem_singleton.mp a1
    subst hi
    have b1 : swapSet i j {i} = {j} := by simp [swapSet]
    rw [b1] at a3
    have hvA : {v} ∈ A := by
      by_contra hvA
      exact huv (mem_singleton.mp (new_member hv hvA).1)
    refine ⟨j, v, ?_, a3, hvA⟩
    rintro rfl
    have b2 : swapSet i j {j} = {i} := by simp [swapSet]
    have := swap_other hu hA hv (disjoint_singleton.mpr huv)
    rw [b2] at this
    exact hA this
  by_cases h1 : {u} ∈ A
  · by_cases h2 : {v} ∈ A
    · exact ⟨u, v, huv, h1, h2⟩
    · exact key v u huv.symm hv hu h2
  · exact key u v huv hu hv h1

/-- **Equality at `p = 1/3`** for a cross-dependent family: it is a 2-star. -/
theorem eq_starOn_of_eq {A : Finset (Finset (Fin m))} (h : CrossDep A A A) (he : muP (1 / 3) A = 5
    / 9) :
    ∃ u v : Fin m, u ≠ v ∧ A = starOn u v := by
  induction hw : weight A using Nat.strong_induction_on generalizing A with
  | _ w ih =>
    subst hw
    -- `A` is an up-set
    have hup : IsUpperSet (A : Set (Finset (Fin m))) := by
      refine isUpperSet_of_upClosure_eq (Eq.symm ?_)
      refine eq_of_subset_of_muP (p := 1 / 3) (by norm_num) (by norm_num) (subset_upClosure A) ?_
      rw [he]
      exact crossDep_third h.upClosure
    -- two singletons
    have hsing : ∃ u v : Fin m, u ≠ v ∧ {u} ∈ A ∧ {v} ∈ A := by
      by_cases hall : ∀ i j : Fin m, i < j → shift i j A = A
      · exact (shifted_eq A hup (shifted_of_forall hall) h he).2
      · push Not at hall
        obtain ⟨i, j, hij, hne⟩ := hall
        obtain ⟨u, v, huv, hB⟩ := ih _ (weight_shift_lt hij hne) (h.shift i j) (by rw
          [shift_preserves_muP, he]) rfl
        refine singletons_of_shift (i := i) (j := j) huv ?_ ?_ <;> rw [hB, mem_starOn] <;> simp
    obtain ⟨u, v, huv, hu, hv⟩ := hsing
    refine ⟨u, v, huv, Eq.symm ?_⟩
    refine eq_of_subset_of_muP (p := 1 / 3) (by norm_num) (by norm_num) ?_ ?_
    · intro S hS
      rcases mem_starOn.mp hS with h' | h'
      · exact hup (singleton_subset_iff.mpr h') hu
      · exact hup (singleton_subset_iff.mpr h') hv
    · rw [muP_starOn _ huv, he]
      norm_num

/-- **Equality at `p = 1/3`.**  Let `∅ ∉ A` and let `A` have no three pairwise disjoint members.
  Then `μ_{1/3}(A) = 5/9` if and only
if `A` is a 2-star. -/
theorem emc_third_eq_iff {A : Finset (Finset (Fin m))} (h0 : ∅ ∉ A) (h : NoThreeDisjoint A) :
    muP (1 / 3) A = 5 / 9 ↔ ∃ u v : Fin m, u ≠ v ∧ A = starOn u v := by
  refine ⟨eq_starOn_of_eq (crossDep_of_noThreeDisjoint h0 h), ?_⟩
  rintro ⟨u, v, huv, rfl⟩
  rw [muP_starOn _ huv]
  norm_num

/-- **Equality for every `p ∈ (0, 1/3]`.**  Let `∅ ∉ A` and let `A` have no three pairwise disjoint
  members.  Then
`μ_p(A) = 1 - (1-p)²` if and only if `A` is a 2-star. -/
theorem emc_eq_iff {A : Finset (Finset (Fin m))} (h0 : ∅ ∉ A) (h : NoThreeDisjoint A) {p : ℝ} (hp :
    p ∈ Set.Ioc (0 : ℝ) (1 / 3)) :
    muP p A = 1 - (1 - p) ^ 2 ↔ ∃ u v : Fin m, u ≠ v ∧ A = starOn u v := by
  constructor
  · intro he
    have hC := crossDep_of_noThreeDisjoint h0 h
    have hup : IsUpperSet (A : Set (Finset (Fin m))) := by
      refine isUpperSet_of_upClosure_eq (Eq.symm ?_)
      refine eq_of_subset_of_muP (p := p) hp.1 (by linarith [hp.2]) (subset_upClosure A) ?_
      rw [he]
      exact crossDep_bound hC.upClosure hp
    refine eq_starOn_of_eq hC (le_antisymm (crossDep_third hC) (not_lt.mp fun hlt => ?_))
    have := muP_lt_star hp.1 hp.2 (by norm_num) A hup 2 (by linarith : muP (1 / 3) A < 1 - (1 - 1 /
      3) ^ 2)
    linarith
  · rintro ⟨u, v, huv, rfl⟩
    exact muP_starOn p huv

/-! ### The random set of Mathlib -/

open ProbabilityTheory in
/-- `μ_p(A)` is the probability that a random subset of `[m]`, which contains every point
  independently with probability
`p` (Mathlib's `setBer(univ, p)`), is a member of `A`. -/
theorem muP_eq_setBernoulli (p : unitInterval) (A : Finset (Finset (Fin m))) :
    muP (p : ℝ) A = setBer((Set.univ : Set (Fin m)), p).real {s | ∃ S ∈ A,
      (S : Set (Fin m)) = s} := by
  have h1 : {s : Set (Fin m) | ∃ S ∈ A, (S : Set (Fin m)) = s} = ⋃ S ∈ A, {(S : Set (Fin m))} := by
    ext s
    simp [eq_comm]
  rw [h1, MeasureTheory.measureReal_biUnion_finset ?_ fun S _ => MeasurableSet.of_discrete]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ, Set.ncard_coe_finset,
      ← Set.compl_eq_univ_sdiff, ← Finset.coe_compl, Set.ncard_coe_finset, card_compl,
        Fintype.card_fin]
  · intro S _ T _ hST
    exact Set.disjoint_singleton.mpr fun h => hST (Finset.coe_injective h)

open ProbabilityTheory in
/-- **The Main Theorem for a random set**: if `∅ ∉ A` and `A` has no three pairwise disjoint
  members, then for `0 < p ≤ 1/3` the
random subset of `[m]` with density `p` is in `A` with probability at most `1 - (1-p)²`. -/
theorem emc_setBernoulli (A : Finset (Finset (Fin m))) (h0 : ∅ ∉ A) (h : NoThreeDisjoint A) (p :
    unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 3)) :
    setBer((Set.univ : Set (Fin m)), p).real {s | ∃ S ∈ A, (S : Set (Fin m)) = s} ≤ 1 - (1 - (p :
      ℝ)) ^ 2 := by
  rw [← muP_eq_setBernoulli]
  exact emc_p_le_third m A h0 h p hp

end FullEMC
