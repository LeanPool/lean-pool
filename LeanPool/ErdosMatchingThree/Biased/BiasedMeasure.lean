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

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
BiasedMeasure.lean — the p-biased measure, Bollobás–Thomason, matching number,
    cross-dependent triples.

  `muP p A = ∑_{S ∈ A} p^|S| (1-p)^(m-|S|)` is the p-biased measure of a family A of subsets of [m].

  * `FullEMC.muP_succ`            μ_p(U) = p μ_p(link of 0) + (1-p) μ_p(deletion of 0)
  * `FullEMC.bt_scalar`           r^k + (1 - r^k) x^k ≤ (r + (1 - r) x)^k   for r, x ∈ [0,1], k ≥ 1
  * `FullEMC.bollobas_thomason`   Bollobás–Thomason (1987): μ_{r₁}(U) ≤ μ_{r₂}(U)^(log r₁ / log
    r₂), U an up-set
  * `FullEMC.muP_le_star`         μ_q(A) ≤ 1 - (1-q)^j  ⟹  μ_p(A) ≤ 1 - (1-p)^j   for up-sets A and
    0 < p ≤ q < 1
  * `FullEMC.muP_lt_star`         the same with <
  * `FullEMC.nu`, `FullEMC.NoThreeDisjoint`, `FullEMC.noThreeDisjoint_iff_nu`      matching number;
    no three disjoint members ↔ ν ≤ 2
  * `FullEMC.CrossDep`            cross-dependent triples of families, their links and deletions

  Self-contained definitions and lemmas depending on Mathlib only.
-/

@[expose] public section

open Finset

namespace FullEMC

/-- The `p`-biased product measure of a family `A` of subsets of `[m]`. -/
noncomputable def muP {m : ℕ} (p : ℝ) (A : Finset (Finset (Fin m))) : ℝ :=
  ∑ S ∈ A, p ^ #S * (1 - p) ^ (m - #S)

/-- Four-point inequality for convex functions: if `u ≤ x, y` and `x + y = u + v`, then
`f x + f y ≤ f u + f v`. -/
lemma convex_four_point {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f) {u v x y : ℝ} (hu : u ∈ s)
    (hv : v ∈ s) (hx : u ≤ x) (hy : u ≤ y) (hsum : x + y = u + v) : f x + f y ≤ f u + f v := by
  rcases (by linarith : u ≤ v).eq_or_lt with h | h
  · have e1 : x = u := by linarith
    have e2 : y = u := by linarith
    rw [e1, e2, ← h]
  · have hd : 0 < v - u := by linarith
    set t := (x - u) / (v - u) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hd]; linarith
    have e0 : t * (v - u) = x - u := div_mul_cancel₀ _ hd.ne'
    have h1 := hf.2 hu hv (show 0 ≤ 1 - t by linarith) ht0 (by ring)
    have h2 := hf.2 hu hv ht0 (show 0 ≤ 1 - t by linarith) (by ring)
    simp only [smul_eq_mul] at h1 h2
    have e1 : (1 - t) * u + t * v = x := by linarith
    have e2 : t * u + (1 - t) * v = y := by linarith
    rw [e1] at h1
    rw [e2] at h2
    linarith

/-- **The scalar inequality behind Bollobás–Thomason**: for `r, x ∈ [0, 1]` and `k ≥ 1`,
`r^k + (1 - r^k) x^k ≤ (r + (1 - r) x)^k`.  (Convexity of `t ↦ t^k`: the points `r,
    x` lie between `r x`
and `r + (1 - r) x`, and both pairs have the same sum.) -/
theorem bt_scalar {r x k : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hk : 1 ≤
    k) :
    r ^ k + (1 - r ^ k) * x ^ k ≤ (r + (1 - r) * x) ^ k := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hx0, hx1⟩ := hx
  have h := convex_four_point (convexOn_rpow hk) (u := r * x) (v := r + (1 - r) * x) (x := r) (y :=
    x)
    (Set.mem_Ici.mpr (mul_nonneg hr0 hx0))
    (Set.mem_Ici.mpr (add_nonneg hr0 (mul_nonneg (by linarith) hx0)))
    (mul_le_of_le_one_right hr0 hx1) (mul_le_of_le_one_left hx0 hr1) (by ring)
  rw [Real.mul_rpow hr0 hx0] at h
  linarith

/-! ### Splitting off the first coordinate -/

/-- The members of `U` that do not contain `0`, as a family on `[m]`. -/
def sec0 {m : ℕ} (U : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  univ.filter fun S => S.map (Fin.succEmb m) ∈ U

/-- The link of `0` in `U`, as a family on `[m]`. -/
def sec1 {m : ℕ} (U : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  univ.filter fun S => insert 0 (S.map (Fin.succEmb m)) ∈ U

lemma zero_notMem_map_succ {m : ℕ} (S : Finset (Fin m)) : (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m)
    := by
  simp [Fin.succ_ne_zero]

lemma sum_finset_fin_succ {m : ℕ} (f : Finset (Fin (m + 1)) → ℝ) :
    ∑ T, f T = ∑ S : Finset (Fin m), f (S.map (Fin.succEmb m)) +
      ∑ S : Finset (Fin m), f (insert 0 (S.map (Fin.succEmb m))) := by
  have h1 : (univ : Finset (Fin (m + 1))) = insert 0 (univ.map (Fin.succEmb m)) := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have h2 : ∀ g : Finset (Fin (m + 1)) → ℝ, ∑ T ∈ (univ.map (Fin.succEmb m)).powerset, g T =
      ∑ S : Finset (Fin m), g (S.map (Fin.succEmb m)) := by
    intro g
    symm
    refine Finset.sum_nbij (fun S => S.map (Fin.succEmb m)) ?_ ?_ ?_ ?_
    · intro S _
      exact mem_powerset.mpr (map_subset_map.mpr (subset_univ S))
    · intro S _ S' _ h
      exact map_injective _ h
    · intro T hT
      have hT' : T ⊆ univ.map (Fin.succEmb m) := mem_powerset.mp hT
      obtain ⟨S, -, hS⟩ := Finset.subset_map_iff.mp hT'
      exact ⟨S, by simp, hS.symm⟩
    · intro S _
      rfl
  rw [← Finset.powerset_univ, h1, Finset.sum_powerset_insert (zero_notMem_map_succ univ), h2, h2]

/-- `μ_p(U) = p μ_p(U₁) + (1 - p) μ_p(U₀)`. -/
lemma muP_succ {m : ℕ} (p : ℝ) (U : Finset (Finset (Fin (m + 1)))) :
    muP p U = p * muP p (sec1 U) + (1 - p) * muP p (sec0 U) := by
  have h0 : muP p U = ∑ T, if T ∈ U then p ^ #T * (1 - p) ^ (m + 1 - #T) else 0 := by
    rw [muP, Finset.sum_ite_mem, univ_inter]
  rw [h0, sum_finset_fin_succ, add_comm, muP, muP, sec0, sec1, Finset.sum_filter, Finset.sum_filter,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S _
    rw [card_insert_of_notMem (zero_notMem_map_succ S), card_map]
    split_ifs
    · rw [show m + 1 - (#S + 1) = m - #S by omega, pow_succ]
      ring
    · ring
  · apply Finset.sum_congr rfl
    intro S _
    have hS : #S ≤ m := by simpa using S.card_le_univ
    rw [card_map]
    split_ifs
    · rw [show m + 1 - #S = (m - #S) + 1 by omega, pow_succ]
      ring
    · ring

lemma isUpperSet_sec0 {m : ℕ} {U : Finset (Finset (Fin (m + 1)))}
    (hU : IsUpperSet (U : Set (Finset (Fin (m + 1))))) : IsUpperSet (sec0 U : Set (Finset (Fin m)))
      := by
  intro S S' hSS' hS
  simp only [sec0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
  exact hU (map_subset_map.mpr hSS') hS

lemma isUpperSet_sec1 {m : ℕ} {U : Finset (Finset (Fin (m + 1)))}
    (hU : IsUpperSet (U : Set (Finset (Fin (m + 1))))) : IsUpperSet (sec1 U : Set (Finset (Fin m)))
      := by
  intro S S' hSS' hS
  simp only [sec1, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
  exact hU (insert_subset_insert 0 (map_subset_map.mpr hSS')) hS

lemma sec0_subset_sec1 {m : ℕ} {U : Finset (Finset (Fin (m + 1)))}
    (hU : IsUpperSet (U : Set (Finset (Fin (m + 1))))) : sec0 U ⊆ sec1 U := by
  intro S hS
  simp only [sec0, sec1, mem_filter, mem_univ, true_and] at hS ⊢
  exact hU (subset_insert 0 _) hS

lemma muP_nonneg {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : Finset (Finset (Fin m))) :
    0 ≤ muP p A :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

lemma muP_mono {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {A B : Finset (Finset (Fin m))} (h : A ⊆
    B) :
    muP p A ≤ muP p B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ =>
    mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

/-- The induction behind Bollobás–Thomason, with the exponent `k ≥ 1` as the parameter:
`μ_{r^k}(U) ≤ μ_r(U)^k` for every up-set `U`. -/
lemma bt_pow {r k : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hk : 1 ≤ k) {m : ℕ} (U : Finset (Finset (Fin
    m)))
    (hU : IsUpperSet (U : Set (Finset (Fin m)))) : muP (r ^ k) U ≤ muP r U ^ k := by
  have hk0 : 0 < k := by linarith
  have hrk0 : 0 ≤ r ^ k := Real.rpow_nonneg hr0.le k
  have hrk1 : r ^ k ≤ 1 := Real.rpow_le_one hr0.le hr1.le hk0.le
  induction m with
  | zero =>
    have h : ∀ q : ℝ, muP q U = #U := by
      intro q
      unfold muP
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun S _ => by
        rw [Subsingleton.elim S ∅]; simp)]
      simp
    rw [h, h]
    have hc : #U ≤ 1 := by
      have := U.card_le_univ
      simpa using this
    interval_cases hU' : #U
    · simp [Real.zero_rpow hk0.ne']
    · simp
  | succ m ih =>
    have h0 := ih (sec0 U) (isUpperSet_sec0 hU)
    have h1 := ih (sec1 U) (isUpperSet_sec1 hU)
    have h01 := muP_mono hr0.le hr1.le (sec0_subset_sec1 hU)
    have hx0 := muP_nonneg hr0.le hr1.le (sec0 U)
    rw [muP_succ, muP_succ]
    set x0 := muP r (sec0 U)
    set x1 := muP r (sec1 U)
    have hx1 : 0 ≤ x1 := hx0.trans h01
    calc r ^ k * muP (r ^ k) (sec1 U) + (1 - r ^ k) * muP (r ^ k) (sec0 U)
        ≤ r ^ k * x1 ^ k + (1 - r ^ k) * x0 ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hrk0) (mul_le_mul_of_nonneg_left h0 (by
            linarith))
      _ ≤ (r * x1 + (1 - r) * x0) ^ k := by
          rcases hx1.eq_or_lt with h | h
          · have e : x0 = 0 := by linarith
            rw [e, ← h]
            simp [Real.zero_rpow hk0.ne']
          · have h2 := bt_scalar (r := r) (x := x0 / x1) ⟨hr0.le, hr1.le⟩
              ⟨div_nonneg hx0 h.le, (div_le_one h).mpr h01⟩ hk
            have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx1 k)
            have hb : 0 ≤ r + (1 - r) * (x0 / x1) :=
              add_nonneg hr0.le (mul_nonneg (by linarith) (div_nonneg hx0 h.le))
            rw [← Real.mul_rpow hb hx1] at h3
            have e1 : (r + (1 - r) * (x0 / x1)) * x1 = r * x1 + (1 - r) * x0 := by
              field_simp
            have e2 : (x0 / x1) ^ k * x1 ^ k = x0 ^ k := by
              rw [← Real.mul_rpow (div_nonneg hx0 h.le) hx1, div_mul_cancel₀ _ h.ne']
            rw [e1] at h3
            have e3 : (r ^ k + (1 - r ^ k) * (x0 / x1) ^ k) * x1 ^ k =
                r ^ k * x1 ^ k + (1 - r ^ k) * ((x0 / x1) ^ k * x1 ^ k) := by ring
            rw [e3, e2] at h3
            exact h3

/-- **Bollobás–Thomason (1987).**  For an up-set `U` of subsets of `[m]` and `0 < r₁ ≤ r₂ < 1`,
`μ_{r₁}(U) ≤ μ_{r₂}(U)^(log r₁ / log r₂)`. -/
theorem bollobas_thomason {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ < 1) {m : ℕ}
    (U : Finset (Finset (Fin m))) (hU : IsUpperSet (U : Set (Finset (Fin m)))) :
    muP r₁ U ≤ muP r₂ U ^ (Real.log r₁ / Real.log r₂) := by
  have hr2 : 0 < r₂ := h1.trans_le h12
  have hl2 : Real.log r₂ < 0 := Real.log_neg hr2 h2
  have hk : 1 ≤ Real.log r₁ / Real.log r₂ := by
    rw [le_div_iff_of_neg hl2, one_mul]
    exact Real.log_le_log h1 h12
  have e : r₂ ^ (Real.log r₁ / Real.log r₂) = r₁ := Real.rpow_logb hr2 h2.ne h1
  have h := bt_pow hr2 h2 hk U hU
  rwa [e] at h

/-! ## Transfer of star bounds to smaller `p` -/

lemma muP_univ {m : ℕ} (p : ℝ) : muP p (univ : Finset (Finset (Fin m))) = 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow p (1 - p) (univ : Finset (Fin m))
  rw [Finset.powerset_univ, card_univ, Fintype.card_fin, add_sub_cancel, one_pow] at h
  exact h

lemma muP_add_compl {m : ℕ} (p : ℝ) (A : Finset (Finset (Fin m))) : muP p A + muP p Aᶜ = 1 := by
  rw [← muP_univ (m := m) p]
  exact Finset.sum_add_sum_compl A _

/-- The dual family `{S : Sᶜ ∉ A}`. -/
def dualFam {m : ℕ} (A : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  univ.filter fun S => Sᶜ ∉ A

lemma isUpperSet_dualFam {m : ℕ} {A : Finset (Finset (Fin m))}
    (hA : IsUpperSet (A : Set (Finset (Fin m)))) : IsUpperSet (dualFam A : Set (Finset (Fin m)))
      := by
  intro S S' hSS' hS
  simp only [dualFam, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
  exact fun h => hS (hA (compl_subset_compl.mpr hSS') h)

/-- `μ_{1-p}(dual A) = 1 - μ_p(A)`. -/
lemma muP_dualFam {m : ℕ} (p : ℝ) (A : Finset (Finset (Fin m))) :
    muP (1 - p) (dualFam A) = 1 - muP p A := by
  have h : muP (1 - p) (dualFam A) = muP p Aᶜ := by
    unfold muP
    refine Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simpa [dualFam] using hS
    · intro S hS
      simpa [dualFam] using hS
    · intro S _
      exact compl_compl S
    · intro S _
      exact compl_compl S
    · intro S _
      have hS : #S ≤ m := by simpa using S.card_le_univ
      rw [card_compl, Fintype.card_fin, Nat.sub_sub_self hS, sub_sub_cancel, mul_comm]
  rw [h]
  linarith [muP_add_compl p A]

/-- **Star bounds go down.**  Let `A` be an up-set and `0 < p ≤ q < 1`.  If `A` is at most as large
  as a
`j`-star `{S : S ∩ [j] ≠ ∅}` at bias `q`, then also at bias `p`:
`μ_q(A) ≤ 1 - (1-q)^j ⟹ μ_p(A) ≤ 1 - (1-p)^j`.  (Bollobás–Thomason for the dual up-set,
    for which the
`j`-star becomes the subcube `{S : [j] ⊆ S}`, an equality case.) -/
theorem muP_le_star {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) {m : ℕ} (A : Finset (Finset
    (Fin m)))
    (hA : IsUpperSet (A : Set (Finset (Fin m)))) (j : ℕ) (h : muP q A ≤ 1 - (1 - q) ^ j) :
    muP p A ≤ 1 - (1 - p) ^ j := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - p := by linarith
  have hl : Real.log (1 - p) < 0 := Real.log_neg h2 (by linarith)
  have hk : 1 ≤ Real.log (1 - q) / Real.log (1 - p) := by
    rw [le_div_iff_of_neg hl, one_mul]
    exact Real.log_le_log h1 (by linarith)
  have hBT := bollobas_thomason h1 (by linarith : 1 - q ≤ 1 - p) (by linarith) (dualFam A)
    (isUpperSet_dualFam hA)
  rw [muP_dualFam, muP_dualFam] at hBT
  set k := Real.log (1 - q) / Real.log (1 - p) with hkdef
  have e : (1 - p) ^ k = 1 - q := Real.rpow_logb h2 (by linarith) h1
  have hnn : 0 ≤ 1 - muP p A := by
    rw [← muP_dualFam]
    exact muP_nonneg h2.le (by linarith) _
  have h3 : ((1 - p) ^ j) ^ k ≤ (1 - muP p A) ^ k := by
    calc ((1 - p) ^ j) ^ k = (1 - q) ^ j := by
          rw [← Real.rpow_natCast (1 - p) j, ← Real.rpow_mul h2.le, mul_comm, Real.rpow_mul h2.le,
            e,
            Real.rpow_natCast]
      _ ≤ 1 - muP q A := by linarith
      _ ≤ _ := hBT
  have h4 := (Real.rpow_le_rpow_iff (pow_nonneg h2.le j) hnn (by linarith : 0 < k)).mp h3
  linarith

/-- The strict form of `muP_le_star`. -/
theorem muP_lt_star {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) {m : ℕ} (A : Finset (Finset
    (Fin m)))
    (hA : IsUpperSet (A : Set (Finset (Fin m)))) (j : ℕ) (h : muP q A < 1 - (1 - q) ^ j) :
    muP p A < 1 - (1 - p) ^ j := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - p := by linarith
  have hl : Real.log (1 - p) < 0 := Real.log_neg h2 (by linarith)
  have hk : 1 ≤ Real.log (1 - q) / Real.log (1 - p) := by
    rw [le_div_iff_of_neg hl, one_mul]
    exact Real.log_le_log h1 (by linarith)
  have hBT := bollobas_thomason h1 (by linarith : 1 - q ≤ 1 - p) (by linarith) (dualFam A)
    (isUpperSet_dualFam hA)
  rw [muP_dualFam, muP_dualFam] at hBT
  set k := Real.log (1 - q) / Real.log (1 - p) with hkdef
  have e : (1 - p) ^ k = 1 - q := Real.rpow_logb h2 (by linarith) h1
  have hnn : 0 ≤ 1 - muP p A := by
    rw [← muP_dualFam]
    exact muP_nonneg h2.le (by linarith) _
  have h3 : ((1 - p) ^ j) ^ k < (1 - muP p A) ^ k := by
    calc ((1 - p) ^ j) ^ k = (1 - q) ^ j := by
          rw [← Real.rpow_natCast (1 - p) j, ← Real.rpow_mul h2.le, mul_comm, Real.rpow_mul h2.le,
            e,
            Real.rpow_natCast]
      _ < 1 - muP q A := by linarith
      _ ≤ _ := hBT
  have h4 := (Real.rpow_lt_rpow_iff (pow_nonneg h2.le j) hnn (by linarith : 0 < k)).mp h3
  linarith

/-- For `0 < p < 1` a larger family has larger measure. -/
lemma muP_lt_of_ssubset {m : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {A B : Finset (Finset (Fin m))}
    (h : A ⊂ B) :
    muP p A < muP p B := by
  obtain ⟨S, hS, hS'⟩ := Finset.exists_of_ssubset h
  exact Finset.sum_lt_sum_of_subset h.subset hS hS' (mul_pos (pow_pos h0 _) (pow_pos (by linarith)
    _))
    fun _ _ _ => mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (by linarith) _)

lemma eq_of_subset_of_muP {m : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {A B : Finset (Finset (Fin m))}
    (h : A ⊆ B)
    (h' : muP p B ≤ muP p A) : A = B := by
  by_contra hne
  exact absurd (muP_lt_of_ssubset h0 h1 (h.ssubset_of_ne hne)) (not_lt.mpr h')

/-! ## Matching number, up-closure, stars -/

variable {m : ℕ}

open Classical in
/-- The matching number `ν(A)`: the largest number of pairwise disjoint members of `A`. -/
noncomputable def nu (A : Finset (Finset (Fin m))) : ℕ :=
  (A.powerset.filter fun M : Finset (Finset (Fin m)) => (M : Set (Finset (Fin m))).PairwiseDisjoint
    id).sup card

lemma card_le_nu {A M : Finset (Finset (Fin m))} (hM : M ⊆ A)
    (hd : (M : Set (Finset (Fin m))).PairwiseDisjoint id) : #M ≤ nu A := by
  classical
  unfold nu
  exact Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hM, hd⟩)

lemma exists_card_eq_nu (A : Finset (Finset (Fin m))) :
    ∃ M ⊆ A, (M : Set (Finset (Fin m))).PairwiseDisjoint id ∧ #M = nu A := by
  classical
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup
    (A.powerset.filter fun M : Finset (Finset (Fin m)) => (M : Set (Finset (Fin
      m))).PairwiseDisjoint id)
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩ card
  rw [mem_filter, mem_powerset] at hM
  exact ⟨M, hM.1, hM.2, h.symm⟩

/-- `A` has no three (distinct) pairwise disjoint members. -/
def NoThreeDisjoint (A : Finset (Finset (Fin m))) : Prop :=
  ¬ ∃ X ∈ A, ∃ Y ∈ A, ∃ Z ∈ A, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z

/-- `NoThreeDisjoint A` says exactly `ν(A) ≤ 2`. -/
theorem noThreeDisjoint_iff_nu (A : Finset (Finset (Fin m))) : NoThreeDisjoint A ↔ nu A ≤ 2 := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨M, hM, hd, hc⟩ := exists_card_eq_nu A
    rw [← hc, Finset.two_lt_card] at hlt
    obtain ⟨X, hX, Y, hY, Z, hZ, hXY, hXZ, hYZ⟩ := hlt
    exact h ⟨X, hM hX, Y, hM hY, Z, hM hZ, hXY, hXZ, hYZ, hd hX hY hXY, hd hX hZ hXZ, hd hY hZ hYZ⟩
  · rintro h ⟨X, hX, Y, hY, Z, hZ, hXY, hXZ, hYZ, dXY, dXZ, dYZ⟩
    have h3 : #({X, Y, Z} : Finset (Finset (Fin m))) = 3 := Finset.card_eq_three.mpr
      ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩
    have hsub : ({X, Y, Z} : Finset (Finset (Fin m))) ⊆ A := by
      intro S hS
      simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl | rfl <;> assumption
    have hd : (({X, Y, Z} : Finset (Finset (Fin m))) : Set (Finset (Fin m))).PairwiseDisjoint id
      := by
      intro S hS T hT hST
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hS hT
      rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl <;>
        first | exact absurd rfl hST | exact dXY | exact dXZ | exact dYZ | exact dXY.symm |
          exact dXZ.symm | exact dYZ.symm
    have := card_le_nu hsub hd
    omega

/-- The up-closure of `A`. -/
def upClosure (A : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) := univ.filter fun S =>
    ∃ X ∈ A, X ⊆ S

lemma mem_upClosure {A : Finset (Finset (Fin m))} {S : Finset (Fin m)} :
    S ∈ upClosure A ↔ ∃ X ∈ A, X ⊆ S := by simp [upClosure]

lemma subset_upClosure (A : Finset (Finset (Fin m))) : A ⊆ upClosure A :=
  fun S hS => mem_upClosure.mpr ⟨S, hS, Subset.rfl⟩

lemma isUpperSet_upClosure (A : Finset (Finset (Fin m))) :
    IsUpperSet (upClosure A : Set (Finset (Fin m))) := by
  intro S S' hSS' hS
  obtain ⟨X, hX, hXS⟩ := mem_upClosure.mp hS
  exact mem_coe.mpr (mem_upClosure.mpr ⟨X, hX, hXS.trans hSS'⟩)

/-! ## Cross-dependent triples -/

/-- `(L₁, L₂, L₃)` is cross-dependent: there are no pairwise disjoint `X₁ ∈ L₁`, `X₂ ∈ L₂`,
  `X₃ ∈ L₃`. -/
def CrossDep (L₁ L₂ L₃ : Finset (Finset (Fin m))) : Prop :=
  ∀ X₁ ∈ L₁, ∀ X₂ ∈ L₂, ∀ X₃ ∈ L₃, ¬ (Disjoint X₁ X₂ ∧ Disjoint X₁ X₃ ∧ Disjoint X₂ X₃)

/-! ### Links and deletions of a cross-dependent triple -/

lemma disjoint_map_succ {S T : Finset (Fin m)} (h : Disjoint S T) :
    Disjoint (S.map (Fin.succEmb m)) (T.map (Fin.succEmb m)) := (disjoint_map _).mpr h

lemma disjoint_insert_map_succ {S T : Finset (Fin m)} (h : Disjoint S T) :
    Disjoint (insert 0 (S.map (Fin.succEmb m))) (T.map (Fin.succEmb m)) :=
  disjoint_insert_left.mpr ⟨zero_notMem_map_succ T, disjoint_map_succ h⟩

lemma mem_sec0 {U : Finset (Finset (Fin (m + 1)))} {S : Finset (Fin m)} :
    S ∈ sec0 U ↔ S.map (Fin.succEmb m) ∈ U := by simp [sec0]

lemma mem_sec1 {U : Finset (Finset (Fin (m + 1)))} {S : Finset (Fin m)} :
    S ∈ sec1 U ↔ insert 0 (S.map (Fin.succEmb m)) ∈ U := by simp [sec1]

/-- Cross-dependence does not depend on the order of the families. -/
lemma CrossDep.rotate {L₁ L₂ L₃ : Finset (Finset (Fin m))} (h : CrossDep L₁ L₂ L₃) : CrossDep L₂ L₃
    L₁ :=
  fun X₂ h₂ X₃ h₃ X₁ h₁ hd => h X₁ h₁ X₂ h₂ X₃ h₃ ⟨hd.2.1.symm, hd.2.2.symm, hd.1⟩

/-- The link in one slot and the deletions in the other two slots are cross-dependent. -/
lemma CrossDep.sec {L₁ L₂ L₃ : Finset (Finset (Fin (m + 1)))} (h : CrossDep L₁ L₂ L₃) :
    CrossDep (sec1 L₁) (sec0 L₂) (sec0 L₃) :=
  fun _ h₁ _ h₂ _ h₃ hd => h _ (mem_sec1.mp h₁) _ (mem_sec0.mp h₂) _ (mem_sec0.mp h₃)
    ⟨disjoint_insert_map_succ hd.1, disjoint_insert_map_succ hd.2.1, disjoint_map_succ hd.2.2⟩

lemma muP_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : Finset (Finset (Fin m))) : muP p A ≤ 1 := by
  rw [← muP_univ (m := m) p]
  exact muP_mono h0 h1 (subset_univ A)

lemma muP_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : Finset (Finset (Fin m))) :
    muP p A ∈ Set.Icc (0 : ℝ) 1 := ⟨muP_nonneg h0 h1 A, muP_le_one h0 h1 A⟩

lemma muP_empty (p : ℝ) : muP p (∅ : Finset (Finset (Fin m))) = 0 := by simp [muP]

/-- The deletions are cross-dependent. -/
lemma CrossDep.del {L₁ L₂ L₃ : Finset (Finset (Fin (m + 1)))} (h : CrossDep L₁ L₂ L₃) :
    CrossDep (sec0 L₁) (sec0 L₂) (sec0 L₃) :=
  fun _ h₁ _ h₂ _ h₃ hd => h _ (mem_sec0.mp h₁) _ (mem_sec0.mp h₂) _ (mem_sec0.mp h₃)
    ⟨disjoint_map_succ hd.1, disjoint_map_succ hd.2.1, disjoint_map_succ hd.2.2⟩

/-- If `∅ ∉ A` and `A` has no three pairwise disjoint members, then the up-closure of `A` is
  cross-dependent with
itself. -/
lemma crossDep_upClosure {A : Finset (Finset (Fin m))} (h0 : ∅ ∉ A) (h : NoThreeDisjoint A) :
    CrossDep (upClosure A) (upClosure A) (upClosure A) := by
  intro X hX Y hY Z hZ ⟨dXY, dXZ, dYZ⟩
  obtain ⟨X', hX', sX⟩ := mem_upClosure.mp hX
  obtain ⟨Y', hY', sY⟩ := mem_upClosure.mp hY
  obtain ⟨Z', hZ', sZ⟩ := mem_upClosure.mp hZ
  have ne : ∀ S ∈ A, ∀ T, Disjoint S T → S ≠ T := by
    rintro S hS T hd rfl
    rw [disjoint_self_iff_empty] at hd
    exact h0 (hd ▸ hS)
  have d₁ := disjoint_of_subset_left sX (disjoint_of_subset_right sY dXY)
  have d₂ := disjoint_of_subset_left sX (disjoint_of_subset_right sZ dXZ)
  have d₃ := disjoint_of_subset_left sY (disjoint_of_subset_right sZ dYZ)
  exact h ⟨X', hX', Y', hY', Z', hZ', ne X' hX' _ d₁, ne X' hX' _ d₂, ne Y' hY' _ d₃, d₁, d₂, d₃⟩

end FullEMC
