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

public import LeanPool.ErdosMatchingThree.Uniform.Cube
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
Levels.lean — how many sets of each size an up-set contains.

  * `kk_strict`       (Kruskal–Katona) a family of (j+1)-sets with more than C(M,
    j+1) members has a shadow with more than C(M, j) members
  * `co_le_choose`    if an up-set misses at most C(M, r) sets of size r ≥ 1,
    it misses at most C(M, j) sets of size j, for every j ≥ r
  * `density_mono`    (local LYM) the share of the j-sets that belong to an up-set increases with j
  * `upC F`           the up-closure
-/

@[expose] public section

open Finset

open scoped FinsetFamily

namespace UniformEMC

/-! ### Kruskal–Katona, strict form -/

/-- **Kruskal–Katona, strict form.**  The extremal family with `C(M, j+1) + 1` members consists of
  the `(j+1)`-subsets of the first `M`
points and one further set. -/
theorem kk_strict {n M j : ℕ} (hM : M < n) (hj : 1 ≤ j) {𝒜 : Finset (Finset (Fin n))} (h𝒜 : (𝒜 :
    Set (Finset (Fin n))).Sized (j + 1))
    (h : M.choose (j + 1) < #𝒜) : M.choose j < #(∂ 𝒜) := by
  have hne : 𝒜.Nonempty := card_pos.mp (by omega)
  rcases Nat.lt_or_ge M j with hjM | hjM
  · -- trivial case
    rw [Nat.choose_eq_zero_of_lt hjM]
    obtain ⟨S, hS⟩ := hne
    obtain ⟨a, ha⟩ := card_pos.mp (by rw [h𝒜 hS]; omega : 0 < #S)
    exact card_pos.mpr ⟨_, erase_mem_shadow hS ha⟩
  -- the points 0, …, M-1 and 0, …, j-1
  have cR : ∀ a ≤ n, #(univ.filter fun x : Fin n => (x : ℕ) < a) = a := by
    intro a ha
    rw [Fin.card_filter_val_lt, min_eq_right ha]
  set R : Finset (Fin n) := univ.filter fun x => (x : ℕ) < M with hR
  set J : Finset (Fin n) := univ.filter fun x => (x : ℕ) < j with hJ
  set q : Fin n := ⟨M, hM⟩ with hq
  have qJ : q ∉ J := by simp [hJ, hq]; omega
  set S : Finset (Fin n) := insert q J with hS
  have cS : #S = j + 1 := by rw [hS, card_insert_of_notMem qJ, hJ, cR j (by omega)]
  -- the initial segment
  have seg : Colex.initSeg S ⊆ insert S (R.powersetCard (j + 1)) := by
    intro T hT
    rw [Colex.mem_initSeg, cS] at hT
    rw [mem_insert, mem_powersetCard]
    by_cases hTS : T = S
    · exact Or.inl hTS
    refine Or.inr ⟨?_, hT.1.symm⟩
    have hlt : toColex T < toColex S := lt_of_le_of_ne hT.2 fun h' => hTS (toColex_inj.mp h')
    rw [Colex.toColex_lt_toColex_iff_exists_forall_lt] at hlt
    obtain ⟨a, ha, haT, hall⟩ := hlt
    have aM : (a : ℕ) ≤ M := by
      rcases mem_insert.mp ha with rfl | h'
      · exact le_rfl
      · have : (a : ℕ) < j := by simpa [hJ] using h'
        omega
    have qT : q ∉ T := by
      intro hqT
      have haj : (a : ℕ) < j := by
        rcases mem_insert.mp ha with rfl | h'
        · exact absurd hqT haT
        · simpa [hJ] using h'
      -- then T ⊆ S
      have hsub : T ⊆ S := by
        intro b hb
        by_contra hbS
        have h1 := hall b hb hbS
        refine hbS (mem_insert_of_mem ?_)
        have : (b : ℕ) < a := h1
        simp [hJ]
        omega
      exact hTS (eq_of_subset_of_card_le hsub (by rw [cS, ← hT.1]))
    intro b hb
    by_cases hbS : b ∈ S
    · rcases mem_insert.mp hbS with rfl | h'
      · exact absurd hb qT
      · have : (b : ℕ) < j := by simpa [hJ] using h'
        simp [hR]
        omega
    · have : (b : ℕ) < a := hall b hb hbS
      simp [hR]
      omega
  have c1 : #(Colex.initSeg S) ≤ #𝒜 := by
    refine (card_le_card seg).trans ((card_insert_le _ _).trans ?_)
    rw [card_powersetCard, hR, cR M hM.le]
    omega
  have hKK : #(∂ (Colex.initSeg S)) ≤ #(∂ 𝒜) := by
    have := Colex.isInitSeg_initSeg (s := S)
    rw [cS] at this
    exact kruskal_katona h𝒜 c1 this
  refine lt_of_lt_of_le ?_ hKK
  -- the shadow of the initial segment
  have j0 : (⟨0, by omega⟩ : Fin n) ∈ J := by simp [hJ]; omega
  set z : Fin n := ⟨0, by omega⟩ with hz
  have zS : z ∈ S := mem_insert_of_mem j0
  have qz : q ≠ z := fun h' => qJ (h' ▸ j0)
  have nm : S.erase z ∉ R.powersetCard j := by
    intro h'
    have := (mem_powersetCard.mp h').1 (mem_erase.mpr ⟨qz, mem_insert_self q J⟩)
    simp [hR, hq] at this
  have sh : insert (S.erase z) (R.powersetCard j) ⊆ ∂ (Colex.initSeg S) := by
    intro T hT
    rcases mem_insert.mp hT with rfl | hT
    · exact erase_mem_shadow Colex.mem_initSeg_self zS
    · obtain ⟨h1, h2⟩ := mem_powersetCard.mp hT
      rcases hjM.eq_or_lt with hjM' | hjM'
      · -- M = j: then T is the set of the first j points
        have hTJ : T = J := by
          refine eq_of_subset_of_card_le ?_ (by rw [h2, hJ, cR j (by omega)])
          rw [hJ, hjM']
          exact h1
        have := erase_mem_shadow (Colex.mem_initSeg_self (s := S)) (mem_insert_self q J)
        rw [erase_insert qJ] at this
        rw [hTJ]
        exact this
      · have hn : 0 < #(R \ T) := by
          rw [card_sdiff_of_subset h1, h2, hR, cR M hM.le]
          omega
        obtain ⟨b, hb⟩ := card_pos.mp hn
        rw [mem_sdiff] at hb
        rw [mem_shadow_iff_insert_mem]
        refine ⟨b, hb.2, Colex.mem_initSeg.mpr ⟨by rw [cS, card_insert_of_notMem hb.2, h2],
          le_of_lt ?_⟩⟩
        rw [Colex.toColex_lt_toColex_iff_exists_forall_lt]
        have hbR : insert b T ⊆ R := insert_subset hb.1 h1
        refine ⟨q, mem_insert_self q J, fun h' => ?_, fun c hc _ => ?_⟩
        · have := hbR h'
          simp [hR, hq] at this
        · have : (c : ℕ) < M := by simpa [hR] using hbR hc
          exact this
  have := card_le_card sh
  rw [card_insert_of_notMem nm, card_powersetCard, hR, cR M hM.le] at this
  omega

/-! ### The sets outside an up-set -/

section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The sets of size `j` outside `U`. -/
def co (U : Finset (Finset α)) (j : ℕ) : Finset (Finset α) := univ.filter fun S => #S = j ∧ S ∉ U

lemma mem_co {U : Finset (Finset α)} {j : ℕ} {S : Finset α} : S ∈ co U j ↔ #S = j ∧ S ∉ U
    := by simp [co]

lemma sized_co (U : Finset (Finset α)) (j : ℕ) : (co U j : Set (Finset α)).Sized j := fun _ hS =>
    (mem_co.mp hS).1

lemma shadow_co {U : Finset (Finset α)} (hU : IsUpperSet (U : Set (Finset α))) (j : ℕ) : ∂ (co U (j
    + 1)) ⊆ co U j := by
  intro S hS
  obtain ⟨T, hT, a, ha, rfl⟩ := mem_shadow_iff.mp hS
  rw [mem_co] at hT ⊢
  exact ⟨by rw [card_erase_of_mem ha, hT.1]; rfl, fun h => hT.2 (hU (erase_subset a T) h)⟩

/-- **Local LYM**: the share of the `j`-sets outside an up-set decreases with `j`. -/
theorem co_density_anti {U : Finset (Finset α)} (hU : IsUpperSet (U : Set (Finset α))) {i j : ℕ}
    (hij : i ≤ j) :
    (#(co U j) : ℝ) / (Fintype.card α).choose j ≤ #(co U i) / (Fintype.card α).choose i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine le_trans ?_ ih
    refine (local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := ℝ) (Nat.succ_ne_zero j) (sized_co
      U (j + 1))).trans ?_
    rw [Nat.succ_sub_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (shadow_co hU j))
      (Nat.cast_nonneg _)

lemma card_level (U : Finset (Finset α)) (j : ℕ) : #(U.filter fun S =>
    #S = j) + #(co U j) = (Fintype.card α).choose j := by
  have h1 : Disjoint (U.filter fun S => #S = j) (co U j) := by
    rw [disjoint_left]
    intro S h1 h2
    exact (mem_co.mp h2).2 (mem_filter.mp h1).1
  rw [← card_union_of_disjoint h1, ← card_univ, ← card_powersetCard]
  congr 1
  ext S
  simp only [mem_union, mem_filter, mem_co, mem_powersetCard, subset_univ, true_and]
  tauto

end

/-- **Kruskal–Katona for up-sets.** -/
theorem co_le_choose {n M r : ℕ} (hM : M < n) (hr : 1 ≤ r) {U : Finset (Finset (Fin n))} (hU :
    IsUpperSet (U : Set (Finset (Fin n))))
    (h : #(co U r) ≤ M.choose r) {j : ℕ} (hj : r ≤ j) : #(co U j) ≤ M.choose j := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    by_contra hc
    have h1 := kk_strict hM (hr.trans hj) (sized_co U (j + 1)) (not_le.mp hc)
    have h2 := card_le_card (shadow_co hU j)
    omega

/-! ### The up-closure -/

/-- The up-closure of `F`. -/
def upC {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := univ.filter fun S =>
    ∃ X ∈ F, X ⊆ S

lemma mem_upC {n : ℕ} {F : Finset (Finset (Fin n))} {S : Finset (Fin n)} : S ∈ upC F ↔ ∃ X ∈ F,
    X ⊆ S := by simp [upC]

lemma isUpperSet_upC {n : ℕ} (F : Finset (Finset (Fin n))) : IsUpperSet (upC F : Set (Finset (Fin
    n))) := by
  intro S T hST hS
  obtain ⟨X, hX, hXS⟩ := mem_upC.mp hS
  exact mem_coe.mpr (mem_upC.mpr ⟨X, hX, hXS.trans hST⟩)

/-- On the level `r` the up-closure of a family of `r`-sets is the family itself. -/
lemma mem_upC_of_card {n r : ℕ} {F : Finset (Finset (Fin n))} (hF : ∀ S ∈ F,
    #S = r) {S : Finset (Fin n)} (hS : #S = r) :
    S ∈ upC F ↔ S ∈ F := by
  rw [mem_upC]
  constructor
  · rintro ⟨X, hX, hXS⟩
    rwa [← eq_of_subset_of_card_le hXS (by rw [hS, hF X hX])]
  · exact fun h => ⟨S, h, Subset.rfl⟩

end UniformEMC
