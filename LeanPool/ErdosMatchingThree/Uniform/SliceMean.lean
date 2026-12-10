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

public import LeanPool.ErdosMatchingThree.Uniform.Slice
public import LeanPool.ErdosMatchingThree.Uniform.Cube

/-!
SliceMean.lean — means over the k-subsets of [N].

  * `Av k f`            the mean of f over the k-subsets of [N]
  * `lkL f`, `dlL f`    the two halves of f at the LAST point
  * `Av_succ`           Av k f = (k/(N+1)) Av (k-1) (lkL f) + (1 - k/(N+1)) Av k (dlL f);
    `Av_first`: the same at the first point
  * `Av_le_up`, `Av_le_down`   u(Z') ≤ v(Z) for all Z' ⊆ Z (or the other way round) ⟹ the same for
    the means
  * `Av_part_le`        f₁(Z₁) + f₂(Z₂) + f₃(Z₃) ≤ c for all pairwise disjoint sets of sizes k₁,
    k₂, k₃  ⟹  the same for the means
  * `Av_tail`           a random k-subset has fewer than κM points among the first M ones with
    probability ≤ exp(-(k/N - κ)² M)
-/

@[expose] public section

open Finset

namespace UniformEMC

variable {N : ℕ}

/-- The mean of `f` over the `k`-subsets of `[N]`. -/
noncomputable def Av (k : ℕ) (f : Finset (Fin N) → ℝ) : ℝ := (∑ Z ∈ powersetCard k univ,
    f Z) / N.choose k

lemma Av_congr {k : ℕ} {f g : Finset (Fin N) → ℝ} (h : ∀ Z, #Z = k → f Z = g Z) : Av k f = Av k g
    := by
  unfold Av
  rw [sum_congr rfl fun Z hZ => h Z (mem_powersetCard.mp hZ).2]

lemma Av_mono {k : ℕ} {f g : Finset (Fin N) → ℝ} (h : ∀ Z, #Z = k → f Z ≤ g Z) : Av k f ≤ Av k g :=
  div_le_div_of_nonneg_right (sum_le_sum fun Z hZ => h Z (mem_powersetCard.mp hZ).2)
    (Nat.cast_nonneg _)

lemma Av_const {k : ℕ} (hk : k ≤ N) (c : ℝ) : Av k (fun _ : Finset (Fin N) => c) = c := by
  have : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  rw [Av, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ this]

lemma Av_add (k : ℕ) (f g : Finset (Fin N) → ℝ) : Av k (fun Z => f Z + g Z) = Av k f + Av k g := by
  rw [Av, sum_add_distrib, add_div]
  rfl

lemma Av_nonneg {k : ℕ} {f : Finset (Fin N) → ℝ} (h : ∀ Z, 0 ≤ f Z) : 0 ≤ Av k f :=
  div_nonneg (sum_nonneg fun Z _ => h Z) (Nat.cast_nonneg _)

lemma Av_le_one {k : ℕ} (hk : k ≤ N) {f : Finset (Fin N) → ℝ} (h : ∀ Z, f Z ≤ 1) : Av k f ≤ 1 :=
  (Av_mono fun Z _ => h Z).trans (Av_const hk 1).le

lemma Av_mem {k : ℕ} (hk : k ≤ N) {f : Finset (Fin N) → ℝ} (h : Unit01 f) : Av k f ∈ Set.Icc (0 :
    ℝ) 1 :=
  ⟨Av_nonneg fun Z => (h Z).1, Av_le_one hk fun Z => (h Z).2⟩

/-! ### The last point -/

/-- `f(Z ∪ {last point})` -/
def lkL (f : Finset (Fin (N + 1)) → ℝ) (Z : Finset (Fin N)) : ℝ := f (insert (Fin.last N) (Z.map
    Fin.castSuccEmb))

/-- `f(Z)` for a set `Z` without the last point. -/
def dlL (f : Finset (Fin (N + 1)) → ℝ) (Z : Finset (Fin N)) : ℝ := f (Z.map Fin.castSuccEmb)

lemma last_notMem (Z : Finset (Fin N)) : Fin.last N ∉ Z.map Fin.castSuccEmb := by
  simp [(Fin.castSucc_lt_last _).ne]

lemma univ_last : (univ : Finset (Fin (N + 1))) = insert (Fin.last N) (univ.map Fin.castSuccEmb)
    := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- The recursion at one point `p`; the other points are the image of `[N]` under `e`. -/
lemma Av_split {p : Fin (N + 1)} {e : Fin N ↪ Fin (N + 1)} (hp : ∀ Z : Finset (Fin N),
    p ∉ Z.map e) (hu : univ = insert p (univ.map e)) {k : ℕ}
    (hk : k ≤ N + 1) (f : Finset (Fin (N + 1)) → ℝ) : Av k f = (k : ℝ) / (N + 1 : ℕ) * Av (k - 1)
      (fun Z => f (insert p (Z.map e))) +
      (1 - (k : ℝ) / (N + 1 : ℕ)) * Av k fun Z => f (Z.map e) := by
  cases k with
  | zero => simp [Av]
  | succ k =>
    have hs : ∑ Z ∈ powersetCard (k + 1) (univ : Finset (Fin (N + 1))), f Z =
        ∑ Z ∈ powersetCard (k + 1) (univ : Finset (Fin N)), f (Z.map e) +
          ∑ Z ∈ powersetCard k (univ : Finset (Fin N)), f (insert p (Z.map e)) := by
      rw [hu, powersetCard_succ_insert (hp _), sum_union, powersetCard_map, sum_map, sum_image,
        powersetCard_map, sum_map]
      · rfl
      · intro Z hZ Z' hZ' h
        have n1 : ∀ Y ∈ powersetCard k ((univ : Finset (Fin N)).map e), p ∉ Y := fun Y hY h' =>
          hp _ ((mem_powersetCard.mp hY).1 h')
        rw [← erase_insert (n1 Z hZ), ← erase_insert (n1 Z' hZ'), h]
      · rw [disjoint_left]
        intro Z hZ hZ'
        obtain ⟨Y, _, rfl⟩ := mem_image.mp hZ'
        exact hp _ ((mem_powersetCard.mp hZ).1 (mem_insert_self _ _))
    have c0 : (0 : ℝ) < (N + 1).choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
    have c1 : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos (by omega)
    have e1 : ((N + 1 : ℕ) : ℝ) * N.choose k = (N + 1).choose (k + 1) * (k + 1 : ℕ)
      := by exact_mod_cast Nat.add_one_mul_choose_eq N k
    have e2 : ((N + 1).choose (k + 1) : ℝ) = N.choose k + N.choose (k + 1)
      := by exact_mod_cast Nat.choose_succ_succ N k
    have hN : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have hq : ((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ) = N.choose k / (N + 1).choose (k + 1) := by
      rw [div_eq_div_iff hN.ne' c0.ne']
      linarith
    have a1 : (N.choose k : ℝ) / (N + 1).choose (k + 1) * Av k (fun Z => f (insert p (Z.map e))) =
        (∑ Z ∈ powersetCard k (univ : Finset (Fin N)), f (insert p (Z.map e))) / (N + 1).choose (k
          + 1) := by
      rw [Av]
      field_simp
    have a2 : (1 - (N.choose k : ℝ) / (N + 1).choose (k + 1)) * Av (k + 1) (fun Z => f (Z.map e)) =
        (∑ Z ∈ powersetCard (k + 1) (univ : Finset (Fin N)), f (Z.map e)) / (N + 1).choose (k + 1)
          := by
      have : 1 - (N.choose k : ℝ) / (N + 1).choose (k + 1) = N.choose (k + 1) / (N + 1).choose (k +
        1) := by
        rw [eq_div_iff c0.ne', sub_mul, div_mul_cancel₀ _ c0.ne', one_mul, e2]
        ring
      rw [this, Av]
      rcases Nat.lt_or_ge N (k + 1) with h | h
      · rw [powersetCard_eq_empty.mpr (by rw [card_univ, Fintype.card_fin]; exact h), sum_empty]
        simp
      · have : (0 : ℝ) < N.choose (k + 1) := by exact_mod_cast Nat.choose_pos h
        field_simp
    rw [hq, Nat.add_sub_cancel, a1, a2, Av, hs]
    ring

/-- The recursion at the last point. -/
lemma Av_succ {k : ℕ} (hk : k ≤ N + 1) (f : Finset (Fin (N + 1)) → ℝ) :
    Av k f = (k : ℝ) / (N + 1 : ℕ) * Av (k - 1) (lkL f) + (1 - (k : ℝ) / (N + 1 : ℕ)) * Av k (dlL
      f) := Av_split last_notMem univ_last hk f

/-- The recursion at the first point. -/
lemma Av_first {k : ℕ} (hk : k ≤ N + 1) (f : Finset (Fin (N + 1)) → ℝ) :
    Av k f = (k : ℝ) / (N + 1 : ℕ) * Av (k - 1) (lk f) + (1 - (k : ℝ) / (N + 1 : ℕ)) * Av k (dl f)
      :=
  Av_split zero_notMem_map_succ univ_fin_succ hk f

/-! ### Subsets and supersets -/

/-- The number of `k`-sets that contain a given set. -/
lemma card_supersets {k : ℕ} (Y : Finset (Fin N)) (hk : #Y ≤ k) :
    #((powersetCard k univ).filter fun Z => Y ⊆ Z) = (N - #Y).choose (k - #Y) := by
  have e : #(powersetCard (k - #Y) Yᶜ) = (N - #Y).choose (k - #Y)
    := by rw [card_powersetCard, card_compl, Fintype.card_fin]
  rw [← e]
  refine card_nbij' (fun Z => Z \ Y) (fun X => X ∪ Y) ?_ ?_ ?_ ?_
  · intro Z hZ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hZ
    simp only [mem_coe, mem_powersetCard]
    exact ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, by rw [card_sdiff_of_subset hZ.2, hZ.1.2]⟩
  · intro X hX
    simp only [mem_coe, mem_powersetCard] at hX
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint, hX.2]
    · omega
    · rw [disjoint_left]
      exact fun x hx hy => (mem_compl.mp (hX.1 hx)) hy
  · intro Z hZ
    simp only [coe_filter, Set.mem_ofPred_eq] at hZ
    exact sdiff_union_of_subset hZ.2
  · intro X hX
    simp only [mem_coe, mem_powersetCard] at hX
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · exact fun h => ⟨Or.inl h, mem_compl.mp (hX.1 h)⟩

/-- Double counting of the pairs `Y ⊆ Z`, `#Y = j`, `#Z = k`. -/
lemma double_count {j k : ℕ} (hjk : j ≤ k) (u v : Finset (Fin N) → ℝ) :
    ∑ Z ∈ powersetCard k univ, ∑ Y ∈ powersetCard j Z, u Y = (N - j).choose (k - j) * ∑ Y ∈
      powersetCard j univ, u Y ∧
      ∑ Z ∈ powersetCard k univ, ∑ _Y ∈ powersetCard j Z, v Z = k.choose j * ∑ Z ∈ powersetCard k
        (univ : Finset (Fin N)), v Z := by
  constructor
  · have e : ∀ Z : Finset (Fin N), ∑ Y ∈ powersetCard j Z, u Y = ∑ Y ∈ powersetCard j univ,
    if Y ⊆ Z then u Y else 0 := by
      intro Z
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext Y
      simp [mem_powersetCard, and_comm]
    rw [sum_congr rfl fun Z _ => e Z, sum_comm, mul_sum]
    refine sum_congr rfl fun Y hY => ?_
    have hc := (mem_powersetCard.mp hY).2
    rw [← sum_filter, sum_const, card_supersets Y (by omega), hc, nsmul_eq_mul]
  · rw [mul_sum]
    refine sum_congr rfl fun Z hZ => ?_
    rw [sum_const, card_powersetCard, (mem_powersetCard.mp hZ).2, nsmul_eq_mul]

lemma choose_cross {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) {A B : ℝ} (h : (N - j).choose (k - j) * A ≤
    k.choose j * B) :
    A / N.choose j ≤ B / N.choose k := by
  have c1 : (0 : ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos (hjk.trans hk)
  have c2 : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  have c3 : (0 : ℝ) < k.choose j := by exact_mod_cast Nat.choose_pos hjk
  have e : (N.choose k : ℝ) * k.choose j = N.choose j * (N - j).choose (k - j)
    := by exact_mod_cast Nat.choose_mul hjk
  rw [div_le_div_iff₀ c1 c2]
  refine le_of_mul_le_mul_right ?_ c3
  calc A * N.choose k * k.choose j = A * (N.choose k * k.choose j) := by ring
    _ = N.choose j * ((N - j).choose (k - j) * A) := by rw [e]; ring
    _ ≤ N.choose j * (k.choose j * B) := mul_le_mul_of_nonneg_left h c1.le
    _ = B * N.choose j * k.choose j := by ring

/-- If `u(Y) ≤ v(Z)` for all `Y ⊆ Z`, then the mean of `u` over the `j`-sets is at most the mean of
  `v` over the `k`-sets, `j ≤ k`. -/
theorem Av_le_up {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) {u v : Finset (Fin N) → ℝ} (h : ∀ Y Z,
    #Y = j → #Z = k → Y ⊆ Z → u Y ≤ v Z) :
    Av j u ≤ Av k v := by
  obtain ⟨e1, e2⟩ := double_count hjk u v
  refine choose_cross hjk hk ?_
  rw [← e1, ← e2]
  exact sum_le_sum fun Z hZ => sum_le_sum fun Y hY =>
    h Y Z (mem_powersetCard.mp hY).2 (mem_powersetCard.mp hZ).2 (mem_powersetCard.mp hY).1

/-- If `v(Z) ≤ u(Y)` for all `Y ⊆ Z`, then the mean of `v` over the `k`-sets is at most the mean of
  `u` over the `j`-sets, `j ≤ k`. -/
theorem Av_le_down {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) {u v : Finset (Fin N) → ℝ} (h : ∀ Y Z,
    #Y = j → #Z = k → Y ⊆ Z → v Z ≤ u Y) :
    Av k v ≤ Av j u := by
  have := Av_le_up (u := fun Y => -u Y) (v := fun Z => -v Z) hjk hk fun Y Z hY hZ hYZ =>
    neg_le_neg (h Y Z hY hZ hYZ)
  simp only [Av, sum_neg_distrib, neg_div] at this
  exact neg_le_neg_iff.mp this

/-! ### Disjoint sets of given sizes -/

lemma disjoint_mapL {S T : Finset (Fin N)} (h : Disjoint S T) : Disjoint (S.map Fin.castSuccEmb)
    (T.map Fin.castSuccEmb) :=
  (disjoint_map _).mpr h

lemma disjoint_insertL {S T : Finset (Fin N)} (h : Disjoint S T) :
    Disjoint (insert (Fin.last N) (S.map Fin.castSuccEmb)) (T.map Fin.castSuccEmb) :=
  disjoint_insert_left.mpr ⟨last_notMem T, disjoint_mapL h⟩

lemma card_insertL (Z : Finset (Fin N)) : #(insert (Fin.last N) (Z.map Fin.castSuccEmb)) = #Z + 1
    := by
  rw [card_insert_of_notMem (last_notMem Z), card_map]

/-- **Averaging over pairwise disjoint sets of given sizes.** -/
theorem Av_part_le : ∀ {N k₁ k₂ k₃ : ℕ} {f₁ f₂ f₃ : Finset (Fin N) → ℝ} {c : ℝ}, k₁ + k₂ + k₃ ≤ N →
    (∀ Z₁ Z₂ Z₃ : Finset (Fin N), Disjoint Z₁ Z₂ → Disjoint Z₁ Z₃ → Disjoint Z₂ Z₃ → #Z₁ = k₁ → #Z₂
      = k₂ → #Z₃ = k₃ →
      f₁ Z₁ + f₂ Z₂ + f₃ Z₃ ≤ c) → Av k₁ f₁ + Av k₂ f₂ + Av k₃ f₃ ≤ c := by
  intro N
  induction N with
  | zero =>
    intro k₁ k₂ k₃ f₁ f₂ f₃ c hk h
    obtain rfl : k₁ = 0 := by omega
    obtain rfl : k₂ = 0 := by omega
    obtain rfl : k₃ = 0 := by omega
    have e : ∀ f : Finset (Fin 0) → ℝ, Av 0 f = f ∅ := fun f => by simp [Av]
    rw [e, e, e]
    exact h ∅ ∅ ∅ (by simp) (by simp) (by simp) rfl rfl rfl
  | succ N ih =>
    intro k₁ k₂ k₃ f₁ f₂ f₃ c hk h
    rw [Av_succ (by omega) f₁, Av_succ (by omega) f₂, Av_succ (by omega) f₃]
    have hN : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    -- the last point belongs to the first, second or third set, or to none of them
    have b₁ : (k₁ : ℝ) / (N + 1 : ℕ) * (Av (k₁ - 1) (lkL f₁) + Av k₂ (dlL f₂) + Av k₃ (dlL f₃)) ≤
      (k₁ : ℝ) / (N + 1 : ℕ) * c := by
      rcases Nat.eq_zero_or_pos k₁ with rfl | h0
      · simp
      · refine mul_le_mul_of_nonneg_left (ih (by omega) fun Z₁ Z₂ Z₃ d₁ d₂ d₃ c₁ c₂ c₃ =>
        ?_) (by positivity)
        refine h _ _ _ (disjoint_insertL d₁) (disjoint_insertL d₂) (disjoint_mapL d₃) ?_ ?_ ?_
        · rw [card_insertL]
          omega
        · rw [card_map, c₂]
        · rw [card_map, c₃]
    have b₂ : (k₂ : ℝ) / (N + 1 : ℕ) * (Av k₁ (dlL f₁) + Av (k₂ - 1) (lkL f₂) + Av k₃ (dlL f₃)) ≤
      (k₂ : ℝ) / (N + 1 : ℕ) * c := by
      rcases Nat.eq_zero_or_pos k₂ with rfl | h0
      · simp
      · refine mul_le_mul_of_nonneg_left (ih (by omega) fun Z₁ Z₂ Z₃ d₁ d₂ d₃ c₁ c₂ c₃ =>
        ?_) (by positivity)
        refine h _ _ _ (disjoint_insertL d₁.symm).symm (disjoint_mapL d₂)
          (disjoint_insertL d₃) ?_ ?_ ?_
        · rw [card_map, c₁]
        · rw [card_insertL]
          omega
        · rw [card_map, c₃]
    have b₃ : (k₃ : ℝ) / (N + 1 : ℕ) * (Av k₁ (dlL f₁) + Av k₂ (dlL f₂) + Av (k₃ - 1) (lkL f₃)) ≤
      (k₃ : ℝ) / (N + 1 : ℕ) * c := by
      rcases Nat.eq_zero_or_pos k₃ with rfl | h0
      · simp
      · refine mul_le_mul_of_nonneg_left (ih (by omega) fun Z₁ Z₂ Z₃ d₁ d₂ d₃ c₁ c₂ c₃ =>
        ?_) (by positivity)
        refine h _ _ _ (disjoint_mapL d₁) (disjoint_insertL d₂.symm).symm
          (disjoint_insertL d₃.symm).symm ?_ ?_ ?_
        · rw [card_map, c₁]
        · rw [card_map, c₂]
        · rw [card_insertL]
          omega
    have b₀ : (1 - (k₁ : ℝ) / (N + 1 : ℕ) - (k₂ : ℝ) / (N + 1 : ℕ) - (k₃ : ℝ) / (N + 1 : ℕ)) *
        (Av k₁ (dlL f₁) + Av k₂ (dlL f₂) + Av k₃ (dlL f₃)) ≤
        (1 - (k₁ : ℝ) / (N + 1 : ℕ) - (k₂ : ℝ) / (N + 1 : ℕ) - (k₃ : ℝ) / (N + 1 : ℕ)) * c := by
      have e : 1 - (k₁ : ℝ) / (N + 1 : ℕ) - (k₂ : ℝ) / (N + 1 : ℕ) - (k₃ : ℝ) / (N + 1 : ℕ) =
          ((N + 1 - (k₁ + k₂ + k₃) : ℕ) : ℝ) / (N + 1 : ℕ) := by
        rw [Nat.cast_sub hk]
        field_simp
        push_cast
        ring
      rw [e]
      rcases Nat.eq_zero_or_pos (N + 1 - (k₁ + k₂ + k₃)) with h0 | h0
      · rw [h0]
        simp
      · refine mul_le_mul_of_nonneg_left (ih (by omega) fun Z₁ Z₂ Z₃ d₁ d₂ d₃ c₁ c₂ c₃ =>
        ?_) (by positivity)
        exact h _ _ _ (disjoint_mapL d₁) (disjoint_mapL d₂) (disjoint_mapL d₃) (by rw [card_map,
          c₁]) (by rw [card_map, c₂])
          (by rw [card_map, c₃])
    linarith

/-! ### The tail bound -/

/-- **A random `k`-subset of `[N]` has fewer than `κM` points among the first `M` ones with
  probability at most `exp(-β² M)`** if
`k/N ≥ κ + β`. -/
theorem Av_tail {k M : ℕ} (hk : k ≤ N) (hN : 0 < N) (hM : M ≤ N) {κ β : ℝ} (hβ : 0 ≤ β) (h : κ + β
    ≤ k / N) :
    Av k (fun Z : Finset (Fin N) => if (#(Z.filter fun i => i.val < M) : ℝ) < κ * M then 1 else 0)
      ≤ Real.exp (-(β ^ 2 * M)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set c : Fin N → ℝ := fun i => if i.val < M then -(2 * β) else 0 with hc
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have cM : #((univ : Finset (Fin N)).filter fun i => i.val < M) = M := by
    rw [Fin.card_filter_val_lt, min_eq_right hM]
  have s1 : ∀ Z : Finset (Fin N), ∑ i ∈ Z, c i = -(2 * β) * #(Z.filter fun i => i.val < M) := by
    intro Z
    rw [hc, ← sum_filter, sum_const, nsmul_eq_mul]
    ring
  have s2 : ∑ i : Fin N, c i ^ 2 = 4 * β ^ 2 * M := by
    have : ∀ i : Fin N, c i ^ 2 = if i.val < M then 4 * β ^ 2 else 0 := by
      intro i
      rw [hc]
      dsimp only
      split_ifs <;> ring
    rw [sum_congr rfl fun i _ => this i, ← sum_filter, sum_const, cM, nsmul_eq_mul]
    ring
  have m := slice_mgf c univ univ_nonempty k (by rw [card_univ, Fintype.card_fin]; exact hk)
  rw [card_univ, Fintype.card_fin, s1, cM, s2] at m
  have c0 : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  rw [Av, div_le_iff₀ c0]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  calc ∑ Z ∈ powersetCard k (univ : Finset (Fin N)), (if (#(Z.filter fun i =>
    i.val < M) : ℝ) < κ * M then (1 : ℝ) else 0)
      ≤ ∑ Z ∈ powersetCard k (univ : Finset (Fin N)), Real.exp (2 * β * (κ * M)) * Real.exp (∑ i ∈
        Z, c i) := by
        refine sum_le_sum fun Z _ => ?_
        rw [← Real.exp_add, s1]
        split_ifs with h'
        · rw [Real.one_le_exp_iff]
          nlinarith
        · exact (Real.exp_pos _).le
    _ = Real.exp (2 * β * (κ * M)) * ∑ Z ∈ powersetCard k (univ : Finset (Fin N)),
      Real.exp (∑ i ∈ Z, c i) := by rw [mul_sum]
    _ ≤ Real.exp (2 * β * (κ * M)) * (N.choose k * Real.exp (k * (-(2 * β) * M / N) + (4 * β ^ 2 *
      M - (-(2 * β) * M) ^ 2 / N) / 4)) :=
        mul_le_mul_of_nonneg_left m (Real.exp_pos _).le
    _ = Real.exp (2 * β * (κ * M) + (k * (-(2 * β) * M / N) + (4 * β ^ 2 * M - (-(2 * β) * M) ^ 2 /
      N) / 4)) * N.choose k := by
        rw [Real.exp_add (2 * β * (κ * M))]
        ring
    _ ≤ Real.exp (-(β ^ 2 * M)) * N.choose k := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) c0.le
        have e1 : (k : ℝ) * (-(2 * β) * M / N) = -(2 * β * M * (k / N)) := by ring
        have e2 : 0 ≤ (-(2 * β) * M : ℝ) ^ 2 / N := by positivity
        have e3 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * β * M)
        rw [e1]
        linarith

end UniformEMC
