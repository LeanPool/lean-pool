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

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
Cube.lean — real functions on the subsets of [m] and their means for the measure μ = μ_{1/3}.

  * `Ex g`              E g(S), S a random subset of [m] that contains every point independently
    with probability 1/3
  * `lk g`, `dl g`      the two halves of g at the first point:  (lk g)(S) = g(S ∪ {first point}),
    (dl g)(S) = g(S)
  * `Ex_succ`           E g = (E lk g + 2 E dl g) / 3
  * `SI g`              g is shifted increasing: it does not drop if a point is added or replaced
    by a smaller one
  * `part_le`           f₁(T₁) + f₂(T₂) + f₃(T₃) ≤ c for all partitions (T₁, T₂,
    T₃) of [m]  ⟹  E f₁ + E f₂ + E f₃ ≤ c
  * `ind U`             the indicator function of a family
-/

@[expose] public section

open Finset

namespace UniformEMC

variable {m : ℕ}

/-- The mean of `g` for the measure `μ_{1/3}` on the subsets of `[m]`. -/
noncomputable def Ex (g : Finset (Fin m) → ℝ) : ℝ := ∑ S, (1 / 3 : ℝ) ^ #S * (2 / 3) ^ (m - #S) * g
    S

/-- `g(S ∪ {first point})`. -/
def lk (g : Finset (Fin (m + 1)) → ℝ) (S : Finset (Fin m)) : ℝ := g (insert 0 (S.map (Fin.succEmb
    m)))

/-- `g(S)` for a set `S` without the first point. -/
def dl (g : Finset (Fin (m + 1)) → ℝ) (S : Finset (Fin m)) : ℝ := g (S.map (Fin.succEmb m))

lemma zero_notMem_map_succ (S : Finset (Fin m)) : (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m) := by
  simp [Fin.succ_ne_zero]

lemma sum_finset_fin_succ (f : Finset (Fin (m + 1)) → ℝ) :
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

/-- **The recursion for means.** -/
lemma Ex_succ (g : Finset (Fin (m + 1)) → ℝ) : Ex g = (Ex (lk g) + 2 * Ex (dl g)) / 3 := by
  rw [Ex, sum_finset_fin_succ, Ex, Ex, mul_sum, add_div, sum_div, sum_div, add_comm]
  congr 1
  · refine sum_congr rfl fun S _ => ?_
    rw [card_insert_of_notMem (zero_notMem_map_succ S), card_map, show m + 1 - (#S + 1) = m - #S by
      omega, pow_succ, lk]
    ring
  · refine sum_congr rfl fun S _ => ?_
    have hS : #S ≤ m := by simpa using S.card_le_univ
    rw [card_map, show m + 1 - #S = (m - #S) + 1 by omega, pow_succ, dl]
    ring

lemma Ex_zero (g : Finset (Fin 0) → ℝ) : Ex g = g ∅ := by
  rw [Ex, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    exact absurd (Subsingleton.elim S ∅) hS
  · intro h
    exact absurd (mem_univ _) h

lemma Ex_mono {f g : Finset (Fin m) → ℝ} (h : ∀ S, f S ≤ g S) : Ex f ≤ Ex g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (by positivity)

lemma Ex_const (c : ℝ) : Ex (fun _ : Finset (Fin m) => c) = c := by
  induction m with
  | zero => rw [Ex_zero]
  | succ m ih =>
    rw [Ex_succ]
    change (Ex (fun _ : Finset (Fin m) => c) + 2 * Ex (fun _ : Finset (Fin m) => c)) / 3 = c
    rw [ih]
    ring

/-- Values in `[0, 1]`. -/
def Unit01 (g : Finset (Fin m) → ℝ) : Prop := ∀ S, 0 ≤ g S ∧ g S ≤ 1

lemma Unit01.lk {g : Finset (Fin (m + 1)) → ℝ} (h : Unit01 g) : Unit01 (lk g) := fun _ => h _

lemma Unit01.dl {g : Finset (Fin (m + 1)) → ℝ} (h : Unit01 g) : Unit01 (dl g) := fun _ => h _

lemma Unit01.Ex_nonneg {g : Finset (Fin m) → ℝ} (h : Unit01 g) : 0 ≤ Ex g := by
  have := Ex_mono fun S => (h S).1
  rwa [Ex_const] at this

lemma Unit01.Ex_le_one {g : Finset (Fin m) → ℝ} (h : Unit01 g) : Ex g ≤ 1 := by
  have := Ex_mono fun S => (h S).2
  rwa [Ex_const] at this

/-! ### Shifted increasing functions -/

/-- **`g` is shifted increasing**: its value does not drop if a point is added to the set or
  replaced by a smaller one. -/
structure SI (g : Finset (Fin m) → ℝ) : Prop where
  mono : ∀ S T : Finset (Fin m), S ⊆ T → g S ≤ g T
  shift : ∀ (S : Finset (Fin m)) (i j : Fin m), i < j → j ∈ S → i ∉ S → g S ≤ g (insert i (S.erase
    j))

lemma SI.dl {g : Finset (Fin (m + 1)) → ℝ} (h : SI g) : SI (dl g) := by
  refine ⟨fun S T hST => h.mono _ _ (map_subset_map.mpr hST), fun S i j hij hj hi => ?_⟩
  have := h.shift (S.map (Fin.succEmb m)) i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    (mem_map_of_mem (Fin.succEmb m) hj)
    (fun h' => hi ((mem_map' (Fin.succEmb m)).mp h'))
  unfold UniformEMC.dl
  rwa [map_insert, map_erase]

lemma SI.lk {g : Finset (Fin (m + 1)) → ℝ} (h : SI g) : SI (lk g) := by
  refine ⟨fun S T hST => h.mono _ _ (insert_subset_insert 0 (map_subset_map.mpr hST)),
    fun S i j hij hj hi => ?_⟩
  have := h.shift (insert 0 (S.map (Fin.succEmb m))) i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    (mem_insert_of_mem (mem_map_of_mem (Fin.succEmb m) hj)) ?_
  · rw [erase_insert_of_ne (Fin.succ_ne_zero j).symm, Finset.insert_comm] at this
    unfold UniformEMC.lk
    rwa [map_insert, map_erase]
  · rw [mem_insert, not_or]
    exact ⟨Fin.succ_ne_zero i, fun h' => hi ((mem_map' (Fin.succEmb m)).mp h')⟩

lemma SI.dl_le_lk {g : Finset (Fin (m + 1)) → ℝ} (h : SI g) (S : Finset (Fin m)) : UniformEMC.dl g
    S ≤ UniformEMC.lk g S :=
  h.mono _ _ (subset_insert 0 _)

/-- **The middle inequality** `g(S ∪ {2}) ≤ g(S ∪ {1})`: this is where shiftedness is used. -/
lemma SI.middle {g : Finset (Fin (m + 2)) → ℝ} (h : SI g) (S : Finset (Fin m)) :
    UniformEMC.lk (UniformEMC.dl g) S ≤ UniformEMC.dl (UniformEMC.lk g) S := by
  have h0 : (0 : Fin (m + 2)) ∉ (insert 0 (S.map (Fin.succEmb m))).map (Fin.succEmb (m + 1)) :=
    zero_notMem_map_succ _
  have h1 : Fin.succ 0 ∈ (insert 0 (S.map (Fin.succEmb m))).map (Fin.succEmb (m + 1)) :=
    mem_map_of_mem (Fin.succEmb (m + 1)) (mem_insert_self _ _)
  have := h.shift _ 0 (Fin.succ 0) (Fin.succ_pos 0) h1 h0
  have e : ((insert 0 (S.map (Fin.succEmb m))).map (Fin.succEmb (m + 1))).erase (Fin.succ 0) =
      (S.map (Fin.succEmb m)).map (Fin.succEmb (m + 1)) := by
    rw [map_insert]
    exact erase_insert fun h' => zero_notMem_map_succ S ((mem_map' (Fin.succEmb (m + 1))).mp h')
  rwa [e] at this

/-! ### Disjoint sets -/

lemma disjoint_map_succ {S T : Finset (Fin m)} (h : Disjoint S T) :
    Disjoint (S.map (Fin.succEmb m)) (T.map (Fin.succEmb m)) := (disjoint_map _).mpr h

lemma disjoint_insert_map_succ {S T : Finset (Fin m)} (h : Disjoint S T) :
    Disjoint (insert 0 (S.map (Fin.succEmb m))) (T.map (Fin.succEmb m)) :=
  disjoint_insert_left.mpr ⟨zero_notMem_map_succ T, disjoint_map_succ h⟩

lemma univ_fin_succ : (univ : Finset (Fin (m + 1))) = insert 0 (univ.map (Fin.succEmb m)) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The union of three sets without the first point, one of which is enlarged by the first point. -/
lemma union_lift (T₁ T₂ T₃ : Finset (Fin m)) : insert 0 (T₁.map (Fin.succEmb m)) ∪ T₂.map
    (Fin.succEmb m) ∪ T₃.map (Fin.succEmb m) =
    insert 0 ((T₁ ∪ T₂ ∪ T₃).map (Fin.succEmb m)) := by
  rw [map_union, map_union, insert_union, insert_union]

/-- **Averaging over random partitions.**  If `f₁(T₁) + f₂(T₂) + f₃(T₃) ≤ c` for all partitions of
  `[m]`, then `E f₁ + E f₂ + E f₃ ≤ c`. -/
theorem part_le : ∀ {m : ℕ} {f₁ f₂ f₃ : Finset (Fin m) → ℝ} {c : ℝ}, (∀ T₁ T₂ T₃ : Finset (Fin m),
    Disjoint T₁ T₂ → Disjoint T₁ T₃ →
    Disjoint T₂ T₃ → T₁ ∪ T₂ ∪ T₃ = univ → f₁ T₁ + f₂ T₂ + f₃ T₃ ≤ c) → Ex f₁ + Ex f₂ + Ex f₃ ≤ c
      := by
  intro m
  induction m with
  | zero =>
    intro f₁ f₂ f₃ c h
    rw [Ex_zero, Ex_zero, Ex_zero]
    exact h ∅ ∅ ∅ (by simp) (by simp) (by simp) (Subsingleton.elim _ _)
  | succ m ih =>
    intro f₁ f₂ f₃ c h
    have h1 : Ex (lk f₁) + Ex (dl f₂) + Ex (dl f₃) ≤ c := ih fun T₁ T₂ T₃ d₁ d₂ d₃ hu =>
      h _ _ _ (disjoint_insert_map_succ d₁) (disjoint_insert_map_succ d₂) (disjoint_map_succ d₃)
        (by rw [union_lift, hu, univ_fin_succ])
    have h2 : Ex (lk f₂) + Ex (dl f₁) + Ex (dl f₃) ≤ c := ih fun T₂ T₁ T₃ d₁ d₂ d₃ hu => by
      have := h (T₁.map (Fin.succEmb m)) (insert 0 (T₂.map (Fin.succEmb m))) (T₃.map (Fin.succEmb
        m)) (disjoint_insert_map_succ d₁).symm
        (disjoint_map_succ d₃) (disjoint_insert_map_succ d₂)
        (by rw [union_comm (T₁.map _), union_lift, hu, univ_fin_succ])
      change f₂ _ + f₁ _ + f₃ _ ≤ c
      linarith
    have h3 : Ex (lk f₃) + Ex (dl f₁) + Ex (dl f₂) ≤ c := ih fun T₃ T₁ T₂ d₁ d₂ d₃ hu => by
      have := h (T₁.map (Fin.succEmb m)) (T₂.map (Fin.succEmb m)) (insert 0 (T₃.map (Fin.succEmb
        m))) (disjoint_map_succ d₃)
        (disjoint_insert_map_succ d₁).symm (disjoint_insert_map_succ d₂).symm
        (by rw [union_comm, ← union_assoc, union_lift, hu, univ_fin_succ])
      change f₃ _ + f₁ _ + f₂ _ ≤ c
      linarith
    rw [Ex_succ f₁, Ex_succ f₂, Ex_succ f₃]
    linarith

/-! ### Indicator functions -/

/-- The indicator function of a family. -/
def ind (U : Finset (Finset (Fin m))) (S : Finset (Fin m)) : ℝ := if S ∈ U then 1 else 0

lemma unit01_ind (U : Finset (Finset (Fin m))) : Unit01 (ind U) := fun S => by
  unfold ind
  split_ifs <;> norm_num

lemma ind_compl (U : Finset (Finset (Fin m))) (S : Finset (Fin m)) : ind Uᶜ S = 1 - ind U S := by
  unfold ind
  by_cases h : S ∈ U <;> simp [h]

lemma Ex_ind_compl (U : Finset (Finset (Fin m))) : Ex (ind U) = 1 - Ex (ind Uᶜ) := by
  have h : Ex (ind U) + Ex (ind Uᶜ) = Ex fun _ : Finset (Fin m) => (1 : ℝ) := by
    rw [Ex, Ex, Ex, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [ind_compl]
    ring
  rw [Ex_const] at h
  linarith

/-- The measure of a family, level by level. -/
lemma Ex_ind_levels (U : Finset (Finset (Fin m))) :
    Ex (ind U) = ∑ j ∈ range (m + 1), (#(U.filter fun S => #S = j) : ℝ) * ((1 / 3) ^ j * (2 / 3) ^
      (m - j)) := by
  have h1 : Ex (ind U) = ∑ S ∈ U, (1 / 3 : ℝ) ^ #S * (2 / 3) ^ (m - #S) := by
    rw [Ex, ← Finset.sum_filter_add_sum_filter_not univ (fun S => S ∈ U)]
    rw [Finset.sum_eq_zero (s := univ.filter fun S => ¬ S ∈ U) fun S hS => by rw [ind,
      ite_eq_right (mem_filter.mp hS).2, mul_zero], add_zero]
    refine sum_congr (by ext S; simp) fun S hS => ?_
    rw [ind, ite_eq_left hS, mul_one]
  rw [h1, ← sum_fiberwise_of_maps_to (g := card) (t := range (m + 1))]
  · refine sum_congr rfl fun j _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
  · intro S _
    rw [mem_range]
    have : #S ≤ m := by simpa using S.card_le_univ
    omega

end UniformEMC
