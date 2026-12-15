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

public import LeanPool.ErdosMatchingThree.Uniform.Stability
public import LeanPool.ErdosMatchingThree.Uniform.Tail
public import LeanPool.ErdosMatchingThree.Uniform.NearStar

/-!
Uniform.lean — THEOREM U1: the exact Erdős matching theorem for three sets,
    for every r ≥ 1 and every n ≥ 3r + 10√r.
  No hypotheses beyond the statement, no external verifier.

  * `emc_uniform_10sqrt`          |F| ≤ C(n, r) - C(n-2, r)
  * `emc_uniform_10sqrt_eq_iff`   r ≥ 2: equality if and only if F is a 2-star {S : |S| = r,
    u ∈ S or v ∈ S}

  Proof for a shifted family F with |F| ≥ C(n, r) - C(n-2, r).  Let D be the members that avoid the
    points 1 and 2.
  1. Kruskal–Katona: the up-closure A of F has μ_{1/3}(A) ≥ 5/9 - θ, θ < 1/1250
    (`measure_upC`, `tail_A`)
  2. Stability: the part of A that avoids {1, 2} has measure d ≤ (3/2) θ
    (`stability_cor`)
  3. Local LYM: |D| / C(n-2, r) ≤ 2d;  counting: |M₁| + |M₂| ≤ |D|;  hence e ≤ 2/25
    (`tail_B`, `tail_C`)
  4. The Near-Star Lemma gives D = ∅.  So F is contained in the 2-star on {1, 2}.
  Arbitrary families: induction along shifts (`shift_induction`, `star_of_shift`).
-/

@[expose] public section

open Finset

namespace UniformEMC

variable {n r : ℕ}

/-! ### The up-closure of a shifted family -/

/-- The indicator function of the up-closure of a shifted family is shifted increasing. -/
lemma SI_upC {F : Finset (Finset (Fin n))} (hs : Shifted F) : SI (ind (upC F)) := by
  have le : ∀ S T : Finset (Fin n), (S ∈ upC F → T ∈ upC F) → ind (upC F) S ≤ ind (upC F) T := by
    intro S T h
    by_cases h1 : S ∈ upC F
    · rw [ind, ind, ite_eq_left h1, ite_eq_left (h h1)]
    · rw [ind, ite_eq_right h1]
      exact (unit01_ind _ T).1
  refine ⟨fun S T hST => le S T fun h => isUpperSet_upC F hST h, fun S i j hij hj hi =>
    le _ _ fun h => ?_⟩
  obtain ⟨X, hX, hXS⟩ := mem_upC.mp h
  rw [mem_upC]
  by_cases hjX : j ∈ X
  · exact ⟨_, hs X hX i j hij hjX (fun h' => hi (hXS h')), insert_subset_insert i
    (erase_subset_erase j hXS)⟩
  · exact ⟨X, hX, fun x hx => mem_insert_of_mem (mem_erase.mpr ⟨fun h' => hjX (h' ▸ hx), hXS hx⟩)⟩

/-- The indicator function of the up-closure of a family without three pairwise disjoint members is
  H-dependent. -/
lemma HDep_upC {F : Finset (Finset (Fin n))} (ne : ∀ S ∈ F, S.Nonempty) (h : NoThreeDisjoint F) :
    HDep (ind (upC F)) (ind (upC F)) (ind (upC F)) := by
  intro X Y Z d₁ d₂ d₃
  have le1 : ∀ S, H (ind (upC F) S) ≤ 1 := fun S => (H_mem (unit01_ind _ S)).2
  have z : ∀ S, S ∉ upC F → H (ind (upC F) S) = -2 := fun S hS => by rw [ind, ite_eq_right hS,
    H_zero]
  by_cases hX : X ∈ upC F
  · by_cases hY : Y ∈ upC F
    · by_cases hZ : Z ∈ upC F
      · exfalso
        obtain ⟨X', hX', sX⟩ := mem_upC.mp hX
        obtain ⟨Y', hY', sY⟩ := mem_upC.mp hY
        obtain ⟨Z', hZ', sZ⟩ := mem_upC.mp hZ
        exact h.elim ne hX' hY' hZ' (disjoint_of_subset_left sX (disjoint_of_subset_right sY d₁))
          (disjoint_of_subset_left sX (disjoint_of_subset_right sZ d₂)) (disjoint_of_subset_left sY
            (disjoint_of_subset_right sZ d₃))
      · linarith [le1 X, le1 Y, z Z hZ]
    · linarith [le1 X, le1 Z, z Y hY]
  · linarith [le1 Y, le1 Z, z X hX]

/-! ### Local LYM -/

/-- The measure of an up-set is at least the share of its `r`-sets times `P(Bin(m, 1/3) ≥ r)`. -/
lemma share_mul_le {m : ℕ} {V : Finset (Finset (Fin m))} (hV : IsUpperSet (V : Set (Finset (Fin
    m)))) (hr : r ≤ m) :
    (#(V.filter fun S => #S = r) : ℝ) / m.choose r * (1 - Pl m r) ≤ Ex (ind V) := by
  set φ : ℝ := (#(V.filter fun S => #S = r) : ℝ) / m.choose r with hφ
  have c0 : ∀ j ≤ m, (0 : ℝ) < m.choose j := fun j hj => by exact_mod_cast Nat.choose_pos hj
  have share : ∀ j, r ≤ j → j ≤ m → φ * m.choose j ≤ #(V.filter fun S => #S = j) := by
    intro j hj hjm
    have h1 := co_density_anti hV hj
    rw [Fintype.card_fin] at h1
    have e : ∀ i ≤ m, (#(co V i) : ℝ) / m.choose i = 1 - #(V.filter fun S =>
      #S = i) / m.choose i := by
      intro i hi
      have h2 := card_level V i
      rw [Fintype.card_fin] at h2
      have h3 : (m.choose i : ℝ) = #(V.filter fun S => #S = i) + #(co V i)
        := by exact_mod_cast h2.symm
      have := (c0 i hi).ne'
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq this, h3]
      ring
    rw [e j hjm, e r hr] at h1
    rw [← le_div_iff₀ (c0 j hjm)]
    linarith
  have h1 : ∑ j ∈ range r, (m.choose j : ℝ) * ((1 / 3) ^ j * (2 / 3) ^ (m - j)) + ∑ j ∈ Ico r (m +
    1), (m.choose j : ℝ) * ((1 / 3) ^ j * (2 / 3) ^ (m - j)) = 1 := by
    rw [sum_range_add_sum_Ico _ (by omega : r ≤ m + 1), sum_choose_range,
      Pl_full m (Nat.lt_succ_self m)]
  rw [sum_choose_range] at h1
  rw [show 1 - Pl m r = ∑ j ∈ Ico r (m + 1), (m.choose j : ℝ) * ((1 / 3) ^ j * (2 / 3) ^ (m - j))
    by linarith, mul_sum, Ex_ind_levels,
    ← sum_range_add_sum_Ico _ (by omega : r ≤ m + 1)]
  have h2 : 0 ≤ ∑ j ∈ range r, (#(V.filter fun S => #S = j) : ℝ) * ((1 / 3) ^ j * (2 / 3) ^ (m -
    j)) := sum_nonneg fun _ _ => by positivity
  refine le_trans (sum_le_sum fun j hj => ?_) (le_add_of_nonneg_left h2)
  rw [← mul_assoc]
  rw [mem_Ico] at hj
  exact mul_le_mul_of_nonneg_right (share j hj.1 (by omega)) (by positivity)

/-! ### Shifted families -/

/-- A subset of the last `m` points of `[m+2]`. -/
def lift2 {m : ℕ} (S : Finset (Fin m)) : Finset (Fin (m + 2)) := (S.map (Fin.succEmb m)).map
    (Fin.succEmb (m + 1))

lemma zero_notMem_lift2 {m : ℕ} (S : Finset (Fin m)) : (0 : Fin (m + 2)) ∉ lift2 S :=
    zero_notMem_map_succ _

lemma one_notMem_lift2 {m : ℕ} (S : Finset (Fin m)) : (1 : Fin (m + 2)) ∉ lift2 S := by
  intro h
  have h1 : (1 : Fin (m + 2)) = Fin.succEmb (m + 1) 0 := rfl
  rw [h1, lift2, mem_map'] at h
  exact zero_notMem_map_succ S h

lemma exists_lift2 {m : ℕ} {T : Finset (Fin (m + 2))} (h0 : (0 : Fin (m + 2)) ∉ T) (h1 : (1 : Fin
    (m + 2)) ∉ T) : ∃ S, lift2 S = T := by
  refine ⟨univ.filter fun x => x.succ.succ ∈ T, ?_⟩
  ext x
  refine Fin.cases ?_ (fun x => ?_) x
  · exact ⟨fun h => absurd h (zero_notMem_lift2 _), fun h => absurd h h0⟩
  · refine Fin.cases ?_ (fun x => ?_) x
    · exact ⟨fun h => absurd h (one_notMem_lift2 _), fun h => absurd h h1⟩
    · simp [lift2]

/-- The part of the up-closure that avoids the first two points. -/
def offC {m : ℕ} (F : Finset (Finset (Fin (m + 2)))) : Finset (Finset (Fin m)) :=
    univ.filter fun S => lift2 S ∈ upC F

lemma dl_dl_ind {m : ℕ} (F : Finset (Finset (Fin (m + 2)))) : dl (dl (ind (upC F))) = ind (offC F)
    := by
  funext S
  change ind (upC F) (lift2 S) = ind (offC F) S
  simp [ind, offC]

/-- The members that avoid the first two points are the `r`-sets of `offC F`. -/
lemma card_dPart_le {m : ℕ} {F : Finset (Finset (Fin (m + 2)))} (hF : ∀ S ∈ F,
    #S = r) : #(dPart F 0 1) ≤ #((offC F).filter fun S => #S = r) := by
  have : dPart F 0 1 ⊆ ((offC F).filter fun S => #S = r).image lift2 := by
    intro T hT
    obtain ⟨t1, t2, t3⟩ := mem_dPart.mp hT
    obtain ⟨S, rfl⟩ := exists_lift2 t2 t3
    have cS : #S = r := by
      rw [← hF _ t1, lift2, card_map, card_map]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (mem_upC_of_card hF (hF _ t1)).mpr t1⟩, cS⟩)
  exact (card_le_card this).trans card_image_le

/-- A family without members that avoid two given points, with at least as many members as the
  2-star, is the 2-star. -/
lemma eq_star_of_dPart_empty {u v : Fin n} (huv : u ≠ v) {F : Finset (Finset (Fin n))} (hF : ∀ S ∈
    F, #S = r)
    (hc : n.choose r - (n - 2).choose r ≤ #F) (hD : ¬ (dPart F u v).Nonempty) : F = starU r u v
      := by
  rw [not_nonempty_iff_eq_empty] at hD
  refine eq_of_subset_of_card_le (fun S hS => ?_) (by rw [card_starU r huv]; exact hc)
  rw [mem_starU]
  refine ⟨hF S hS, ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  have : S ∈ dPart F u v := mem_dPart.mpr ⟨hS, hcon⟩
  rw [hD] at this
  exact notMem_empty S this

/-- **The main step**: a shifted family with at least as many members as the 2-star is the 2-star
  on the first two points. -/
theorem shifted_star {m : ℕ} (hr : 2 ≤ r) (hn : (3 * r : ℝ) + 10 * Real.sqrt r ≤ (m + 2 : ℕ)) {F :
    Finset (Finset (Fin (m + 2)))}
    (hF : ∀ S ∈ F, #S = r) (h : NoThreeDisjoint F) (hs : Shifted F) (hc : (m + 2).choose r -
      m.choose r ≤ #F) : F = starU r 0 1 := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have hn1 := n0_le (by omega) hn
  have hn2 := (n0_bounds hr).1
  have ne : ∀ S ∈ F, S.Nonempty := fun S hS => card_pos.mp (by rw [hF S hS]; omega)
  have hm2 : m + 2 - 2 = m := rfl
  -- the tails
  have tA := tail_A hr hn
  have tB := tail_B hr hn
  have tC := tail_C hr hn
  rw [hm2] at tA tB tC
  set P := Pl m (r - 1) with hP
  -- 1. the measure of the up-closure
  have hE := measure_upC hr (by omega) (by omega) hF (by rw [hm2]; exact hc)
  rw [hm2, ← hP] at hE
  -- 2. stability
  have hd := stability_cor (unit01_ind (upC F)) (SI_upC hs) (HDep_upC ne h) (θ :=
    5 / 9 * P) (by linarith) (by linarith)
  -- D is empty
  have hD : ¬ (dPart F 0 1).Nonempty := by
    intro hD
    refine absurd (near_star_lemma hr (by omega) hF h h01 hD ?_) (by rw [hm2]; omega)
    rw [hm2]
    -- 3. the part of the up-closure that avoids the first two points
    have eV := dl_dl_ind F
    have cV := card_dPart_le hF
    have uV : IsUpperSet (offC F : Set (Finset (Fin m))) := by
      intro S T hST hS
      rw [mem_coe, offC, mem_filter] at hS ⊢
      exact ⟨mem_univ _, isUpperSet_upC F (map_subset_map.mpr (map_subset_map.mpr hST)) hS.2⟩
    set V := offC F
    have hL := share_mul_le uV (by omega : r ≤ m)
    rw [← eV] at hL
    -- 4. the numbers
    have hB := card_bookkeeping (by omega : 1 ≤ r) hF h01
    rw [hm2] at hB
    have hle := Nat.choose_le_choose r (by omega : m ≤ m + 2)
    have hM : (#(missing F r 0 1) + #(missing F r 1 0) : ℝ) ≤ #(V.filter fun S => #S = r) := by
      exact_mod_cast (by omega : #(missing F r 0 1) + #(missing F r 1 0) ≤ #(V.filter fun S =>
        #S = r))
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [show k + 1 - 1 = k from rfl] at *
    have c1 : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos (by omega)
    have c2 : (0 : ℝ) < m.choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have c3 : (m.choose (k + 1) : ℝ) * (k + 1) ≤ m.choose k * m := by
      have h1 := Nat.choose_succ_right_eq m k
      have h2 : m.choose (k + 1) * (k + 1) ≤ m.choose k * m := by
        rw [h1]
        exact Nat.mul_le_mul_left _ (Nat.sub_le m k)
      exact_mod_cast h2
    set v : ℝ := (#(V.filter fun S => #S = k + 1) : ℝ) with hv
    have v0 : 0 ≤ v := Nat.cast_nonneg _
    have hφ : v / m.choose (k + 1) ≤ 5 / 3 * P := by
      have h0 : 0 ≤ v / m.choose (k + 1) := by positivity
      nlinarith
    rw [div_le_iff₀ c2] at hφ
    have P0 : 0 ≤ P := Pl_nonneg _ _
    rw [div_le_iff₀ c1]
    push_cast at tB
    have hk : (0 : ℝ) < k + 1 := by positivity
    -- v (k+1) ≤ (5/3) P C(m,k+1) (k+1) ≤ (5/3) P m C(m,k) ≤ (5/3) (468/25000) (k+1) C(m,k)
    have s1 : v * (k + 1) ≤ 5 / 3 * (468 / 25000) * m.choose k * (k + 1) := by
      calc v * (k + 1) ≤ 5 / 3 * P * m.choose (k + 1) * (k + 1) :=
          mul_le_mul_of_nonneg_right hφ hk.le
        _ = 5 / 3 * P * (m.choose (k + 1) * (k + 1)) := by ring
        _ ≤ 5 / 3 * P * (m.choose k * m) := mul_le_mul_of_nonneg_left c3 (by positivity)
        _ = 5 / 3 * m.choose k * (m * P) := by ring
        _ ≤ 5 / 3 * m.choose k * (468 / 25000 * (k + 1)) := mul_le_mul_of_nonneg_left tB (by
          positivity)
        _ = _ := by ring
    have s2 := le_of_mul_le_mul_right s1 hk
    nlinarith
  exact eq_star_of_dPart_empty h01 hF (by rw [hm2]; exact hc) hD

/-! ### All families -/

/-- A family with at least as many members as the 2-star is a 2-star (`r ≥ 2`, `n ≥ 3r + 10√r`). -/
theorem eq_star_of_le (hr : 2 ≤ r) (hn : (3 * r : ℝ) + 10 * Real.sqrt r ≤ n) (F : Finset (Finset
    (Fin n))) :
    (∀ S ∈ F, #S = r) → NoThreeDisjoint F → n.choose r - (n - 2).choose r ≤ #F → ∃ u v : Fin n,
      u ≠ v ∧ F = starU r u v := by
  have hn1 := n0_le (by omega) hn
  have hn2 := (n0_bounds hr).1
  refine shift_induction (P := fun F => (∀ S ∈ F, #S = r) → NoThreeDisjoint F → n.choose r - (n -
    2).choose r ≤ #F →
    ∃ u v : Fin n, u ≠ v ∧ F = starU r u v) ?_ ?_ F
  · intro F hs hF h hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact ⟨0, 1, by simp, shifted_star hr hn hF h hs hc⟩
  · intro F i j hij ih hF h hc
    obtain ⟨x, y, hxy, he⟩ := ih (sized_shift hF) (h.shift i j) (by rw [card_shift]; exact hc)
    exact star_of_shift hr (by omega) hF h hij.ne hxy he

/-- **Theorem U1 (the Erdős matching conjecture for three sets, for every `r ≥ 1` and every `n ≥ 3r
  + 10√r`).**
A family of `r`-subsets of `[n]` without three pairwise disjoint members has at most `C(n,
r) - C(n-2, r)` members. -/
theorem emc_uniform_10sqrt : ∀ (r n : ℕ), 1 ≤ r → (3 * r : ℝ) + 10 * Real.sqrt r ≤ n → ∀ (F :
    Finset (Finset (Fin n))),
    (∀ S ∈ F, S.card = r) → NoThreeDisjoint F → F.card ≤ Nat.choose n r - Nat.choose (n - 2) r := by
  intro r n hr hn F hF h
  rcases hr.eq_or_lt with rfl | hr
  · -- r = 1: three singletons are pairwise disjoint
    by_contra hc
    have h1 := n0_le le_rfl hn
    have h2 : 2 ≤ n := by unfold n0 at h1; omega
    rw [Nat.choose_one_right, Nat.choose_one_right, not_le] at hc
    obtain ⟨X, hX, Y, hY, Z, hZ, n₁, n₂, n₃⟩ := two_lt_card.mp (by omega : 2 < #F)
    obtain ⟨x, rfl⟩ := card_eq_one.mp (hF X hX)
    obtain ⟨y, rfl⟩ := card_eq_one.mp (hF Y hY)
    obtain ⟨z, rfl⟩ := card_eq_one.mp (hF Z hZ)
    refine h ⟨_, hX, _, hY, _, hZ, n₁, n₂, n₃, ?_, ?_, ?_⟩ <;> rw [disjoint_singleton] <;> rintro
      rfl
    · exact n₁ rfl
    · exact n₂ rfl
    · exact n₃ rfl
  · by_contra hc
    obtain ⟨u, v, huv, he⟩ := eq_star_of_le hr hn F hF h (not_le.mp hc).le
    rw [he, card_starU r huv] at hc
    exact hc le_rfl

/-- **Theorem U1, the case of equality.**  Let `r ≥ 2` and `n ≥ 3r + 10√r`.  A family of
  `r`-subsets of `[n]` without three pairwise
disjoint members has exactly `C(n, r) - C(n-2, r)` members if and only if it is a 2-star `{S : |S|
= r, u ∈ S or v ∈ S}`, `u ≠ v`. -/
theorem emc_uniform_10sqrt_eq_iff (r n : ℕ) (hr : 2 ≤ r) (hn : (3 * r : ℝ) + 10 * Real.sqrt r ≤ n)
    (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, S.card = r) (h : NoThreeDisjoint F) :
    F.card = Nat.choose n r - Nat.choose (n - 2) r ↔ ∃ u v : Fin n, u ≠ v ∧ F = univ.filter fun S
      => S.card = r ∧ (u ∈ S ∨ v ∈ S) := by
  constructor
  · exact fun he => eq_star_of_le hr hn F hF h he.ge
  · rintro ⟨u, v, huv, rfl⟩
    exact card_starU r huv

end UniformEMC
