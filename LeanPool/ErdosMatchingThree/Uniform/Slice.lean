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

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Tactic
public import Mathlib.Probability.Moments.SubGaussian

/-!
Slice.lean — functions on the k-element subsets of a finite set.

  Spectral part.  `up` and `dn` are the two one-step operators between neighbouring levels.  They
    are adjoint to each other and
  dn ∘ up - up ∘ dn = N - 2j on level j (the sl₂ relation).  A two-line induction gives the norm of
    `dn` and `up` on functions that are
  orthogonal to all functions of "degree" at most 1 (`Perp`); no eigenspaces are needed.

  * `slice_contract`   for a function f on k-sets with `Perp f`, the averages of f over the
    k-subsets of a j-set satisfy
                       E[avg²] ≤ σ² E[f²],   σ² = k(k-1)(N-j)(N-j-1) / (j(j-1)(N-k)(N-k-1))

  Moment part.
  * `bernoulli_mgf`    1 - p + p e^δ ≤ exp(pδ + δ²/8)      (Hoeffding's lemma for one bit)
  * `slice_mgf`        E exp(∑_{x ∈ S} c_x) ≤ exp(k·mean(c) + ¼ ∑ (c_x - mean(c))²)  for a random
    k-set S.   Induction on the ground set.
-/

@[expose] public section


open Finset

namespace UniformEMC

section Spectral

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `(dn g)(Y) = ∑_{x ∉ Y} g(Y ∪ {x})`. -/
def dn (g : Finset α → ℝ) (Y : Finset α) : ℝ := ∑ x ∈ Yᶜ, g (insert x Y)

/-- `(up g)(Z) = ∑_{z ∈ Z} g(Z \ {z})`. -/
def up (g : Finset α → ℝ) (Z : Finset α) : ℝ := ∑ z ∈ Z, g (Z.erase z)

/-- The squared norm (sum over all subsets). -/
def nsq (g : Finset α → ℝ) : ℝ := ∑ S, g S ^ 2

/-- `g` lives on the sets of size `j`. -/
def Lev (j : ℕ) (g : Finset α → ℝ) : Prop := ∀ S, #S ≠ j → g S = 0

/-- `g` is orthogonal to the functions `S ↦ 1[x ∈ S]`. -/
def Perp (g : Finset α → ℝ) : Prop := ∀ x, ∑ S, (if x ∈ S then g S else 0) = 0

omit [DecidableEq α] in
lemma nsq_nonneg (g : Finset α → ℝ) : 0 ≤ nsq g := sum_nonneg fun _ _ => sq_nonneg _

/-- `up` and `dn` are adjoint. -/
lemma sum_up_mul (h g : Finset α → ℝ) : ∑ Z, up h Z * g Z = ∑ Y, h Y * dn g Y := by
  simp only [up, dn, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1,
    p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨Z, z⟩ _
    simp
  · rintro ⟨Y, x⟩ _
    simp
  · rintro ⟨Z, z⟩ h
    simp only [mem_sigma, mem_univ, true_and] at h
    simp [insert_erase h]
  · rintro ⟨Y, x⟩ h
    simp only [mem_sigma, mem_univ, true_and, mem_compl] at h
    simp [erase_insert h]
  · rintro ⟨Z, z⟩ h
    simp only [mem_sigma, mem_univ, true_and] at h
    simp [insert_erase h]

/-- The sl₂ relation. -/
lemma dn_up (g : Finset α → ℝ) (Y : Finset α) :
    dn (up g) Y = up (dn g) Y + ((Fintype.card α : ℝ) - 2 * #Y) * g Y := by
  have h1 : dn (up g) Y = ∑ x ∈ Yᶜ, (g Y + ∑ z ∈ Y, g (insert x (Y.erase z))) := by
    refine sum_congr rfl fun x hx => ?_
    rw [mem_compl] at hx
    rw [up, sum_insert hx, erase_insert hx]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    rw [erase_insert_of_ne]
    rintro rfl
    exact hx hz
  have h2 : up (dn g) Y = ∑ z ∈ Y, (g Y + ∑ x ∈ Yᶜ, g (insert x (Y.erase z))) := by
    refine sum_congr rfl fun z hz => ?_
    have e : (Y.erase z)ᶜ = insert z Yᶜ := by
      ext x
      simp only [mem_compl, mem_erase, mem_insert]
      tauto
    rw [dn, e, sum_insert (by simpa using hz), insert_erase hz]
  have h3 : (#Yᶜ : ℝ) = Fintype.card α - #Y := by
    rw [card_compl, Nat.cast_sub (card_le_univ Y)]
  rw [h1, h2, sum_add_distrib, sum_add_distrib, sum_comm, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, h3]
  ring

lemma nsq_up {j : ℕ} {g : Finset α → ℝ} (h : Lev j g) : nsq (up g) = nsq (dn g) + ((Fintype.card α
    : ℝ) - 2 * j) * nsq g := by
  have e1 : nsq (up g) = ∑ Y, g Y * dn (up g) Y := by
    rw [← sum_up_mul]
    exact sum_congr rfl fun _ _ => sq _
  have e2 : nsq (dn g) = ∑ Y, up (dn g) Y * g Y := by
    rw [sum_up_mul]
    exact sum_congr rfl fun _ _ => sq _
  rw [e1, e2, nsq, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun Y _ => ?_
  rw [dn_up]
  by_cases hY : #Y = j
  · rw [hY]
    ring
  · rw [h Y hY]
    ring

lemma Lev.dn {j : ℕ} {g : Finset α → ℝ} (h : Lev (j + 1) g) : Lev j (dn g) := by
  intro Y hY
  refine sum_eq_zero fun x hx => h _ ?_
  rw [card_insert_of_notMem (mem_compl.mp hx)]
  omega

omit [Fintype α] in
lemma Lev.up {j : ℕ} {g : Finset α → ℝ} (h : Lev j g) : Lev (j + 1) (up g) := by
  intro Z hZ
  refine sum_eq_zero fun z hz => h _ ?_
  rw [card_erase_of_mem hz]
  have := card_pos.mpr ⟨z, hz⟩
  omega

lemma Perp.dn {j : ℕ} {g : Finset α → ℝ} (h : Lev (j + 1) g) (hp : Perp g) : Perp (dn g) := by
  intro x
  have e := sum_up_mul (fun Y => if x ∈ Y then (1 : ℝ) else 0) g
  have e1 : ∑ Y, (if x ∈ Y then UniformEMC.dn g Y else 0) = ∑ Y, (if x ∈ Y then (1 : ℝ) else 0) *
    UniformEMC.dn g Y :=
    sum_congr rfl fun Y _ => by split_ifs <;> simp
  suffices h' : ∑ Z, UniformEMC.up (fun Y => if x ∈ Y then (1 : ℝ) else 0) Z * g Z = j * ∑ Z,
    (if x ∈ Z then g Z else 0) by
    rw [e1, ← e, h', hp x, mul_zero]
  rw [mul_sum]
  refine sum_congr rfl fun Z _ => ?_
  by_cases hZ : #Z = j + 1
  · have e2 : UniformEMC.up (fun Y => if x ∈ Y then (1 : ℝ) else 0) Z = if x ∈ Z then (j : ℝ) else
    0 := by
      split_ifs with hx
      · rw [UniformEMC.up, ← add_sum_erase _ _ hx]
        simp only [notMem_erase, ite_false, zero_add]
        rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun z hz => ite_eq_left (mem_erase.mpr
          ⟨(ne_of_mem_erase hz).symm, hx⟩)), sum_const,
          card_erase_of_mem hx, hZ]
        simp
      · exact sum_eq_zero fun z _ => ite_eq_right fun h' => hx (mem_of_mem_erase h')
    rw [e2]
    split_ifs <;> simp
  · rw [h Z hZ]
    simp

/-- A function on a level `j ≥ 1` with `Perp` has sum zero. -/
lemma Perp.sum_eq_zero {j : ℕ} {g : Finset α → ℝ} (h : Lev j g) (hj : 1 ≤ j) (hp : Perp g) : ∑ S,
    g S = 0 := by
  have e : ∑ x : α, ∑ S : Finset α, (if x ∈ S then g S else 0) = j * ∑ S, g S := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    by_cases hS : #S = j
    · rw [hS]
    · rw [h S hS]
      simp
  rw [sum_congr rfl (g := fun _ => (0 : ℝ)) (fun x _ => hp x), sum_const_zero] at e
  have hj' : (j : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp e.symm).resolve_left hj'

lemma Perp.up {j : ℕ} {g : Finset α → ℝ} (h : Lev j g) (hj : 1 ≤ j) (hp : Perp g) : Perp (up g)
    := by
  intro x
  have e := sum_up_mul g (fun Y => if x ∈ Y then (1 : ℝ) else 0)
  have e1 : ∑ Y, (if x ∈ Y then UniformEMC.up g Y else 0) = ∑ Y, UniformEMC.up g Y * (if x ∈ Y then
    (1 : ℝ) else 0) :=
    sum_congr rfl fun Y _ => by split_ifs <;> simp
  rw [e1, e]
  have e2 : ∀ Y, g Y * UniformEMC.dn (fun Y => if x ∈ Y then (1 : ℝ) else 0) Y =
      g Y + ((Fintype.card α : ℝ) - j - 1) * (if x ∈ Y then g Y else 0) := by
    intro Y
    by_cases hY : #Y = j
    · have hc : (#Yᶜ : ℝ) = Fintype.card α - j := by
        rw [card_compl, Nat.cast_sub (card_le_univ Y), hY]
      by_cases hx : x ∈ Y
      · have : UniformEMC.dn (fun Y => if x ∈ Y then (1 : ℝ) else 0) Y = #Yᶜ := by
          rw [UniformEMC.dn, sum_congr rfl (g := fun _ => (1 : ℝ)) (fun z _ =>
            ite_eq_left (mem_insert_of_mem hx)), sum_const]
          simp
        rw [this, hc, ite_eq_left hx]
        ring
      · have : UniformEMC.dn (fun Y => if x ∈ Y then (1 : ℝ) else 0) Y = 1 := by
          rw [UniformEMC.dn, ← add_sum_erase _ _ (mem_compl.mpr hx), ite_eq_left (mem_insert_self x
            Y),
            Finset.sum_eq_zero (fun z hz => ite_eq_right (fun h' => ?_)), add_zero]
          rcases mem_insert.mp h' with h' | h'
          · exact ne_of_mem_erase hz h'.symm
          · exact hx h'
        rw [this, ite_eq_right hx]
        ring
    · rw [h Y hY]
      simp
  rw [sum_congr rfl fun Y _ => e2 Y, sum_add_distrib, ← mul_sum, hp x, hp.sum_eq_zero h hj]
  ring

/-- **The norm of `dn` beyond degree 1**, by induction on the level. -/
lemma nsq_dn_le (j : ℕ) : ∀ g : Finset α → ℝ, Lev (j + 1) g → Perp g → j + 2 ≤ Fintype.card α →
    nsq (dn g) ≤ ((j : ℝ) - 1) * (Fintype.card α - j - 2) * nsq g := by
  induction j with
  | zero =>
    intro g h hp _
    -- on level 1 the condition `Perp` says `g = 0`
    have hg : ∀ S, g S = 0 := by
      intro S
      by_cases hS : #S = 1
      · obtain ⟨x, rfl⟩ := card_eq_one.mp hS
        have := hp x
        rw [Finset.sum_eq_single {x}] at this
        · simpa using this
        · intro T _ hT
          split_ifs with hx
          · refine h T fun hc => hT ?_
            obtain ⟨y, rfl⟩ := card_eq_one.mp hc
            rw [mem_singleton.mp hx]
          · rfl
        · intro h'
          exact absurd (mem_univ _) h'
      · exact h S hS
    have e1 : nsq g = 0 := sum_eq_zero fun S _ => by rw [hg S]; norm_num
    have e2 : nsq (dn g) = 0 := sum_eq_zero fun S _ => by
      rw [dn, Finset.sum_eq_zero fun x _ => hg _]
      norm_num
    rw [e1, e2, mul_zero]
  | succ j ih =>
    intro g h hp hN
    have h1 : Lev (j + 1) (dn g) := h.dn
    have i1 := ih (dn g) h1 (hp.dn h) (by omega)
    have i2 := nsq_up h1
    have hN' : (j : ℝ) + 1 + 2 ≤ Fintype.card α := by exact_mod_cast hN
    -- Cauchy–Schwarz
    have i3 : nsq (dn g) ^ 2 ≤ nsq (up (dn g)) * nsq g := by
      have e : nsq (dn g) = ∑ Z, up (dn g) Z * g Z := by
        rw [sum_up_mul]
        exact sum_congr rfl fun _ _ => sq _
      rw [e]
      exact sum_mul_sq_le_sq_mul_sq _ _ _
    push_cast at i2 ⊢
    have i4 : nsq (up (dn g)) ≤ (j : ℝ) * (Fintype.card α - j - 3) * nsq (dn g) := by
      rw [i2]
      nlinarith
    have hc : 0 ≤ (j : ℝ) * (Fintype.card α - j - 3) := mul_nonneg (Nat.cast_nonneg j) (by linarith)
    have hn := nsq_nonneg (dn g)
    have hg := nsq_nonneg g
    rcases hn.eq_or_lt with h0 | h0
    · rw [← h0]
      have : 0 ≤ (j : ℝ) * (Fintype.card α - j - 3) * nsq g := mul_nonneg hc hg
      linarith
    · have i5 : nsq (dn g) * nsq (dn g) ≤ ((j : ℝ) * (Fintype.card α - j - 3) * nsq g) * nsq (dn g)
      := by
        calc nsq (dn g) * nsq (dn g) = nsq (dn g) ^ 2 := (sq _).symm
          _ ≤ nsq (up (dn g)) * nsq g := i3
          _ ≤ ((j : ℝ) * (Fintype.card α - j - 3) * nsq (dn g)) * nsq g :=
            mul_le_mul_of_nonneg_right i4 hg
          _ = _ := by ring
      have := le_of_mul_le_mul_right i5 h0
      linarith

lemma nsq_up_le {j : ℕ} {g : Finset α → ℝ} (h : Lev (j + 1) g) (hp : Perp g) (hN : j + 2 ≤
    Fintype.card α) :
    nsq (up g) ≤ (j : ℝ) * (Fintype.card α - j - 3) * nsq g := by
  have h1 := nsq_dn_le j g h hp hN
  have h2 := nsq_up h
  push_cast at h2
  rw [h2]
  nlinarith

/-! ### Averages over the `k`-subsets of a set -/

/-- The average of `f` over the `k`-subsets of `Z`. -/
noncomputable def av (k : ℕ) (f : Finset α → ℝ) (Z : Finset α) : ℝ := (∑ X ∈ Z.powersetCard k,
    f X) / (#Z).choose k

/-- The average, as a function on the sets of size `j`. -/
noncomputable def lv (j k : ℕ) (f : Finset α → ℝ) (Z : Finset α) : ℝ :=
    if #Z = j then av k f Z else 0

omit [DecidableEq α] [Fintype α] in
lemma lev_lv (j k : ℕ) (f : Finset α → ℝ) : Lev j (lv j k f) := fun _ hS => ite_eq_right hS

omit [Fintype α] in
lemma sum_powersetCard_erase (k : ℕ) (f : Finset α → ℝ) (Z : Finset α) :
    ∑ z ∈ Z, ∑ X ∈ (Z.erase z).powersetCard k, f X = ((#Z : ℝ) - k) * ∑ X ∈ Z.powersetCard k,
      f X := by
  have e : ∀ z ∈ Z, ∑ X ∈ (Z.erase z).powersetCard k, f X = ∑ X ∈ Z.powersetCard k,
    if z ∉ X then f X else 0 := by
    intro z _
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext X
    simp only [mem_powersetCard, mem_filter, subset_erase]
    tauto
  rw [sum_congr rfl e, sum_comm, mul_sum]
  refine sum_congr rfl fun X hX => ?_
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  have : Z.filter (fun z => z ∉ X) = Z \ X := by
    ext z
    simp
  rw [this, card_sdiff_of_subset h1, Nat.cast_sub (card_le_card h1), h2]

omit [Fintype α] in
lemma up_lv {j k : ℕ} (hk : k ≤ j) (f : Finset α → ℝ) (Z : Finset α) : up (lv j k f) Z = (j + 1) *
    lv (j + 1) k f Z := by
  by_cases hZ : #Z = j + 1
  · have e : ∀ z ∈ Z, lv j k f (Z.erase z) = (∑ X ∈ (Z.erase z).powersetCard k,
    f X) / j.choose k := by
      intro z hz
      have : #(Z.erase z) = j := by rw [card_erase_of_mem hz, hZ]; rfl
      rw [lv, ite_eq_left this, av, this]
    rw [up, sum_congr rfl e, ← sum_div, sum_powersetCard_erase, lv, ite_eq_left hZ, av, hZ]
    have c1 : (0 : ℝ) < j.choose k := by exact_mod_cast Nat.choose_pos hk
    have c2 : (0 : ℝ) < (j + 1).choose k
      := by exact_mod_cast Nat.choose_pos (hk.trans (Nat.le_succ j))
    have c3 : (j.choose k : ℝ) * (j + 1) = (j + 1).choose k * ((j + 1 : ℕ) - k) := by
      have := Nat.choose_mul_succ_eq j k
      rw [← Nat.cast_sub (hk.trans (Nat.le_succ j))]
      exact_mod_cast this
    rw [div_eq_iff c1.ne']
    field_simp
    linear_combination (-(∑ X ∈ Z.powersetCard k, f X)) * c3
  · rw [(lev_lv j k f).up Z hZ, lv, ite_eq_right hZ, mul_zero]

omit [DecidableEq α] [Fintype α] in
lemma lv_self {k : ℕ} {f : Finset α → ℝ} (h : Lev k f) : lv k k f = f := by
  funext Z
  by_cases hZ : #Z = k
  · rw [lv, ite_eq_left hZ, av, hZ]
    subst hZ
    simp
  · rw [lv, ite_eq_right hZ, h Z hZ]

lemma perp_lv {k : ℕ} (hk : 1 ≤ k) {f : Finset α → ℝ} (h : Lev k f) (hp : Perp f) {j : ℕ} (hj : k ≤
    j) : Perp (lv j k f) := by
  induction j, hj using Nat.le_induction with
  | base => rwa [lv_self h]
  | succ j hj ih =>
    have h1 := ih.up (lev_lv j k f) (hk.trans hj)
    intro x
    have h2 := h1 x
    have e : ∑ S, (if x ∈ S then up (lv j k f) S else 0) = (j + 1) * ∑ S,
      (if x ∈ S then lv (j + 1) k f S else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      split_ifs
      · exact up_lv hj f S
      · simp
    rw [e] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by positivity)

/-- **The contraction beyond degree 1.** -/
theorem slice_contract {k : ℕ} (hk : 1 ≤ k) {f : Finset α → ℝ} (h : Lev k f) (hp : Perp f) {j : ℕ}
    (hj : k ≤ j)
    (hN : j + 2 ≤ Fintype.card α) :
    nsq (lv j k f) * ((Fintype.card α).choose k * (j * (j - 1) * (Fintype.card α - k) *
      (Fintype.card α - k - 1))) ≤
      nsq f * ((Fintype.card α).choose j * (k * (k - 1) * (Fintype.card α - j) * (Fintype.card α -
        j - 1))) := by
  induction j, hj using Nat.le_induction with
  | base => rw [lv_self h]
  | succ j hj ih =>
    have i0 := ih (by omega)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    set N := Fintype.card α with hNdef
    have hN' : (i : ℝ) + 4 ≤ N := by exact_mod_cast (by omega : i + 4 ≤ N)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : k + 1 ≤ N)
    have i1 := nsq_up_le (lev_lv (i + 1) k f) (perp_lv hk h hp hj) (by omega)
    have i2 : nsq (up (lv (i + 1) k f)) = ((i : ℝ) + 2) ^ 2 * nsq (lv (i + 1 + 1) k f) := by
      rw [nsq, nsq, mul_sum]
      refine sum_congr rfl fun Z _ => ?_
      rw [up_lv hj]
      push_cast
      ring
    have c : (N.choose (i + 1 + 1) : ℝ) * (i + 2) = N.choose (i + 1) * (N - (i + 1)) := by
      have := Nat.choose_succ_right_eq N (i + 1)
      have h' : ((N - (i + 1) : ℕ) : ℝ) = N - (i + 1) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [← h']
      exact_mod_cast this
    rw [i2, ← hNdef] at i1
    have c1 : (0 : ℝ) ≤ N.choose k := Nat.cast_nonneg _
    push_cast at i0 i1 ⊢
    have w1 : 0 ≤ (N.choose k : ℝ) * ((i + 1) * (N - k) * (N - k - 1)) := by
      refine mul_nonneg c1 (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    have s1 := mul_le_mul_of_nonneg_right i1 w1
    have s2 := mul_le_mul_of_nonneg_left i0 (by linarith : (0 : ℝ) ≤ N - i - 3)
    have hi : (0 : ℝ) < i + 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hi
    calc ((i : ℝ) + 2) * (nsq (lv (i + 1 + 1) k f) * (N.choose k * ((i + 1 + 1) * (i + 1 + 1 - 1) *
      (N - k) * (N - k - 1))))
        = (i + 2) ^ 2 * nsq (lv (i + 1 + 1) k f) * (N.choose k * ((i + 1) * (N - k) * (N - k - 1)))
          := by ring
      _ ≤ i * (N - i - 3) * nsq (lv (i + 1) k f) * (N.choose k * ((i + 1) * (N - k) * (N - k - 1)))
        := s1
      _ = (N - i - 3) * (nsq (lv (i + 1) k f) * (N.choose k * ((i + 1) * (i + 1 - 1) * (N - k) * (N
        - k - 1)))) := by ring
      _ ≤ (N - i - 3) * (nsq f * (N.choose (i + 1) * (k * (k - 1) * (N - (i + 1)) * (N - (i + 1) -
        1)))) := s2
      _ = (N - i - 3) * nsq f * (k * (k - 1) * (N - (i + 1) - 1)) * (N.choose (i + 1) * (N - (i +
        1))) := by ring
      _ = (i + 2) * (nsq f * (N.choose (i + 1 + 1) * (k * (k - 1) * (N - (i + 1 + 1)) * (N - (i + 1
        + 1) - 1)))) := by
        rw [← c]
        ring

end Spectral

/-! ### Moments -/

open MeasureTheory ProbabilityTheory in
/-- **Hoeffding's lemma for one bit.** -/
lemma bernoulli_mgf {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (δ : ℝ) : 1 - p + p * Real.exp δ ≤ Real.exp
    (p * δ + δ ^ 2 / 8) := by
  -- the measure with weight `p` at `1` and `1 - p` at `0`
  let μ : Measure ℝ := ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith)]
    simp
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = p * f 1 + (1 - p) * f 0 := by
    intro f
    have i1 : ∀ c a : ℝ, Integrable f (ENNReal.ofReal c • Measure.dirac a) := fun c a =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure (i1 _ _) (i1 _ _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
    simp
  have hb : ∀ᵐ x ∂μ, id x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _ <;> simp [ae_dirac_eq]
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := id) (a := 0) (b :=
    1) aemeasurable_id hb).mgf_le δ
  rw [mgf, hint, hint] at h
  have e1 : p * Real.exp (δ * (id 1 - (p * id 1 + (1 - p) * id 0))) + (1 - p) * Real.exp (δ * (id 0
    - (p * id 1 + (1 - p) * id 0))) =
      Real.exp (-(p * δ)) * (1 - p + p * Real.exp δ) := by
    have e3 : δ * (id 1 - (p * id 1 + (1 - p) * id 0)) = -(p * δ) + δ := by simp; ring
    have e4 : δ * (id 0 - (p * id 1 + (1 - p) * id 0)) = -(p * δ) := by simp; ring
    rw [e3, e4, Real.exp_add]
    ring
  rw [e1] at h
  have e2 : ((((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)) * δ ^ 2 / 2 = δ ^ 2 / 8 := by
    push_cast
    simp
    ring
  rw [e2] at h
  calc 1 - p + p * Real.exp δ = Real.exp (p * δ) * (Real.exp (-(p * δ)) * (1 - p + p * Real.exp δ))
    := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp (p * δ) * Real.exp (δ ^ 2 / 8) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

/-- **The moment generating function of a random `k`-subset** `S` of `s`:  with `A = ∑ c`,
  `B = ∑ c²` and `N = #s`
`∑_S exp(∑_{x ∈ S} c_x) ≤ C(N,k) exp(k A/N + (B - A²/N)/4)`. -/
theorem slice_mgf {ι : Type*} (c : ι → ℝ) (s : Finset ι) (hs : s.Nonempty) : ∀ k ≤
    #s,
    ∑ S ∈ s.powersetCard k, Real.exp (∑ x ∈ S, c x) ≤
      (#s).choose k * Real.exp (k * ((∑ x ∈ s, c x) / #s) + (∑ x ∈ s, c x ^ 2 - (∑ x ∈ s,
        c x) ^ 2 / #s) / 4) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro k hk
    rw [card_singleton] at hk
    interval_cases k
    · simp
    · rw [powersetCard_one]
      simp
  | cons a s ha hs ih =>
    intro k hk
    have hn : (1 : ℝ) ≤ #s := by exact_mod_cast card_pos.mpr hs
    rw [card_cons] at hk ⊢
    rw [sum_cons, sum_cons]
    set A := ∑ x ∈ s, c x
    set B := ∑ x ∈ s, c x ^ 2
    set n : ℝ := (#s : ℝ) with hndef
    -- the variance does not decrease
    have hQ : (B - A ^ 2 / n) / 4 + (c a - A / n) ^ 2 / 8 ≤ (c a ^ 2 + B - (c a + A) ^ 2 / (n + 1))
      / 4 := by
      have e : (c a ^ 2 + B - (c a + A) ^ 2 / (n + 1)) / 4 - ((B - A ^ 2 / n) / 4 + (c a - A / n) ^
        2 / 8) =
          (c a - A / n) ^ 2 * (n - 1) / (8 * (n + 1)) := by
        have : n ≠ 0 := by positivity
        have : n + 1 ≠ 0 := by positivity
        field_simp
        ring
      have : 0 ≤ (c a - A / n) ^ 2 * (n - 1) / (8 * (n + 1)) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
      linarith
    cases k with
    | zero =>
      simp only [powersetCard_zero, sum_singleton, sum_empty, Real.exp_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul,
        Nat.cast_zero, zero_mul, zero_add]
      refine Real.one_le_exp ?_
      have h0 := ih 0 (Nat.zero_le _)
      simp only [powersetCard_zero, sum_singleton, sum_empty, Real.exp_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul,
        Nat.cast_zero, zero_mul, zero_add, Real.one_le_exp_iff] at h0
      push_cast
      have : 0 ≤ (c a - A / n) ^ 2 / 8 := by positivity
      linarith
    | succ k =>
      have hk' : k ≤ #s := by omega
      have e1 : ∑ S ∈ (cons a s ha).powersetCard (k + 1), Real.exp (∑ x ∈ S, c x) =
          ∑ S ∈ s.powersetCard (k + 1), Real.exp (∑ x ∈ S, c x) +
            Real.exp (c a) * ∑ S ∈ s.powersetCard k, Real.exp (∑ x ∈ S, c x) := by
        rw [cons_eq_insert, powersetCard_succ_insert ha, sum_union]
        · congr 1
          rw [sum_image, mul_sum]
          · refine sum_congr rfl fun S hS => ?_
            have : a ∉ S := fun h => ha ((mem_powersetCard.mp hS).1 h)
            rw [sum_insert this, Real.exp_add]
          · intro S hS T hT hST
            have h1 : a ∉ S := fun h => ha ((mem_powersetCard.mp hS).1 h)
            have h2 : a ∉ T := fun h => ha ((mem_powersetCard.mp hT).1 h)
            rw [← erase_insert h1, ← erase_insert h2, hST]
        · rw [disjoint_left]
          intro S h1 h2
          obtain ⟨T, _, rfl⟩ := mem_image.mp h2
          exact ha ((mem_powersetCard.mp h1).1 (mem_insert_self a T))
      -- the two inductive bounds
      have h2 := ih k hk'
      have h1 : ∑ S ∈ s.powersetCard (k + 1), Real.exp (∑ x ∈ S, c x) ≤
          (#s).choose (k + 1) * Real.exp ((k + 1 : ℕ) * (A / n) + (B - A ^ 2 / n) / 4) := by
        rcases Nat.lt_or_ge (#s) (k + 1) with h | h
        · rw [powersetCard_eq_empty.mpr h, sum_empty]
          positivity
        · exact ih (k + 1) h
      set E := Real.exp ((k + 1 : ℕ) * (A / n) + (B - A ^ 2 / n) / 4) with hE
      have h3 : Real.exp (c a) * Real.exp (k * (A / n) + (B - A ^ 2 / n) / 4) = E * Real.exp (c a -
        A / n) := by
        rw [hE, ← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
      -- `p = (k+1)/(n+1)` is the probability that `a ∈ S`
      set p : ℝ := (k + 1 : ℝ) / (n + 1) with hp
      have hp0 : 0 ≤ p := by positivity
      have hkn : (k : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hk'
      have hp1 : p ≤ 1 := by rw [hp, div_le_one (by positivity)]; linarith
      have cpos : (0 : ℝ) ≤ (#s + 1).choose (k + 1) := Nat.cast_nonneg _
      have c1 : ((#s).choose k : ℝ) = (#s + 1).choose (k + 1) * p := by
        have := Nat.add_one_mul_choose_eq (#s) k
        have h' : ((#s : ℝ) + 1) * (#s).choose k = (#s + 1).choose (k + 1) * (k + 1)
          := by exact_mod_cast this
        rw [hp, hndef]
        field_simp
        linarith
      have c2 : ((#s).choose (k + 1) : ℝ) = (#s + 1).choose (k + 1) * (1 - p) := by
        have := Nat.choose_succ_succ (#s) k
        have h' : ((#s + 1).choose (k + 1) : ℝ) = (#s).choose k + (#s).choose (k + 1)
          := by exact_mod_cast this
        linarith
      rw [e1]
      calc ∑ S ∈ s.powersetCard (k + 1), Real.exp (∑ x ∈ S, c x) + Real.exp (c a) * ∑ S ∈
        s.powersetCard k, Real.exp (∑ x ∈ S, c x)
          ≤ (#s).choose (k + 1) * E + Real.exp (c a) * ((#s).choose k * Real.exp (k * (A / n) + (B
            - A ^ 2 / n) / 4)) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
        _ = (#s + 1).choose (k + 1) * (E * (1 - p + p * Real.exp (c a - A / n))) := by
            rw [mul_left_comm, h3, c1, c2]
            ring
        _ ≤ (#s + 1).choose (k + 1) * (E * Real.exp (p * (c a - A / n) + (c a - A / n) ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bernoulli_mgf hp0 hp1 _)
              (Real.exp_pos _).le) cpos
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ cpos
            rw [hE, ← Real.exp_add, Real.exp_le_exp]
            have e5 : ((k + 1 : ℕ) : ℝ) * (A / n) + p * (c a - A / n) = (k + 1 : ℕ) * ((c a + A) /
              ((#s + 1 : ℕ) : ℝ)) := by
              have : n ≠ 0 := by positivity
              have : n + 1 ≠ 0 := by positivity
              rw [hp]
              push_cast
              rw [← hndef]
              field_simp
              ring
            have e6 : ((#s + 1 : ℕ) : ℝ) = n + 1 := by push_cast; rfl
            rw [← e5, e6]
            linarith

end UniformEMC
