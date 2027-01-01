/-
Copyright (c) 2026 Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix
-/
module

public import LeanPool.QuotientMultisetObstructions.KTwoReach

/-! Lean Pool module documentation for quotient multiset obstructions. -/
@[expose] public section

/-! Bounded growth of normalized products and completion of a prefix. -/

namespace QuotientWords
open Subgroup
variable {G : Type*} [Group G] [DecidableEq G] {g h d e : G} {n m i : ℕ}

/-- Words over the two selected group elements. -/
def Alphabet (g h : G) (w : List G) : Prop := ∀ x ∈ w, x = g ∨ x = h

/-- The bounded normalized-product reachability set. -/
def R (g h e : G) (n : ℕ) : Set (G × G) :=
  {z | ∃ w : List G, w.length = n ∧ Alphabet g h w ∧
    (w.prod * (g^n)⁻¹, e ^ w.count h) = z}

theorem r_mono (hne : g ≠ h) (e : G) : Monotone (R g h e) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨w,hw,ha,rfl⟩
  refine ⟨w ++ [g], by simp [hw], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ha x hx
    · exact Or.inl (List.mem_singleton.mp hx)
  · simp [List.count_append, List.count_cons_of_ne hne, pow_succ, mul_assoc]

theorem r_one (hne : g ≠ h) (e : G) (n : ℕ) : 1 ∈ R g h e n := by
  apply r_mono hne e (Nat.zero_le n)
  exact ⟨[],rfl,by simp [Alphabet],by simp⟩

theorem prefixed (hne : g ≠ h) (e : G) (n : ℕ) (hsub : R g h e (n + 1) ⊆ R g h e n) :
    Shift (R g h e n) (g, 1) (g, 1) ∧ Shift (R g h e n) (h,e) (g, 1) := by
  constructor
  · rintro _ ⟨w,hw,ha,rfl⟩
    refine hsub ⟨g :: w, by simp [hw], ?_, ?_⟩
    · simp only [Alphabet, List.mem_cons] at *
      exact fun x hx => hx.elim Or.inl (ha x)
    · ext <;> simp [pow_succ',mul_assoc,List.count_cons_of_ne hne]
  · rintro _ ⟨w,hw,ha,rfl⟩
    refine hsub ⟨h :: w, by simp [hw], ?_, ?_⟩
    · simp only [Alphabet, List.mem_cons] at *
      exact fun x hx => hx.elim Or.inr (ha x)
    · ext <;> simp [pow_succ',mul_assoc]

omit [DecidableEq G] in
theorem normalized_mem {N : Subgroup G} [N.Normal] (hd : d ∈ N)
    (w : List G) (hw : Alphabet g (g * d) w) :
    w.prod * (g ^ w.length)⁻¹ ∈ N := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := ih fun x hx => hw x (List.mem_cons_of_mem a hx)
    rw [List.prod_cons, List.length_cons, pow_succ', mul_inv_rev]
    rcases hw a List.mem_cons_self with ha | ha <;> rw [ha]
    · simpa only [mul_assoc] using Normal.conj_mem _ h g
    · simpa only [mul_assoc] using Normal.conj_mem _ (N.mul_mem hd h) g

variable [Finite G]

theorem plateau (hne : g ≠ h) (hc : (R g h e n).ncard ≤ n) :
    ∃ i < n, R g h e (i+1) ⊆ R g h e i := by
  by_contra! hn
  have growth (i : ℕ) (hi : i ≤ n) : i < (R g h e i).ncard := by
    induction i with
    | zero => exact (Set.ncard_pos).mpr ⟨1, r_one hne e 0⟩
    | succ i ih =>
      have hlt := Set.ncard_lt_ncard (show R g h e i ⊂ R g h e (i+1) from
        ⟨r_mono hne e (Nat.le_succ i), hn i hi⟩)
      exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hi)) hlt
  exact (growth n le_rfl).not_ge hc

theorem r_bound {N : Subgroup G} [N.Normal] (hd : d ∈ N)
    (hinj : Set.InjOn Prod.fst (R g (g * d) e n)) :
    (R g (g * d) e n).ncard ≤ Nat.card N := by
  change _ ≤ Nat.card ↥(N : Set G)
  rw [Nat.card_coe_set_eq (N : Set G)]
  apply Set.ncard_le_ncard_of_injOn _ _ hinj
  rintro _ ⟨w,rfl,hw,rfl⟩
  exact normalized_mem hd w hw

theorem r_collision {N : Subgroup G} [N.Normal] (hd : d ∈ N)
    (hne : g ≠ g * d) (hn : Nat.card N ≤ n)
    (hx : d ^ m ∈ ⁅generated g d, generated g d⁆) (hpow : d ^ m ≠ 1) :
    ¬ Set.InjOn Prod.fst (R g (g * d) d n) := by
  intro hinj
  obtain ⟨i,hi,hs⟩ := plateau hne ((r_bound hd hinj).trans hn)
  obtain ⟨hg,hh⟩ := prefixed hne d i hs
  exact clash hg hh (r_one hne d i) hx hpow (hinj.mono (r_mono hne d hi.le))

omit [Finite G] [DecidableEq G] in
theorem shift_word {T : Set (G × G)}
    (hg : Shift T (g, 1) (g, 1)) (hh : Shift T (h, 1) (g, 1))
    {w : List G} (hw : Alphabet g h w) :
    Shift T (w.prod, 1) (g ^ w.length, 1) := by
  induction w with
  | nil => rw [List.prod_nil, List.length_nil, pow_zero]; exact shift_id _
  | cons a w ih =>
    have H := ih fun x hx => hw x (List.mem_cons_of_mem a hx)
    have ha : Shift T (a, 1) (g, 1) := (hw a List.mem_cons_self).elim
      (fun hx => hx.symm ▸ hg) (fun hx => hx.symm ▸ hh)
    simpa only [Prod.mk_mul_mk, mul_one,List.prod_cons, List.length_cons, pow_succ'] using ha.mul H

omit [DecidableEq G] in
theorem suffix {N : Subgroup G} [N.Normal] (hd : d ∈ N)
    (hne : g ≠ g * d) (hn : Nat.card N ≤ n)
    (w : List G) (hw : Alphabet g (g * d) w) (hlen : w.length + n = Nat.card G) :
    ∃ v : List G, v.length = n ∧ Alphabet g (g * d) v ∧ w.prod * v.prod = 1 := by
  classical
  have hinj : Set.InjOn Prod.fst (R g (g * d) 1 n) := by
    rintro _ ⟨a,_,_,rfl⟩ _ ⟨b,_,_,rfl⟩ h
    exact Prod.ext h (by simp)
  obtain ⟨i,hi,hs⟩ := plateau hne ((r_bound hd hinj).trans hn)
  obtain ⟨hg,hh⟩ := prefixed hne 1 i hs
  have hv := (shift_word hg hh hw).inv 1 (r_one hne 1 i)
  have hv' : (w.prod⁻¹ * g^w.length,(1:G)) ∈ R g (g * d) 1 i := by
    simpa using hv
  obtain ⟨v,hvlen,hva,he⟩ := r_mono hne 1 hi.le hv'
  refine ⟨v,hvlen,hva,?_⟩
  have hfst : v.prod * (g^n)⁻¹ = w.prod⁻¹ * g^w.length := congrArg Prod.fst he
  rw [mul_inv_eq_iff_eq_mul.mp hfst, mul_assoc, ← pow_add, hlen, pow_card_eq_one',
    mul_one, mul_inv_cancel]

/-- Witness data for the two-value obstruction. -/
def Witness (g h : G) : Prop :=
  ∃ w : List G, w.length = Nat.card G ∧ Alphabet g h w ∧ w.prod = 1 ∧
    ¬ orderOf (g⁻¹*h) ∣ w.count h

theorem normal_witness {N : Subgroup G} [N.Normal] (hd : d ∈ N) (hp : N ≠ ⊤)
    (hx : d ^ m ∈ ⁅generated g d, generated g d⁆) (hpow : d ^ m ≠ 1) :
    Witness g (g * d) := by
  have hne : g ≠ g * d := by
    intro he
    have hd1 : d = 1 := mul_left_cancel (he.symm.trans (mul_one g).symm)
    exact hpow (by rw [hd1,one_pow])
  have hi : 2 ≤ N.index := by
    have h1 : N.index ≠ 1 := fun h => hp (index_eq_one.mp h)
    have h0 : 0 < N.index := index_pos
    omega
  let r := Nat.card N
  have h2 : 2 * r ≤ Nat.card G := (Nat.mul_le_mul_right r hi).trans_eq N.index_mul_card
  have hcol := r_collision hd hne (le_refl r) hx hpow
  unfold Set.InjOn at hcol
  push Not at hcol
  obtain ⟨_,⟨u,hu,hua,rfl⟩,_,⟨w,hw,hwa,rfl⟩,he,hdiff⟩ := hcol
  have he' : u.prod = w.prod := mul_right_cancel he
  have hcnt : d ^ u.count (g * d) ≠ d ^ w.count (g * d) :=
    fun h => hdiff (Prod.ext he h)
  obtain ⟨v,hv,hva,hvprod⟩ := suffix hd hne (n := Nat.card G - r) (by omega)
    w hwa (by omega)
  by_contra hh
  have H (z : List G) (hz : z.length = r) (hza : Alphabet g (g * d) z)
      (hzp : z.prod = w.prod) : d ^ z.count (g * d) * d ^ v.count (g * d) = 1 := by
    by_contra hn
    apply hh
    refine ⟨z ++ v, by rw [List.length_append]; omega, ?_, ?_, ?_⟩
    · exact fun x hx => (List.mem_append.mp hx).elim (hza x) (hva x)
    · rw [List.prod_append,hzp,hvprod]
    · rw [inv_mul_cancel_left, orderOf_dvd_iff_pow_eq_one, List.count_append,pow_add]
      exact hn
  exact hcnt (mul_right_cancel ((H u hu hua he').trans (H w hw hwa rfl).symm))

end QuotientWords
