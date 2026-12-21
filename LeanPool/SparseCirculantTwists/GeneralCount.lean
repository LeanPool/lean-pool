/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Main
public import LeanPool.SparseCirculantTwists.GeneralPacking
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Set.Card

/-!
# Counting characters by quarter-circle codes

The parameter group can be the group of all characters or a given family.
The counted set excludes the zero parameter. No connectivity is needed
until one passes from the signs to the Hessian.
-/

@[expose] public section

noncomputable section
namespace Twist

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
variable {m : ℕ} [NeZero m]

/-- Undirected Cayley graph. Jumps may be given in either orientation. -/
def cayley (T : Finset G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun u v => u - v ∈ T)

instance (T : Finset G) : DecidableRel (cayley T).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (u - v ∈ T ∨ v - u ∈ T)))

/-- Real angle representing a character with values in the m-th roots of unity. -/
def charAngle (χ : G →+ ZMod m) (u : G) : ℝ := angle (χ u)

private theorem count_code {A B : Type*} [AddCommGroup A] [Fintype A] [Fintype B]
    (code : A → B) (P : Set A)
    (accept : ∀ j k, code j = code k → j ≠ k → j - k ∈ P) :
    Fintype.card A ≤ Fintype.card B * (P.ncard + 1) := by
  classical
  by_contra! h
  obtain ⟨b, hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card code h
  let F := Finset.univ.filter (fun j => code j = b)
  change P.ncard + 1 < F.card at hb
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  apply not_le_of_gt hb
  rw [← Set.ncard_coe_finset]
  refine le_trans ?_ (Set.ncard_insert_le 0 P)
  refine Set.ncard_le_ncard_of_injOn (fun j => j - k) ?_ ?_
  · intro j hj
    by_cases e : j = k
    · simp [e]
    exact Set.mem_insert_of_mem 0 (accept j k
      ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm) e)
  · intro j _ l _ h
    exact sub_left_inj.mp h

private def quarter (x : ZMod m) : ℕ := 4 * x.val / m

private theorem quarter_bound_four (x : ZMod m) : quarter x < 4 := by
  apply (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr
  exact Nat.mul_lt_mul_of_pos_left x.val_lt (by decide)

/-- An arbitrary enumeration orients each distinct opposite pair. -/
private def charBit (e : G ≃ Fin (Fintype.card G)) (χ : G →+ ZMod m) (a : G) : Fin 2 :=
  if e a < e (-a) then
    ⟨quarter (χ a) % 2, Nat.mod_lt _ (by decide)⟩
  else if e (-a) < e a then
    ⟨quarter (χ (-a)) / 2, by have := quarter_bound_four (χ (-a)); omega⟩
  else if χ a = 0 then 0 else 1

omit [DecidableEq G] in
private theorem decode_pair {e : G ≃ Fin (Fintype.card G)} {χ ψ : G →+ ZMod m} {a : G}
    (ha : e a < e (-a)) (lo : charBit e χ a = charBit e ψ a)
    (hi : charBit e χ (-a) = charBit e ψ (-a)) :
    quarter (χ a) = quarter (ψ a) := by
  have h₀ := congrArg Fin.val lo
  have h₁ := congrArg Fin.val hi
  simp only [charBit, neg_neg, ha, ite_true, not_lt_of_ge ha.le, ite_false] at h₀ h₁
  omega

omit [DecidableEq G] in
private theorem decode_self {e : G ≃ Fin (Fintype.card G)} {χ ψ : G →+ ZMod m} {a : G}
    (ha : -a = a) (h : charBit e χ a = charBit e ψ a) : χ a = ψ a := by
  simp only [charBit, ha, lt_self_iff_false, ite_false] at h
  by_cases hj : χ a = 0
  · by_cases hk : ψ a = 0
    · exact hj.trans hk.symm
    · simp [hj, hk] at h
  by_cases hk : ψ a = 0
  · simp [hj, hk] at h
  have hneg (t : G →+ ZMod m) (ht : t a ≠ 0) : (t a).val = m - (t a).val := by
    have hv := ZMod.neg_val (t a)
    rw [ite_eq_right ht, ← map_neg, ha] at hv
    exact hv
  have := hneg χ hj
  have := hneg ψ hk
  have := (χ a).val_lt
  have := (ψ a).val_lt
  apply ZMod.val_injective m
  omega

omit [DecidableEq G] in
private theorem decode_quarter {e : G ≃ Fin (Fintype.card G)} {χ ψ : G →+ ZMod m} {a : G}
    (lo : charBit e χ a = charBit e ψ a) (hi : charBit e χ (-a) = charBit e ψ (-a)) :
    quarter (χ a) = quarter (ψ a) ∨ quarter (χ (-a)) = quarter (ψ (-a)) := by
  rcases lt_trichotomy (e a) (e (-a)) with hlt | he | hgt
  · exact Or.inl (decode_pair hlt lo hi)
  · left
    rw [decode_self (e.injective he.symm) lo]
  · right
    apply decode_pair _ hi
    · simpa only [neg_neg] using lo
    · simpa only [neg_neg] using hgt

private theorem cos_pos_quarter {x y : ZMod m} (h : quarter x = quarter y) :
    0 < Real.cos (angle (x - y)) := by
  have h' : 4 * (x * 1).val / m = 4 * (y * 1).val / m := by
    simpa only [quarter, mul_one] using h
  simpa only [twist, mul_one] using cos_pos_of_box h'

private theorem positive_of_code {A : Type*} [AddCommGroup A]
    (T : Finset G) (f : A →+ (G →+ ZMod m)) (e : G ≃ Fin (Fintype.card G))
    (j k : A) (he : (fun a : (cayley T).neighborFinset 0 => charBit e (f j) a.val) =
      (fun a : (cayley T).neighborFinset 0 => charBit e (f k) a.val)) :
    ∀ u v, (cayley T).Adj u v →
      0 < Real.cos (charAngle (f (j - k)) u - charAngle (f (j - k)) v) := by
  let S := (cayley T).neighborFinset 0
  intro u v huv
  have ha : u - v ∈ S := by
    simp only [S]
    rw [SimpleGraph.mem_neighborFinset]
    simp only [cayley, SimpleGraph.fromRel_adj,
      zero_sub, sub_zero, neg_sub]
    exact ⟨(sub_ne_zero.mpr huv.1).symm, huv.2.symm⟩
  have hb : -(u - v) ∈ S := by
    simp only [S]
    rw [SimpleGraph.mem_neighborFinset]
    simp only [cayley, SimpleGraph.fromRel_adj,
      zero_sub, sub_zero, neg_neg]
    exact ⟨(neg_ne_zero.mpr (sub_ne_zero.mpr huv.1)).symm, by rw [neg_sub]; exact huv.2⟩
  have lo : charBit e (f j) (u - v) = charBit e (f k) (u - v) := congrFun he ⟨_, ha⟩
  have hi : charBit e (f j) (-(u - v)) = charBit e (f k) (-(u - v)) := congrFun he ⟨_, hb⟩
  unfold charAngle
  rcases decode_quarter lo hi with h | h
  · rw [periodic_sub _ Real.cos_add_two_pi, ← map_sub, map_sub f, AddMonoidHom.sub_apply]
    exact cos_pos_quarter h
  · rw [← Real.cos_neg, neg_sub, periodic_sub _ Real.cos_add_two_pi, ← map_sub,
      map_sub f, AddMonoidHom.sub_apply]
    rw [neg_sub] at h
    exact cos_pos_quarter h

/-- A family of characters indexed additively by A has at least this many
nonzero parameters for which every edge cosine is strictly positive. -/
theorem count_positive_parameters {A : Type*} [AddCommGroup A] [Fintype A]
    (T : Finset G) (f : A →+ (G →+ ZMod m)) :
    (Fintype.card A ⌈/⌉ (2 ^ (cayley T).degree 0 : ℕ)) - 1 ≤
      {p : A | p ≠ 0 ∧ ∀ u v, (cayley T).Adj u v →
        0 < Real.cos (charAngle (f p) u - charAngle (f p) v)}.ncard := by
  classical
  let e := Fintype.equivFin G
  let S := (cayley T).neighborFinset 0
  let code (j : A) (a : S) := charBit e (f j) a.val
  rw [tsub_le_iff_right, ceilDiv_le_iff_le_mul (by positivity)]
  have hc : Fintype.card (↥S → Fin 2) = 2 ^ (cayley T).degree 0 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      SimpleGraph.card_neighborFinset_eq_degree]
  rw [← hc]
  apply count_code code
  intro j k he hjk
  exact ⟨sub_ne_zero.mpr hjk, positive_of_code T f e j k he⟩

omit [NeZero m] in
private theorem determined_by_jumps {T : Finset G} (hc : (cayley T).Connected)
    {χ ψ : G →+ ZMod m}
    (h : ∀ a ∈ (cayley T).neighborFinset 0, χ a = ψ a) : χ = ψ := by
  have step (u v : G) (huv : (cayley T).Adj u v) : (χ - ψ) u = (χ - ψ) v := by
    have ha : u - v ∈ (cayley T).neighborFinset 0 := by
      rw [SimpleGraph.mem_neighborFinset]
      simp only [cayley, SimpleGraph.fromRel_adj,
        zero_sub, sub_zero, neg_sub]
      exact ⟨(sub_ne_zero.mpr huv.1).symm, huv.2.symm⟩
    rw [← sub_eq_zero, ← map_sub, AddMonoidHom.sub_apply, h _ ha, sub_self]
  have const (i j : G) : (χ - ψ) i = (χ - ψ) j := by
    obtain ⟨w⟩ := hc i j
    induction w with
    | nil => rfl
    | cons e _ ih => exact (step _ _ e).trans ih
  ext i
  exact sub_eq_zero.mp ((const i 0).trans (map_zero _))

/-- On a connected graph the differences from an extreme point and their
negatives count separately, provided distinct parameters index distinct characters. -/
theorem count_positive_parameters_double {A : Type*} [AddCommGroup A] [Fintype A]
    {T : Finset G} (hc : (cayley T).Connected) (f : A →+ (G →+ ZMod m))
    (hf : Function.Injective f) :
    2 * ((Fintype.card A ⌈/⌉ (2 ^ (cayley T).degree 0 : ℕ)) - 1) ≤
      {p : A | p ≠ 0 ∧ ∀ u v, (cayley T).Adj u v →
        0 < Real.cos (charAngle (f p) u - charAngle (f p) v)}.ncard := by
  classical
  let e := Fintype.equivFin G
  let S := (cayley T).neighborFinset 0
  let code (j : A) (a : S) := charBit e (f j) a.val
  let rep (a : G) := if e (-a) < e a then - a else a
  let L (a : G) : A →+ ZMod m :=
    { toFun := fun j => f j (rep a)
      map_zero' := by simp
      map_add' := by intro j k; simp }
  have hcard : Fintype.card (↥S → Fin 2) = 2 ^ (cayley T).degree 0 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      SimpleGraph.card_neighborFinset_eq_degree]
  rw [← hcard]
  refine count_antipodal code (by rw [hcard]; positivity) _ L S ?_ ?_ ?_
  · intro j k h
    apply hf
    apply determined_by_jumps hc
    intro a ha
    have he : f j (rep a) = f k (rep a) := h a ha
    unfold rep at he
    split_ifs at he
    · simpa only [map_neg, neg_inj] using he
    · exact he
  · intro a ha j k he
    have hb : -a ∈ S := by
      simp only [S] at ha ⊢
      rw [SimpleGraph.mem_neighborFinset] at ha ⊢
      simp only [cayley, SimpleGraph.fromRel_adj,
        zero_sub, sub_zero, neg_neg] at ha ⊢
      exact ⟨fun h => ha.1 (by simpa using congrArg Neg.neg h), ha.2.symm⟩
    have lo : charBit e (f j) a = charBit e (f k) a := congrFun he ⟨a, ha⟩
    have hi : charBit e (f j) (-a) = charBit e (f k) (-a) := congrFun he ⟨-a, hb⟩
    change quarter (f j (rep a)) = quarter (f k (rep a))
    unfold rep
    split_ifs with h
    · apply decode_pair _ hi
      · simpa only [neg_neg] using lo
      · simpa only [neg_neg] using h
    · rcases lt_or_eq_of_le (le_of_not_gt h) with h' | h'
      · exact decode_pair h' lo hi
      · rw [decode_self (e.injective h'.symm) lo]
  · intro j k he hjk
    exact ⟨sub_ne_zero.mpr hjk, positive_of_code T f e j k he⟩

private def cyclicFamily : ZMod m →+ (ZMod m →+ ZMod m) :=
  { toFun := AddMonoidHom.mulLeft
    map_zero' := by ext x; exact zero_mul x
    map_add' := by intro x y; ext a; exact add_mul x y a }

/-- Exact integer lower bound for the number of positive nonzero cyclic twists. -/
theorem count_positive_twists (T : Finset (ZMod m)) :
    (m ⌈/⌉ (2 ^ (circulant T).degree 0 : ℕ)) - 1 ≤
      {p : ZMod m | p ≠ 0 ∧ ∀ u v, (circulant T).Adj u v →
        0 < Real.cos (twist p u - twist p v)}.ncard := by
  have h := count_positive_parameters T cyclicFamily
  rw [ZMod.card] at h
  exact h

/-- The doubled version for connected circulants. -/
theorem count_positive_twists_double {T : Finset (ZMod m)} (hc : (circulant T).Connected) :
    2 * ((m ⌈/⌉ (2 ^ (circulant T).degree 0 : ℕ)) - 1) ≤
      {p : ZMod m | p ≠ 0 ∧ ∀ u v, (circulant T).Adj u v →
        0 < Real.cos (twist p u - twist p v)}.ncard := by
  have hi : Function.Injective (cyclicFamily (m := m)) := by
    intro j k h
    have he : j * 1 = k * 1 := DFunLike.congr_fun h 1
    simpa only [quarter, mul_one] using he
  have h := count_positive_parameters_double (T := T) hc cyclicFamily hi
  rw [ZMod.card] at h
  exact h

theorem count_stable_twists {T : Finset (ZMod m)} (hc : (circulant T).Connected) :
    2 * ((m ⌈/⌉ (2 ^ (circulant T).degree 0 : ℕ)) - 1) ≤
      {p : ZMod m | p ≠ 0 ∧ Stable T p}.ncard := by
  apply (count_positive_twists_double hc).trans
  refine Set.ncard_le_ncard ?_
  exact fun _ h => ⟨h.1, stable_of_positive hc h.2⟩

end Twist
