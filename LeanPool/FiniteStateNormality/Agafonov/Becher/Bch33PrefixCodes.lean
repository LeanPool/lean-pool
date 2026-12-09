/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

-- Agafonov/Becher/Bch33PrefixCodes.lean
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Finite prefix codes and entropy

Becher, Carton and Heiber (2018), *Finite-state independence*,
Section 3, proof of Proposition 3.3; see
`docs/becher/A1-paper-phase.md`, Sections 3.2 and 3.3.

The greedy Kraft construction is expressed as induction on a
finite set of prescribed lengths. Only an upper bound on the
number of forbidden extensions is needed. The entropy estimates
include the boundary of the probability simplex.
-/

@[expose] public section



namespace Agafonov.Becher

open scoped BigOperators

noncomputable section

/-- A family of words is prefix free: no codeword is a prefix of another. -/
def PrefixFree {b : ℕ} {ι : Type*} (code : ι → List (Fin b)) : Prop :=
  ∀ i j, i ≠ j → ¬ (code i).IsPrefix (code j)

/-- All words of a specified length, represented as a finite set. -/
private def wordLayer (b n : ℕ) : Finset (List (Fin b)) := by
  classical
  exact (Finset.univ : Finset (Fin n → Fin b)).image List.ofFn

private theorem mem_wordLayer {b n : ℕ} (w : List (Fin b)) :
    w ∈ wordLayer b n ↔ w.length = n := by
  classical
  unfold wordLayer
  constructor
  · intro h
    obtain ⟨f,_,hf⟩ := Finset.mem_image.mp h
    rw [← hf,List.length_ofFn]
  · intro h
    subst n
    exact Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,List.ofFn_get w⟩

private theorem wordLayer_card (b n : ℕ) :
    (wordLayer b n).card = b^n := by
  classical
  unfold wordLayer
  rw [Finset.card_image_of_injective _ List.ofFn_injective,
    Finset.card_univ,Fintype.card_fun]
  simp only [Fintype.card_fin]

/-- Rescaling one Kraft summand to a common depth counts its
possible extensions at that depth. -/
private theorem kraft_scale (b : ℝ) (hb : 0 < b) (m n : ℕ) (hm : m ≤ n) :
    b^n*(b⁻¹)^m = b^(n-m) := by
  calc
    b^n*(b⁻¹)^m = b^(n-m+m)*(b⁻¹)^m := by
      rw [Nat.sub_add_cancel hm]
    _ = b^(n-m) := by
      rw [pow_add,mul_assoc,← mul_pow,mul_inv_cancel₀ hb.ne',one_pow,mul_one]

/-- The union of the sets of forbidden extensions is bounded by the
sum of their cardinalities, whether or not the sets overlap. -/
private def forbiddenWords {b : ℕ} {ι : Type*}
    (s : Finset ι) (l : ι → ℕ) (code : ι → List (Fin b)) (n : ℕ) :
    Finset (List (Fin b)) := by
  classical
  exact s.biUnion (fun j =>
    (wordLayer b (n-l j)).image (fun u => code j ++ u))

private theorem forbiddenWords_card_le {b : ℕ} {ι : Type*}
    (s : Finset ι) (l : ι → ℕ) (code : ι → List (Fin b)) (n : ℕ) :
    (forbiddenWords s l code n).card ≤ ∑ j ∈ s, b^(n-l j) := by
  classical
  unfold forbiddenWords
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro j _
  exact Finset.card_image_le.trans_eq (wordLayer_card b (n-l j))

/-- An available word of length n has no prescribed earlier word
as a prefix, provided those earlier lengths are at most n. -/
private theorem availableWord_not_prefixed {b : ℕ} {ι : Type*}
    (s : Finset ι) (l : ι → ℕ) (code : ι → List (Fin b)) (n : ℕ)
    (hlen : ∀ j ∈ s, (code j).length = l j)
    (v : List (Fin b)) (hv : v.length = n)
    (hfree : v ∉ forbiddenWords s l code n)
    (j : ι) (hj : j ∈ s) :
    ¬ (code j).IsPrefix v := by
  classical
  intro h
  obtain ⟨u,hu⟩ := h
  have hlength := congrArg List.length hu
  rw [List.length_append,hlen j hj,hv] at hlength
  have huLength : u.length = n-l j := by omega
  apply hfree
  unfold forbiddenWords
  exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image.mpr
    ⟨u,(mem_wordLayer u).mpr huLength,hu⟩⟩

/-- Greedy extension on a finite set of indices. Remove a longest
requested word, construct the shorter family, then choose a word
outside the union of its forbidden extensions. -/
private theorem kraft_on_finset {ι : Type*} (b : ℕ) (hb : 0 < b)
    (l : ι → ℕ) (hl : ∀ i, 1 ≤ l i) (s : Finset ι) :
    (∑ i ∈ s, ((b : ℝ)⁻¹)^l i) ≤ 1 →
    ∃ code : ι → List (Fin b),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ (code i).IsPrefix (code j)) ∧
      ∀ i ∈ s, (code i).length = l i := by
  classical
  refine Finset.strongInductionOn (p := fun s : Finset ι =>
    (∑ i ∈ s, ((b : ℝ)⁻¹)^l i) ≤ 1 →
    ∃ code : ι → List (Fin b),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ (code i).IsPrefix (code j)) ∧
      ∀ i ∈ s, (code i).length = l i) s ?_
  intro s ih hK
  by_cases hS : s.Nonempty
  · obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s l hS
    let t := s.erase i
    let n := l i
    have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
    have hweight : 0 < ((b : ℝ)⁻¹)^l i := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (hl i)
      rw [hm,pow_add,pow_one]
      exact mul_pos (inv_pos.mpr hbR) (pow_pos (inv_pos.mpr hbR) m)
    have hsplit :
        (∑ j ∈ t, ((b : ℝ)⁻¹)^l j) + ((b : ℝ)⁻¹)^l i =
          ∑ j ∈ s, ((b : ℝ)⁻¹)^l j :=
      Finset.sum_erase_add s (fun j => ((b : ℝ)⁻¹)^l j) hi
    have hsmall : (∑ j ∈ t, ((b : ℝ)⁻¹)^l j) < 1 := by
      calc
        _ < (∑ j ∈ t, ((b : ℝ)⁻¹)^l j)+((b : ℝ)⁻¹)^l i :=
          lt_add_of_pos_right _ hweight
        _ = _ := hsplit
        _ ≤ 1 := hK
    obtain ⟨old,hold,hlen⟩ := ih t (Finset.erase_ssubset hi) hsmall.le
    have hcast :
        ((∑ j ∈ t, b^(n-l j) : ℕ) : ℝ) =
          (b : ℝ)^n*(∑ j ∈ t, ((b : ℝ)⁻¹)^l j) := by
      rw [Nat.cast_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
      rw [Nat.cast_pow]
      exact (kraft_scale (b : ℝ) hbR (l j) n (hmax j hjs)).symm
    have hreal : ((∑ j ∈ t, b^(n-l j) : ℕ) : ℝ) < (b : ℝ)^n := by
      rw [hcast]
      calc
        _ < (b : ℝ)^n*1 := mul_lt_mul_of_pos_left hsmall (pow_pos hbR n)
        _ = _ := mul_one _
    have hnat : (∑ j ∈ t, b^(n-l j)) < b^n := by exact_mod_cast hreal
    have hcard : (forbiddenWords t l old n).card < (wordLayer b n).card := by
      rw [wordLayer_card]
      exact (forbiddenWords_card_le t l old n).trans_lt hnat
    obtain ⟨v,hvMem,hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hv : v.length = n := (mem_wordLayer v).mp hvMem
    have hno (j : ι) (hj : j ∈ t) : ¬ (old j).IsPrefix v :=
      availableWord_not_prefixed t l old n hlen v hv hfree j hj
    let code (j : ι) := if j = i then v else old j
    refine ⟨code,?_,?_⟩
    · intro x hx y hy hxy
      by_cases hxi : x = i
      · subst x
        have hyi : y ≠ i := hxy.symm
        have hyt : y ∈ t := Finset.mem_erase.mpr ⟨hyi,hy⟩
        change ¬ (if i = i then v else old i).IsPrefix
          (if y = i then v else old y)
        rw [ite_eq_left rfl,ite_eq_right hyi]
        intro h
        have hle : (old y).length ≤ v.length := by
          rw [hlen y hyt,hv]
          exact hmax y hy
        have he : v = old y := h.eq_of_length_le hle
        exact hno y hyt ⟨[],(List.append_nil _).trans he.symm⟩
      · have hxt : x ∈ t := Finset.mem_erase.mpr ⟨hxi,hx⟩
        by_cases hyi : y = i
        · subst y
          change ¬ (if x = i then v else old x).IsPrefix
            (if i = i then v else old i)
          rw [ite_eq_right hxi,ite_eq_left rfl]
          exact hno x hxt
        · have hyt : y ∈ t := Finset.mem_erase.mpr ⟨hyi,hy⟩
          change ¬ (if x = i then v else old x).IsPrefix
            (if y = i then v else old y)
          rw [ite_eq_right hxi,ite_eq_right hyi]
          exact hold x hxt y hyt hxy
    · intro j hj
      by_cases hji : j = i
      · subst j
        change (if i = i then v else old i).length = l i
        rw [ite_eq_left rfl]
        exact hv
      · change (if j = i then v else old j).length = l j
        rw [ite_eq_right hji]
        exact hlen j (Finset.mem_erase.mpr ⟨hji,hj⟩)
  · refine ⟨fun _ => [],?_,?_⟩
    · intro i hi _ _ _
      exact (hS ⟨i,hi⟩).elim
    · intro i hi
      exact (hS ⟨i,hi⟩).elim

/-- Kraft's sufficient condition for a finite family of positive
integer lengths over an alphabet of size b. -/
theorem kraft_exists_prefix_free {ι : Type*} [Fintype ι] (b : ℕ) (hb : 2 ≤ b)
    (l : ι → ℕ) (hl : ∀ i, 1 ≤ l i)
    (hK : ∑ i, ((b : ℝ)⁻¹) ^ l i ≤ 1) :
    ∃ code : ι → List (Fin b), PrefixFree code ∧ ∀ i, (code i).length = l i := by
  classical
  obtain ⟨code,hfree,hlen⟩ := kraft_on_finset b (by omega) l hl Finset.univ hK
  exact ⟨code,fun i j h => hfree i (Finset.mem_univ i) j (Finset.mem_univ j) h,
    fun i => hlen i (Finset.mem_univ i)⟩

/-- A prefix relation between coded concatenations forces the same
relation between their lists of source indices. -/
theorem flatMap_cancel {ι : Type*} (b : ℕ) (code : ι → List (Fin b))
    (hp : PrefixFree code) (hne : ∀ i, code i ≠ []) (L L' : List ι)
    (h : (L.flatMap code).IsPrefix (L'.flatMap code)) : L.IsPrefix L' := by
  induction L generalizing L' with
  | nil => exact ⟨L',rfl⟩
  | cons i L ih =>
      cases L' with
      | nil =>
          change (code i ++ L.flatMap code).IsPrefix [] at h
          have H : (code i).IsPrefix [] :=
            (List.prefix_append (code i) (L.flatMap code)).trans h
          exact (hne i (List.prefix_nil.mp H)).elim
      | cons j R =>
          change (code i ++ L.flatMap code).IsPrefix
            (code j ++ R.flatMap code) at h
          have hi : (code i).IsPrefix (code j ++ R.flatMap code) :=
            (List.prefix_append (code i) (L.flatMap code)).trans h
          have hj := List.prefix_append (code j) (R.flatMap code)
          have he : i = j := by
            by_cases hij : i = j
            · exact hij
            · rcases List.prefix_or_prefix_of_prefix hi hj with H | H
              · exact (hp i j hij H).elim
              · exact (hp j i (Ne.symm hij) H).elim
          subst j
          have ht : (L.flatMap code).IsPrefix (R.flatMap code) :=
            (List.prefix_append_right_inj (code i)).mp h
          obtain ⟨u,hu⟩ := ih R ht
          exact ⟨u,congrArg (List.cons i) hu⟩

/-- A positive weight in a subprobability law with at least two
indices is strictly smaller than one. -/
private theorem weight_lt_one {ι : Type*} [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (p : ι → ℝ)
    (hpos : ∀ i, 0 < p i) (hsum : ∑ i, p i ≤ 1) (i : ι) :
    p i < 1 := by
  classical
  obtain ⟨j,hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) i
  let t := (Finset.univ : Finset ι).erase i
  have hj : j ∈ t := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩
  have htail : p j ≤ ∑ a ∈ t, p a :=
    Finset.single_le_sum (fun a _ => (hpos a).le) hj
  have hsplit : (∑ a ∈ t, p a)+p i = ∑ a, p a :=
    Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)
  calc
    p i < p i+p j := lt_add_of_pos_right _ (hpos j)
    _ ≤ (∑ a ∈ t, p a)+p i := by
      rw [add_comm (p i) (p j)]
      exact add_le_add htail le_rfl
    _ = _ := hsplit
    _ ≤ 1 := hsum

/-- Shannon lengths, rounded upwards to natural numbers, satisfy
Kraft's inequality and have strict overhead less than one letter. -/
theorem exists_prefix_code_of_weights {ι : Type*} [Fintype ι] (b : ℕ) (hb : 2 ≤ b)
    (hι : 2 ≤ Fintype.card ι) (p : ι → ℝ) (hpos : ∀ i, 0 < p i) (hsum : ∑ i, p i ≤ 1) :
    ∃ code : ι → List (Fin b), PrefixFree code ∧ (∀ i, code i ≠ []) ∧
      ∀ i, ((code i).length : ℝ) < 1 - Real.logb b (p i) := by
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb0 : 0 < (b : ℝ) := zero_lt_one.trans hbR
  let l (i : ι) := ⌈-Real.logb b (p i)⌉₊
  have hx (i : ι) : 0 < -Real.logb b (p i) :=
    neg_pos.mpr (Real.logb_neg hbR (hpos i) (weight_lt_one hι p hpos hsum i))
  have hl (i : ι) : 1 ≤ l i := Nat.one_le_ceil_iff.mpr (hx i)
  have hweight (i : ι) : ((b : ℝ)⁻¹)^l i ≤ p i := by
    have hc : -Real.logb b (p i) ≤ (l i : ℝ) := Nat.le_ceil _
    have he : -(l i : ℝ) ≤ Real.logb b (p i) := by
      simpa only [neg_neg] using neg_le_neg hc
    calc
      ((b : ℝ)⁻¹)^l i = (b : ℝ)^(-(l i : ℝ)) := by
        rw [Real.rpow_neg hb0.le,Real.rpow_natCast,inv_pow]
      _ ≤ (b : ℝ)^Real.logb b (p i) := Real.rpow_le_rpow_of_exponent_le hbR.le he
      _ = p i := Real.rpow_logb hb0 (ne_of_gt hbR) (hpos i)
  have hK : (∑ i, ((b : ℝ)⁻¹)^l i) ≤ 1 :=
    (Finset.sum_le_sum (fun i _ => hweight i)).trans hsum
  obtain ⟨code,hfree,hlen⟩ := kraft_exists_prefix_free b hb l hl hK
  refine ⟨code,hfree,?_,?_⟩
  · intro i hnil
    have H := hlen i
    rw [hnil,List.length_nil] at H
    have hi := hl i
    omega
  · intro i
    rw [hlen i]
    calc
      (l i : ℝ) < -Real.logb b (p i)+1 := Nat.ceil_lt_add_one (hx i).le
      _ = _ := by ring

/-- A normalized finite law cannot have an empty index set. -/
private theorem entropy_card_pos {α : Type*} [Fintype α]
    (q : α → ℝ) (hs : ∑ a, q a = 1) :
    0 < (Fintype.card α : ℝ) := by
  apply Nat.cast_pos.mpr
  apply Nat.pos_of_ne_zero
  intro hc
  let : IsEmpty α := Fintype.card_eq_zero_iff.mp hc
  simp at hs

/-- Scaling a normalized law by its cardinality expresses the
entropy gap as the sum of scaled negative multiplication logarithms.
The multiplication identity remains valid at zero. -/
private theorem entropy_scaled_sum {α : Type*} [Fintype α]
    (q : α → ℝ) (hs : ∑ a, q a = 1) :
    let C : ℝ := Fintype.card α
    (∑ a, Real.negMulLog (C*q a)) =
      C*((∑ a, Real.negMulLog (q a))-Real.log C) := by
  let C : ℝ := Fintype.card α
  change (∑ a, Real.negMulLog (C*q a)) =
    C*((∑ a, Real.negMulLog (q a))-Real.log C)
  calc
    _ = ∑ a, (q a*Real.negMulLog C+C*Real.negMulLog (q a)) :=
      Finset.sum_congr rfl (fun a _ => Real.negMulLog_mul C (q a))
    _ = Real.negMulLog C+C*(∑ a, Real.negMulLog (q a)) := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hs,one_mul]
    _ = _ := by
      change -C*Real.log C+C*(∑ a, Real.negMulLog (q a)) =
        C*((∑ a, Real.negMulLog (q a))-Real.log C)
      ring

private theorem entropy_scaled_tangent_sum {α : Type*} [Fintype α]
    (q : α → ℝ) (hs : ∑ a, q a = 1) :
    (∑ a, (1-(Fintype.card α : ℝ)*q a)) = 0 := by
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs,mul_one]
  simp

/-- The entropy of a finite probability law is at most the natural
logarithm of the alphabet cardinality. -/
theorem entropy_le_log_card {α : Type*} [Fintype α] (q : α → ℝ) (hq : ∀ a, 0 ≤ q a)
    (hs : ∑ a, q a = 1) :
    ∑ a, Real.negMulLog (q a) ≤ Real.log (Fintype.card α) := by
  let C : ℝ := Fintype.card α
  have hc : 0 < C := entropy_card_pos q hs
  have H : (∑ a, Real.negMulLog (C*q a)) ≤ ∑ a, (1-C*q a) :=
    Finset.sum_le_sum (fun a _ => Real.negMulLog_le_one_sub_self
      (mul_nonneg hc.le (hq a)))
  have hzero : (∑ a, (1-C*q a)) = 0 := entropy_scaled_tangent_sum q hs
  have hscale : (∑ a, Real.negMulLog (C*q a)) =
      C*((∑ a, Real.negMulLog (q a))-Real.log C) := entropy_scaled_sum q hs
  rw [hscale,hzero] at H
  change (∑ a, Real.negMulLog (q a)) ≤ Real.log C
  apply le_of_not_gt
  intro h
  exact (not_lt_of_ge H) (mul_pos hc (sub_pos.mpr h))

/-- The entropy bound is strict for every nonuniform probability
law, including a law with missing support. -/
theorem entropy_lt_log_card {α : Type*} [Fintype α] (q : α → ℝ) (hq : ∀ a, 0 ≤ q a)
    (hs : ∑ a, q a = 1) (hne : ∃ a, q a ≠ 1 / (Fintype.card α : ℝ)) :
    ∑ a, Real.negMulLog (q a) < Real.log (Fintype.card α) := by
  let C : ℝ := Fintype.card α
  have hc : 0 < C := entropy_card_pos q hs
  obtain ⟨a,ha⟩ := hne
  have hneq : C*q a ≠ 1 := by
    intro h
    have he : 1/C = q a := (div_eq_iff hc.ne').mpr
      (h.symm.trans (mul_comm C (q a)))
    exact ha he.symm
  have H : (∑ j, Real.negMulLog (C*q j)) < ∑ j, (1-C*q j) :=
    Finset.sum_lt_sum
      (fun j _ => Real.negMulLog_le_one_sub_self (mul_nonneg hc.le (hq j)))
      ⟨a,Finset.mem_univ a,Real.negMulLog_lt_one_sub_self
        (mul_nonneg hc.le (hq a)) hneq⟩
  have hzero : (∑ j, (1-C*q j)) = 0 := entropy_scaled_tangent_sum q hs
  have hscale : (∑ j, Real.negMulLog (C*q j)) =
      C*((∑ j, Real.negMulLog (q j))-Real.log C) := entropy_scaled_sum q hs
  rw [hscale,hzero] at H
  change (∑ j, Real.negMulLog (q j)) < Real.log C
  apply lt_of_not_ge
  intro h
  exact (not_lt_of_ge (mul_nonneg hc.le (sub_nonneg.mpr h))) H

/-- Mixing with the uniform law makes every probability positive
and increases the cross-entropy by at most the negative logarithm
of the retained mass. -/
theorem smoothing_bound {α : Type*} [Fintype α] [Nonempty α] (q : α → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a = 1) (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    (∀ a, 0 < (1 - η) * q a + η / (Fintype.card α : ℝ)) ∧
    (∑ a, ((1 - η) * q a + η / (Fintype.card α : ℝ))) = 1 ∧
    (∑ a, (q a * (-Real.log ((1 - η) * q a + η / (Fintype.card α : ℝ))))) ≤
      (∑ a, Real.negMulLog (q a)) - Real.log (1 - η) := by
  let C : ℝ := Fintype.card α
  let r (a : α) : ℝ := (1-η)*q a+η/C
  have hc : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  have hkeep : 0 < 1-η := sub_pos.mpr h1
  have hmix : 0 < η/C := div_pos h0 hc
  have hr (a : α) : 0 < r a :=
    add_pos_of_nonneg_of_pos (mul_nonneg hkeep.le (hq a)) hmix
  have hnorm : ∑ a, r a = 1 := by
    change (∑ a, ((1-η)*q a+η/C)) = 1
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hs,mul_one]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (1-η)+C*(η/C) = 1
    have H : C*(η/C) = η := by rw [mul_comm,div_mul_cancel₀ _ hc.ne']
    rw [H]
    ring
  change (∀ a, 0 < r a) ∧ (∑ a, r a) = 1 ∧
    (∑ a, (q a*(-Real.log (r a)))) ≤
      (∑ a, Real.negMulLog (q a))-Real.log (1-η)
  refine ⟨hr,hnorm,?_⟩
  have hpoint (a : α) :
      q a*(-Real.log (r a)) ≤ Real.negMulLog (q a)-q a*Real.log (1-η) := by
    by_cases hz : q a = 0
    · simp [hz]
    · have hp : 0 < q a := lt_of_le_of_ne (hq a) (Ne.symm hz)
      have hlow : (1-η)*q a ≤ r a := le_add_of_nonneg_right hmix.le
      have hl := Real.log_le_log (mul_pos hkeep hp) hlow
      rw [Real.log_mul hkeep.ne' hp.ne'] at hl
      calc
        _ ≤ q a*(-(Real.log (1-η)+Real.log (q a))) :=
          mul_le_mul_of_nonneg_left (neg_le_neg hl) (hq a)
        _ = _ := by
          change q a*(-(Real.log (1-η)+Real.log (q a))) =
            -(q a)*Real.log (q a)-q a*Real.log (1-η)
          ring
  calc
    _ ≤ ∑ a, (Real.negMulLog (q a)-q a*Real.log (1-η)) :=
      Finset.sum_le_sum (fun a _ => hpoint a)
    _ = _ := by rw [Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]

end
end Agafonov.Becher
