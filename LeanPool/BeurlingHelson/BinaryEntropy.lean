/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

/-! # Binary entropy and tail mass estimates -/

@[expose] public section
namespace FourierBank
open scoped BigOperators
namespace BinaryEntropy
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The total weight `∑ i ∈ A, p i` that `p` assigns to the finite set `A`. -/
def mass (p : ι → ℝ) (A : Finset ι) : ℝ := ∑ i ∈ A, p i

/-- The finite set of indices `i` with `t ≤ X i`. -/
noncomputable def tail (X : ι → ℝ) (t : ℝ) : Finset ι := Finset.univ.filter (fun i => t ≤ X i)

omit [Fintype ι] [DecidableEq ι] in
theorem mass_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (A : Finset ι) :
    0 ≤ mass p A := Finset.sum_nonneg (fun i _ => hp i)

omit [DecidableEq ι] in
theorem mass_le_one (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (A : Finset ι) :
    mass p A ≤ 1 := by
  rw [← hp1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => hp i)

omit [DecidableEq ι] in
theorem tail_mass_lt_one (p X : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hcenter : ∑ i, p i * X i = 0) (t : ℝ) (ht : 0 < t) :
    mass p (tail X t) < 1 := by
  classical
  have hu := mass_le_one p hp hp1 (tail X t)
  by_contra! h
  have hmass : mass p (tail X t) = 1 := le_antisymm hu h
  have hsum : ∑ i ∈ (Finset.univ \ tail X t), p i = 0 := by
    have he := Finset.sum_sdiff (Finset.subset_univ (tail X t)) (f:=p)
    change (∑ i ∈ (Finset.univ \ tail X t), p i) + mass p (tail X t) = ∑ i, p i at he
    linarith
  have hz (i : ι) (hi : i ∉ tail X t) : p i = 0 := by
    have hi' : i ∈ Finset.univ \ tail X t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    have hle := Finset.single_le_sum (f:=p) (fun j _ => hp j) hi'
    rw [hsum] at hle
    exact le_antisymm hle (hp i)
  have hout : ∑ i ∈ (Finset.univ \ tail X t), p i * X i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hz i (Finset.mem_sdiff.mp hi).2, zero_mul]
  have hin : t ≤ ∑ i ∈ tail X t, p i * X i := by
    calc
      t = ∑ i ∈ tail X t, t * p i := by
          rw [← Finset.mul_sum]
          change t=t*mass p (tail X t)
          rw [hmass,mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => by
          rw [mul_comm t (p i)]; exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (hp i))
  have he := Finset.sum_sdiff (Finset.subset_univ (tail X t)) (f:=fun i => p i * X i)
  linarith

/-- Discrete layer-cake bound. A threshold exactly at an integer is safe. -/
theorem layer_count (Y : ℝ) (N : ℕ) (_hY : 0 ≤ Y) (hN : Y ≤ (N : ℝ)) :
    Y ≤ 2 + ∑ j ∈ Finset.range N, if (j:ℝ)+2 ≤ Y then (1:ℝ) else 0 := by
  by_cases h : Y ≤ 2
  · have hn : 0 ≤ ∑ j ∈ Finset.range N, if (j:ℝ)+2 ≤ Y then (1:ℝ) else 0 := by
      apply Finset.sum_nonneg; intro j _; split <;> norm_num
    linarith
  · let K := ⌈Y-2⌉₊
    have hK : K ≤ N := by apply Nat.ceil_le.mpr; linarith
    have hKY : Y-2 ≤ (K:ℝ) := Nat.le_ceil _
    have h1 : (∑ j ∈ Finset.range K, if (j:ℝ)+2 ≤ Y then (1:ℝ) else 0) = (K:ℝ) := by
      calc
        _ = ∑ _j ∈ Finset.range K, (1:ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : (j:ℝ)<Y-2 := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
          split <;> linarith
        _ = _ := by simp
    have hle : (∑ j ∈ Finset.range K, if (j:ℝ)+2 ≤ Y then (1:ℝ) else 0) ≤
        ∑ j ∈ Finset.range N, if (j:ℝ)+2 ≤ Y then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
      intro j _ _
      split <;> norm_num
    linarith

theorem geometric_bound (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2:ℝ)^k ≤ 2 := by
  have he : (∑ k ∈ Finset.range N, (1 / 2:ℝ)^k) = 2 - 2*(1 / 2:ℝ)^N := by
    induction N with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [he]
  have hn : 0 ≤ (1 / 2:ℝ)^N := by positivity
  linarith

omit [DecidableEq ι] in
/-- The dyadic signed tail criterion with C=8. The threshold k need not be minimal. -/
theorem dyadic_tail_cut (p X : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hcenter : ∑ i, p i * X i = 0)
    (V : ℝ) (hV : 0 < V) (hvar : ∑ i, p i * X i ^ 2 = V)
    (B : ℝ) (_hB : 0 ≤ B) (hbounded : ∀ i, |X i| ≤ B) :
    ∃ (sgn t : ℝ) (k : ℕ), (sgn=1 ∨ sgn= -1) ∧ 0<t ∧
      let q := mass p (tail (fun i => sgn*X i) t)
      0<q ∧ q<1 ∧ (1:ℝ) ≤ 2^k*q ∧ V*((k:ℝ)+2)/8 ≤ t^2 := by
  classical
  by_contra! bad
  let T : ℕ → ℝ := fun k => Real.sqrt (V*((k:ℝ)+2)/8)
  have hT (k : ℕ) : 0 < T k := Real.sqrt_pos.2 (by positivity)
  have hT2 (k : ℕ) : (T k)^2 = V*((k:ℝ)+2)/8 := by
    dsimp [T]; rw [Real.sq_sqrt (by positivity)]
  have hmass (sgn : ℝ) (hsgn : sgn=1 ∨ sgn= -1) (k : ℕ) :
      mass p (tail (fun i => sgn*X i) (T k)) ≤ (1/2:ℝ)^k := by
    let q := mass p (tail (fun i => sgn*X i) (T k))
    have hq0 : 0 ≤ q := mass_nonneg p hp _
    have hc : ∑ i, p i * (sgn*X i) = 0 := by
      calc
        _ = ∑ i, sgn*(p i*X i) := Finset.sum_congr rfl (fun i _ => by ring)
        _ = _ := by rw [←Finset.mul_sum,hcenter,mul_zero]
    have hq1 : q < 1 := tail_mass_lt_one p (fun i => sgn*X i) hp hp1 hc _ (hT k)
    by_cases hz : q=0
    · simp only [q] at hz
      rw [hz]; positivity
    · have hpq : 0<q := lt_of_le_of_ne hq0 (Ne.symm hz)
      have hrel : 2^k*q < (1:ℝ) := by
        by_contra! h
        exact bad sgn (T k) k hsgn (hT k) ⟨hpq,hq1,h,(hT2 k).ge⟩
      have hpos : (0:ℝ)<2^k := by positivity
      have hh : q < (1:ℝ)/(2^k) := (lt_div_iff₀ hpos).mpr (by simpa [mul_comm] using hrel)
      exact hh.le.trans_eq (by rw [div_pow,one_pow])
  obtain ⟨N,hN⟩ := exists_nat_gt (8*B^2/V)
  have hbnd (i : ι) : 8*(X i)^2/V ≤ (N:ℝ) := by
    have hx : (X i)^2 ≤ B^2 := by
      calc
        _ = |X i|^2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (hbounded i) 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) hV.le).trans
        hN.le
  have hlayer (i : ι) : 8*(X i)^2/V ≤
      2+∑ k ∈ Finset.range N, if (T k)^2 ≤ (X i)^2 then (1:ℝ) else 0 := by
    have h := layer_count (8*(X i)^2/V) N (by positivity) (hbnd i)
    convert h using 2
    apply Finset.sum_congr rfl
    intro k _
    have he : (T k)^2 ≤ (X i)^2 ↔ (k:ℝ)+2 ≤ 8*(X i)^2/V := by
      rw [hT2,le_div_iff₀ hV]
      constructor <;> intro H <;> nlinarith
    by_cases hh : (T k)^2 ≤ (X i)^2
    · simp [hh,he.mp hh]
    · have hh' : ¬(k:ℝ)+2 ≤ 8*(X i)^2/V := fun h => hh (he.mpr h)
      simp [hh,hh']
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hlayer i) (hp i))
  have hL : ∑ i, p i * (8*(X i)^2/V) = 8 := by
    calc
      _ = (8/V)*(∑ i, p i*(X i)^2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by rw [hvar]; field_simp
  have hR : (∑ i, p i * (2+∑ k ∈ Finset.range N, if (T k)^2 ≤ (X i)^2 then (1:ℝ) else 0)) =
      2 + ∑ k ∈ Finset.range N, ∑ i, p i * (if (T k)^2 ≤ (X i)^2 then (1:ℝ) else 0) := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_mul,hp1,one_mul]
    rw [Finset.sum_comm]
  have htail (k : ℕ) :
      (∑ i, p i * (if (T k)^2 ≤ (X i)^2 then (1:ℝ) else 0)) ≤
        mass p (tail (fun i => (1:ℝ)*X i) (T k)) +
          mass p (tail (fun i => (-1:ℝ)*X i) (T k)) := by
    classical
    rw [mass,mass,tail,tail,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hsq : (T k)^2 ≤ (X i)^2
    · have ha : T k ≤ |X i| := by nlinarith [sq_abs (X i),hT k,abs_nonneg (X i)]
      rcases le_total 0 (X i) with hx|hx
      · rw [abs_of_nonneg hx] at ha
        simp [hsq,ha]
        split <;> simp [hp i]
      · rw [abs_of_nonpos hx] at ha
        simp [hsq,ha]
        split <;> simp [hp i]
    · simp [hsq]
      split <;> split <;> linarith [hp i]
  have htail' (k : ℕ) :
      (∑ i, p i * (if (T k)^2 ≤ (X i)^2 then (1:ℝ) else 0)) ≤ 2*(1/2:ℝ)^k := by
    have h1 := hmass 1 (Or.inl rfl) k
    have h2 := hmass (-1) (Or.inr rfl) k
    linarith [htail k]
  have hsum' := Finset.sum_le_sum (s:=Finset.range N) (fun k _ => htail' k)
  rw [←Finset.mul_sum] at hsum'
  rw [hL,hR] at hsum
  linarith [geometric_bound N]

/-- The binary entropy `-q log q - (1-q) log (1-q)` in natural logarithms. -/
noncomputable def binaryEntropy (q : ℝ) : ℝ := -q*Real.log q-(1-q)*Real.log (1-q)

theorem binary_entropy_bound (q : ℝ) (k : ℕ) (hq : 0 < q) (hq1 : q < 1)
    (hdyadic : (1 : ℝ) ≤ 2 ^ k * q) : binaryEntropy q ≤ q*((k:ℝ)+2) := by
  have hlog : 0 ≤ Real.log (2^k*q) := Real.log_nonneg hdyadic
  rw [Real.log_mul (by positivity) hq.ne', Real.log_pow] at hlog
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h ⊢
    exact h
  have hk : (k:ℝ)*Real.log 2 ≤ (k:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left h2 (show (0:ℝ)≤(k:ℝ) by positivity)
  have hqlog : -Real.log q ≤ (k:ℝ) := by linarith
  have h1q : 0 < 1-q := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (1-q)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have hh := mul_le_mul_of_nonneg_left h h1q.le
  have he : (1-q)*((1-q)⁻¹-1)=q := by
    field_simp
    ring
  rw [he] at hh
  have hp := mul_le_mul_of_nonneg_left hqlog hq.le
  unfold binaryEntropy
  nlinarith only [hp,hh,hq.le]

theorem binary_entropy_price (q V t : ℝ) (k : ℕ) (hq : 0 < q) (hq1 : q < 1) (hV : 0 < V)
    (hdyadic : (1 : ℝ) ≤ 2 ^ k * q) (ht : V * ((k : ℝ) + 2) / 8 ≤ t ^ 2) :
    binaryEntropy q ≤ 8/V *(q*t^2) := by
  have h1 := binary_entropy_bound q k hq hq1 hdyadic
  have h2 := mul_le_mul_of_nonneg_left ht (show 0≤q by linarith)
  rw [show 8/V*(q*t^2)=(8*(q*t^2))/V by ring]
  apply (le_div_iff₀ hV).2
  nlinarith [mul_le_mul_of_nonneg_left h1 hV.le]

omit [DecidableEq ι] in
/-- A weighted average price inequality implies a single child pays its own
code length. Zero-probability children cause no difficulty. -/
theorem exists_priced_child (q E : ι → ℝ) (parent C : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hprice : (∑ i, q i * (-Real.log (q i))) ≤ ∑ i, q i * (C * (E i - parent))) :
    ∃ i, 0<q i ∧ -Real.log (q i)≤C*(E i-parent) := by
  classical
  by_contra! bad
  have hi (i : ι) : q i*(C*(E i-parent)) ≤ q i*(-Real.log (q i)) := by
    by_cases hz : q i=0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (bad i (lt_of_le_of_ne (hq i) (Ne.symm hz))).le (hq i)
  obtain ⟨i,hi0⟩ : ∃ i, 0<q i := by
    by_contra! H
    have hz : ∀ i,q i=0 := fun i => le_antisymm (H i) (hq i)
    simp [hz] at hq1
  have hs := Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => hi j)
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (bad i hi0) hi0⟩
  exact (not_lt_of_ge hprice) hs

omit [Fintype ι] [DecidableEq ι] in
/-- A single-child logarithmic price descent telescopes without counting
branching depth or invoking an entropy tree theorem. -/
theorem entropy_descent (good : Finset ι → Prop) (E : Finset ι → ℝ) (C : ℝ)
    (step : ∀ S : Finset ι, S.Nonempty → ¬good S →
      ∃ T : Finset ι, T.Nonempty ∧ T ⊂ S ∧
        Real.log ((S.card:ℝ)/(T.card:ℝ))≤C*(E T-E S))
    (S : Finset ι) (hS : S.Nonempty) :
    ∃ T : Finset ι, T.Nonempty ∧ T⊆S ∧ good T ∧
      Real.log ((S.card:ℝ)/(T.card:ℝ))≤C*(E T-E S) := by
  classical
  revert hS
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    by_cases hg : good S
    · refine ⟨S,hS,Finset.Subset.rfl,hg,?_⟩
      rw [div_self (by exact_mod_cast hS.card_ne_zero), Real.log_one,sub_self,mul_zero]
    · obtain ⟨U,hU,hUS,hstep⟩ := step S hS hg
      obtain ⟨T,hT,hTU,hg',hrest⟩ := ih U hUS hU
      have hs : 0<(S.card:ℝ) := by exact_mod_cast hS.card_pos
      have hu : 0<(U.card:ℝ) := by exact_mod_cast hU.card_pos
      have ht : 0<(T.card:ℝ) := by exact_mod_cast hT.card_pos
      have he : (S.card:ℝ)/(T.card:ℝ) =
          ((S.card:ℝ)/(U.card:ℝ))*((U.card:ℝ)/(T.card:ℝ)) := by field_simp
      refine ⟨T,hT,hTU.trans hUS.le,hg',?_⟩
      rw [he,Real.log_mul (by positivity) (by positivity)]
      linarith

omit [Fintype ι] [DecidableEq ι] in theorem entropy_descent_fraction (good : Finset ι → Prop)
    (E : Finset ι → ℝ) (C M : ℝ)
    (hC : 0 ≤ C) (hE : ∀ S : Finset ι, 0≤E S ∧ E S≤M)
    (step : ∀ S : Finset ι, S.Nonempty → ¬good S →
      ∃ T : Finset ι, T.Nonempty ∧ T ⊂ S ∧
        Real.log ((S.card:ℝ)/(T.card:ℝ))≤C*(E T-E S))
    (S : Finset ι) (hS : S.Nonempty) :
    ∃ T : Finset ι, T.Nonempty ∧ T⊆S ∧ good T ∧
      Real.exp (-C*M) ≤ (T.card:ℝ)/(S.card:ℝ) := by
  obtain ⟨T,hT,hsub,hg,hprice⟩ := entropy_descent good E C step S hS
  have h1 : Real.log ((S.card:ℝ)/(T.card:ℝ))≤C*M :=
    hprice.trans (mul_le_mul_of_nonneg_left (by linarith [(hE T).2,(hE S).1]) hC)
  have hs : 0<(S.card:ℝ) := by exact_mod_cast hS.card_pos
  have ht : 0<(T.card:ℝ) := by exact_mod_cast hT.card_pos
  have h2 : Real.log ((T.card:ℝ)/(S.card:ℝ)) = -Real.log ((S.card:ℝ)/(T.card:ℝ)) := by
    rw [show (T.card:ℝ)/(S.card:ℝ)=((S.card:ℝ)/(T.card:ℝ))⁻¹ by field_simp, Real.log_inv]
  refine ⟨T,hT,hsub,hg,?_⟩
  have h3 : -C*M ≤ Real.log ((T.card:ℝ)/(S.card:ℝ)) := by rw [h2]; linarith
  exact (Real.le_log_iff_exp_le (by positivity)).1 h3

end BinaryEntropy


end FourierBank
