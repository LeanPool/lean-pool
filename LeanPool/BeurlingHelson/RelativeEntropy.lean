/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.BinaryEntropy

/-! # Geometric level thresholds for relative entropy -/

@[expose] public section
namespace FourierBank

open scoped BigOperators
namespace RelativeEntropy
open BinaryEntropy
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The threshold `(k + 2) * (3/2)^k`. -/
noncomputable def level (k : ℕ) : ℝ := ((k:ℝ)+2)*(3/2:ℝ)^k

theorem level_nonneg (k : ℕ) : 0≤level k := by unfold level; positivity

theorem level_ge_nat (k : ℕ) : (k:ℝ)≤level k := by
  unfold level
  have h : 1≤(3/2:ℝ)^k := one_le_pow₀ (by norm_num)
  have h' := mul_le_mul_of_nonneg_left h (show 0≤(k:ℝ)+2 by positivity)
  linarith

theorem level_mono : Monotone level := by
  apply monotone_nat_of_le_succ
  intro k
  unfold level
  rw [Nat.cast_succ,pow_succ]
  have h0 : 0≤(3/2:ℝ)^k := by positivity
  have h1 : 0≤(k:ℝ)*(3/2:ℝ)^k := by positivity
  nlinarith only [h0,h1]

theorem level_sum_diff (N : ℕ) :
    (∑ k ∈ Finset.range N, (level (k+1)-level k))=level N-level 0 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

theorem level_layer_count (Y : ℝ) (N : ℕ) (hN : Y ≤ level N) :
    Y≤level 0+∑ k∈Finset.range N, if level k≤Y then level (k+1)-level k else 0 := by
  induction N with
  | zero => simpa using hN
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : Y≤level n
    · have hle := ih h
      have h0 : 0≤(if level n≤Y then level (n+1)-level n else (0:ℝ)) := by
        split
        · exact sub_nonneg.mpr (level_mono (Nat.le_succ _))
        · norm_num
      linarith
    · have he : (∑ k∈Finset.range n, if level k≤Y then level (k+1)-level k else 0) =
          ∑ k∈Finset.range n, (level (k+1)-level k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hh := (level_mono (Nat.le_of_lt (Finset.mem_range.mp hk))).trans (le_of_not_ge h)
        simp [hh]
      rw [he,level_sum_diff,ite_eq_left (le_of_not_ge h)]
      linarith

theorem weighted_geometric_bound (N : ℕ) :
    ∑ k∈Finset.range N, ((k:ℝ)+3)*(3/4:ℝ)^k ≤ 24 := by
  have he : (∑ k∈Finset.range N, ((k:ℝ)+3)*(3/4:ℝ)^k) =
      24-(4*(N:ℝ)+24)*(3/4:ℝ)^N := by
    induction N with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ,pow_succ]; ring
  rw [he]
  have h : 0≤(4*(N:ℝ)+24)*(3/4:ℝ)^N := by positivity
  linarith

theorem level_weighted_bound (N : ℕ) :
    ∑ k∈Finset.range N, (level (k+1)-level k)*(1/2:ℝ)^k ≤ 36 := by
  calc
    _ ≤ ∑ k∈Finset.range N, (3/2:ℝ)*(((k:ℝ)+3)*(3/4:ℝ)^k) := by
      apply Finset.sum_le_sum
      intro k _
      have h := sub_le_self (level (k+1)) (level_nonneg k)
      have hh := mul_le_mul_of_nonneg_right h (show 0≤(1/2:ℝ)^k by positivity)
      refine hh.trans_eq ?_
      unfold level
      rw [show ((k+1:ℕ):ℝ)=(k:ℝ)+1 by norm_cast,pow_succ]
      have he : (3/2:ℝ)^k*(1/2:ℝ)^k=(3/4:ℝ)^k := by rw [←mul_pow]; norm_num
      rw [←he]
      ring
    _ = (3/2:ℝ)*(∑ k∈Finset.range N, ((k:ℝ)+3)*(3/4:ℝ)^k) := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith [weighted_geometric_bound N]

theorem level_root_dyadic (q : ℝ) (k : ℕ) (hq : 0 ≤ q)
    (hdyad : 1 ≤ 2 ^ k * q) :
    (k:ℝ)+2 ≤ level k*Real.sqrt q := by
  have hpow : (2:ℝ)^k≤((3/2:ℝ)^2)^k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [←pow_mul, Nat.mul_comm 2 k, pow_mul] at hpow
  have hprod : 1≤((3/2:ℝ)^k)^2*q := hdyad.trans (mul_le_mul_of_nonneg_right hpow hq)
  have hsq : 1^2≤((3/2:ℝ)^k*Real.sqrt q)^2 := by
    rw [mul_pow,Real.sq_sqrt hq,one_pow]
    exact hprod
  have hroot := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(3/2:ℝ)^k*Real.sqrt q)).1 hsq
  unfold level
  have hh := mul_le_mul_of_nonneg_left hroot (show 0≤(k:ℝ)+2 by positivity)
  nlinarith only [hh]

omit [DecidableEq ι] in
/-- A finite weighted signed-tail law suited to unbounded L² tests.
The extra probability square root in the payoff still costs only O(1). -/
theorem relative_tail_cut (p X : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hcenter : ∑ i, p i * X i = 0)
    (V : ℝ) (hV : 0 < V) (hvar : ∑ i, p i * (X i) ^ 2 = V)
    (B : ℝ) (hbounded : ∀ i, |X i| ≤ B) :
    ∃ (sgn t : ℝ) (k : ℕ), (sgn=1 ∨ sgn= -1) ∧ 0<t ∧
      let q := mass p (tail (fun i => sgn*X i) t)
      0<q ∧ q<1 ∧ (1:ℝ)≤2^k*q ∧ V*((k:ℝ)+2)/128 ≤ t^2*Real.sqrt q := by
  classical
  by_contra! bad
  let T : ℕ → ℝ := fun k => Real.sqrt (V*level k/128)
  have hT (k : ℕ) : 0<T k := Real.sqrt_pos.2 (by unfold level; positivity)
  have hT2 (k : ℕ) : (T k)^2=V*level k/128 := by
    dsimp [T]; rw [Real.sq_sqrt (by linarith [mul_nonneg hV.le (level_nonneg k)])]
  have hmass (sgn : ℝ) (hsgn : sgn=1 ∨ sgn= -1) (k : ℕ) :
      mass p (tail (fun i => sgn*X i) (T k)) ≤ (1/2:ℝ)^k := by
    let q := mass p (tail (fun i => sgn*X i) (T k))
    have hq0 : 0≤q := mass_nonneg p hp _
    have hc : ∑ i,p i*(sgn*X i)=0 := by
      calc
        _ = ∑ i,sgn*(p i*X i) := Finset.sum_congr rfl (fun i _ => by ring)
        _ = _ := by rw [←Finset.mul_sum,hcenter,mul_zero]
    have hq1 : q<1 := tail_mass_lt_one p (fun i => sgn*X i) hp hp1 hc _ (hT k)
    by_cases hz : q=0
    · simp only [q] at hz
      rw [hz]; positivity
    · have hpq : 0<q := lt_of_le_of_ne hq0 (Ne.symm hz)
      have hrel : 2^k*q<(1:ℝ) := by
        by_contra! h
        have hh := level_root_dyadic q k hq0 h
        have hthr : V*((k:ℝ)+2)/128≤(T k)^2*Real.sqrt q := by
          rw [hT2]
          nlinarith [mul_le_mul_of_nonneg_left hh hV.le]
        exact bad sgn (T k) k hsgn (hT k) ⟨hpq,hq1,h,hthr⟩
      have hpos : (0:ℝ)<2^k := by positivity
      have hh : q<(1:ℝ)/(2^k) := (lt_div_iff₀ hpos).mpr (by simpa [mul_comm] using hrel)
      exact hh.le.trans_eq (by rw [div_pow,one_pow])
  obtain ⟨N,hN⟩ := exists_nat_gt (128*B^2/V)
  have hbnd (i : ι) : 128*(X i)^2/V≤level N := by
    have hx : (X i)^2≤B^2 := by
      calc
        _=|X i|^2 := (sq_abs _).symm
        _≤_ := pow_le_pow_left₀ (abs_nonneg _) (hbounded i) 2
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) hV.le).trans
        hN.le).trans (level_ge_nat N)
  have hlayer (i : ι) : 128*(X i)^2/V≤
      level 0+∑ k∈Finset.range N, if (T k)^2≤(X i)^2 then level (k+1)-level k else 0 := by
    have h := level_layer_count (128*(X i)^2/V) N (hbnd i)
    convert h using 2
    apply Finset.sum_congr rfl
    intro k _
    have he : (T k)^2≤(X i)^2 ↔ level k≤128*(X i)^2/V := by
      rw [hT2,le_div_iff₀ hV]
      constructor <;> intro H <;> nlinarith
    by_cases hh : (T k)^2≤(X i)^2
    · simp [hh,he.mp hh]
    · have hh' : ¬level k≤128*(X i)^2/V := fun h => hh (he.mpr h)
      simp [hh,hh']
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hlayer i) (hp i))
  have hL : ∑ i,p i*(128*(X i)^2/V)=128 := by
    calc
      _=(128/V)*(∑ i,p i*(X i)^2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _=_ := by rw [hvar]; field_simp
  have hR : (∑ i,p i*(level 0+∑ k∈Finset.range N, if (T k)^2≤(X i)^2 then level (k+1)-level k else
      0)) =
      level 0+∑ k∈Finset.range N, (level (k+1)-level k)*
        (∑ i,p i*(if (T k)^2≤(X i)^2 then (1:ℝ) else 0)) := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_mul,hp1,one_mul]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring
  have htail (k : ℕ) :
      (∑ i,p i*(if (T k)^2≤(X i)^2 then (1:ℝ) else 0)) ≤
        mass p (tail (fun i => (1:ℝ)*X i) (T k)) +
          mass p (tail (fun i => (-1:ℝ)*X i) (T k)) := by
    rw [mass,mass,tail,tail,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hsq : (T k)^2≤(X i)^2
    · have ha : T k≤|X i| := by nlinarith [sq_abs (X i),hT k,abs_nonneg (X i)]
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
      (∑ i,p i*(if (T k)^2≤(X i)^2 then (1:ℝ) else 0))≤2*(1/2:ℝ)^k := by
    linarith [htail k,hmass 1 (Or.inl rfl) k,hmass (-1) (Or.inr rfl) k]
  have hsum' :
      (∑ k∈Finset.range N,(level (k+1)-level k)*
          (∑ i,p i*(if (T k)^2≤(X i)^2 then (1:ℝ) else 0))) ≤
        2*∑ k∈Finset.range N,(level (k+1)-level k)*(1/2:ℝ)^k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hh := mul_le_mul_of_nonneg_left (htail' k) (sub_nonneg.mpr (level_mono (Nat.le_succ k)))
    convert hh using 1; ring
  rw [hL,hR] at hsum
  have h0 : level 0=2 := by norm_num [level]
  linarith [level_weighted_bound N]

theorem relative_entropy_price (q V t : ℝ) (k : ℕ) (hq : 0 < q) (hq1 : q < 1) (hV : 0 < V)
    (hdyadic : (1 : ℝ) ≤ 2 ^ k * q) (ht : V * ((k : ℝ) + 2) / 128 ≤ t ^ 2 * Real.sqrt q) :
    binaryEntropy q≤(128/V)*(q*t^2*Real.sqrt q) := by
  have h1 := binary_entropy_bound q k hq hq1 hdyadic
  have h2 := mul_le_mul_of_nonneg_left ht hq.le
  rw [show (128/V)*(q*t^2*Real.sqrt q)=(128*(q*t^2*Real.sqrt q))/V by ring]
  apply (le_div_iff₀ hV).2
  nlinarith [mul_le_mul_of_nonneg_left h1 hV.le]

/-- Strong relative test scalar comparison. The child mean w'=b² is at
most w/p=a²/p, since its probability is p in the parent. -/
theorem relative_divergence_sq (a b q : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hchild : q * b ^ 2 ≤ a ^ 2) :
    ((b^2-a^2)/a)^2 ≤ (8/Real.sqrt q)*((b-a)^2/(2*a)) := by
  have hs : 0<Real.sqrt q := Real.sqrt_pos.2 hq
  have hs1 : Real.sqrt q≤1 := (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith⟩
  have hba : b*Real.sqrt q≤a := by
    apply (sq_le_sq₀ (by positivity) ha.le).1
    rw [mul_pow,Real.sq_sqrt hq.le,mul_comm]
    exact hchild
  have hratio : (b+a)*Real.sqrt q≤2*a := by
    have h1 := mul_le_mul_of_nonneg_left hs1 ha.le
    nlinarith
  have hsum : b+a≤2 := by linarith
  have hproduct : (b+a)^2*Real.sqrt q≤4*a := by
    have h1 := mul_le_mul_of_nonneg_left hratio (show 0≤b+a by positivity)
    have h2 := mul_le_mul_of_nonneg_right hsum (show 0≤2*a by positivity)
    nlinarith
  have hd := mul_le_mul_of_nonneg_left hproduct (sq_nonneg (b-a))
  rw [div_pow]
  rw [show 8/Real.sqrt q*((b-a)^2/(2*a))= (8*(b-a)^2)/(Real.sqrt q*(2*a)) by ring]
  apply (div_le_div_iff₀ (sq_pos_of_pos ha) (show 0<Real.sqrt q*(2*a) by positivity)).2
  have hh := mul_le_mul_of_nonneg_right hd (show 0≤2*a by positivity)
  convert hh using 1 <;> ring

end RelativeEntropy


end FourierBank
