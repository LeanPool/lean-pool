/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Records
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Uniform finite record charges

Álvarez, Becher and Carton, Finite-state independence and normal sequences,
JCSS 103 (2019), Theorem 1, converse coding implication.
The normalized finite record law charges the state, two word lengths
and two words. The resulting length-header overhead is logarithmic.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open scoped BigOperators

noncomputable section

private def recordWordWeight {b N : ℕ} (r : ShortWords b N) : ℝ :=
  ((N : ℝ) * (b : ℝ)^r.1.val)⁻¹

private theorem record_word_weight_pos {b N : ℕ} (hb : 0 < b) (hN : 0 < N)
    (r : ShortWords b N) : 0 < recordWordWeight r :=
  inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) (pow_pos (Nat.cast_pos.mpr hb) _))

private theorem record_word_weight_sum {b N : ℕ} (hb : 0 < b) (hN : 0 < N) :
    ∑ r : ShortWords b N, recordWordWeight r = 1 := by
  classical
  have hrow (j : Fin N) :
      (∑ w : Fin j.val → Fin b, recordWordWeight (⟨j,w⟩ : ShortWords b N)) =
        (N : ℝ)⁻¹ := by
    change (∑ _w : Fin j.val → Fin b, ((N : ℝ)*(b : ℝ)^j.val)⁻¹) = (N : ℝ)⁻¹
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    field_simp [Nat.cast_ne_zero.mpr hb.ne',Nat.cast_ne_zero.mpr hN.ne']
  change (∑ r : Σ j : Fin N, Fin j → Fin b, recordWordWeight r) = 1
  rw [Fintype.sum_sigma]
  simp_rw [hrow]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

private theorem record_prod_sum {α β : Type} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) :
    (∑ r : α × β, f r.1 * g r.2) = (∑ i, f i) * (∑ j, g j) := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

private def recordWeight {a d q N H : ℕ}
    (r : Fin q × (ShortWords a N × ShortWords d H)) : ℝ :=
  (q : ℝ)⁻¹ * (recordWordWeight r.2.1 * recordWordWeight r.2.2)

private theorem record_weight_pos {a d q N H : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hq : 0 < q) (hN : 0 < N) (hH : 0 < H)
    (r : Fin q × (ShortWords a N × ShortWords d H)) : 0 < recordWeight r :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hq))
    (mul_pos (record_word_weight_pos ha hN _) (record_word_weight_pos hd hH _))

private theorem record_weight_sum {a d q N H : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hq : 0 < q) (hN : 0 < N) (hH : 0 < H) :
    ∑ r : Fin q × (ShortWords a N × ShortWords d H), recordWeight r = 1 := by
  classical
  change (∑ r : Fin q × (ShortWords a N × ShortWords d H),
    (q : ℝ)⁻¹ * (recordWordWeight r.2.1 * recordWordWeight r.2.2)) = 1
  rw [record_prod_sum (fun _ : Fin q => (q : ℝ)⁻¹)
    (fun r : ShortWords a N × ShortWords d H => recordWordWeight r.1 * recordWordWeight r.2),
    record_prod_sum,record_word_weight_sum ha hN,record_word_weight_sum hd hH]
  rw [mul_one,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')

private theorem record_word_charge {b N : ℕ} (hb : 0 < b) (hN : 0 < N)
    (r : ShortWords b N) :
    -Real.log (recordWordWeight r) =
      Real.log (N : ℝ) + (r.1.val : ℝ)*Real.log (b : ℝ) := by
  unfold recordWordWeight
  rw [Real.log_inv,neg_neg,Real.log_mul (Nat.cast_ne_zero.mpr hN.ne')
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb.ne')),Real.log_pow]

private theorem record_charge {a d q N H : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hq : 0 < q) (hN : 0 < N) (hH : 0 < H)
    (r : Fin q × (ShortWords a N × ShortWords d H)) :
    -Real.log (recordWeight r) =
      (Real.log (q : ℝ)+Real.log (N : ℝ)+Real.log (H : ℝ)) +
        (r.2.1.1.val : ℝ)*Real.log (a : ℝ) +
        (r.2.2.1.val : ℝ)*Real.log (d : ℝ) := by
  unfold recordWeight
  rw [Real.log_mul (inv_ne_zero (Nat.cast_ne_zero.mpr hq.ne'))
    (mul_ne_zero (record_word_weight_pos ha hN r.2.1).ne'
      (record_word_weight_pos hd hH r.2.2).ne'),
    Real.log_inv,Real.log_mul (record_word_weight_pos ha hN r.2.1).ne'
      (record_word_weight_pos hd hH r.2.2).ne']
  linarith only [record_word_charge ha hN r.2.1,record_word_charge hd hH r.2.2]

/-- Negative log charge for the endpoint and the two word lengths. -/
def recordHeader (q n B : ℕ) : ℝ :=
  Real.log (q : ℝ) + Real.log ((n+1 : ℕ) : ℝ) +
    Real.log ((n*B+1 : ℕ) : ℝ)

/-- An injective finite record charges its two words in their own units. -/
theorem record_average_bound {a d q n B : ℕ}
    (ha : 2 ≤ a) (hd : 2 ≤ d) (hq : 0 < q)
    (F : (Fin n → Fin a) → Fin q × (ShortWords a (n + 1) × ShortWords d (n * B + 1)))
    (hF : Function.Injective F) (P W : (Fin n → Fin a) → ℝ)
    (hP : ∀ w, P w + ((F w).2.1.1.val : ℝ) = (n : ℝ))
    (hW : ∀ w, W w = ((F w).2.2.1.val : ℝ)) :
    (∑ w, P w)/(a : ℝ)^n ≤
      codingUnits a d * ((∑ w, W w)/(a : ℝ)^n) +
        recordHeader q n B / Real.log (a : ℝ) := by
  classical
  let : Nonempty (Fin n → Fin a) := ⟨fun _ => ⟨0,by omega⟩⟩
  have hapos : 0 < a := by omega
  have hdpos : 0 < d := by omega
  have hN : 0 < n+1 := by omega
  have hH : 0 < n*B+1 := by omega
  have hcard : (Fintype.card (Fin n → Fin a) : ℝ) = (a : ℝ)^n := by
    simp
  have hp : 0 < (a : ℝ)^n := pow_pos (Nat.cast_pos.mpr hapos) _
  have hl : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hlog := coding_uniform_record_charge F hF recordWeight
    (record_weight_pos hapos hdpos hq hN hH)
    (record_weight_sum hapos hdpos hq hN hH).le
  rw [hcard,Real.log_pow] at hlog
  have hbound := (le_div_iff₀ hp).mp hlog
  have hpoint (w : Fin n → Fin a) :
      -Real.log (recordWeight (F w)) + P w*Real.log (a : ℝ) =
        (recordHeader q n B + (n : ℝ)*Real.log (a : ℝ)) +
          W w*Real.log (d : ℝ) := by
    rw [record_charge hapos hdpos hq hN hH,hW w]
    have he := congrArg (fun t : ℝ => t*Real.log (a : ℝ)) (hP w)
    rw [add_mul] at he
    change _ = (Real.log (q : ℝ)+Real.log ((n+1 : ℕ) : ℝ)+
      Real.log ((n*B+1 : ℕ) : ℝ)+(n : ℝ)*Real.log (a : ℝ)) +
        ((F w).2.2.1.val : ℝ)*Real.log (d : ℝ)
    linarith only [he]
  have hsum :
      (∑ w, -Real.log (recordWeight (F w))) + (∑ w, P w)*Real.log (a : ℝ) =
        (a : ℝ)^n*(recordHeader q n B + (n : ℝ)*Real.log (a : ℝ)) +
          (∑ w, W w)*Real.log (d : ℝ) := by
    calc
      _ = ∑ w, (-Real.log (recordWeight (F w)) + P w*Real.log (a : ℝ)) := by
        rw [Finset.sum_add_distrib,Finset.sum_mul]
      _ = ∑ w, ((recordHeader q n B + (n : ℝ)*Real.log (a : ℝ)) +
          W w*Real.log (d : ℝ)) := Finset.sum_congr rfl (fun w _ => hpoint w)
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          hcard,← Finset.sum_mul]
  have hcost : (∑ w, P w)*Real.log (a : ℝ) ≤
      (a : ℝ)^n*recordHeader q n B + (∑ w, W w)*Real.log (d : ℝ) := by
    nlinarith only [hsum,hbound]
  calc
    _ = ((∑ w, P w)*Real.log (a : ℝ))/((a : ℝ)^n*Real.log (a : ℝ)) := by
      field_simp [hp.ne',hl.ne']
    _ ≤ ((a : ℝ)^n*recordHeader q n B + (∑ w, W w)*Real.log (d : ℝ))/
          ((a : ℝ)^n*Real.log (a : ℝ)) :=
      div_le_div_of_nonneg_right hcost (mul_pos hp hl).le
    _ = _ := by
      unfold codingUnits
      field_simp [hp.ne',hl.ne']
      ring

/-- The endpoint and word length charges grow sublinearly in the horizon. -/
theorem record_header_small {a q B : ℕ}
    (ha : 2 ≤ a) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ recordHeader q n B / Real.log (a : ℝ) ≤ ε*(n : ℝ) := by
  have hl : 0 < Real.log (a : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  let A := Real.log (q : ℝ)+Real.log 2+Real.log ((B+1 : ℕ) : ℝ)
  let δ := ε*Real.log (a : ℝ)
  have hδ : 0 < δ := mul_pos hε hl
  have hA : 0 ≤ A := by
    exact add_nonneg
      (add_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega)))
        (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B+1 by omega)))
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ((A+4)/δ))
  have hkone : (1 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hkNat : 0 < k := Nat.cast_pos.mp hkpos
  have hksq : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith [sq_nonneg ((k : ℝ)-1)]
  let n := k*k
  have hcast : (n : ℝ) = (k : ℝ)^2 := by simp [n,pow_two]
  have hbound : ((n+1 : ℕ) : ℝ) ≤ 2*(k : ℝ)^2 := by
    rw [Nat.cast_add,Nat.cast_one,hcast]
    linarith
  have hlog : Real.log ((n+1 : ℕ) : ℝ) ≤ Real.log 2+2*Real.log (k : ℝ) := by
    have h := (Real.log_le_log_iff (by positivity : 0 < ((n+1 : ℕ) : ℝ))
      (by positivity : 0 < 2*(k : ℝ)^2)).mpr hbound
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hkpos.ne'),Real.log_pow] at h
    simpa using h
  have hbound' : ((n*B+1 : ℕ) : ℝ) ≤ ((B+1 : ℕ) : ℝ)*(k : ℝ)^2 := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,hcast]
    nlinarith only [hksq]
  have hlog' : Real.log ((n*B+1 : ℕ) : ℝ) ≤
      Real.log ((B+1 : ℕ) : ℝ)+2*Real.log (k : ℝ) := by
    have h := (Real.log_le_log_iff (by positivity : 0 < ((n*B+1 : ℕ) : ℝ))
      (by positivity : 0 < ((B+1 : ℕ) : ℝ)*(k : ℝ)^2)).mpr hbound'
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hkpos.ne'),Real.log_pow] at h
    simpa using h
  have hkδ : A+4 < (k : ℝ)*δ :=
    (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hk)
  have hm := mul_lt_mul_of_pos_right hkδ hkpos
  have hlinear : A+4*(k : ℝ) ≤ (A+4)*(k : ℝ) := by
    have hh := mul_nonneg hA (sub_nonneg.mpr hkone.le)
    nlinarith only [hh]
  have hlogk := Real.log_le_sub_one_of_pos hkpos
  have hheader : recordHeader q n B ≤ A+4*(k : ℝ) := by
    unfold recordHeader A
    linarith only [hlog,hlog',hlogk]
  refine ⟨n,Nat.mul_pos hkNat hkNat,?_⟩
  apply (div_le_iff₀ hl).mpr
  rw [hcast]
  have hmul : (A+4)*(k : ℝ) <
      ε*(k : ℝ)^2*Real.log (a : ℝ) := by
    change (A+4)*(k : ℝ) < (k : ℝ)*(ε*Real.log (a : ℝ))*(k : ℝ) at hm
    nlinarith only [hm]
  exact hheader.trans (hlinear.trans hmul.le)

/-- Theorem 1: the uniform physical-path record bound follows from
accepting-slice injectivity and a product law with length headers. -/
theorem UniformSliceRecordBoundStatement_holds : UniformSliceRecordBoundStatement := by
  classical
  intro a d q ha hd C hC x y hacc K hK hentry henabled ε hε
  have hq : 0 < q := Nat.zero_lt_of_lt C.driver.start.isLt
  let B := recordBudget C
  obtain ⟨n,hn,hheader⟩ := record_header_small (B := B) ha hq hε
  refine ⟨n,hn,?_⟩
  intro p hp
  have hex (w : Fin n → Fin a) :
      ∃ r g u v o, r ∈ K ∧ RecordPath C r p g u v o ∧ g.map (Sum.elim id id) = List.ofFn w :=
    record_class_word C K hK henabled p hp (List.ofFn w)
  choose r g u v o hmem hpath hword using hex
  have hlength (w : Fin n → Fin a) : n = (u w).length+(v w).length := by
    have hg := congrArg List.length (hword w)
    simp only [List.length_map, List.length_ofFn] at hg
    exact hg.symm.trans (record_path_length (hpath w))
  have hv (w : Fin n → Fin a) : (v w).length < n+1 := by
    have h := hlength w
    omega
  have ho (w : Fin n → Fin a) : (o w).length < n*B+1 := by
    have h : (o w).length ≤ n*B := by
      have hg := congrArg List.length (hword w)
      simp only [List.length_map, List.length_ofFn] at hg
      simpa only [hg, B] using record_output_bound (hpath w)
    omega
  let F (w : Fin n → Fin a) :
      Fin q × (ShortWords a (n+1) × ShortWords d (n*B+1)) :=
    (r w,(encodeShortOutput ⟨v w,hv w⟩,encodeShortOutput ⟨o w,ho w⟩))
  have hinj : Function.Injective F := by
    intro w w' he
    have hr : r w = r w' := congrArg Prod.fst he
    have hv' : v w = v w' := by
      have h := congrArg (fun z : Fin q × (ShortWords a (n+1) × ShortWords d (n*B+1)) =>
        decodeShortOutput z.2.1) he
      simpa [F] using h
    have ho' : o w = o w' := by
      have h := congrArg (fun z : Fin q × (ShortWords a (n+1) × ShortWords d (n*B+1)) =>
        decodeShortOutput z.2.2) he
      simpa [F] using h
    have hpeer := hpath w'
    rw [← hr,← hv',← ho'] at hpeer
    have hg := record_collision C hC x y hacc K hK hentry henabled hp (hmem w)
      (hpath w) hpeer (by
        have h := congrArg List.length (hword w)
        have h' := congrArg List.length (hword w')
        simp only [List.length_map, List.length_ofFn] at h h'
        exact h.trans h'.symm)
    have hw' := hword w'
    rw [← hg.1] at hw'
    have hw : List.ofFn w = List.ofFn w' := (hword w).symm.trans hw'
    funext i
    have h := congrArg (fun l : List (Fin a) => l[i.val]?) hw
    simpa [i.isLt] using h
  let P (w : Fin n → Fin a) :=
    codingFiniteScore C.driver.completeTable codingPrimaryScore p (List.ofFn w)
  let W (w : Fin n → Fin a) :=
    codingFiniteScore C.driver.completeTable (codingOutputScore C) p (List.ofFn w)
  have hP (w : Fin n → Fin a) :
      P w + ((F w).2.1.1.val : ℝ) = (n : ℝ) := by
    change codingFiniteScore C.driver.completeTable codingPrimaryScore p (List.ofFn w) +
      ((v w).length : ℝ) = (n : ℝ)
    have hs := (record_path_scores (hpath w)).1
    rw [hword w] at hs
    rw [hs, ← Nat.cast_add, ← hlength w]
  have hW (w : Fin n → Fin a) : W w = ((F w).2.2.1.val : ℝ) :=
    by
      have hs := (record_path_scores (hpath w)).2
      rw [hword w] at hs
      exact hs
  have h := record_average_bound ha hd hq F hinj P W hP hW
  change (∑ w, P w)/(a : ℝ)^n ≤
    codingUnits a d*((∑ w,W w)/(a : ℝ)^n)+ε*(n : ℝ)
  exact h.trans (add_le_add le_rfl hheader)

/-- Theorem 1: the stationary averaging argument turns the uniform
record bound into the lower bound for every accepted serial slice. -/
theorem BalancedCodingStatement_holds : BalancedCodingStatement :=
  balancedCoding_of_uniform_records UniformSliceRecordBoundStatement_holds

end

end Agafonov.Becher.A3
