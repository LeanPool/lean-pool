/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.ClosureSound
public import LeanPool.YuHalfStability.QStab.Stage2.Conditions

/-!
# Cell semantics of the C-B2 certificate polynomials

For integer cell data `ci` matching a cell `c` (`MatchCI ci c`), the integer polynomials of
`QStab/Cert/ClosureDefs.lean` evaluate (in scaled coordinates `m' = S m`, `x' = S x`) to positive
multiples of
`P̂`, `B̂`, `C`, `A`, `J₁`, `V₀`, `V₁` ((M) (9.9)-(9.11), Lemma 9.9). Together with the covering of
`Ω` by the five
trapezoids of (M) l. 2970-2976 and `checkPT_sound`, this turns the kernel-checked certificates into
`ProfilePos c` and `ClosureEndpoints c` (`profilePos_of_certs`, `closureEndpoints_of_certs`).
-/

@[expose] public section

namespace QStab.Sec9.CB2

/-- `ci` is the integer data of the cell `c`. -/
structure MatchCI (ci : CI) (c : Cell) : Prop where
  r0 : (c.r0 : ℝ) = (ci.R0 : ℝ) / 10000
  r1 : (c.r1 : ℝ) = (ci.R1 : ℝ) / 10000
  al : (c.alpha : ℝ) = (ci.Al : ℝ) / 1000
  la : (c.Lam : ℝ) = (ci.La : ℝ) / 1000
  mu : (c.mu : ℝ) = (ci.Mu : ℝ) / 100000
  coef : ∀ j : Fin 12, c.coef j = ci.coef.getD j.val 0

lemma pcoef_eq {ci : CI} {c : Cell} (hc : MatchCI ci c) (j : ℕ) :
    (pcoef c j : ℝ) = (pcoefI ci j : ℝ) / 10 ^ 9 := by
  unfold pcoef pcoefI
  by_cases h0 : j = 0
  · simp [h0]
    norm_num
  · by_cases h12 : j ≤ 12
    · rw [ite_eq_right h0, dite_eq_left h12, ite_eq_right h0, ite_eq_left h12,
        hc.coef ⟨j - 1, by omega⟩]
      push_cast
      ring
    · rw [ite_eq_right h0, dite_eq_right h12, ite_eq_right h0, ite_eq_right h12]
      simp

lemma bcoef_eq {ci : CI} {c : Cell} (hc : MatchCI ci c) (k : ℕ) :
    (bcoef c k : ℝ) = (bcoefI ci k : ℝ) / 10 ^ 9 := by
  unfold bcoef bcoefI
  split_ifs with hk
  · push_cast
    rw [pcoef_eq hc, pcoef_eq hc]
    ring
  · push_cast
    rw [pcoef_eq hc]
    ring

lemma chooseI_eq : ∀ n k : ℕ, chooseI n k = Nat.choose n k
  | _, 0 => by simp [chooseI]
  | 0, _ + 1 => by simp [chooseI]
  | n + 1, k + 1 => by rw [chooseI, Nat.choose_succ_succ, chooseI_eq n k, chooseI_eq n (k + 1)]

lemma evalQ_ite (p : Prop) [Decidable p] (A : List (List ℤ)) (m x : ℝ) :
    evalQ (if p then A else []) m x = if p then evalQ A m x else 0 := by
  split_ifs <;> simp

lemma evalQ_const (a : ℤ) (m x : ℝ) : evalQ [[a]] m x = (a : ℝ) := by simp

lemma evalQ_X (m x : ℝ) : evalQ [[], [1]] m x = x := by simp

lemma evalQ_X2 (m x : ℝ) : evalQ [[], [], [1]] m x = x ^ 2 := by simp; ring

/-- `10⁹ S¹³ C(m, x)`. -/
theorem evalQ_Cpoly {ci : CI} {c : Cell} (hc : MatchCI ci c) (S : ℤ) (m x : ℝ) :
    evalQ (Cpoly ci S) ((S : ℝ) * m) ((S : ℝ) * x) = 10 ^ 9 * (S : ℝ) ^ 13 * Cc c m x := by
  unfold Cpoly Cc ddC
  have hk : ∀ k ∈ Finset.range (14 + 1),
      evalQ (qsmul (bS ci S k) (sumN qadd [] (k + 1) fun j =>
        if j % 2 = 1 then qsmul (chooseI k j) (mono2 (k - j) (j - 1)) else []))
        ((S : ℝ) * m) ((S : ℝ) * x) =
      10 ^ 9 * (S : ℝ) ^ 13 * ((bcoef c k : ℝ) * ∑ j ∈ Finset.range (k + 1),
        if j % 2 = 1 then (Nat.choose k j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) := by
    intro k hk
    rw [evalQ_qsmul, evalQ_sumN, bcoef_eq hc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [evalQ_ite]
    simp only [Finset.mem_range] at hk hj
    split_ifs with hodd
    · rw [evalQ_qsmul, evalQ_mono2, chooseI_eq]
      have hexp : (S : ℝ) ^ (14 - k) * (S : ℝ) ^ (k - j) * (S : ℝ) ^ (j - 1) = (S : ℝ) ^ 13 := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      unfold bS
      push_cast
      rw [mul_pow, mul_pow]
      linear_combination ((bcoefI ci k : ℝ) * (Nat.choose k j : ℝ) * m ^ (k - j) * x ^ (j - 1)) *
        hexp
    · simp
  rw [evalQ_sumN, Finset.sum_congr rfl hk, ← Finset.mul_sum]

/-- `10⁹ S¹² A(m, x)`. -/
theorem evalQ_Apoly {ci : CI} {c : Cell} (hc : MatchCI ci c) (S : ℤ) (m x : ℝ) :
    evalQ (Apoly ci S) ((S : ℝ) * m) ((S : ℝ) * x) = 10 ^ 9 * (S : ℝ) ^ 12 * Ac c m x := by
  unfold Apoly Ac ddA
  have hk : ∀ k ∈ Finset.range (14 + 1),
      evalQ (qsmul (bS ci S k) (sumN qadd [] (k + 1) fun j =>
        if 2 ≤ j ∧ j % 2 = 0 then qsmul (chooseI k j) (mono2 (k - j) (j - 2)) else []))
        ((S : ℝ) * m) ((S : ℝ) * x) =
      10 ^ 9 * (S : ℝ) ^ 12 * ((bcoef c k : ℝ) * ∑ j ∈ Finset.range (k + 1),
        if 2 ≤ j ∧ j % 2 = 0 then (Nat.choose k j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) := by
    intro k hk
    rw [evalQ_qsmul, evalQ_sumN, bcoef_eq hc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [evalQ_ite]
    simp only [Finset.mem_range] at hk hj
    split_ifs with hev
    · rw [evalQ_qsmul, evalQ_mono2, chooseI_eq]
      have hexp : (S : ℝ) ^ (14 - k) * (S : ℝ) ^ (k - j) * (S : ℝ) ^ (j - 2) = (S : ℝ) ^ 12 := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      unfold bS
      push_cast
      rw [mul_pow, mul_pow]
      linear_combination ((bcoefI ci k : ℝ) * (Nat.choose k j : ℝ) * m ^ (k - j) * x ^ (j - 2)) *
        hexp
    · simp
  rw [evalQ_qsmul, evalQ_sumN, Finset.sum_congr rfl hk, ← Finset.mul_sum]
  push_cast
  ring

/-- `10⁹ S¹⁴ B̂(m)`. -/
theorem evalQ_Bpoly {ci : CI} {c : Cell} (hc : MatchCI ci c) (S : ℤ) (m x : ℝ) :
    evalQ (Bpoly ci S) ((S : ℝ) * m) ((S : ℝ) * x) = 10 ^ 9 * (S : ℝ) ^ 14 * Bhat c m := by
  unfold Bpoly
  rw [Bhat_eq_polyEval, evalQ_sumN]
  unfold polyEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  simp only [Finset.mem_range] at hk
  dsimp only
  rw [evalQ_qsmul, evalQ_mono2, bcoef_eq hc]
  have hexp : (S : ℝ) ^ (14 - k) * (S : ℝ) ^ k = (S : ℝ) ^ 14 := by
    rw [← pow_add]
    congr 1
    omega
  unfold bS
  push_cast
  rw [mul_pow]
  linear_combination ((bcoefI ci k : ℝ) * m ^ k) * hexp

lemma Phat_eq_sum (c : Cell) (m : ℝ) : Phat c m = ∑ j ∈ Finset.range 13, (pcoef c j : ℝ) * m ^ j
  := by
  have hp : ∀ j : Fin 12, ((c.coef j : ℝ) / 10 ^ 9) * m ^ (j.val + 1) =
      (pcoef c (j.val + 1) : ℝ) * m ^ (j.val + 1) := by
    intro j
    congr 1
    unfold pcoef
    have hj1 : j.val + 1 ≠ 0 := by omega
    have hj2 : j.val + 1 ≤ 12 := by omega
    rw [ite_eq_right hj1, dite_eq_left hj2]
    have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin 12) = j := by ext; simp
    rw [hfin]
    push_cast
    rfl
  unfold Phat
  simp_rw [hp]
  rw [Fin.sum_univ_eq_sum_range (fun k => (pcoef c (k + 1) : ℝ) * m ^ (k + 1)) 12,
    Finset.sum_range_succ' _ 12]
  have hp0 : pcoef c 0 = 1 := rfl
  rw [hp0]
  push_cast
  ring

/-- `10⁹ S¹² P̂(m)`. -/
theorem evalQ_Ppoly {ci : CI} {c : Cell} (hc : MatchCI ci c) (S : ℤ) (m x : ℝ) :
    evalQ (Ppoly ci S) ((S : ℝ) * m) ((S : ℝ) * x) = 10 ^ 9 * (S : ℝ) ^ 12 * Phat c m := by
  unfold Ppoly
  rw [Phat_eq_sum, evalQ_sumN, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_range] at hj
  rw [evalQ_qsmul, evalQ_mono2, pcoef_eq hc]
  have hexp : (S : ℝ) ^ (12 - j) * (S : ℝ) ^ j = (S : ℝ) ^ 12 := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  rw [mul_pow]
  linear_combination ((pcoefI ci j : ℝ) * m ^ j) * hexp

/-- `6540 · 10⁹ S¹³ J₁(m, x)`. -/
theorem evalQ_J1P {ci : CI} {c : Cell} (hc : MatchCI ci c) (m x : ℝ) :
    evalQ (J1P ci) (16 * m) (16 * x) = 6540 * 10 ^ 9 * 16 ^ 13 * J1 c m x := by
  have h := evalQ_Cpoly hc 16 m x
  push_cast at h
  unfold J1P Jpoly J1 LG
  rw [evalQ_qadd, evalQ_qsmul, evalQ_const, h, hc.r1]
  push_cast
  ring

/-- `6540² · 10³¹ S²⁶ V(r)` for `r = R/10⁴`. -/
theorem evalQ_Vpoly {ci : CI} {c : Cell} (hc : MatchCI ci c) (R : ℤ) (m x : ℝ) :
    evalQ (Vpoly ci 16 R (Bpoly ci 16) (Cpoly ci 16) (Apoly ci 16)) (16 * m) (16 * x) =
      6540 ^ 2 * 10 ^ 31 * 16 ^ 26 * Vend c ((R : ℝ) / 10000) m x := by
  have hB := evalQ_Bpoly hc 16 m x
  have hC := evalQ_Cpoly hc 16 m x
  have hA := evalQ_Apoly hc 16 m x
  push_cast at hB hC hA
  unfold Vpoly Jpoly Vend closureRHS closureLHS LG
  simp only [evalQ_qadd, evalQ_qsmul, evalQ_qmul, evalQ_const, evalQ_X, evalQ_X2, hB, hC, hA]
  rw [hc.al, hc.la, hc.mu]
  push_cast
  ring

/-! ## Covering `Ω` by the five trapezoids ((M) l. 2970-2976) -/

/-- The five trapezoids `(a, h, c₀, e)` of `Ω`, scaled by 16: knots `(-16, 0), (-14, 2), (-6, 6),
(6, 6), (14, 2),
(16, 0)`; the trapezoid between knots `(a, c₀)` and `(a + h, c₀ + e)` is `m' = a + h u`, `x' = v (c₀
+ e u)`. -/
def trapsΩ : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-16, 2, 0, 2), (-14, 8, 2, 4), (-6, 12, 6, 0), (6, 8, 6, -4), (14, 2, 2, -2)]

lemma cover_aux {m x a h c0 e : ℝ} (hh : 0 < h) (hma : a ≤ 16 * m) (hmb : 16 * m ≤ a + h)
    (hx0 : 0 ≤ x) (hxg : 16 * x ≤ c0 + e * ((16 * m - a) / h)) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ 16 * m = a + h * u ∧ 16 * x = v * (c0 + e * u) := by
  have hu0 : 0 ≤ (16 * m - a) / h := div_nonneg (by linarith) hh.le
  have hu1 : (16 * m - a) / h ≤ 1 := by rw [div_le_one hh]; linarith
  have hm : 16 * m = a + h * ((16 * m - a) / h) := by field_simp; ring
  rcases eq_or_lt_of_le (show 0 ≤ c0 + e * ((16 * m - a) / h) by linarith) with hg0 | hgpos
  · refine ⟨(16 * m - a) / h, 0, hu0, hu1, le_rfl, zero_le_one, hm, ?_⟩
    have hx : x = 0 := by linarith
    rw [hx]
    ring
  · refine ⟨(16 * m - a) / h, 16 * x / (c0 + e * ((16 * m - a) / h)), hu0, hu1,
      div_nonneg (by linarith) hgpos.le, (div_le_one hgpos).mpr hxg, hm, ?_⟩
    rw [div_mul_cancel₀ _ hgpos.ne']

lemma omega_cover {m x : ℝ} (hΩ : InOmega m x) :
    ∃ T ∈ trapsΩ, ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      16 * m = (T.1 : ℝ) + (T.2.1 : ℝ) * u ∧ 16 * x = v * ((T.2.2.1 : ℝ) + (T.2.2.2 : ℝ) * u) := by
  obtain ⟨hm0, hm1, hx0, hxb⟩ := hΩ
  have hb1 : bcap m ≤ 3 / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hb2 : bcap m ≤ 9 / 16 - |m| / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hb3 : bcap m ≤ 1 - |m| := min_le_right _ _
  rcases le_total m (-14 / 16) with h1 | h1
  · have habs : |m| = -m := abs_of_nonpos (by linarith)
    obtain ⟨u, v, h⟩ := cover_aux (m := m) (x := x) (a := -16) (h := 2) (c0 := 0) (e := 2) (by
      norm_num) (by linarith)
      (by linarith) hx0 (by rw [habs] at hb3; linarith)
    exact ⟨(-16, 2, 0, 2), by simp [trapsΩ], u, v, by push_cast; exact h⟩
  rcases le_total m (-6 / 16) with h2 | h2
  · have habs : |m| = -m := abs_of_nonpos (by linarith)
    obtain ⟨u, v, h⟩ := cover_aux (m := m) (x := x) (a := -14) (h := 8) (c0 := 2) (e := 4) (by
      norm_num) (by linarith)
      (by linarith) hx0 (by rw [habs] at hb2; linarith)
    exact ⟨(-14, 8, 2, 4), by simp [trapsΩ], u, v, by push_cast; exact h⟩
  rcases le_total m (6 / 16) with h3 | h3
  · obtain ⟨u, v, h⟩ := cover_aux (m := m) (x := x) (a := -6) (h := 12) (c0 := 6) (e := 0) (by
    norm_num) (by linarith)
      (by linarith) hx0 (by linarith)
    exact ⟨(-6, 12, 6, 0), by simp [trapsΩ], u, v, by push_cast; exact h⟩
  rcases le_total m (14 / 16) with h4 | h4
  · have habs : |m| = m := abs_of_nonneg (by linarith)
    obtain ⟨u, v, h⟩ := cover_aux (m := m) (x := x) (a := 6) (h := 8) (c0 := 6) (e := -4) (by
      norm_num) (by linarith)
      (by linarith) hx0 (by rw [habs] at hb2; linarith)
    exact ⟨(6, 8, 6, -4), by simp [trapsΩ], u, v, by push_cast; exact h⟩
  · have habs : |m| = m := abs_of_nonneg (by linarith)
    obtain ⟨u, v, h⟩ := cover_aux (m := m) (x := x) (a := 14) (h := 2) (c0 := 2) (e := -2) (by
      norm_num) (by linarith)
      (by linarith) hx0 (by rw [habs] at hb3; linarith)
    exact ⟨(14, 2, 2, -2), by simp [trapsΩ], u, v, by push_cast; exact h⟩

/-! ## From certificates to `ProfilePos` and `ClosureEndpoints` -/

/-- The certificate for one polynomial on the five trapezoids of `Ω`, with split trees `t₀, …, t₄`.
-/
lemma certs_of_checkTraps {N K : ℕ} {P : List (List ℤ)} {t0 t1 t2 t3 t4 : STree}
    (h : checkTraps N K P [(-16, 2, 0, 2, t0), (-14, 8, 2, 4, t1), (-6, 12, 6, 0, t2), (6, 8, 6,
      -4, t3),
      (14, 2, 2, -2, t4)] = true) :
    ∀ T ∈ trapsΩ, ∃ t, checkPT N K P T.1 T.2.1 T.2.2.1 T.2.2.2 t = true := by
  intro T hT
  simp only [checkTraps_cons, Bool.and_eq_true] at h
  simp only [trapsΩ, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl
  · exact ⟨t0, h.1⟩
  · exact ⟨t1, h.2.1⟩
  · exact ⟨t2, h.2.2.1⟩
  · exact ⟨t3, h.2.2.2.1⟩
  · exact ⟨t4, h.2.2.2.2.1⟩

/-- The certificate for one polynomial given trapezoid by trapezoid. -/
lemma certs_of_five {N K : ℕ} {P : List (List ℤ)} {t0 t1 t2 t3 t4 : STree}
    (h0 : checkPT N K P (-16) 2 0 2 t0 = true) (h1 : checkPT N K P (-14) 8 2 4 t1 = true)
    (h2 : checkPT N K P (-6) 12 6 0 t2 = true) (h3 : checkPT N K P 6 8 6 (-4) t3 = true)
    (h4 : checkPT N K P 14 2 2 (-2) t4 = true) :
    ∀ T ∈ trapsΩ, ∃ t, checkPT N K P T.1 T.2.1 T.2.2.1 T.2.2.2 t = true := by
  intro T hT
  simp only [trapsΩ, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl
  · exact ⟨t0, h0⟩
  · exact ⟨t1, h1⟩
  · exact ⟨t2, h2⟩
  · exact ⟨t3, h3⟩
  · exact ⟨t4, h4⟩

/-- Positivity of a certified polynomial at the points of `Ω`. -/
lemma pos_of_certs {N K : ℕ} {P : List (List ℤ)}
    (hP : ∀ T ∈ trapsΩ, ∃ t, checkPT N K P T.1 T.2.1 T.2.2.1 T.2.2.2 t = true) {m x : ℝ}
    (hΩ : InOmega m x) : 0 < evalQ P (16 * m) (16 * x) := by
  obtain ⟨T, hT, u, v, hu0, hu1, hv0, hv1, hm, hx⟩ := omega_cover hΩ
  obtain ⟨t, ht⟩ := hP T hT
  rw [hm, hx]
  exact checkPT_sound ht hu0 hu1 hv0 hv1

/-- **Closure endpoints from the certificates** ((M) Lemma 9.9 hypotheses, Remark 9.10). -/
theorem closureEndpoints_of_certs {ci : CI} {c : Cell} (hc : MatchCI ci c)
    (hJ : ∀ T ∈ trapsΩ, ∃ t, checkPT 13 12 (J1P ci) T.1 T.2.1 T.2.2.1 T.2.2.2 t = true)
    (hV0 : ∀ T ∈ trapsΩ, ∃ t, checkPT 26 26 (V0P ci) T.1 T.2.1 T.2.2.1 T.2.2.2 t = true)
    (hV1 : ∀ T ∈ trapsΩ, ∃ t, checkPT 26 26 (V1P ci) T.1 T.2.1 T.2.2.1 T.2.2.2 t = true) :
    ClosureEndpoints c := by
  intro m x hΩ
  refine ⟨?_, ?_, ?_⟩
  · have h := pos_of_certs hJ hΩ
    rw [evalQ_J1P hc] at h
    have hk : (0 : ℝ) < 6540 * 10 ^ 9 * 16 ^ 13 := by norm_num
    exact pos_of_mul_pos_right h hk.le
  · have h := pos_of_certs hV0 hΩ
    unfold V0P at h
    rw [evalQ_Vpoly hc, ← hc.r0] at h
    have hk : (0 : ℝ) < 6540 ^ 2 * 10 ^ 31 * 16 ^ 26 := by norm_num
    exact pos_of_mul_pos_right h hk.le
  · have h := pos_of_certs hV1 hΩ
    unfold V1P at h
    rw [evalQ_Vpoly hc, ← hc.r1] at h
    have hk : (0 : ℝ) < 6540 ^ 2 * 10 ^ 31 * 16 ^ 26 := by norm_num
    exact pos_of_mul_pos_right h hk.le

/-- **Profile positivity from the certificate** ((M) Remark 9.10): `P̂ > 0` on `[-1, 0]` and `[0,
1]`. -/
theorem profilePos_of_certs {ci : CI} {c : Cell} (hc : MatchCI ci c) {t0 t1 : STree}
    (h : checkTraps 12 0 (PP ci) [(-16, 16, 0, 0, t0), (0, 16, 0, 0, t1)] = true) : ProfilePos c :=
      by
  intro m hm0 hm1
  simp only [checkTraps_cons, Bool.and_eq_true] at h
  have key : 0 < evalQ (PP ci) (16 * m) (16 * 0) := by
    rcases le_total m 0 with hm | hm
    · have h1 := checkPT_sound h.1 (u := m + 1) (v := 0) (by linarith) (by linarith)
        le_rfl zero_le_one
      convert h1 using 2 <;> push_cast <;> ring
    · have h1 := checkPT_sound h.2.1 (u := m) (v := 0) hm hm1 le_rfl zero_le_one
      convert h1 using 2 <;> push_cast <;> ring
  unfold PP at key
  have h2 := evalQ_Ppoly hc 16 m 0
  push_cast at h2
  rw [h2] at key
  have hk : (0 : ℝ) < 10 ^ 9 * 16 ^ 12 := by norm_num
  exact pos_of_mul_pos_right key hk.le

end QStab.Sec9.CB2
