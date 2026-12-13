/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage1.FourierFacts
public import LeanPool.YuHalfStability.QStab.Stage1.LowInfluence
public import LeanPool.YuHalfStability.QStab.Analysis.DFun
public import LeanPool.YuHalfStability.QStab.Cert.BulkCert

/-!
# The bulk regime ((M) Proposition 7.6 with (C) Proposition `small`; blueprint A5)

For balanced monotone Boolean `f` with `a = max_i f̂({i}) ≤ 9/10` and `0 < ρ ≤ 1/4`:
`(a, W) ∈ 𝒟` (Lemmas 7.3(i),(ii), 7.5), `φ(ρ) - E φ(T_ρ f) ≥ ρ² G(a, W)` (series bounds, Lemmas
7.3(iv), 7.4),
and `G > 0` on `𝒟` (the certificate, `QStab/Cert/BulkCert.lean`). Hence `E D(T_ρ f) > D(ρ)`.
-/

@[expose] public section

namespace QStab

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Helpers -/

omit [Fintype ι] [DecidableEq ι] in
/-- Boolean functions are bounded. -/
private lemma isBounded_of_isBoolean {f : (ι → Bool) → ℝ} (hB : IsBoolean f) : IsBounded f :=
  fun x => by rcases hB x with h | h <;> simp [h]

/-- `f̂({i})² ≤ W₁(f)`. -/
private lemma sq_fc_le_W1 (f : (ι → Bool) → ℝ) (i : ι) : fc f {i} ^ 2 ≤ W1 f :=
  Finset.single_le_sum (f := fun j => fc f {j} ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- `P_k ≥ 0` when `E_k ≥ 0` and `ρ ≥ 0`. -/
private lemma Pk_nonneg {k : ℕ} (hk : 1 ≤ k) {Ek ρ W : ℝ} (hE : 0 ≤ Ek) (hρ : 0 ≤ ρ) :
    0 ≤ Pk k Ek ρ W := by
  have h2k : (0 : ℝ) ≤ 2 * k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hl : 0 ≤ Ek ^ ((1 : ℝ) / (2 * k)) := Real.rpow_nonneg hE _
  unfold Pk
  refine add_nonneg (add_nonneg hE (by positivity)) (Finset.sum_nonneg fun j _ => ?_)
  positivity

/-- `P_k` is nondecreasing in `ρ ≥ 0` (when `E_k ≥ 0`): every term is a nonnegative multiple of a
power of
`ρ` or of `(2k-1)ρ√(1-W) ≥ 0`. -/
private lemma Pk_mono {k : ℕ} (hk : 1 ≤ k) {Ek ρ ρ' W : ℝ} (hE : 0 ≤ Ek) (hρ : 0 ≤ ρ)
    (hρρ' : ρ ≤ ρ') : Pk k Ek ρ W ≤ Pk k Ek ρ' W := by
  have h2k : (0 : ℝ) ≤ 2 * k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hl : 0 ≤ Ek ^ ((1 : ℝ) / (2 * k)) := Real.rpow_nonneg hE _
  unfold Pk
  gcongr

/-! ## The bulk domain, the lower bound, and Proposition 7.6 -/

/-- `(a, W) ∈ 𝒟` for balanced monotone Boolean `f` with `a = max_i f̂({i}) ≤ 9/10`. -/
theorem bulk_domain {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) (hmono : Monotone f)
    {i0 : ι} (hmax : ∀ j, fc f {j} ≤ fc f {i0}) (ha : fc f {i0} ≤ 9 / 10) :
    (fc f {i0}, W1 f) ∈ Dbulk := by
  -- Lemma 7.3(i) gives the two caps, Lemma 7.3(ii) with `a = a_{i0}` the FKN-type constraint, and
  -- Lemma 7.5
  -- with `F = f`, `β = a²/W` (`a_j² ≤ a² = βW`; `β ≤ 1/3` iff `3a² ≤ W`) the low-influence cap.
  have ha0 : ∀ j, 0 ≤ fc f {j} := fc_singleton_nonneg_of_monotone hmono
  have hfi := fourierFacts_i (i0 := i0) hB hmono
  have habs : ∀ j, |fc f {j}| ≤ fc f {i0} := fun j => by
    rw [abs_of_nonneg (ha0 j)]
    exact hmax j
  refine ⟨ha0 i0, ha, sq_fc_le_W1 f i0, W1_le_one hB, hfi.1, hfi.2, fourierFacts_ii hB hbal habs,
    fun hW h3 => ?_⟩
  refine lowInfluence_cap (isBounded_of_isBoolean hB) hW (fun j => ?_) ?_
  · rw [div_mul_cancel₀ _ hW.ne']
    exact pow_le_pow_left₀ (ha0 j) (hmax j) 2
  · rw [div_le_iff₀ hW]
    linarith

/-- `φ(ρ) - E φ(T_ρ f) ≥ ρ² G(a, W)` for `0 < ρ ≤ 1/4`. -/
theorem bulk_lower {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) (hmono : Monotone f)
    {i0 : ι} (hmax : ∀ j, fc f {j} ≤ fc f {i0}) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    ρ ^ 2 * Gbulk (fc f {i0}) (W1 f) ≤ phi ρ - E (fun x => phi (T ρ f x)) := by
  /- Plan ((M) proof of Proposition 7.6). With `u = T_ρ f` (`|u| ≤ 1`), Lemma 7.1 gives
  `φ(ρ) - Eφ(u) ≥ Σ_{k ≤ 3} c_k (ρ^{2k} - E u^{2k}) - τ₃ E u⁶`. Then
  `c₁(ρ² - Eu²) ≥ c₁ρ²(1-ρ²)(1-W) ≥ c₁ρ²(1-ρ_*²)(1-W)` (Lemma 7.3(iv)), and for `k = 2, 3`
  `c_k(ρ^{2k} - Eu^{2k}) ≥ c_k ρ^{2k} min{0, 1 - P_k(ρ)} ≥ ρ² c_k ρ_*^{2k-2} min{0, 1 - P_k(ρ_*)}`
  (Lemma 7.4 and monotonicity of `P_k` in `ρ`, `E_k ≥ 0` on `a² ≤ W`), and
  `τ₃ Eu⁶ ≤ τ₃ ρ⁶ P₃(ρ) ≤ tauU ρ² ρ_*⁴ P₃(ρ_*)`. -/
  have hρabs : |ρ| ≤ 1 := by
    rw [abs_of_pos hρ0]
    linarith
  have hu : ∀ x, |T ρ f x| ≤ 1 := abs_T_le_one hρabs (isBounded_of_isBoolean hB)
  have ha0 : ∀ j, 0 ≤ fc f {j} := fc_singleton_nonneg_of_monotone hmono
  have habs : ∀ j, |fc f {j}| ≤ fc f {i0} := fun j => by
    rw [abs_of_nonneg (ha0 j)]
    exact hmax j
  have hatt : ∃ i, |fc f {i}| = fc f {i0} := ⟨i0, abs_of_nonneg (ha0 i0)⟩
  -- the moment bounds (Lemmas 7.3(iv), 7.4)
  have hm2 := fourierFacts_iv hB hbal hρabs
  have hm4 := moments_u_four hB hbal habs hatt hρ0.le (by nlinarith)
  have hm6 := moments_u_six hB hbal habs hatt hρ0.le (by nlinarith)
  -- the series bounds (Lemma 7.1)
  have hφρ := phi_ge_partial hρabs
  have hφu : E (fun x => phi (T ρ f x)) ≤
      (c1 : ℝ) * E (fun x => T ρ f x ^ 2) + (c2 : ℝ) * E (fun x => T ρ f x ^ 4) +
        (c3 : ℝ) * E (fun x => T ρ f x ^ 6) + tau3 * E (fun x => T ρ f x ^ 6) := by
    have h := E_mono (fun x => phi_le_partial_add_tail (hu x))
    rw [E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul] at h
    exact h
  obtain ⟨htau0, htauU⟩ := tau3_nonneg_le_tauU
  have hc1 : (c1 : ℝ) = 1 / 8 := by norm_num [c1]
  have hc2 : (c2 : ℝ) = 5 / 128 := by norm_num [c2]
  have hc3 : (c3 : ℝ) = 21 / 1024 := by norm_num [c3]
  have htauU' : (tauU : ℝ) = 1 - 7071067 / 10 ^ 7 - 1 / 8 - 5 / 128 - 21 / 1024 := by
    norm_num [tauU, c1, c2, c3]
  rw [hc1, hc2, hc3] at hφρ hφu
  unfold Gbulk
  rw [hc1, hc2, hc3]
  set a := fc f {i0} with hadef
  set W := W1 f with hWdef
  have hW1 : W ≤ 1 := W1_le_one hB
  have haW : a ^ 2 ≤ W := sq_fc_le_W1 f i0
  -- `E₂, E₃ ≥ 0` on `a² ≤ W` ((C) item 3)
  have hE2 : 0 ≤ E2 a W := by
    unfold E2
    nlinarith [mul_nonneg (sub_nonneg.2 haW) (add_nonneg (sq_nonneg a) (sq_nonneg a)),
      sq_nonneg (a ^ 2)]
  have hE3 : 0 ≤ E3 a W := by
    unfold E3
    have hd : 0 ≤ W - a ^ 2 := by linarith
    have e : 15 * W ^ 3 - 30 * W * a ^ 4 + 16 * a ^ 6 =
        a ^ 6 + 15 * a ^ 4 * (W - a ^ 2) + 45 * a ^ 2 * (W - a ^ 2) ^ 2 + 15 * (W - a ^ 2) ^ 3 := by
      ring
    rw [e]
    positivity
  have hP2 := Pk_mono (k := 2) (W := W) (by norm_num) hE2 hρ0.le hρ1
  have hP3 := Pk_mono (k := 3) (W := W) (by norm_num) hE3 hρ0.le hρ1
  have hP3nn : 0 ≤ Pk 3 (E3 a W) (1 / 4) W := Pk_nonneg (by norm_num) hE3 (by norm_num)
  set P2r := Pk 2 (E2 a W) ρ W with hP2r
  set P2q := Pk 2 (E2 a W) (1 / 4) W with hP2q
  set P3r := Pk 3 (E3 a W) ρ W with hP3r
  set P3q := Pk 3 (E3 a W) (1 / 4) W with hP3q
  set m2 := min 0 (1 - P2q) with hm2def
  set m3 := min 0 (1 - P3q) with hm3def
  have hm2a : m2 ≤ 0 := min_le_left _ _
  have hm2b : m2 ≤ 1 - P2q := min_le_right _ _
  have hm3a : m3 ≤ 0 := min_le_left _ _
  have hm3b : m3 ≤ 1 - P3q := min_le_right _ _
  have hρ2 : ρ ^ 2 ≤ 1 / 16 := by nlinarith
  have hρ4 : ρ ^ 4 ≤ ρ ^ 2 / 16 := by nlinarith
  have hρ6 : ρ ^ 6 ≤ ρ ^ 2 / 256 := by nlinarith
  -- `k = 1`
  have k1 : 0 ≤ ρ ^ 2 * (1 - W) * (1 / 16 - ρ ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  -- `k = 2`
  have k2a : ρ ^ 4 * P2r ≤ ρ ^ 4 * P2q := mul_le_mul_of_nonneg_left hP2 (by positivity)
  have k2b : ρ ^ 4 * m2 ≤ ρ ^ 4 * (1 - P2q) := mul_le_mul_of_nonneg_left hm2b (by positivity)
  have k2c : ρ ^ 2 / 16 * m2 ≤ ρ ^ 4 * m2 := mul_le_mul_of_nonpos_right hρ4 hm2a
  -- `k = 3`
  have k3a : ρ ^ 6 * P3r ≤ ρ ^ 6 * P3q := mul_le_mul_of_nonneg_left hP3 (by positivity)
  have k3b : ρ ^ 6 * m3 ≤ ρ ^ 6 * (1 - P3q) := mul_le_mul_of_nonneg_left hm3b (by positivity)
  have k3c : ρ ^ 2 / 256 * m3 ≤ ρ ^ 6 * m3 := mul_le_mul_of_nonpos_right hρ6 hm3a
  -- the tail
  have t1 : tau3 * E (fun x => T ρ f x ^ 6) ≤ tau3 * (ρ ^ 6 * P3r) :=
    mul_le_mul_of_nonneg_left hm6 htau0
  have t2 : tau3 * (ρ ^ 6 * P3r) ≤ tau3 * (ρ ^ 6 * P3q) := mul_le_mul_of_nonneg_left k3a htau0
  have t3 : tau3 * (ρ ^ 6 * P3q) ≤ (tauU : ℝ) * (ρ ^ 6 * P3q) :=
    mul_le_mul_of_nonneg_right htauU (by positivity)
  have t4 : (tauU : ℝ) * (ρ ^ 6 * P3q) ≤ (tauU : ℝ) * (ρ ^ 2 / 256 * P3q) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ6 hP3nn) (by rw [htauU']; norm_num)
  rw [htauU'] at t3 t4 ⊢
  linarith

/-- (M) Proposition 7.6: `E D(T_ρ f) > D(ρ)` in the bulk regime (uses `Gbulk_pos` from
`QStab/Cert/BulkCert.lean`). -/
theorem bulk_main {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) (hmono : Monotone f)
    {i0 : ι} (hmax : ∀ j, fc f {j} ≤ fc f {i0}) (ha : fc f {i0} ≤ 9 / 10) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 4) :
    Spec.D ρ < E (fun x => Spec.D (T ρ f x)) := by
  -- `φ = 1 - D/√2`, so `E D(u) - D(ρ) = √2 (φ(ρ) - E φ(u)) ≥ √2 ρ² G(a, W) > 0`.
  have hG : 0 < Gbulk (fc f {i0}) (W1 f) := Gbulk_pos (bulk_domain hB hbal hmono hmax ha)
  have hlow := bulk_lower hB hbal hmono hmax hρ0 hρ1
  have hpos : 0 < ρ ^ 2 * Gbulk (fc f {i0}) (W1 f) := mul_pos (by positivity) hG
  have hEphi : E (fun x => phi (T ρ f x)) = 1 - E (fun x => Spec.D (T ρ f x)) / Real.sqrt 2 := by
    have hfun : (fun x => phi (T ρ f x)) =
        fun x => 1 + (-(1 / Real.sqrt 2)) * Spec.D (T ρ f x) := by
      funext x
      simp only [phi]
      ring
    rw [hfun, E_add, E_const, E_smul]
    ring
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [hEphi, phi] at hlow
  have h : Spec.D ρ / Real.sqrt 2 < E (fun x => Spec.D (T ρ f x)) / Real.sqrt 2 := by linarith
  exact (div_lt_div_iff_of_pos_right hs2).1 h

end QStab
