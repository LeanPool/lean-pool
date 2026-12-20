/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedNumbers

/-!
# Soundness of the finite scalar comparisons

The variables are those of `ShiftedCheck`. Here `H3` is three times the
corrected shadow, `D` the degree dispersion, `Δ` the total degree deficit,
and `Z` the error graph contribution. The conclusion excludes a positive
even excess of the corrected shadow over the dispersion.
-/

@[expose] public section

namespace FonDerFlaassV2.ShiftedFinite

private theorem lookup_count {lo : ℤ} {test : ℤ → Bool} {m i : ℕ}
    (h : allCount lo test m = true) (hi : i < m) : test (lo + i) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [allCount, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem lookup {lo hi x : ℤ} {test : ℤ → Bool}
    (h : allFrom lo hi test = true) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    test x = true := by
  have hp := lookup_count (i := (x - lo).toNat) h (by omega)
  rwa [show lo + ((x - lo).toNat : ℤ) = x by omega] at hp

theorem delOK_sound (j : ℕ) (r e x u w : ℤ) (hd : deletion j r e x u)
    (h : delOK j r e x w = true) : u < w := by
  induction j generalizing r e x u w with
  | zero =>
    rw [delOK] at h
    rw [deletion] at hd
    exact lt_of_le_of_lt hd (of_decide_eq_true h)
  | succ j ih =>
    rw [delOK] at h
    rw [deletion] at hd
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h₁, h₂⟩
    · exact lt_of_le_of_lt hd.1 (of_decide_eq_true h)
    obtain ⟨hr, he⟩ := of_decide_eq_true h₁
    obtain ⟨q, v, hq, hq', h₃, h₄, h₅⟩ := hd.2 hr he
    have hl := lookup h₂ hq hq'
    rw [Bool.or_eq_true] at hl
    rcases hl with hl | hl
    · exact lt_of_le_of_lt h₃ (of_decide_eq_true hl)
    have hv := ih _ _ _ _ _ h₅ hl
    omega

private theorem min_quadratic (c b l w : ℤ) (hc : 0 ≤ c) (hb : c ≤ b) (hl : 0 ≤ l) :
    min 0 (b * (w - l * b)) ≤ c * (w - l * c) := by
  by_cases h : 0 ≤ w - l * c
  · exact (min_le_left _ _).trans (mul_nonneg hc h)
  apply le_trans (min_le_right _ _)
  have h₁ := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ -(w - l * c) by omega)
  have h₂ := mul_nonneg (mul_nonneg (hc.trans hb) hl) (sub_nonneg.mpr hb)
  nlinarith only [h₁, h₂]

private theorem uniform_lower (s r c δ k k0 b D : ℤ) (hc : 0 ≤ c) (hb : c ≤ b)
    (hk : k0 ≤ k)
    (ht : ∀ l : ℤ, 0 ≤ l → l * (2 * δ + c * (2 * s + 1 - c) - (3 * r - s + 3 * c) * (l + 1)) ≤ D) :
    uniformLower s r δ k0 b ≤ D + 2 * c * k := by
  let l := max 0 (δ / (3 * r - s))
  have hl : 0 ≤ l := le_max_left _ _
  have hq := min_quadratic c b l (2 * k0 + l * (2 * s - 2 - 3 * l)) hc hb hl
  have h₁ := ht l hl
  have h₂ := mul_nonneg hc (sub_nonneg.mpr hk)
  change l * (2 * δ - (3 * r - s) * (l + 1)) + min 0 (b * (2 * k0 + l * (2 * s - 2 - 3
    * l - b))) ≤ _
  rw [show 2 * k0 + l * (2 * s - 2 - 3 * l - b) = 2 * k0 + l * (2 * s - 2 - 3 * l) - l * b by ring]
  nlinarith only [hq, h₁, h₂]

private theorem tangent_le (n δ2 Δ D : ℤ) (hδ : δ2 ≤ 2 * Δ)
    (h : ∀ l : ℤ, 0 ≤ l → l * (2 * Δ - n * (l + 1)) ≤ D) :
    tangent n δ2 ≤ D := by
  let l := max 0 (δ2 / (2 * n))
  have hl : 0 ≤ l := le_max_left _ _
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hδ (n * (l + 1))) hl).trans (h l hl)

private theorem lookup_E (s r α β e k D c : ℤ)
    (hr : 2 ≤ r) (hs : s = 1 ∨ s = 2) (hα : 1 ≤ α) (hab : α + β = r + s)
    (hle : α ≤ β) (he : e < α * β) (hk : 0 ≤ k) (hke : 2 * k ≤ e)
    (hcap : D + 2 * c * k + 2 ≤ (r - s) * α * β + s * (s - 1) - (r - s) * e)
    (hdisp : base r - 2 * (r - 1) * e - (3 * r - s - 2) * k ≤ D + 2 * c * k)
    (h : checkR s r = true) : checkE s r α β e = true := by
  have h₁ := lookup h hα (by omega)
  dsimp only at h₁
  rw [show r + s - α = β by omega] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hke (show 0 ≤ 3 * r - s - 2 by omega)
  refine lookup h₁ (max_le (by omega) ?_) (by omega)
  apply (Int.ediv_le_iff_le_mul (show 0 < 5 * r + s - 6 by omega)).2
  nlinarith only [h₂, hcap, hdisp]

private theorem lookup_C (s r α β c e k k0 cap z d0 δ cap2 X Y D : ℤ)
    (hc : 0 ≤ c) (hk : k0 ≤ k) (hke : 2 * k ≤ e)
    (hU : D + 2 * c * k + 2 ≤ cap2)
    (hT : tangent (3 * r - s + 3 * c) (2 * δ + c * (2 * s + 1 - c)) ≤ D)
    (h : checkC s r α β c e k0 cap z d0 δ cap2 X Y = true) :
    checkK s r α β c (r - s + c) e k X Y cap z d0 (2 * δ + c * (2 * s + 1 - c)) (3 * r - s + 3
      * c) = true := by
  have h₁ := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2 * c by omega)
  dsimp only [checkC] at h
  rw [ite_eq_right (by omega)] at h
  have hhi : k ≤ if c = 0 then e / 2 else min (e / 2) ((cap2 - 2 - tangent (3 * r - s + 3 * c)
      (2 * δ + c * (2 * s + 1 - c))) / (2 * c)) := by
    split
    · omega
    · refine le_min (by omega) ?_
      apply (Int.le_ediv_iff_mul_le (show 0 < 2 * c by omega)).2
      nlinarith only [hU, hT]
  have out := lookup h hk hhi
  exact out

private theorem lookup_K (s r α β c t e k m X Y cap z d0 δ2 n D a b : ℤ)
    (ht : 0 < t) (hm : 0 ≤ m) (hab : a + b + m = e) (hk : k = min a b)
    (hU : D + 2 * c * k + 2 ≤ cap - 2 * t * m)
    (hB : d0 - (3 * r - s - 2) * k ≤ D + 2 * c * k)
    (hT : tangent n δ2 ≤ D) (hT' : tangent n (δ2 + 4 * m) ≤ D)
    (h : checkK s r α β c t e k X Y cap z d0 δ2 n = true) :
    endPoint s r α β c t e m X Y a b cap z d0
      (max (d0 - (3 * r - s - 2) * k) (2 * c * k + tangent n (δ2 + 4 * m))) = true := by
  dsimp only [checkK] at h
  have h₁ := lookup h hm (by
    refine le_min (by omega) ?_
    apply (Int.le_ediv_iff_mul_le (show 0 < 2 * t by omega)).2
    rw [mul_comm m]
    omega)
  rw [Bool.or_eq_true, Bool.and_eq_true] at h₁
  rcases h₁ with h₁ | ⟨h₁, h₂⟩
  · have := of_decide_eq_true h₁
    omega
  rcases le_total a b with hab' | hab'
  · rw [show k = a by omega] at h₁ ⊢
    rwa [show e - a - m = b by omega] at h₁
  · rw [show k = b by omega] at h₂ ⊢
    rwa [show e - b - m = a by omega] at h₂

private theorem lookup_positive (s r α β c e k m X Y cap z d0 D Δ a b : ℤ)
    (hr : 2 ≤ r) (hs : s = 1 ∨ s = 2) (hc : 0 ≤ c) (hc' : s = 2 → α = 1 → 1 ≤ c)
    (ht : 0 < r - s + c) (hm : 0 ≤ m) (hab : a + b + m = e) (hk : k = min a b) (hk' : 0 < k)
    (hG : cap = (r - s) * α * β + s * (s - 1) - (r - s) * e) (hz : z = (r - s) * α * β + s *
      (s - 1) - 2 * r * e)
    (hd : d0 = base r - 2 * (r - 1) * e)
    (hX : X = β + (α * β - e) / (r + s - 1)) (hY : Y = α + (α * β - e) / (r + s - 1))
    (hD : 0 ≤ D) (hU : D + 2 * c * k + 2 ≤ cap - 2 * (r - s + c) * m)
    (hV : D + 2 * c * k + 2 ≤ z - 2 * (r - s + c) * m + phi X e)
    (hB : d0 - (3 * r - s - 2) * k ≤ D + 2 * c * k)
    (hΔ : 2 * (r * (3 * r - s) - (r - s + α) * (r - s + β) - e) + c * (2 * s + 1 - c) + 4 * m
      ≤ 2 * Δ)
    (hJ : ∀ l : ℤ, 0 ≤ l → l * (2 * Δ - (3 * r - s + 3 * c) * (l + 1)) ≤ D)
    (h : checkE s r α β e = true) :
    ∃ L : ℤ, L ≤ D + 2 * c * k ∧ endPoint s r α β c (r - s + c) e m X Y a b cap z d0 L = true := by
  let K := 3 * r - s - 2
  let k0 := max 1 ((d0 - cap + 2 + K - 1) / K)
  let δ := r * (3 * r - s) - (r - s + α) * (r - s + β) - e
  let δ2 := 2 * δ + c * (2 * s + 1 - c)
  let cap2 := min cap (z + phi X e)
  let cmax := (cap2 - 2) / (2 * k0)
  have htm := mul_nonneg (show 0 ≤ 2 * (r - s + c) by omega) hm
  have hcap : D + 2 * c * k + 2 ≤ cap2 := le_min (by omega) (by omega)
  have hk0 : k0 ≤ k := by
    refine max_le (by omega) ?_
    apply (Int.ediv_le_iff_le_mul (show 0 < K by unfold K; omega)).2
    unfold K
    nlinarith only [hB, hU, htm]
  have he : 2 * k ≤ e := by omega
  have hkm : 1 ≤ k0 := le_max_left _ _
  have hb : c ≤ cmax := by
    apply (Int.le_ediv_iff_mul_le (show 0 < 2 * k0 by omega)).2
    have h₁ := mul_nonneg hc (sub_nonneg.mpr hk0)
    nlinarith only [h₁, hcap, hD]
  have hΔ0 : δ2 ≤ 2 * Δ := by unfold δ2 δ; omega
  have hΔ1 : δ2 + 4 * m ≤ 2 * Δ := hΔ
  have hun := uniform_lower s r c δ k k0 cmax D hc hb hk0 (by
    intro l hl
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hΔ0 _) hl).trans (hJ l hl))
  have hbound : ¬cap2 < uniformLower s r δ k0 cmax + 2 := by omega
  have hmin : (if s = 2 ∧ α = 1 then (1 : ℤ) else 0) ≤ c := by
    split
    · exact hc' (by omega) (by omega)
    · exact hc
  dsimp only [checkE] at h
  rw [Bool.and_eq_true, ← hG, ← hz, ← hd, ← hX, ← hY] at h
  have hp := h.2
  rw [ite_eq_right (show ¬e < 2 * k0 by omega), ite_eq_right hbound] at hp
  have hcgood := lookup hp hmin hb
  have ht0 := tangent_le _ _ _ _ hΔ0 hJ
  have ht1 := tangent_le _ _ _ _ hΔ1 hJ
  have hkGood := lookup_C s r α β c e k k0 cap z d0 δ cap2 X Y D hc hk0 he hcap ht0 hcgood
  exact ⟨_, max_le hB (by omega), lookup_K s r α β c (r - s + c) e k m X Y cap z d0 δ2
    (3 * r - s + 3 * c) D a b ht hm hab hk hU hB ht0 ht1 hkGood⟩

private theorem lookup_zero (s r α β e X D Z : ℤ)
    (hX : X = β + (α * β - e) / (r + s - 1)) (hD : 0 ≤ D)
    (hcap : D + 2 ≤ (r - s) * α * β + s * (s - 1) - (r - s) * e)
    (hB : base r - 2 * (r - 1) * e ≤ D)
    (hZ : D + 2 ≤ (r - s) * α * β + s * (s - 1) - 2 * r * e + Z)
    (hdel : deletion 7 r e X (Z - D)) (h : checkE s r α β e = true) : False := by
  dsimp only [checkE] at h
  rw [Bool.and_eq_true, ← hX] at h
  have hz := h.1
  rw [Bool.or_eq_true] at hz
  rcases hz with hz | hz
  · have := of_decide_eq_true hz
    omega
  have := delOK_sound _ _ _ _ _ _ hdel hz
  omega

private theorem endpoint_exception (r s α β e a b m c k D Z Δ : ℤ)
    (hab : α + β = r + s) (hsum : a + b + m = e) (hk : k = min a b)
    (hc : 0 ≤ c)
    (hU : D + 2 * c * k + 2 ≤ (r - s) * α * β + s * (s - 1) - (r - s) * e - 2 * (r - s + c) * m)
    (hZ : D + 2 * c * k + 2 ≤ (r - s) * α * β + s * (s - 1) - 2 * r * e - 2 * (r - s + c) * m + Z)
    (hΔ : 2 * (r * (3 * r - s) - (r - s + α) * (r - s + β) - e) + c * (2 * s + 1 - c) + 4 * m
      ≤ 2 * Δ)
    (hJ : ∀ l : ℤ, 0 ≤ l → l * (2 * Δ - (3 * r - s + 3 * c) * (l + 1)) ≤ D)
    (hex5 : s = 2 → r = 5 → α = 3 → a = 5 → b = 1 → m = 0 → c ≤ 2 → Z ≤ 28 ∨ 22 ≤ D)
    (hex8 : s = 2 → r = 8 → α = 5 → a = 6 → b = 6 → m = 0 → c = 0 → Z ≤ 79 ∨ 110 ≤ D)
    (h : (s = 2 ∧ r = 5 ∧ α = 3 ∧ a = 5 ∧ b = 1 ∧ m = 0 ∧ c ≤ 2) ∨
      (s = 2 ∧ r = 8 ∧ α = 5 ∧ a = 6 ∧ b = 6 ∧ m = 0 ∧ c = 0)) : False := by
  have ht := hJ 1 (by decide)
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc'⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain rfl : β = 4 := by omega
    obtain rfl : e = 6 := by omega
    obtain rfl : k = 1 := by omega
    have hx := hex5 rfl rfl rfl rfl rfl rfl hc'
    have hv := mul_nonneg hc (show 0 ≤ 2 - c by omega)
    rcases hx with hx | hx
    · nlinarith only [hΔ, ht, hZ, hv, hx]
    · nlinarith only [hU, hx, hc]
  · obtain rfl : β = 5 := by omega
    obtain rfl : e = 12 := by omega
    have hx := hex8 rfl rfl rfl rfl rfl rfl rfl
    rcases hx with hx | hx
    · nlinarith only [hΔ, ht, hZ, hx]
    · nlinarith only [hU, hx]

end FonDerFlaassV2.ShiftedFinite

namespace FonDerFlaassV2

open ShiftedFinite

theorem shifted_finite_scalar (r s c α β a b m e k X Y H3 D Δ Z : ℤ)
    (hr : 2 ≤ r) (hR : r ≤ 40) (hs : s = 1 ∨ s = 2)
    (hc : 0 ≤ c) (hc' : s = 2 → α = 1 → 1 ≤ c) (ht : 0 < r - s + c)
    (hα : 1 ≤ α) (hab : α + β = r + s) (hle : α ≤ β)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hsum : a + b + m = e) (he : e < α * β) (hk : k = min a b)
    (hX : X = β + (α * β - e) / (r + s - 1)) (hY : Y = α + (α * β - e) / (r + s - 1))
    (hD : 0 ≤ D)
    (hH : H3 + 6 * c * k ≤ 3 * ((r - s) * α * β + s * (s - 1) - (r - s) * e - 2 * (r - s + c) * m))
    (hH' : H3 + 6 * c * k ≤ 3 * ((r - s) * α * β + s * (s - 1) - 2 * r * e - 2 * (r - s + c) * m
      + Z))
    (hZ : Z ≤ phi X e)
    (hZ' : Z ≤ phi X a + phi Y b + 2 * (X + Y - 1) * m)
    (hQ : base r - 2 * (r - 1) * e - (3 * r - s - 2) * k ≤ D + 2 * c * k)
    (hQ' : base r - 2 * (r - 1) * e - min (((r - s + c) + β - 2) * a + phi X a)
      (((r - s + c) + α - 2) * b + phi Y b) ≤ D)
    (hΔ : 2 * (r * (3 * r - s) - (r - s + α) * (r - s + β) - e) + c * (2 * s + 1 - c) + 4 * m
      ≤ 2 * Δ)
    (hJ : ∀ l : ℤ, 0 ≤ l → l * (2 * Δ - (3 * r - s + 3 * c) * (l + 1)) ≤ D)
    (hdel : k = 0 → deletion 7 r e X (Z - D))
    (hex5 : s = 2 → r = 5 → α = 3 → a = 5 → b = 1 → m = 0 → c ≤ 2 → Z ≤ 28 ∨ 22 ≤ D)
    (hex8 : s = 2 → r = 8 → α = 5 → a = 6 → b = 6 → m = 0 → c = 0 → Z ≤ 79 ∨ 110 ≤ D)
    : H3 < 3 * D + 6 := by
  have hcert := checked s r hs hr hR
  by_contra! hbad
  let cap := (r - s) * α * β + s * (s - 1) - (r - s) * e
  let z := (r - s) * α * β + s * (s - 1) - 2 * r * e
  let d0 := base r - 2 * (r - 1) * e
  have htm := mul_nonneg (mul_nonneg (by decide : (0 : ℤ) ≤ 2) ht.le) hm
  have hU : D + 2 * c * k + 2 ≤ cap - 2 * (r - s + c) * m := by
    unfold cap
    nlinarith only [hbad, hH]
  have hV : D + 2 * c * k + 2 ≤ z - 2 * (r - s + c) * m + Z := by
    unfold z
    nlinarith only [hbad, hH']
  have hVr : D + 2 * c * k + 2 ≤ z - 2 * (r - s + c) * m + phi X e := by
    exact hV.trans (add_le_add_right hZ _)
  have hcap : D + 2 * c * k + 2 ≤ cap := hU.trans (sub_le_self _ htm)
  have hk0 : 0 ≤ k := hk.symm ▸ le_min ha hb
  have hke : 2 * k ≤ e := by
    rw [hk]
    linarith only [hsum, hm, min_le_left a b, min_le_right a b]
  have hrow := lookup_E s r α β e k D c hr hs hα hab hle he hk0 hke
    hcap hQ hcert
  rcases hk0.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero, add_zero] at hcap hV
    rw [← hzero, mul_zero, mul_zero, sub_zero, add_zero] at hQ
    exact lookup_zero s r α β e X D Z hX hD hcap hQ (hV.trans (add_le_add_left
      (sub_le_self _ htm) _)) (hdel hzero.symm) hrow
  obtain ⟨L, hL, hend⟩ := lookup_positive s r α β c e k m X Y cap z d0 D Δ a b
    hr hs hc hc' ht hm hsum hk hpos rfl rfl rfl hX hY hD hU hVr hQ hΔ hJ hrow
  dsimp only [endPoint] at hend
  rcases of_decide_eq_true hend with h | h
  · have hVm : D + 2 * c * k + 2 ≤ z + phi X a + phi Y b + 2 * (X + Y - 1 - (r - s + c)) * m := by
      nlinarith only [hV, hZ']
    have hlow : d0 - min (((r - s + c) + β - 2) * a + phi X a)
        (((r - s + c) + α - 2) * b + phi Y b) + 2 * c * min a b ≤ D + 2 * c * k := by
      rw [← hk]
      exact add_le_add_left hQ' _
    exact (not_lt_of_ge ((add_le_add_left (max_le hL hlow) 2).trans
      (le_min hU (le_min hVm hVr)))) h
  · exact endpoint_exception r s α β e a b m c k D Z Δ hab hsum hk hc hU hV hΔ hJ hex5 hex8 h

end FonDerFlaassV2
