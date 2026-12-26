/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module
public import LeanPool.OrderedPathRamsey.Defs
public import LeanPool.OrderedPathRamsey.Chain
public import LeanPool.OrderedPathRamsey.Split
public import LeanPool.OrderedPathRamsey.Chunks
public import LeanPool.OrderedPathRamsey.Arith
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Off-diagonal induction, Proposition 2, and the final bound

The off-diagonal induction follows `offdiag` in the pinned upstream `Assemble.lean`.
The diagonal bound uses the resulting asymmetric estimate in its base cases.
-/

@[expose] public section

namespace GJJ2401

open Finset

open scoped Classical in
lemma HasQ.mono_s {α : Type*} [LinearOrder α] {G : SimpleGraph α} {t s s' : ℕ} {X : Finset α}
    {m : ℕ} (hs : s ≤ s') (h : HasQ G t s' X m) : HasQ G t s X m := by
  obtain ⟨A, S, m', hm, hT, hA, hS⟩ := h
  exact ⟨A, S, m', hm, hT, by omega, by omega⟩

open scoped Classical in
lemma hasQ_of_clique {α : Type*} [LinearOrder α] {G : SimpleGraph α} {t s m : ℕ} (ht : 1 ≤ t)
    (hts : t ≤ s) (hm : 2 ≤ m) {X C : Finset α} (hCX : C ⊆ X) (hC : Clq G C)
    (hcard : m * s ≤ C.card) : HasQ G t s X m := by
  obtain ⟨A, S, hT, hA, hS⟩ := Clq.exists_tail ht hts m hm C hC hcard
  exact ⟨A, S, m, le_rfl, hT.mono hCX, hA, hS⟩

open scoped Classical in
/-- The off-diagonal clique-versus-chain bound at exponent `e`, following the pinned
[upstream Lean proof][offdiag].

[offdiag]: https://github.com/linh-math-proofs/girao-janzer-janzer-2401-02360-p41/blob/352bc8d0b287115ae28a23ad63a25e0ec53c2bef/Assemble.lean#L31
-/
theorem offdiag (t : ℕ) (ht : 1 ≤ t) (e : ℝ) (he : 1 < e) (r smin : ℕ) (hr : 1 ≤ r) :
    ∃ s : ℕ, smin ≤ s ∧ t ≤ s ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ (α : Type) [LinearOrder α] (G : SimpleGraph α) (n : ℕ), 2 ≤ n → ∀ (X : Finset α),
        D * (n : ℝ) ^ e ≤ X.card →
        (∃ C ⊆ X, Clq Gᶜ C ∧ r ≤ C.card) ∨ HasQ G t s X n := by
  obtain ⟨R, hR2, hR4⟩ := exists_nat_rpow e he 4
  obtain ⟨H, hH⟩ : ∃ H, H = 64 * R * r := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 256 * R * r := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 16 * K * H * H := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = 8 * t * H := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = M * (t * 2 ^ s₁) + K * K * s₁ + 2 * s₁ + smin + t := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ := ramsey_finset (4 * R * s) r
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℕ, Dn = R₀ + 128 * R * K + 1 := ⟨_, rfl⟩
  have hRr : 1 ≤ R * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hH1 : 1 ≤ H := by rw [hH]; nlinarith
  have hH64 : 64 * R ≤ H := by rw [hH]; nlinarith
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hD1 : (1 : ℝ) ≤ Dn := by exact_mod_cast (by omega : 1 ≤ Dn)
  have hDR : (R₀ : ℝ) ≤ Dn := by exact_mod_cast (by omega : R₀ ≤ Dn)
  have hDK : (128 : ℝ) * R * K ≤ Dn := by exact_mod_cast (by omega : 128 * R * K ≤ Dn)
  refine ⟨s, by omega, by omega, Dn, hD1, ?_⟩
  intro α _ G n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn X hX
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnc, hnq⟩ := hcon
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hne1 : (1 : ℝ) ≤ (n : ℝ) ^ e := Real.one_le_rpow (by linarith) (by linarith)
  obtain ⟨Gr, hGr⟩ : ∃ Gr : ℝ, Gr = Dn * (n : ℝ) ^ e := ⟨_, rfl⟩
  rw [← hGr] at hX
  have hGD : (Dn : ℝ) ≤ Gr := by
    rw [hGr]; exact le_mul_of_one_le_right (by linarith) hne1
  have hG0 : 0 < Gr := by linarith
  by_cases hbase : n ≤ 4 * R
  · have hXR : R₀ ≤ X.card := by exact_mod_cast (show (R₀ : ℝ) ≤ X.card by linarith)
    rcases hR₀ α G X hXR with ⟨C, hC, hclq, hcard⟩ | ⟨C, hC, hclq, hcard⟩
    · exact hnq ((hasQ_of_clique ht (by omega) (by omega) hC hclq hcard).anti hbase)
    · exact hnc ⟨C, hC, hclq, hcard⟩
  · have hceil : ⌈Gr⌉₊ ≤ X.card := Nat.ceil_le.mpr hX
    obtain ⟨X', hX'X, hX'c⟩ := Finset.exists_subset_card_eq hceil
    have hN1 : Gr ≤ (X'.card : ℝ) := by rw [hX'c]; exact Nat.le_ceil _
    have hN2 : (X'.card : ℝ) ≤ 2 * Gr := by
      rw [hX'c]
      have h := Nat.ceil_lt_add_one hG0.le
      linarith
    obtain ⟨d, hd⟩ : ∃ d, d = n / (2 * R) := ⟨_, rfl⟩
    have hd1 : d * (2 * R) ≤ n := by rw [hd]; exact Nat.div_mul_le_self _ _
    have hd2 : n < 2 * R * (d + 1) := by rw [hd]; exact Nat.lt_mul_div_succ _ (by omega)
    have hd3 : 1 ≤ d := by
      rw [hd]; exact (Nat.one_le_div_iff (by omega)).mpr (by omega)
    obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = d + 1 := ⟨_, rfl⟩
    have e1 : d * (2 * R) = 2 * (d * R) := by ring
    have e2 : n₁ * R = d * R + R := by rw [hn₁]; ring
    have hn₁R : n₁ * R ≤ n := by omega
    have hn₁2 : 2 * n₁ ≤ n := by
      have h := Nat.mul_le_mul_left n₁ hR2
      omega
    have hn₁n : n < 2 * R * n₁ := by rw [hn₁]; exact hd2
    have hfree' : ¬ HasQ G t s X' (n₁ + (n - n₁)) := by
      rw [Nat.add_sub_cancel' (by omega)]; exact fun h => hnq (h.mono hX'X)
    have hnc' : ¬ ∃ C ⊆ X', Clq Gᶜ C ∧ r ≤ C.card :=
      fun ⟨C, hC, h⟩ => hnc ⟨C, hC.trans hX'X, h⟩
    have hIH : ∀ n', 2 ≤ n' → n' < n → ∀ Y ⊆ X', ¬ HasQ G t s Y n' →
        (Y.card : ℝ) ≤ Dn * (n' : ℝ) ^ e := by
      intro n' h2 hlt Y hY hYq
      by_contra hc
      rcases ih n' hlt h2 Y (not_le.mp hc).le with ⟨C, hC, h⟩ | h
      · exact hnc' ⟨C, hC.trans hY, h⟩
      · exact hYq h
    have h128 : (0 : ℝ) < 128 * R := mul_pos (by norm_num) hR0
    have hsk := skeleton G t s s₁ M K H n₁ (n - n₁) X' ht hH1 hK1 hs₁ (by omega) (by omega)
      (by omega) (le_of_eq hM.symm) hfree' (Dn * (n₁ : ℝ) ^ e)
      (Dn * ((n - n₁ : ℕ) : ℝ) ^ e) ((X'.card : ℝ) / (128 * R))
      (hIH n₁ (by omega) (by omega)) (hIH (n - n₁) (by omega) (by omega))
      (fun w Uc B hw hKw hB hBX hUw hbel hP => by
        have h := sparse_clique_sum G K w H r X' Uc B hw hB hBX hUw hbel hP hnc'
        obtain ⟨Sn, hSn⟩ : ∃ Sn, Sn = ∑ a ∈ Finset.range K, (B a).card := ⟨_, rfl⟩
        rw [← hSn] at h
        have h2 : 256 * R * r * Sn ≤ 256 * R * r * (2 * (r * w)) := by
          rw [hH, hK] at h; nlinarith [h]
        have h3 : Sn ≤ 2 * (r * w) := Nat.le_of_mul_le_mul_left h2
          (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
        have h4 : 128 * R * Sn ≤ X'.card := by
          calc 128 * R * Sn ≤ 128 * R * (2 * (r * w)) := Nat.mul_le_mul_left _ h3
            _ = K * w := by rw [hK]; ring
            _ ≤ X'.card := hKw
        have h5 : (128 * R * (Sn : ℝ)) ≤ X'.card := by exact_mod_cast h4
        have h6 : ((Sn : ℕ) : ℝ) = ∑ a ∈ Finset.range K, ((B a).card : ℝ) := by
          rw [hSn]; exact Nat.cast_sum _ _
        rw [← h6, le_div_iff₀ h128]
        linarith)
      (by positivity) (by positivity)
    have hθ1 : (1 : ℝ) ≤ 2 * R * ((n₁ : ℝ) / n) := by
      have h : (n : ℝ) ≤ 2 * R * n₁ := by exact_mod_cast hn₁n.le
      rw [show (2 : ℝ) * R * ((n₁ : ℝ) / n) = (2 * R * n₁) / n by ring, le_div_iff₀ hn0]
      linarith
    have hn₁0 : (0 : ℝ) ≤ n₁ := by positivity
    have hn₁R' : (n₁ : ℝ) * R ≤ n := by exact_mod_cast hn₁R
    have hz : (Dn : ℝ) * (n₁ : ℝ) ^ e ≤ ((n₁ : ℝ) / n) / 4 * Gr := by
      have sp := small_part he.le (by omega : 1 ≤ R) (by norm_num : (0 : ℝ) < 4) hR4 hn₁0 hn0
        hn₁R'
      calc (Dn : ℝ) * (n₁ : ℝ) ^ e ≤ Dn * (((n₁ : ℝ) / n) / 4 * (n : ℝ) ^ e) :=
            mul_le_mul_of_nonneg_left sp (by positivity)
        _ = ((n₁ : ℝ) / n) / 4 * Gr := by rw [hGr]; ring
    have hcast : ((n - n₁ : ℕ) : ℝ) = (n : ℝ) - n₁ := Nat.cast_sub (by omega)
    have ha : (Dn : ℝ) * ((n - n₁ : ℕ) : ℝ) ^ e ≤ (1 - (n₁ : ℝ) / n) * Gr := by
      rw [hcast]
      have lp := large_part he.le hn₁0 (by exact_mod_cast (by omega : n₁ ≤ n)) hn0
      calc (Dn : ℝ) * ((n : ℝ) - n₁) ^ e ≤ Dn * ((1 - (n₁ : ℝ) / n) * (n : ℝ) ^ e) :=
            mul_le_mul_of_nonneg_left lp (by positivity)
        _ = (1 - (n₁ : ℝ) / n) * Gr := by rw [hGr]; ring
    have hσK : ((X'.card : ℝ) / (128 * R) + K) * (128 * R) ≤ 3 * Gr := by
      have h1 : (X'.card : ℝ) / (128 * R) * (128 * R) = X'.card :=
        div_mul_cancel₀ _ h128.ne'
      rw [add_mul, h1]
      linarith
    exact fin_arith R H (by omega) hH64 Gr X'.card _ _ _ K ((n₁ : ℝ) / n) hG0 hN1 hN2
      hz ha hθ1 hσK hsk

open scoped Classical in
lemma hb_small {e D Gr β yc ℓ n k w : ℝ} {R T' : ℕ} (he : 1 ≤ e) (hT1 : 1 ≤ T')
    (hR0 : 0 < (R : ℝ)) (hT : 512 * (R : ℝ) * T' ≤ (T' : ℝ) ^ e) (hD0 : 0 ≤ D)
    (hℓ0 : 0 < ℓ) (hn0 : 0 < n) (hk : 1 ≤ k) (hw0 : 0 ≤ w)
    (hGr : Gr = D * (ℓ * n) ^ e) (hG0 : 0 < Gr) (hTk : (k + 1) * T' ≤ n)
    (hβ : β = (Gr / (256 * R) + 2 * w * T') / n)
    (h1 : yc ≤ D * (ℓ * (k + 1)) ^ e) : yc ≤ β * k := by
  have h512 : (0 : ℝ) < 512 * R := mul_pos (by norm_num) hR0
  have hT0 : (0 : ℝ) ≤ T' := by positivity
  have hk0 : 0 ≤ k := by linarith
  have hnne : n ≠ 0 := hn0.ne'
  have hRne : (R : ℝ) ≠ 0 := hR0.ne'
  have hx0 : 0 ≤ ℓ * (k + 1) := mul_nonneg hℓ0.le (by linarith)
  have hy0 : 0 < ℓ * n := mul_pos hℓ0 hn0
  have hxy : ℓ * (k + 1) * T' ≤ ℓ * n := by
    have h := mul_le_mul_of_nonneg_left hTk hℓ0.le
    linarith
  have sp := small_part he hT1 h512 hT hx0 hy0 hxy
  have hratio : ℓ * (k + 1) / (ℓ * n) ≤ 2 * k / n := by
    rw [div_le_div_iff₀ hy0 hn0]
    nlinarith [mul_nonneg (mul_nonneg hℓ0.le hn0.le) (by linarith : (0 : ℝ) ≤ 2 * k - (k + 1))]
  have h2 : D * (ℓ * (k + 1)) ^ e ≤ ℓ * (k + 1) / (ℓ * n) / (512 * R) * Gr := by
    calc D * (ℓ * (k + 1)) ^ e ≤ D * (ℓ * (k + 1) / (ℓ * n) / (512 * R) * (ℓ * n) ^ e) :=
          mul_le_mul_of_nonneg_left sp hD0
      _ = _ := by rw [hGr]; ring
  have h3 : ℓ * (k + 1) / (ℓ * n) / (512 * R) * Gr ≤ 2 * k / n / (512 * R) * Gr := by
    apply mul_le_mul_of_nonneg_right _ hG0.le
    exact div_le_div_of_nonneg_right hratio h512.le
  have h4 : 2 * k / n / (512 * R) * Gr = Gr / (256 * R) * k / n := by
    field_simp; ring
  have h5 : Gr / (256 * R) * k / n ≤ β * k := by
    have hβk : β * k = (Gr / (256 * R) + 2 * w * T') * k / n := by rw [hβ]; ring
    rw [hβk]
    apply div_le_div_of_nonneg_right _ hn0.le
    nlinarith [mul_nonneg (mul_nonneg hw0 hT0) hk0]
  linarith

open scoped Classical in
lemma hb_cap {Gr β yc n k w : ℝ} {R T' : ℕ} (hR0 : 0 < (R : ℝ)) (hn0 : 0 < n) (hk0 : 0 ≤ k)
    (hw0 : 0 ≤ w) (hG0 : 0 < Gr) (hnT : n ≤ T' * (2 * k))
    (hβ : β = (Gr / (256 * R) + 2 * w * T') / n) (h1 : yc ≤ w) : yc ≤ β * k := by
  have hg0 : 0 ≤ Gr / (256 * R) := div_nonneg hG0.le (by positivity)
  have h2 : w * n ≤ (Gr / (256 * R) + 2 * w * T') * k := by
    have h := mul_le_mul_of_nonneg_left hnT hw0
    nlinarith [mul_nonneg hg0 hk0]
  have h3 : w ≤ β * k := by
    rw [hβ, div_mul_eq_mul_div, le_div_iff₀ hn0]; exact h2
  linarith

open scoped Classical in
lemma main_hb {α : Type} [LinearOrder α] (G : SimpleGraph α) (t s sE R T' ℓ n N' w : ℕ)
    (e DE D Gr β : ℝ) (X X' : Finset α)
    (ht : 1 ≤ t) (he : 1 < e) (hR2 : 2 ≤ R) (hT2 : 2 ≤ T')
    (hT : 512 * (R : ℝ) * T' ≤ (T' : ℝ) ^ e) (hts : t ≤ s) (hsE : s ≤ sE)
    (hDE1 : 1 ≤ DE) (hD0 : 0 ≤ D)
    (hE : ∀ (m : ℕ), 2 ≤ m → ∀ (Y : Finset α), DE * (m : ℝ) ^ e ≤ Y.card →
      (∃ C ⊆ Y, Clq Gᶜ C ∧ 4 * R * s ≤ C.card) ∨ HasQ G t sE Y m)
    (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) (hsum : ℓ + n ≤ N' + 1)
    (hGr : Gr = D * ((ℓ : ℝ) * n) ^ e) (hG0 : 0 < Gr)
    (hX'X : X' ⊆ X) (hnr : ¬ HasQ G t s X ℓ)
    (hIH : ∀ ℓ' n', 2 ≤ ℓ' → 2 ≤ n' → ℓ' + n' ≤ N' → ∀ Y ⊆ X', ¬ HasQ G t s Y ℓ' →
      ¬ HasQ Gᶜ t s Y n' → (Y.card : ℝ) ≤ D * ((ℓ' : ℝ) * n') ^ e)
    (hβ : β = (Gr / (256 * R) + 2 * w * T') / n) :
    ∀ Y ⊆ X', Y.card ≤ w → ∀ k, ¬ HasQ Gᶜ t s Y (k + 1) →
      (Y.card : ℝ) ≤ DE * (ℓ : ℝ) ^ e + β * k := by
  intro Y hY hYw k hYk
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw0 : (0 : ℝ) ≤ w := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hDEℓ : 0 ≤ DE * (ℓ : ℝ) ^ e := mul_nonneg (by linarith) (Real.rpow_nonneg hℓ0.le _)
  by_cases hk : k ≤ 1
  · have hg0 : 0 ≤ Gr / (256 * R) := div_nonneg hG0.le (by positivity)
    have hβ0 : 0 ≤ β := by
      rw [hβ]; exact div_nonneg (add_nonneg hg0 (by positivity)) hn0.le
    have hβk : 0 ≤ β * k := mul_nonneg hβ0 hk0
    have hY2 : ¬ HasQ Gᶜ t s Y 2 := fun h => hYk (h.anti (by omega))
    by_contra hc
    have h1 : DE * (ℓ : ℝ) ^ e ≤ Y.card := by linarith [not_le.mp hc]
    rcases hE ℓ hℓ Y h1 with ⟨C, hC, hclq, hcard⟩ | h
    · exact hY2 ((hasQ_of_clique ht hts (by omega) hC hclq hcard).anti (by omega))
    · exact hnr ((h.mono_s hsE).mono (hY.trans hX'X))
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    by_cases hTk : T' * (k + 1) ≤ n
    · have hk1n : k + 1 < n := by
        have h := Nat.mul_le_mul_right (k + 1) hT2
        omega
      have h1 := hIH ℓ (k + 1) hℓ (by omega) (by omega) Y hY
        (fun h => hnr (h.mono (hY.trans hX'X))) hYk
      push_cast at h1
      have hTk' : ((k : ℝ) + 1) * T' ≤ n := by
        exact_mod_cast (by rw [mul_comm]; exact hTk : (k + 1) * T' ≤ n)
      have h2 := hb_small he.le (by omega : 1 ≤ T') hR0 hT hD0 hℓ0 hn0 hk1 hw0 hGr hG0 hTk' hβ h1
      linarith
    · have hnT : n ≤ T' * (2 * k) := by
        have h := Nat.mul_le_mul_left T' (by omega : k + 1 ≤ 2 * k)
        omega
      have hnT' : (n : ℝ) ≤ T' * (2 * k) := by exact_mod_cast hnT
      have hYw' : (Y.card : ℝ) ≤ w := by exact_mod_cast hYw
      have h2 := hb_cap hR0 hn0 hk0 hw0 hG0 hnT' hβ hYw'
      linarith

open scoped Classical in
lemma main_sigma {α : Type} [LinearOrder α] (G : SimpleGraph α) (t s s₁ sE R T' K H ℓ n N' : ℕ)
    (e DE D Gr : ℝ) (X X' : Finset α)
    (ht : 1 ≤ t) (he : 1 < e) (hR2 : 2 ≤ R) (hT2 : 2 ≤ T')
    (hT : 512 * (R : ℝ) * T' ≤ (T' : ℝ) ^ e) (hts : t ≤ s) (hsE : s ≤ sE)
    (hs₁t : 2 * t ≤ s₁) (hss : s₁ ≤ s) (hsb : t * 2 ^ s₁ ≤ s) (hH1 : 1 ≤ H) (hK1 : 1 ≤ K)
    (hDE1 : 1 ≤ DE) (hD0 : 0 ≤ D)
    (hE : ∀ (m : ℕ), 2 ≤ m → ∀ (Y : Finset α), DE * (m : ℝ) ^ e ≤ Y.card →
      (∃ C ⊆ Y, Clq Gᶜ C ∧ 4 * R * s ≤ C.card) ∨ HasQ G t sE Y m)
    (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) (hsum : ℓ + n ≤ N' + 1)
    (hGr : Gr = D * ((ℓ : ℝ) * n) ^ e) (hG0 : 0 < Gr)
    (hX'X : X' ⊆ X) (hnr : ¬ HasQ G t s X ℓ) (hnb' : ¬ HasQ Gᶜ t s X' n)
    (hIH : ∀ ℓ' n', 2 ≤ ℓ' → 2 ≤ n' → ℓ' + n' ≤ N' → ∀ Y ⊆ X', ¬ HasQ G t s Y ℓ' →
      ¬ HasQ Gᶜ t s Y n' → (Y.card : ℝ) ≤ D * ((ℓ' : ℝ) * n') ^ e)
    (w : ℕ) (Uc B : ℕ → Finset α) (hw : 1 ≤ w) (hKw : K * w ≤ X'.card)
    (hB : ∀ a, B a ⊆ Uc a) (hBX : ∀ a, B a ⊆ X') (hUw : ∀ a, (Uc a).card ≤ w)
    (hbel : ∀ a b, a < b → Below (Uc a) (Uc b))
    (hP : ∀ a₀ a, a₀ < a → a < K → ∀ x ∈ B a₀,
      4 * H * ((Uc a).filter (fun u => G.Adj x u)).card < w) :
    (∑ a ∈ Finset.range K, ((B a).card : ℝ)) ≤
      K * (DE * (ℓ : ℝ) ^ e) + (X'.card : ℝ) / (2 * H) + Gr / (256 * R) +
        2 * T' * (X'.card : ℝ) / K := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT0 : (0 : ℝ) ≤ T' := by positivity
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hw0 : (0 : ℝ) ≤ w := by positivity
  have hg0 : 0 ≤ Gr / (256 * R) := div_nonneg hG0.le (by positivity)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (Gr / (256 * R) + 2 * w * T') / n := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by
    rw [hβ]; exact div_nonneg (add_nonneg hg0 (by positivity)) hn0.le
  have hβn : β * n = Gr / (256 * R) + 2 * w * T' := by
    rw [hβ]; exact div_mul_cancel₀ _ hn0.ne'
  have hb := main_hb G t s sE R T' ℓ n N' w e DE D Gr β X X' ht he hR2 hT2 hT hts hsE hDE1 hD0
    hE hℓ hn hsum hGr hG0 hX'X hnr hIH hβ
  have hch := sparse_chain G t s s₁ K w H n X' Uc B (DE * (ℓ : ℝ) ^ e) β ht hs₁t hss hsb hw hH1
    hβ0 hB hBX hUw hbel hP hnb' hb
  rw [hβn] at hch
  have hKw' : (K : ℝ) * w ≤ X'.card := by exact_mod_cast hKw
  have hH0 : (0 : ℝ) < 2 * H := by
    have h : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    linarith
  have t1 : (K : ℝ) * ((w : ℝ) / (2 * H)) ≤ (X'.card : ℝ) / (2 * H) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hKw' hH0.le
  have t2 : 2 * (w : ℝ) * T' ≤ 2 * T' * (X'.card : ℝ) / K := by
    rw [le_div_iff₀ hK0]; nlinarith [mul_le_mul_of_nonneg_left hKw' hT0]
  linarith

open scoped Classical in
lemma main_fin (R H K T' ℓ ℓ₁ n : ℕ) (e D DE Gr Nx : ℝ)
    (he : 1 < e) (hR2 : 2 ≤ R) (hR4 : 4 * (R : ℝ) ≤ (R : ℝ) ^ e) (hH : H = 256 * R)
    (hK : K = 1024 * R * T') (hT2 : 2 ≤ T') (hD0 : 0 ≤ D) (_ : 1 ≤ DE)
    (hD_DE : 256 * R * K * DE ≤ D) (hD_K : 256 * (R : ℝ) * K ≤ D)
    (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) (hℓ₁R : ℓ₁ * R ≤ ℓ) (hℓ₁ℓ : ℓ < 2 * R * ℓ₁) (hℓ₁le : ℓ₁ ≤ ℓ)
    (hGr : Gr = D * ((ℓ : ℝ) * n) ^ e) (hG0 : 0 < Gr) (hN1 : Gr ≤ Nx) (hN2 : Nx ≤ 2 * Gr)
    (hsk : 2 * H * Nx ≤ 2 * H * (2 * (D * ((ℓ₁ : ℝ) * n) ^ e) +
        D * (((ℓ - ℓ₁ : ℕ) : ℝ) * n) ^ e +
        (K * (DE * (ℓ : ℝ) ^ e) + Nx / (2 * H) + Gr / (256 * R) + 2 * T' * Nx / K) + K) + Nx) :
    False := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hT0 : (0 : ℝ) < T' := by exact_mod_cast (by omega : 0 < T')
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hRne : (R : ℝ) ≠ 0 := hR0.ne'
  have hTne : (T' : ℝ) ≠ 0 := hT0.ne'
  have hHr : (H : ℝ) = 256 * R := by rw [hH]; push_cast; ring
  have hKr : (K : ℝ) = 1024 * R * T' := by rw [hK]; push_cast; ring
  have hℓe1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ e :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ ℓ)) (by linarith)
  have hne1 : (1 : ℝ) ≤ (n : ℝ) ^ e :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
  have hmul : ((ℓ : ℝ) * n) ^ e = (ℓ : ℝ) ^ e * (n : ℝ) ^ e := Real.mul_rpow hℓ0.le hn0.le
  have hGℓ : D * (ℓ : ℝ) ^ e ≤ Gr := by
    rw [hGr, hmul]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hne1) hD0
  have hGD : D ≤ Gr := le_trans (le_mul_of_one_le_right hD0 hℓe1) hGℓ
  have hy0 : (0 : ℝ) < (ℓ : ℝ) * n := mul_pos hℓ0 hn0
  have hx0 : (0 : ℝ) ≤ (ℓ₁ : ℝ) * n := by positivity
  have hℓ₁R' : (ℓ₁ : ℝ) * R ≤ ℓ := by exact_mod_cast hℓ₁R
  have hxy : (ℓ₁ : ℝ) * n * R ≤ (ℓ : ℝ) * n := by
    have h := mul_le_mul_of_nonneg_right hℓ₁R' hn0.le
    linarith
  have hθ1 : (1 : ℝ) ≤ 2 * R * ((ℓ₁ : ℝ) * n / ((ℓ : ℝ) * n)) := by
    have h : (ℓ : ℝ) ≤ 2 * R * ℓ₁ := by exact_mod_cast hℓ₁ℓ.le
    rw [show (2 : ℝ) * R * ((ℓ₁ : ℝ) * n / ((ℓ : ℝ) * n)) =
      (2 * R * (ℓ₁ * n)) / ((ℓ : ℝ) * n) by ring, le_div_iff₀ hy0]
    have h' := mul_le_mul_of_nonneg_right h hn0.le
    linarith
  have hz : D * ((ℓ₁ : ℝ) * n) ^ e ≤ ((ℓ₁ : ℝ) * n / ((ℓ : ℝ) * n)) / 4 * Gr := by
    have sp := small_part he.le (by omega : 1 ≤ R) (by norm_num : (0 : ℝ) < 4) hR4 hx0 hy0 hxy
    calc D * ((ℓ₁ : ℝ) * n) ^ e
        ≤ D * (((ℓ₁ : ℝ) * n / ((ℓ : ℝ) * n)) / 4 * ((ℓ : ℝ) * n) ^ e) :=
          mul_le_mul_of_nonneg_left sp hD0
      _ = _ := by rw [hGr]; ring
  have hcast : (((ℓ - ℓ₁ : ℕ) : ℝ)) * n = (ℓ : ℝ) * n - (ℓ₁ : ℝ) * n := by
    rw [Nat.cast_sub hℓ₁le]; ring
  have ha : D * (((ℓ - ℓ₁ : ℕ) : ℝ) * n) ^ e ≤ (1 - (ℓ₁ : ℝ) * n / ((ℓ : ℝ) * n)) * Gr := by
    rw [hcast]
    have hle : (ℓ₁ : ℝ) * n ≤ (ℓ : ℝ) * n := by
      have h : (ℓ₁ : ℝ) ≤ ℓ := by exact_mod_cast hℓ₁le
      exact mul_le_mul_of_nonneg_right h hn0.le
    have lp := large_part he.le hx0 hle hy0
    calc D * ((ℓ : ℝ) * n - (ℓ₁ : ℝ) * n) ^ e
        ≤ D * ((1 - (ℓ₁ : ℝ) * n / ((ℓ : ℝ) * n)) * ((ℓ : ℝ) * n) ^ e) :=
          mul_le_mul_of_nonneg_left lp hD0
      _ = _ := by rw [hGr]; ring
  have hσK : (K * (DE * (ℓ : ℝ) ^ e) + Nx / (2 * H) + Gr / (256 * R) +
      2 * T' * Nx / K + K) * (128 * R) ≤ 3 * Gr := by
    have t1 : (K : ℝ) * (DE * (ℓ : ℝ) ^ e) * (128 * R) ≤ Gr / 2 := by
      have h := mul_le_mul_of_nonneg_right hD_DE (by linarith : (0 : ℝ) ≤ (ℓ : ℝ) ^ e)
      linarith
    have t2 : Nx / (2 * H) * (128 * R) = Nx / 4 := by
      rw [hHr]; field_simp; ring
    have t3 : Gr / (256 * R) * (128 * R) = Gr / 2 := by field_simp; ring
    have t4 : 2 * T' * Nx / K * (128 * R) = Nx / 4 := by
      rw [hKr]; field_simp; ring
    have t5 : (K : ℝ) * (128 * R) ≤ Gr / 2 := by linarith
    linarith
  exact fin_arith R H (by omega) (by omega) Gr Nx _ _ _ K _ hG0 hN1 hN2 hz ha hθ1 hσK hsk

open scoped Classical in
/-- Lean variant of Proposition 2 of the upstream note, stated for every real exponent `e > 1`. -/
theorem mainprop (t : ℕ) (ht : 1 ≤ t) (e : ℝ) (he : 1 < e) :
    ∃ s : ℕ, t ≤ s ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ (α : Type) [LinearOrder α] (G : SimpleGraph α) (N' ℓ n : ℕ), ℓ + n ≤ N' → 2 ≤ ℓ →
        2 ≤ n → ∀ X : Finset α, D * ((ℓ : ℝ) * n) ^ e ≤ X.card →
        HasQ G t s X ℓ ∨ HasQ Gᶜ t s X n := by
  obtain ⟨R, hR2, hR4⟩ := exists_nat_rpow e he 4
  obtain ⟨T', hT2, hT⟩ := exists_nat_rpow e he (512 * R)
  obtain ⟨H, hH⟩ : ∃ H, H = 256 * R := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 1024 * R * T' := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 16 * K * H * H := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = 8 * t * H := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = M * (t * 2 ^ s₁) + K * K * s₁ + 2 * s₁ + t := ⟨_, rfl⟩
  have hRT : 1 ≤ R * T' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hH1 : 1 ≤ H := by omega
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero
      (Nat.mul_ne_zero (by norm_num) (by omega)) (by omega)) (by omega))
  have hs₁t : 2 * t ≤ s₁ := by rw [hs₁]; nlinarith
  have hsb : t * 2 ^ s₁ ≤ s := by
    have h : 1 * (t * 2 ^ s₁) ≤ M * (t * 2 ^ s₁) := Nat.mul_le_mul_right _ hM1
    omega
  have hts : t ≤ s := by omega
  have hRs : 1 ≤ 4 * R * s := by nlinarith
  obtain ⟨sE, hsE, _, DE, hDE1, hE⟩ := offdiag t ht e he (4 * R * s) s hRs
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 256 * R * K * (DE + 1) := ⟨_, rfl⟩
  have hRK1 : (1 : ℝ) ≤ R * K := by
    have h1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
    have h2 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    nlinarith
  have hD_DE : 256 * R * K * DE ≤ D := by rw [hD]; nlinarith [hRK1]
  have hD_K : 256 * (R : ℝ) * K ≤ D := by rw [hD]; nlinarith [hRK1, hDE1]
  have hD_E : DE ≤ D := by nlinarith [hRK1, hDE1, hD_DE]
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 ≤ D := by linarith
  clear hD hRK1 hRT
  refine ⟨s, hts, D, hD1, ?_⟩
  intro α _ G N'
  induction N' with
  | zero => intro ℓ n h1 h2; omega
  | succ N' ih =>
  intro ℓ n hsum hℓ hn X hX
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnr, hnb⟩ := hcon
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hℓe1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ e :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ ℓ)) (by linarith only [he])
  have hne1 : (1 : ℝ) ≤ (n : ℝ) ^ e :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith only [he])
  have hmul : ((ℓ : ℝ) * n) ^ e = (ℓ : ℝ) ^ e * (n : ℝ) ^ e := Real.mul_rpow hℓ0.le hn0.le
  obtain ⟨Gr, hGr⟩ : ∃ Gr : ℝ, Gr = D * ((ℓ : ℝ) * n) ^ e := ⟨_, rfl⟩
  rw [← hGr] at hX
  have hℓe0 : (0 : ℝ) ≤ (ℓ : ℝ) ^ e := le_trans zero_le_one hℓe1
  have hne0 : (0 : ℝ) ≤ (n : ℝ) ^ e := le_trans zero_le_one hne1
  have hGℓ : D * (ℓ : ℝ) ^ e ≤ Gr := by
    rw [hGr, hmul]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hℓe0 hne1) hD0
  have hGn : D * (n : ℝ) ^ e ≤ Gr := by
    rw [hGr, hmul]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hne0 hℓe1) hD0
  have hGD : D ≤ Gr := le_trans (le_mul_of_one_le_right hD0 hℓe1) hGℓ
  have hG0 : 0 < Gr := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hD1) hGD
  by_cases hb1 : ℓ ≤ 4 * R
  · have hX1 : DE * (n : ℝ) ^ e ≤ X.card :=
      le_trans (le_trans (mul_le_mul_of_nonneg_right hD_E hne0) hGn) hX
    rcases hE α Gᶜ n hn X hX1 with ⟨C, hC, hclq, hcard⟩ | h
    · rw [compl_compl] at hclq
      exact hnr ((hasQ_of_clique ht hts (by omega) hC hclq hcard).anti hb1)
    · exact hnb (h.mono_s hsE)
  by_cases hb2 : n ≤ 4 * R
  · have hX1 : DE * (ℓ : ℝ) ^ e ≤ X.card :=
      le_trans (le_trans (mul_le_mul_of_nonneg_right hD_E hℓe0) hGℓ) hX
    rcases hE α G ℓ hℓ X hX1 with ⟨C, hC, hclq, hcard⟩ | h
    · exact hnb ((hasQ_of_clique ht hts (by omega) hC hclq hcard).anti hb2)
    · exact hnr (h.mono_s hsE)
  have hceil : ⌈Gr⌉₊ ≤ X.card := Nat.ceil_le.mpr hX
  obtain ⟨X', hX'X, hX'c⟩ := Finset.exists_subset_card_eq hceil
  have hN1 : Gr ≤ (X'.card : ℝ) := by rw [hX'c]; exact Nat.le_ceil _
  have hN2 : (X'.card : ℝ) ≤ 2 * Gr := by
    rw [hX'c]
    have h := Nat.ceil_lt_add_one hG0.le
    linarith only [h, hGD, hD1]
  obtain ⟨d, hd⟩ : ∃ d, d = ℓ / (2 * R) := ⟨_, rfl⟩
  have hd1 : d * (2 * R) ≤ ℓ := by rw [hd]; exact Nat.div_mul_le_self _ _
  have hd2 : ℓ < 2 * R * (d + 1) := by rw [hd]; exact Nat.lt_mul_div_succ _ (by omega)
  have hd3 : 1 ≤ d := by
    rw [hd]; exact (Nat.one_le_div_iff (by omega)).mpr (by omega)
  obtain ⟨ℓ₁, hℓ₁⟩ : ∃ ℓ₁, ℓ₁ = d + 1 := ⟨_, rfl⟩
  have e1 : d * (2 * R) = 2 * (d * R) := by ring
  have e2 : ℓ₁ * R = d * R + R := by rw [hℓ₁]; ring
  have hℓ₁R : ℓ₁ * R ≤ ℓ := by omega
  have hℓ₁2 : 2 * ℓ₁ ≤ ℓ := by
    have h := Nat.mul_le_mul_left ℓ₁ hR2
    omega
  have hℓ₁ℓ : ℓ < 2 * R * ℓ₁ := by rw [hℓ₁]; exact hd2
  have hℓ₁ge : 2 ≤ ℓ₁ := by omega
  clear hd hd1 hd2 hd3 e1 e2 hℓ₁
  have hnr' : ¬ HasQ G t s X' (ℓ₁ + (ℓ - ℓ₁)) := by
    rw [Nat.add_sub_cancel' (by omega)]; exact fun h => hnr (h.mono hX'X)
  have hnb' : ¬ HasQ Gᶜ t s X' n := fun h => hnb (h.mono hX'X)
  have hIH : ∀ ℓ' n', 2 ≤ ℓ' → 2 ≤ n' → ℓ' + n' ≤ N' → ∀ Y ⊆ X', ¬ HasQ G t s Y ℓ' →
      ¬ HasQ Gᶜ t s Y n' → (Y.card : ℝ) ≤ D * ((ℓ' : ℝ) * n') ^ e := by
    intro ℓ' n' h1 h2 h3 Y hY hYr hYb
    by_contra hc
    rcases ih ℓ' n' h3 h1 h2 Y (not_le.mp hc).le with h | h
    · exact hYr h
    · exact hYb h
  have hσ := main_sigma G t s s₁ sE R T' K H ℓ n N' e DE D Gr X X' ht he hR2 hT2 hT hts hsE
    hs₁t (by omega) hsb hH1 hK1 hDE1 hD0 (hE α G) hℓ hn hsum hGr hG0 hX'X hnr hnb' hIH
  have hσ0 : 0 ≤ K * (DE * (ℓ : ℝ) ^ e) + (X'.card : ℝ) / (2 * H) + Gr / (256 * R) +
      2 * T' * (X'.card : ℝ) / K := by
    have a1 : 0 ≤ (K : ℝ) * (DE * (ℓ : ℝ) ^ e) :=
      mul_nonneg (by positivity) (mul_nonneg (le_trans zero_le_one hDE1) hℓe0)
    have a2 : 0 ≤ (X'.card : ℝ) / (2 * H) := by positivity
    have a3 : 0 ≤ Gr / (256 * R) := div_nonneg hG0.le (by positivity)
    have a4 : 0 ≤ 2 * T' * (X'.card : ℝ) / K := by positivity
    linarith only [a1, a2, a3, a4]
  have hsk := skeleton G t s s₁ M K H ℓ₁ (ℓ - ℓ₁) X' ht hH1 hK1 hs₁ (by omega) (by omega)
    (by omega) (le_of_eq hM.symm) hnr' (D * ((ℓ₁ : ℝ) * n) ^ e)
    (D * (((ℓ - ℓ₁ : ℕ) : ℝ) * n) ^ e)
    (K * (DE * (ℓ : ℝ) ^ e) + (X'.card : ℝ) / (2 * H) + Gr / (256 * R) +
      2 * T' * (X'.card : ℝ) / K)
    (fun Y hY hYq => hIH ℓ₁ n hℓ₁ge hn (by omega) Y hY hYq (fun h => hnb' (h.mono hY)))
    (fun Y hY hYq => hIH (ℓ - ℓ₁) n (by omega) hn (by omega) Y hY hYq
      (fun h => hnb' (h.mono hY)))
    hσ hσ0 (mul_nonneg hD0 (by positivity))
  exact main_fin R H K T' ℓ ℓ₁ n e D DE Gr X'.card he hR2 hR4 hH hK hT2 hD0 hDE1 hD_DE hD_K
    hℓ hn hℓ₁R hℓ₁ℓ (by omega) hGr hG0 hN1 hN2 hsk

open scoped Classical in
/-- Problem 4.1 of Girão–Janzer–Janzer: `R_<(P_n^t, P_n^t) ≤ C n^{2+ε}`. -/
theorem pathPowerQuadratic : PathPowerQuadraticProblem := by
  intro t ht ε hε
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 + ε / 2 := ⟨_, rfl⟩
  have he1 : 1 < e := by rw [he]; linarith
  obtain ⟨s, hts, D, hD1, hP⟩ := mainprop t ht e he1
  refine ⟨D + 1, by linarith, ?_⟩
  intro n hn
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hn1 : n = 1 := by omega
    rw [hn1]
    have hmem : OrderedRamseyProp (pathPower 1 t) (pathPower 1 t) 1 := by
      refine ⟨le_rfl, fun R => Or.inl ⟨id, strictMono_id, ?_⟩⟩
      intro u v huv
      exact absurd (Subsingleton.elim u v) huv.1
    have hle : orderedRamseyNumber (pathPower 1 t) (pathPower 1 t) ≤ 1 := Nat.sInf_le hmem
    have h1 : ((orderedRamseyNumber (pathPower 1 t) (pathPower 1 t) : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast hle
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    linarith
  · have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    obtain ⟨Gr, hGr⟩ : ∃ Gr : ℝ, Gr = D * ((n : ℝ) * n) ^ e := ⟨_, rfl⟩
    have hpow : ((n : ℝ) * n) ^ e = (n : ℝ) ^ (2 + ε) := by
      rw [Real.mul_rpow hn0.le hn0.le, ← Real.rpow_add hn0]
      congr 1; rw [he]; ring
    have hne1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 + ε) := Real.one_le_rpow (by linarith) (by linarith)
    have hG3 : Gr = D * (n : ℝ) ^ (2 + ε) := by rw [hGr, hpow]
    have hG0 : 0 < Gr := by
      rw [hG3]; exact mul_pos (by linarith) (by linarith)
    have hmem : OrderedRamseyProp (pathPower n t) (pathPower n t) ⌈Gr⌉₊ := by
      refine ⟨Nat.ceil_pos.mpr hG0, fun Rg => ?_⟩
      have hX : D * ((n : ℝ) * n) ^ e ≤ ((Finset.univ : Finset (Fin ⌈Gr⌉₊)).card : ℝ) := by
        rw [Finset.card_univ, Fintype.card_fin, ← hGr]; exact Nat.le_ceil _
      rcases hP (Fin ⌈Gr⌉₊) Rg (n + n) n n le_rfl hn2 hn2 Finset.univ hX with
        ⟨A, S, m', hm, hT, _, _⟩ | ⟨A, S, m', hm, hT, _, _⟩
      · exact Or.inl (containsOrderedCopy_of_tail ht hT n hm)
      · exact Or.inr (containsOrderedCopy_of_tail ht hT n hm)
    have hle : orderedRamseyNumber (pathPower n t) (pathPower n t) ≤ ⌈Gr⌉₊ := Nat.sInf_le hmem
    have h1 : ((orderedRamseyNumber (pathPower n t) (pathPower n t) : ℕ) : ℝ) ≤
        (⌈Gr⌉₊ : ℝ) := by exact_mod_cast hle
    have h2 := Nat.ceil_lt_add_one hG0.le
    have h3 : (D + 1) * (n : ℝ) ^ (2 + ε) = D * (n : ℝ) ^ (2 + ε) + (n : ℝ) ^ (2 + ε) := by ring
    rw [h3]
    linarith

end GJJ2401
