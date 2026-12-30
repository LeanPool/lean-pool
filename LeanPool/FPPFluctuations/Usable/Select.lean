/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.Many.Dyadic
import LeanPool.FPPFluctuations.Many.LowerMain
import LeanPool.FPPFluctuations.PolyLower.Main
import LeanPool.FPPFluctuations.Record.Basic

/-!
# Selected records for the usable-scale argument

Keep a parity class of the dyadic indices from Corollary `many`. The resulting records
are separated by a factor two. The scale estimates are uniform over the entire range of
record lengths in the corollary, once the logarithmic factor is fixed.
-/

public section

open IsotropicVariance IsotropicVariance.Paper
open Filter FPPFluctuations.BoundJ FPPFluctuations.Exp FPPFluctuations.Record FPPFluctuations.Slab

namespace FPPFluctuations.Usable

universe u

/-- A largest parity class retains at least half the indices and has gaps of at least two. -/
private theorem exists_dyadic_index_subset (S : Finset ℕ) :
    ∃ T : Finset ℕ, T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ j ∈ T, ∀ j' ∈ T, j < j' → j + 2 ≤ j' := by
  let E := S.filter fun j => j % 2 = 0
  let O := S.filter fun j => j % 2 ≠ 0
  have hcard : E.card + O.card = S.card :=
    S.card_filter_add_card_filter_not (fun j => j % 2 = 0)
  by_cases h : O.card ≤ E.card
  · refine ⟨E, Finset.filter_subset _ _, by omega, ?_⟩
    intro j hj j' hj' hjj'
    have hEven := (Finset.mem_filter.mp hj).2
    have hEven' := (Finset.mem_filter.mp hj').2
    omega
  · refine ⟨O, Finset.filter_subset _ _, by omega, ?_⟩
    intro j hj j' hj' hjj'
    have hOdd := (Finset.mem_filter.mp hj).2
    have hOdd' := (Finset.mem_filter.mp hj').2
    omega

/-- **USABLE-s** (l.666–668): a deterministic list of records, one per retained dyadic interval,
of size at least `c_I log h`. From `Many.many_of_growth` (with `PolyLower.qScale_ge_of_condS`),
keeping the larger parity class of dyadic indices so that `s < s' → 2s ≤ s'`. -/
theorem exists_isSelected_of_growth (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C) :
    ∃ c_I h₀ : ℝ, 0 < c_I ∧ ∀ h : ℝ, h₀ ≤ h →
      ∃ I : Finset ℝ, IsSelected X h I ∧ c_I * Real.log h ≤ I.card := by
  classical
  obtain ⟨C, _hC, hR⟩ := hgrowth
  obtain ⟨c, n₀, hc, hlow⟩ := PolyLower.qScale_ge_of_condS m M X hnorm hm hX hS
  have hM : X.IsUpperBound M := fun ω x => (hX ω x).2
  obtain ⟨c₀, h₀, hc₀, hmany⟩ := Many.many_of_growth X hM hR hc hlow
  refine ⟨c₀ / 3, h₀, div_pos hc₀ (by norm_num), ?_⟩
  intro h hh
  obtain ⟨S, hScard, hSrec⟩ := hmany h hh
  obtain ⟨T, hTS, hTcard, hgap⟩ := exists_dyadic_index_subset S
  choose s hslo hshi hsrec using fun j : {j // j ∈ T} => (hSrec j (hTS j.property)).2.2
  have hsep {j j' : {j // j ∈ T}} (hjj' : j < j') : 2 * s j < s j' := by
    calc
      2 * s j ≤ 2 * (2 : ℝ) ^ ((j : ℕ) + 1) :=
        mul_le_mul_of_nonneg_left (hshi j) (by norm_num)
      _ = (2 : ℝ) ^ ((j : ℕ) + 2) := (pow_succ' (2 : ℝ) ((j : ℕ) + 1)).symm
      _ ≤ (2 : ℝ) ^ (j' : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (hgap j j.property j' j'.property hjj')
      _ < s j' := hslo j'
  have hsMono : StrictMono s := by
    intro j j' hjj'
    have hpos : 0 < s j := (by positivity : 0 < (2 : ℝ) ^ (j : ℕ)).trans (hslo j)
    exact (le_mul_of_one_le_left hpos.le (by norm_num)).trans_lt (hsep hjj')
  refine ⟨T.attach.image s, ⟨?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    have hbounds := hSrec j (hTS j.property)
    exact ⟨hsrec j, hbounds.1.trans (hslo j).le, (hshi j).trans hbounds.2.1⟩
  · intro r hr r' hr' hrr'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hr'
    exact (hsep (hsMono.lt_iff_lt.mp hrr')).le
  · rw [Finset.card_image_of_injective _ hsMono.injective, Finset.card_attach]
    have hTcard' : (S.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hTcard
    rw [div_mul_eq_mul_div]
    linarith only [hScard, hTcard', Nat.cast_nonneg (α := ℝ) T.card]

/-- At sufficiently large allowances the ceiling of the logarithmic factor
is positive and at most `ε * h^2000`. -/
private theorem unitsK_bounds_of_large {ε A h : ℝ} (hε : 0 < ε) (hA : 1 ≤ A)
    (he : Real.exp 1 ≤ h) (hlarge : (A + 1) / ε ≤ h) :
    1 ≤ h ∧ (1 : ℝ) ≤ unitsK A h ∧ (unitsK A h : ℝ) ≤ ε * h ^ (2000 : ℝ) := by
  have hh : 1 < h := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le he
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hlog : 0 < A * Real.log h := mul_pos (zero_lt_one.trans_le hA) (Real.log_pos hh)
  have hk : (1 : ℝ) ≤ unitsK A h := by
    have hkpos : 0 < unitsK A h := Nat.ceil_pos.mpr hlog
    exact_mod_cast (show 1 ≤ unitsK A h from hkpos)
  refine ⟨hh.le, hk, ?_⟩
  calc
    (unitsK A h : ℝ) ≤ A * Real.log h + 1 := (Nat.ceil_lt_add_one hlog.le).le
    _ ≤ A * h + h := add_le_add
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (zero_lt_one.trans hh) |>.trans
        (sub_le_self h zero_le_one)) hA0) hh.le
    _ = (A + 1) * h := by rw [add_mul, one_mul]
    _ ≤ (h * ε) * h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hlarge) (by positivity)
    _ = ε * h ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    _ ≤ ε * h ^ (2000 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num)) hε.le

/-- **USABLE-s** (l.509, l.518, l.712): at the scales `s ∈ [h^100, h^4000]`, `h = o(H)`,
`H = o(ℓ)` and `ℓ = o(h^6000)` uniformly once `A_*` is fixed. From `Many.le_envelope_of_condS`
(`R(s) ≥ K h`) and `Record.tendsto_envelope_div` (`R(s) = o(s)`). -/
theorem selected_small_of_condS (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M) :
    ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 1 ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
    ∀ s : ℝ, h ^ (100 : ℝ) ≤ s → s ≤ h ^ (4000 : ℝ) →
      1 ≤ h ∧ h ≤ ε * (unitsK A h * envelope X s) ∧
        unitsK A h * envelope X s ≤ ε * (unitsK A h * s) ∧
        unitsK A h * s ≤ ε * h ^ (6000 : ℝ) := by
  intro ε hε A hA
  obtain ⟨hR, hlower⟩ := Many.le_envelope_of_condS m M X hnorm hm hX hS (1 / ε)
  obtain ⟨s₀, hupper⟩ := eventually_atTop.1
    ((tendsto_envelope_div X hnorm hm hX).eventually (gt_mem_nhds hε))
  refine ⟨max (max (Real.exp 1) ((A + 1) / ε)) (max hR s₀), ?_⟩
  intro h hh s hslo hshi
  have hhleft := (le_max_left _ _).trans hh
  have hhright := (le_max_right _ _).trans hh
  obtain ⟨hh₁, hk₁, hkupper⟩ :=
    unitsK_bounds_of_large hε hA ((le_max_left _ _).trans hhleft) ((le_max_right _ _).trans hhleft)
  have hhpow : h ≤ h ^ (100 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hh₁ (by norm_num : (1 : ℝ) ≤ 100))
  have hhs := hhpow.trans hslo
  have hspos : 0 < s := (zero_lt_one.trans_le hh₁).trans_le hhs
  have hRlower := hlower h ((le_max_left _ _).trans hhright) s hslo
  rw [one_div, inv_mul_eq_div] at hRlower
  have hRnonneg : 0 ≤ envelope X s :=
    (div_nonneg (zero_le_one.trans hh₁) hε.le).trans hRlower
  have hRupper : envelope X s ≤ ε * s :=
    (div_lt_iff₀ hspos).mp (hupper s (((le_max_right _ _).trans hhright).trans hhs)) |>.le
  have hk0 : (0 : ℝ) ≤ unitsK A h := zero_le_one.trans hk₁
  refine ⟨hh₁, ?_, ?_, ?_⟩
  · calc
      h ≤ ε * envelope X s := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hRlower
      _ ≤ ε * (unitsK A h * envelope X s) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hRnonneg hk₁) hε.le
  · calc
      unitsK A h * envelope X s ≤ unitsK A h * (ε * s) :=
        mul_le_mul_of_nonneg_left hRupper hk0
      _ = ε * (unitsK A h * s) := by rw [mul_left_comm]
  · calc
      unitsK A h * s ≤ (ε * h ^ (2000 : ℝ)) * h ^ (4000 : ℝ) :=
        mul_le_mul hkupper hshi hspos.le (by positivity)
      _ = ε * h ^ (6000 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hh₁)]
        norm_num

end FPPFluctuations.Usable
