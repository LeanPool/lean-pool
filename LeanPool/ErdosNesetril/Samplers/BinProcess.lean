/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.ModEq
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp
public import LeanPool.ErdosNesetril.Rounding.Reindex
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.WithBot
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Data.Fintype.Powerset

/-! The shifted bins of Section 4.2. We use the period kq and gap q. -/

@[expose] public section

/- EN.Samplers.BinWindows -/
section


namespace EN.Samplers

/-- Left endpoint of a logarithmic bin when the spacing between shifts is q. -/
noncomputable def binLeft {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ) : ℝ :=
  ((k : ℝ) * (z : ℝ) + (j.val : ℝ)) * q

/-- Right endpoint. Successive bins within a shift have a gap of size q. -/
noncomputable def binRight {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ) : ℝ :=
  binLeft q j z + ((k : ℝ) - 1) * q

/-- The continuous taper from zero at the endpoints to one in the interior. -/
noncomputable def binTaper {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ) (y : ℝ) : ℝ :=
  max (min 1 (min (y - binLeft q j z) (binRight q j z - y))) 0

/-- Weight used by the bin process. -/
noncomputable def taperedWeight {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ) (w : ℝ) : ℝ :=
  w * binTaper q j z (Real.log w)

theorem taperedWeight_continuousOn {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ) :
    ContinuousOn (taperedWeight q j z) (Set.Ioi (0 : ℝ)) := by
  unfold taperedWeight binTaper
  have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    fun x hx => (Real.continuousAt_log (ne_of_gt hx)).continuousWithinAt
  exact continuous_id.continuousOn.mul (ContinuousOn.inf continuousOn_const
    ((hlog.sub continuousOn_const).inf (continuousOn_const.sub hlog)) |>.sup continuousOn_const)

theorem taperedWeight_nonneg {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ taperedWeight q j z w := mul_nonneg hw (le_max_right _ _)

theorem taperedWeight_le {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ) {w : ℝ} (hw : 0 ≤ w) :
    taperedWeight q j z w ≤ w := by
  have h : binTaper q j z (Real.log w) ≤ 1 := max_le (min_le_left _ _) zero_le_one
  exact (mul_le_mul_of_nonneg_left h hw).trans_eq (mul_one _)

theorem taperedWeight_pos_iff {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ) {w : ℝ} (hw : 0 < w) :
    0 < taperedWeight q j z w ↔ binLeft q j z < Real.log w ∧ Real.log w < binRight q j z := by
  simp [taperedWeight, binTaper, hw, lt_min_iff, sub_pos]

theorem taperedWeight_eq_full {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ) {w : ℝ}
    (hL : binLeft q j z + 1 ≤ Real.log w) (hR : Real.log w + 1 ≤ binRight q j z) :
    taperedWeight q j z w = w := by
  unfold taperedWeight binTaper
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_left zero_le_one, mul_one]

theorem bin_gap {k : ℕ} (q : ℝ) (hq : 0 ≤ q) (j : Fin k) {z z' : ℤ} (h : z < z') :
    binRight q j z + q ≤ binLeft q j z' := by
  have hz : (z : ℝ) + 1 ≤ (z' : ℝ) := by exact_mod_cast (show z + 1 ≤ z' by omega)
  have hmul := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hmul' := mul_le_mul_of_nonneg_right (add_le_add_left hmul (j.val : ℝ)) hq
  unfold binRight binLeft
  linarith only [hmul', show
    ((k : ℝ) * ((z : ℝ) + 1) + (j.val : ℝ)) * q =
      ((k : ℝ) * (z : ℝ) + (j.val : ℝ)) * q + ((k : ℝ) - 1) * q + q by ring]

theorem taperedWeight_unique_bin {k : ℕ} (q : ℝ) (hq : 0 ≤ q) (j : Fin k) {z z' : ℤ}
    {w : ℝ} (hw : 0 < w) (h : 0 < taperedWeight q j z w) (h' : 0 < taperedWeight q j z' w) :
    z = z' := by
  obtain ⟨hL, hR⟩ := (taperedWeight_pos_iff q j z hw).mp h
  obtain ⟨hL', hR'⟩ := (taperedWeight_pos_iff q j z' hw).mp h'
  rcases lt_trichotomy z z' with hlt | he | hgt
  · linarith only [bin_gap q hq j hlt, hR, hL', hq]
  · exact he
  · linarith only [bin_gap q hq j hgt, hR', hL, hq]

theorem taperedWeight_bounds {k : ℕ} (q : ℝ) (j : Fin k) (z : ℤ)
    {w : ℝ} (hw : 0 < w) (h : 0 < taperedWeight q j z w) :
    w ≤ Real.exp (binRight q j z) ∧
      Real.exp (binRight q j z) ≤ Real.exp (((k : ℝ) - 1) * q) * w := by
  obtain ⟨hL, hR⟩ := (taperedWeight_pos_iff q j z hw).mp h
  constructor
  · exact Real.le_exp_of_log_le hR.le
  · unfold binRight
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL.le |>.trans_eq (Real.exp_log hw))
      (Real.exp_nonneg _)

theorem taperedWeight_separation {k : ℕ} (q : ℝ) (hq : 0 ≤ q) (j : Fin k) {z z' : ℤ}
    {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w') (hz : z < z')
    (h : 0 < taperedWeight q j z w) (h' : 0 < taperedWeight q j z' w') :
    Real.exp q * w ≤ w' := by
  obtain ⟨_, hR⟩ := (taperedWeight_pos_iff q j z hw).mp h
  obtain ⟨hL', _⟩ := (taperedWeight_pos_iff q j z' hw').mp h'
  have he : q + Real.log w ≤ Real.log w' := by linarith only [bin_gap q hq j hz, hR, hL']
  simpa only [Real.exp_add, Real.exp_log hw, Real.exp_log hw'] using Real.exp_le_exp.mpr he

open Classical in
theorem centered_bin_full_weights {k : ℕ} (hk : 3 < k) (q : ℝ) (hq : 1 ≤ q)
    (w : ℝ) (_hw : 0 < w) :
    (k - 3) ≤ (Finset.univ.filter fun j : Fin k => ∃ z, taperedWeight q j z w = w).card := by
  classical
  let H : Finset ℕ := Finset.Icc 1 (k - 3)
  let b : ℤ := ⌊Real.log w / q⌋
  have hk₀ : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  have hq₀ : 0 < q := by linarith
  let j (i : ℕ) : Fin k := ⟨((b - (i : ℤ)) % (k : ℤ)).toNat,
    by
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg _ hk₀.ne')]
      exact Int.emod_lt_of_pos _ hk₀⟩
  let z (i : ℕ) : ℤ := (b - (i : ℤ)) / (k : ℤ)
  have hj (i : ℕ) : ((j i).val : ℤ) = (b - (i : ℤ)) % (k : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hk₀.ne')
  have hJ : Set.InjOn j H := by
    intro a ha b' hb' h
    have ha' : 1 ≤ a ∧ a ≤ k - 3 := Finset.mem_Icc.mp ha
    have hb'' : 1 ≤ b' ∧ b' ≤ k - 3 := Finset.mem_Icc.mp hb'
    have hmod : (b - (a : ℤ)) % (k : ℤ) = (b - (b' : ℤ)) % (k : ℤ) := by rw [← hj, ← hj, h]
    have eq₀ : (a : ℤ) % (k : ℤ) = (b' : ℤ) % (k : ℤ) := (Int.emod_sub_cancel_left b).mp hmod
    rw [Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ (a : ℤ)) (by omega),
      Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ (b' : ℤ)) (by omega)] at eq₀
    exact_mod_cast eq₀
  have hcovered (i : ℕ) (hi : i ∈ H) : taperedWeight q (j i) (z i) w = w := by
    have hi' := Finset.mem_Icc.mp hi
    have heq : (k : ℤ) * z i + ((j i).val : ℤ) = b - (i : ℤ) := by
      rw [hj]
      exact Int.mul_ediv_add_emod _ _
    have heq' : (k : ℝ) * (z i : ℝ) + ((j i).val : ℝ) = (b : ℝ) - (i : ℝ) := by exact_mod_cast heq
    have hL := (le_div_iff₀ hq₀).mp (Int.floor_le (Real.log w / q))
    have hR := (div_lt_iff₀ hq₀).mp (Int.lt_floor_add_one (Real.log w / q))
    change (b : ℝ) * q ≤ Real.log w at hL
    change Real.log w < ((b : ℝ) + 1) * q at hR
    have hi₀ : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi'.1
    have hi₁ : (i : ℝ) + 3 ≤ k := by exact_mod_cast (show i + 3 ≤ k by omega)
    have hineq := mul_le_mul_of_nonneg_right hi₀ hq₀.le
    have hineq' := mul_le_mul_of_nonneg_right hi₁ hq₀.le
    apply taperedWeight_eq_full q _ _
    · unfold binLeft
      rw [heq']
      nlinarith only [hL, hineq, hq]
    · unfold binRight binLeft
      rw [heq']
      nlinarith only [hR, hineq', hq]
  have hsub : H.image j ⊆ Finset.univ.filter (fun a : Fin k => ∃ z, taperedWeight q a z w = w) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z i, hcovered i hi⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hJ] at hh
  simpa [H, Nat.card_Icc] using hh

end EN.Samplers
end

/- EN.Samplers.SamplerParameters -/
section
/- Uniform constants and the choice of the number of finite slots. -/

namespace EN.Samplers

open Filter

/-- Uniform parameters of the sampler in Sections 4.2–4.4. -/
structure SamplerParameters (Λ K : ℝ) where
  /-- The cap used in the damping rule for each bin. -/
  cap : ℝ
  /-- The spacing of successive weight bins on the logarithmic scale. -/
  spacing : ℝ
  /-- The number of shifted weight-bin systems. -/
  shifts : ℕ
  /-- The time horizon of the bin process. -/
  duration : ℝ
  /-- The neighbourhood radius used for the local sampling rule. -/
  radius : ℕ
  /-- The permitted error from discretizing the bin process into slots. -/
  slotError : ℝ
  /-- The guaranteed lower bound on the scaled sampling gain. -/
  gain : ℝ
  cap_pos : 0 < cap
  spacing_one : 1 ≤ spacing
  shifts_gt : 3 < shifts
  duration_pos : 0 < duration
  slotError_pos : 0 < slotError
  gain_gt : 1 / K < gain
  correction_nonneg : 0 ≤ 1 - 2 * cap / Real.exp spacing
  gain_le : gain ≤
    (1 - 2 * cap / Real.exp spacing) *
      ((2 * (((shifts - 3 : ℕ) : ℝ) / shifts) -
        12 * cap * Real.exp (((shifts : ℝ) - 1) * spacing) / duration - slotError) /
        (Λ + 36 / cap)) -
      2 * duration * (4 * duration)^radius / ((radius + 1).factorial : ℝ)

/-- Choose the parameters with slack in the desired weighted gain. -/
theorem exists_samplerParameters (Λ K : ℝ) (hΛ : 0 < Λ) (hK : Λ / 2 < K) :
    Nonempty (SamplerParameters Λ K) := by
  have hK₀ : 0 < K := (by positivity : 0 < Λ / 2).trans hK
  have hlt : 1 / K < 2 / Λ := by
    apply (div_lt_div_iff₀ hK₀ hΛ).mpr
    linarith only [hK]
  let g := (1 / K + 2 / Λ) / 2
  have hg : 1 / K < g := by unfold g; linarith only [hlt]
  have hg' : g < 2 / Λ := by unfold g; linarith only [hlt]
  have hg₀ : 0 < g := (by positivity : 0 < 1 / K).trans hg
  have h₂ : 0 < 2 - Λ * g := by
    have h := (lt_div_iff₀ hΛ).mp hg'
    linarith only [h]
  let b := 6 + g + Λ
  let δ := min (1 / 4) ((2 - Λ * g) / (2 * b))
  have hb : 0 < b := by unfold b; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos h₂ (by positivity))
  have hδ₁ : δ ≤ 1 / 4 := min_le_left _ _
  have hδb : δ * b ≤ (2 - Λ * g) / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * b)).mp
      (min_le_right (1 / 4 : ℝ) ((2 - Λ * g) / (2 * b)))
    nlinarith only [h]
  let C := 1 + 36 / δ
  have hC : 0 < C := by unfold C; positivity
  have hC' : 36 / C ≤ δ := (div_le_iff₀ hC).mpr (by
    have hh := (div_mul_cancel₀ (36 : ℝ) hδ.ne')
    unfold C
    nlinarith only [hh, hδ])
  let q := max 1 (Real.log (2 * C / δ))
  have hq : 1 ≤ q := le_max_left _ _
  have hq' : 2 * C / Real.exp q ≤ δ := by
    have he : 2 * C / δ ≤ Real.exp q := Real.le_exp_of_log_le (le_max_right _ _)
    exact (div_le_iff₀ (Real.exp_pos q)).mpr (by simpa [mul_comm δ] using (div_le_iff₀ hδ).mp he)
  obtain ⟨k, hk⟩ := exists_nat_gt (max 4 (6 / δ))
  have hk₀ : 4 < k := by exact_mod_cast (lt_of_le_of_lt (le_max_left (4 : ℝ) (6 / δ)) hk)
  have hk' : 6 / (k : ℝ) ≤ δ := by
    have h := (le_max_right (4 : ℝ) (6 / δ)).trans hk.le
    exact (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k))).mpr
      (by simpa [mul_comm δ] using (div_le_iff₀ hδ).mp h)
  let R := Real.exp (((k : ℝ) - 1) * q)
  have hR : 0 < R := Real.exp_pos _
  let T := 1 + 12 * C * R / δ
  have hT : 0 < T := by unfold T; positivity
  have hT' : 12 * C * R / T ≤ δ := (div_le_iff₀ hT).mpr (by
    have hh := div_mul_cancel₀ (12 * C * R) hδ.ne'
    unfold T
    nlinarith only [hh, hδ])
  have hTail : Tendsto (fun x : ℕ => 2 * T * ((4 * T)^x / (x.factorial : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (FloorSemiring.tendsto_pow_div_factorial_atTop (4 *
      T)).const_mul (2 * T)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hTail.eventually_lt_const hδ)
  have hl : 2 * T * (4 * T)^L / ((L + 1).factorial : ℝ) ≤ δ := by
    have hBase := (hL L le_rfl).le
    have hFact : (L.factorial : ℝ) ≤ ((L + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ L)
    calc
      _ = 2 * T * ((4 * T)^L / ((L + 1).factorial : ℝ)) := by ring
      _ ≤ 2 * T * ((4 * T)^L / (L.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
          (by exact_mod_cast Nat.factorial_pos L) hFact) (by positivity)
      _ ≤ _ := hBase
  refine ⟨⟨C, q, k, T, L, δ, g, hC, hq, by omega, hT, hδ, hg, by linarith only [hq', hδ₁], ?_⟩⟩
  have hkcast : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := Nat.cast_sub (by omega)
  have hkR : 0 < (k : ℝ) := by positivity
  have hCover : 2 - δ ≤ 2 * (((k - 3 : ℕ) : ℝ) / (k : ℝ)) := by
    rw [hkcast, sub_div, div_self hkR.ne']
    linarith only [hk', show (6 : ℝ) / k = 2 * (3 / (k : ℝ)) by ring]
  let B := 2 * (((k - 3 : ℕ) : ℝ) / (k : ℝ)) - 12 * C * R / T - δ
  have hB : 2 - 3 * δ ≤ B := by unfold B; linarith only [hCover, hT']
  have hB₀ : 0 ≤ 2 - 3 * δ := by linarith only [hδ₁]
  have hDen : 0 < Λ + 36 / C := by positivity
  have hProd : (1 - δ) * ((2 - 3 * δ) / (Λ + δ)) ≤
      (1 - 2 * C / Real.exp q) * (B / (Λ + 36 / C)) := by
    apply mul_le_mul (by linarith only [hq'])
    · exact (div_le_div_of_nonneg_left hB₀ hDen (by linarith only [hC'])).trans
        (div_le_div_of_nonneg_right hB hDen.le)
    · positivity
    · linarith only [hq', hδ₁]
  have hNum : (g + δ) * (Λ + δ) ≤ (1 - δ) * (2 - 3 * δ) := by
    have hδsq : δ^2 ≤ δ := by nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - δ by linarith only [hδ₁])]
    unfold b at hδb
    nlinarith only [hδb, hδsq, h₂, sq_nonneg δ]
  have hQ : g + δ ≤ (1 - δ) * ((2 - 3 * δ) / (Λ + δ)) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr hNum
  change g ≤ (1 - 2 * C / Real.exp q) * (B / (Λ + 36 / C)) -
    2 * T * (4 * T)^L / ((L + 1).factorial : ℝ)
  linarith only [hQ.trans hProd, hl]

/-- The number of slots may depend on the host size. The rule radius and
activation bound are independent of this number. -/
theorem exists_slot_count (N C T ε Λ n : ℝ) (hN : 0 < N) (hC : 0 < C)
    (hT : 0 < T) (hε : 0 < ε) (L : ℕ) :
    ∃ m : ℕ, L + 1 ≤ m ∧
      0 < T / (m : ℝ) ∧ T / (m : ℝ) ≤ C ∧ T / (m : ℝ) ≤ N ∧
      (m : ℝ) * (Λ * N * n * ((T / (m : ℝ)) / N)^2 +
        (n + 1) * 12 * (n^2 * ((T / (m : ℝ)) / N)^2)) ≤ ε := by
  let B := (Λ * N * n + (n + 1) * 12 * n^2) * (T / N)^2
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((L : ℝ) + 1) (max (T / C) (max (T / N) (B / ε))))
  have hLm : L + 1 ≤ m := by
    have h := (le_max_left ((L : ℝ) + 1) _).trans hm.le
    exact_mod_cast h
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmc := (le_max_left (T / C) _).trans ((le_max_right ((L : ℝ) + 1) _).trans hm.le)
  have hmn := (le_max_left (T / N) _).trans ((le_max_right (T / C) _).trans
    ((le_max_right ((L : ℝ) + 1) _).trans hm.le))
  have hmε := (le_max_right (T / N) (B / ε)).trans ((le_max_right (T / C) _).trans
    ((le_max_right ((L : ℝ) + 1) _).trans hm.le))
  refine ⟨m, hLm, div_pos hT hm₀, (div_le_iff₀ hm₀).mpr ?_,
    (div_le_iff₀ hm₀).mpr ?_, ?_⟩
  · simpa [mul_comm C] using (div_le_iff₀ hC).mp hmc
  · simpa [mul_comm N] using (div_le_iff₀ hN).mp hmn
  have he : (m : ℝ) * (Λ * N * n * ((T / (m : ℝ)) / N)^2 +
        (n + 1) * 12 * (n^2 * ((T / (m : ℝ)) / N)^2)) = B / (m : ℝ) := by
    unfold B
    field_simp [hm₀.ne', hN.ne']
  rw [he, div_le_iff₀ hm₀]
  simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hmε

/-- Convert the count of antitone clock tuples into the graph-size
independent factorial error in Section 4.4. -/
theorem slot_tail_bound (N T : ℝ) (hN : 0 < N) (hT : 0 ≤ T) (D m L : ℕ)
    (hD : (D : ℝ) ≤ 2 * N) (hm : L + 1 ≤ m) :
    (D : ℝ)^L * (((m + L).choose (L + 1) : ℝ) * ((T / m) / N)^(L + 1)) ≤
      (2 * T * (4 * T)^L / ((L + 1).factorial : ℝ)) / N := by
  have hCard := Nat.choose_le_pow_div (α := ℝ) (L + 1) (m + L)
  have hM : ((m + L : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast (show m + L ≤ 2 * m by omega)
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hFact : 0 < ((L + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc
    _ ≤ (2 * N)^L * (((2 * (m : ℝ))^(L + 1) / ((L + 1).factorial : ℝ)) *
        ((T / m) / N)^(L + 1)) := by
      have hPow := pow_le_pow_left₀ (Nat.cast_nonneg D) hD L
      have hCount := hCard.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hM _) hFact.le)
      exact mul_le_mul hPow (mul_le_mul_of_nonneg_right hCount (by positivity)) (by positivity)
        (by positivity)
    _ = _ := by
      simp only [mul_pow, div_pow, pow_succ _ L]
      field_simp [hN.ne', hm₀.ne', hFact.ne']
      ring_nf
      rw [Nat.mul_comm L 2, pow_mul]
      norm_num

end EN.Samplers
end

/- EN.Samplers.BinEstimates -/
section
/- Scalar estimates for the slot process in Section 4.3. -/

namespace EN.Samplers

open Finset

/-- The damped weight used to set a vertex's flag probability in one slot. -/
noncomputable def dampedWeight (a N C p : ℝ) : ℝ :=
  a * max (1 - N * p / C) 0

theorem dampedWeight_nonneg {a N C p : ℝ} (ha : 0 ≤ a) :
    0 ≤ dampedWeight a N C p :=
  mul_nonneg ha (le_max_right _ _)

theorem dampedWeight_le {a N C p : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hp : 0 ≤ p) : dampedWeight a N C p ≤ a := by
  simpa only [dampedWeight, mul_one] using mul_le_mul_of_nonneg_left
    (max_le (sub_le_self _ (div_nonneg (mul_nonneg hN hp) hC)) zero_le_one) ha

theorem dampedWeight_drop_le {a N C p q : ℝ} (ha : 0 ≤ a)
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hpq : p ≤ q) :
    dampedWeight a N C p - dampedWeight a N C q ≤ (N / C) * a * (q - p) := by
  have hle : N * p / C ≤ N * q / C :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpq hN) hC
  have hd : max (1 - N * p / C) 0 - max (1 - N * q / C) 0 ≤
      N * q / C - N * p / C := by
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · linarith only [le_max_left (1 - N * q / C) (0 : ℝ)]
    · linarith only [le_max_right (1 - N * q / C) (0 : ℝ), hle]
  calc
    dampedWeight a N C p - dampedWeight a N C q =
        a * (max (1 - N * p / C) 0 - max (1 - N * q / C) 0) := by
          simp only [dampedWeight, mul_sub]
    _ ≤ a * (N * q / C - N * p / C) := mul_le_mul_of_nonneg_left hd ha
    _ = (N / C) * a * (q - p) := by ring

theorem dampedWeight_ge_half {a N C p : ℝ} (ha : 0 ≤ a) (hN : 0 < N) (hC : 0 < C)
    (hp : p ≤ C / (2 * N)) : a / 2 ≤ dampedWeight a N C p := by
  have h : N * p / C ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hC).mpr
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * N)).mp hp
    linarith only [h']
  calc
    a / 2 = a * (1 / 2) := by ring
    _ ≤ dampedWeight a N C p := mul_le_mul_of_nonneg_left
      ((show (1 : ℝ) / 2 ≤ 1 - N * p / C by linarith).trans (le_max_left _ _)) ha

theorem flagProb_le_budget {a N C U p h : ℝ} (haU : a ≤ U)
    (hN : 0 < N) (hC : 0 < C) (hU : 0 < U) (hh : 0 ≤ h)
    (hp : p ≤ C / N) :
    h * dampedWeight a N C p / (N * U) ≤ (h / C) * (C / N - p) := by
  have hp' := (le_div_iff₀ hN).mp hp
  have hcap : 0 ≤ 1 - N * p / C := by
    rw [sub_nonneg, div_le_iff₀ hC]
    linarith only [hp']
  have hle : dampedWeight a N C p ≤ U * (1 - N * p / C) := by
    rw [dampedWeight, max_eq_left hcap]
    exact mul_le_mul_of_nonneg_right haU hcap
  calc
    h * dampedWeight a N C p / (N * U) ≤ h * (U * (1 - N * p / C)) / (N * U) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hh) (by positivity)
    _ = (h / C) * (C / N - p) := by field_simp

/-- When probability increments are bounded by the flag rate, damping
keeps all marginal probabilities below the bin cap. -/
theorem slot_probability_le_cap {a N C U p q h : ℝ}
    (haU : a ≤ U) (hN : 0 < N) (hC : 0 < C) (hU : 0 < U)
    (hh : 0 ≤ h) (hhC : h ≤ C) (hp : p ≤ C / N)
    (hinc : q - p ≤ h * dampedWeight a N C p / (N * U)) :
    q ≤ C / N := by
  have hr := hinc.trans (flagProb_le_budget haU hN hC hU hh hp)
  have hmul := mul_le_mul_of_nonneg_right ((div_le_one hC).mpr hhC) (sub_nonneg.mpr hp)
  rw [one_mul] at hmul
  linarith only [hr, hmul]

/-- The terminal term for a vertex whose probability is at least half the cap. -/
theorem terminal_high {a w b p N C : ℝ} (ha : 0 ≤ a) (haw : a ≤ w) (hb : b ≤ 1)
    (hp : C / (2 * N) ≤ p) (hN : 0 < N) (hC : 0 < C) :
    a * b ≤ (2 * N / C) * w * p := by
  have hw := ha.trans haw
  have hprob : 1 ≤ (2 * N / C) * p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hC, one_mul]
    simpa only [mul_comm (2 * N)] using (div_le_iff₀ (by positivity : 0 < 2 * N)).mp hp
  calc
    a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb ha
    _ ≤ w := by simpa using haw
    _ = w * 1 := by ring
    _ ≤ w * ((2 * N / C) * p) := mul_le_mul_of_nonneg_left hprob hw
    _ = (2 * N / C) * w * p := by ring

/-- When the final acceptance probability is below half the cap, the
terminal weight is bounded using the availability at the final slot. -/
theorem terminal_low {a b p N C U T : ℝ} (hN : 0 < N) (hU : 0 < U) (hT : 0 < T)
    (hp : p ≤ C / (2 * N)) (htrial : T * a * b / (2 * N * U) ≤ p) :
    a * b ≤ C * U / T := by
  apply (le_div_iff₀ hT).mpr
  have h := htrial.trans hp
  have h' := (div_le_iff₀ (by positivity : 0 < 2 * N * U)).mp h
  have he : C / (2 * N) * (2 * N * U) = C * U := by
    field_simp
  rw [he] at h'
  nlinarith only [h']

/-- Summing slot estimates over the duration of a bin, then bounding
the terminal potential, gives its weighted gain. -/
theorem bin_gain_of_slot_bounds {V : Type*} [Fintype V]
    (Z : Finset V) (w a : V → ℝ) (p b : ℕ → V → ℝ) (Ψ : ℕ → ℝ)
    (m : ℕ) (N C B Λ R U T err : ℝ)
    (hN : 0 < N) (hC : 0 < C) (hB : 0 ≤ B) (hU : 0 < U) (hT : 0 < T)
    (ha : ∀ v ∈ Z, 0 ≤ a v ∧ a v ≤ w v ∧ U ≤ R * w v)
    (hw : ∀ v, 0 ≤ w v) (hp₀ : ∀ v, p 0 v = 0) (hp : ∀ v, 0 ≤ p m v)
    (hb : ∀ v, b m v ≤ 1)
    (hInitial : 2 * (∑ v, a v) ≤ Ψ 0)
    (hTerminal : Ψ m ≤ B * ∑ v ∈ Z, a v * b m v)
    (hTrial : ∀ v ∈ Z, p m v < C / (2 * N) → T * a v * b m v / (2 * N * U) ≤ p m v)
    (hDrop : ∀ i < m, Ψ i - Ψ (i + 1) ≤ (Λ + B / C) * N *
      ((∑ v, w v * p (i + 1) v) - ∑ v, w v * p i v) + err) :
    2 * (∑ v, a v) - (B * C * R / T * (∑ v ∈ Z, w v) + (m : ℝ) * err)
      ≤ (Λ + 3 * B / C) * N * ∑ v, w v * p m v := by
  let q (i : ℕ) := ∑ v, w v * p i v
  have hq₀ : q 0 = 0 := by simp [q, hp₀]
  have hTel : Ψ 0 - Ψ m ≤ (Λ + B / C) * N * q m + (m : ℝ) * err := by
    have he := Finset.sum_le_sum (s := Finset.range m)
      (fun i hi => hDrop i (Finset.mem_range.mp hi))
    change (∑ i ∈ Finset.range m, (Ψ i - Ψ (i + 1))) ≤
      (∑ i ∈ Finset.range m, ((Λ + B / C) * N * (q (i + 1) - q i) + err)) at he
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq₀, sub_zero] at he
    have hId : (∑ i ∈ Finset.range m, (Ψ i - Ψ (i + 1))) = Ψ 0 - Ψ m := by
      calc
        _ = -(∑ i ∈ Finset.range m, (Ψ (i + 1) - Ψ i)) := by
          rw [← Finset.sum_neg_distrib]
          simp only [neg_sub]
        _ = _ := by rw [Finset.sum_range_sub, neg_sub]
    rw [hId] at he
    exact he
  have hZ (v : V) (hv : v ∈ Z) : a v * b m v ≤
      C * R / T * w v + (2 * N / C) * (w v * p m v) := by
    have ha₀ := (ha v hv).1
    have haw := (ha v hv).2.1
    have hUw := (ha v hv).2.2
    have hcr : 0 ≤ C * R / T * w v := by
      have h : 0 ≤ R * w v := hU.le.trans hUw
      rw [div_mul_eq_mul_div, mul_assoc]
      positivity
    have hnp := mul_nonneg (show 0 ≤ 2 * N / C by positivity) (mul_nonneg (hw v) (hp v))
    by_cases hvp : p m v < C / (2 * N)
    · have hlow := terminal_low hN hU hT hvp.le (hTrial v hv hvp)
      have hru := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUw hC.le) hT.le
      calc
        a v * b m v ≤ C * U / T := hlow
        _ ≤ C * R / T * w v := by simpa only [div_mul_eq_mul_div, mul_assoc] using hru
        _ ≤ _ := le_add_of_nonneg_right hnp
    · have hhigh := terminal_high ha₀ haw (hb v) (le_of_not_gt hvp) hN hC
      rw [mul_assoc] at hhigh
      exact hhigh.trans (le_add_of_nonneg_left hcr)
  have hSum := Finset.sum_le_sum hZ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  have hSub : (∑ v ∈ Z, w v * p m v) ≤ q m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ =>
      mul_nonneg (hw v) (hp v))
  have hWeighted := mul_le_mul_of_nonneg_left hSub (show 0 ≤ 2 * N / C by positivity)
  have hB' := hTerminal.trans (mul_le_mul_of_nonneg_left
    (hSum.trans (add_le_add_right hWeighted _)) hB)
  calc
    2 * (∑ v, a v) - (B * C * R / T * (∑ v ∈ Z, w v) + (m : ℝ) * err) ≤
        (Λ + B / C) * N * q m + B * (2 * N / C) * q m := by
          ring_nf at hInitial hTel hB' ⊢
          linarith only [hInitial, hTel, hB']
    _ = _ := by unfold q; ring

end EN.Samplers
end

/- EN.Samplers.Greedy -/
section
/- The greedy acceptance and the decreasing paths in Section 4.4. -/

namespace EN.Samplers

open Rounding

variable {V : Type*} (X : SimpleGraph V)

/-- A vertex is accepted if it is eligible and no earlier neighbour is accepted. -/
def accepted (eligible : V → Prop) (key : V → ℕ) : V → Prop :=
  (measure key).wf.fix fun v decideEarlier =>
    eligible v ∧ ∀ u, X.Adj v u → ∀ h : key u < key v, ¬decideEarlier u h

theorem accepted_iff (eligible : V → Prop) (key : V → ℕ) (v : V) :
    accepted X eligible key v ↔
      eligible v ∧ ∀ u, X.Adj v u → key u < key v → ¬accepted X eligible key u := by
  conv_lhs => unfold accepted; rw [WellFounded.fix_eq]
  rfl

theorem accepted_independent {eligible : V → Prop} {key : V → ℕ} {u v : V}
    (hkey : Function.Injective key) (hu : accepted X eligible key u)
    (hv : accepted X eligible key v) : ¬X.Adj u v := by
  intro h
  have hne := hkey.ne h.ne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (accepted_iff X _ _ _).mp hv |>.2 u h.symm hlt hu
  · exact (accepted_iff X _ _ _).mp hu |>.2 v h hgt hv

/-- A decreasing path of the given length consisting of eligible vertices. -/
def descending (eligible : V → Prop) (key : V → ℕ) (v : V) : ℕ → Prop
  | 0 => eligible v
  | n + 1 => eligible v ∧ ∃ u, X.Adj v u ∧ key u < key v ∧ descending eligible key u n

/-- A vertex is good if it is accepted and starts no decreasing path of length L. -/
def good (eligible : V → Prop) (key : V → ℕ) (v : V) (L : ℕ) : Prop :=
  accepted X eligible key v ∧ ¬descending X eligible key v L

variable [Fintype V] [DecidableEq V] [DecidableRel X.Adj]

omit [Fintype V] in
theorem activeBall_self {S : Finset V} {v : V} (hv : v ∈ S) (n : ℕ) :
    v ∈ activeBall X S v n :=
  (mem_activeBall_iff X S v v n).mpr ⟨.nil, by simp, by simpa using hv⟩

omit [Fintype V] in
theorem activeBall_neighbour_subset {S : Finset V} {v u : V} {n : ℕ}
    (hv : v ∈ S) (h : X.Adj v u) :
    activeBall X S u n ⊆ activeBall X S v (n + 1) := by
  intro z hz
  obtain ⟨p, hp, hS⟩ := (mem_activeBall_iff X S u z n).mp hz
  exact (mem_activeBall_iff X S v z (n + 1)).mpr
    ⟨.cons h p, by simpa using hp, by simpa using And.intro hv hS⟩

omit [Fintype V] in
theorem activeBall_neighbour_eq {S T : Finset V} [Finite V] {v u : V} {n : ℕ}
    (hvS : v ∈ S) (hvT : v ∈ T) (h : X.Adj v u)
    (hball : activeBall X S v (n + 1) = activeBall X T v (n + 1)) :
    activeBall X S u n = activeBall X T u n := by
  let _ := Fintype.ofFinite V
  have step {A B : Finset V} (hv : v ∈ A)
      (hball : activeBall X A v (n + 1) ⊆ activeBall X B v (n + 1)) :
      activeBall X A u n ⊆ activeBall X B u n := by
    intro w hw
    obtain ⟨p, hp, hA⟩ := (mem_activeBall_iff X A u w n).mp hw
    refine (mem_activeBall_iff X B u w n).mpr ⟨p, hp, fun z hz => ?_⟩
    apply activeBall_subset_active (X := X) B v (n + 1)
    apply hball
    apply activeBall_neighbour_subset X hv h
    exact (mem_activeBall_iff X A u z n).mpr
      ⟨p.takeUntil z hz, (p.length_takeUntil_le_length hz).trans hp,
        fun y hy => hA y (p.support_takeUntil_subset_support hz hy)⟩
  exact Finset.Subset.antisymm (step hvS hball.le) (step hvT hball.ge)

omit [Fintype V] in
theorem activeBall_neighbour_mem {S : Finset V} {v u : V} {n : ℕ}
    (hv : v ∈ S) (hu : u ∈ S) (h : X.Adj v u) :
    u ∈ activeBall X S v (n + 1) :=
  activeBall_neighbour_subset X hv h (activeBall_self X hu n)

omit [Fintype V] in
theorem descending_congr [Finite V] (qualified : V → Prop) {S T : Finset V} {v : V}
    {key key' : V → ℕ} {n : ℕ} (hvS : v ∈ S) (hvT : v ∈ T)
    (hball : activeBall X S v n = activeBall X T v n)
    (hkey : ∀ u ∈ activeBall X S v n, key u = key' u) :
    descending X (fun u => u ∈ S ∧ qualified u) key v n ↔
      descending X (fun u => u ∈ T ∧ qualified u) key' v n := by
  let _ := Fintype.ofFinite V
  induction n generalizing v with
  | zero => simp [descending, hvS, hvT]
  | succ n ih =>
    simp only [descending, hvS, hvT, true_and]
    refine and_congr_right' ?_
    have step {A B : Finset V} {k k' : V → ℕ} (hvA : v ∈ A) (hvB : v ∈ B)
        (hball : activeBall X A v (n + 1) = activeBall X B v (n + 1))
        (hkeys : ∀ u ∈ activeBall X A v (n + 1), k u = k' u)
        (hdesc : ∀ u, X.Adj v u → u ∈ A → u ∈ B →
          descending X (fun w => w ∈ A ∧ qualified w) k u n →
            descending X (fun w => w ∈ B ∧ qualified w) k' u n) :
        (∃ u, X.Adj v u ∧ k u < k v ∧ descending X (fun w => w ∈ A ∧ qualified w) k u n) →
        (∃ u, X.Adj v u ∧ k' u < k' v ∧ descending X (fun w => w ∈ B ∧ qualified w) k' u n) := by
      rintro ⟨u, hadj, hlt, hd⟩
      have huA : u ∈ A := by
        cases n with
        | zero => exact hd.1
        | succ n => exact hd.1.1
      have huBall := activeBall_neighbour_mem X hvA huA (n := n) hadj
      have huB := activeBall_subset_active (X := X) B v (n + 1) (hball ▸ huBall)
      exact ⟨u, hadj, by simpa only [hkeys u huBall, hkeys v (activeBall_self X hvA _)] using hlt,
        hdesc u hadj huA huB hd⟩
    constructor
    · apply step hvS hvT hball hkey
      intro u hadj huS huT hu
      exact (ih huS huT (activeBall_neighbour_eq X hvS hvT hadj hball)
        (fun w hw => hkey w (activeBall_neighbour_subset X hvS hadj hw))).mp hu
    · apply step hvT hvS hball.symm (fun u hu => (hkey u (hball.symm ▸ hu)).symm)
      intro u hadj huT huS hu
      exact (ih huS huT (activeBall_neighbour_eq X hvS hvT hadj hball)
        (fun w hw => hkey w (activeBall_neighbour_subset X hvS hadj hw))).mpr hu

omit [Fintype V] in
theorem accepted_congr_of_no_descending [Finite V] (qualified : V → Prop) {S T : Finset V} {v : V}
    {key key' : V → ℕ} {n : ℕ} (hvS : v ∈ S) (hvT : v ∈ T)
    (hball : activeBall X S v n = activeBall X T v n)
    (hkey : ∀ u ∈ activeBall X S v n, key u = key' u)
    (hS : ¬descending X (fun u => u ∈ S ∧ qualified u) key v n)
    (hT : ¬descending X (fun u => u ∈ T ∧ qualified u) key' v n) :
    accepted X (fun u => u ∈ S ∧ qualified u) key v ↔
      accepted X (fun u => u ∈ T ∧ qualified u) key' v := by
  let _ := Fintype.ofFinite V
  induction n generalizing v with
  | zero =>
    rw [accepted_iff, accepted_iff]
    exact ⟨fun h => (hS h.1).elim, fun h => (hT h.1).elim⟩
  | succ n ih =>
    rw [accepted_iff X _ _ v, accepted_iff X _ _ v]
    simp only [hvS, hvT, true_and]
    refine and_congr_right ?_
    intro hvq
    have hroot := hkey v (activeBall_self X hvS (n + 1))
    have step {u : V} (hadj : X.Adj v u) (huS : u ∈ S) (huT : u ∈ T)
        (hlt : key u < key v) (hlt' : key' u < key' v) :
        accepted X (fun w => w ∈ S ∧ qualified w) key u ↔
          accepted X (fun w => w ∈ T ∧ qualified w) key' u := by
      apply ih huS huT (activeBall_neighbour_eq X hvS hvT hadj hball)
        (fun w hw => hkey w (activeBall_neighbour_subset X hvS hadj hw))
      · exact fun h => hS ⟨⟨hvS, hvq⟩, u, hadj, hlt, h⟩
      · exact fun h => hT ⟨⟨hvT, hvq⟩, u, hadj, hlt', h⟩
    constructor
    · intro hall u hadj hlt' hu
      have huT := ((accepted_iff X _ _ u).mp hu).1.1
      have hInT := activeBall_neighbour_mem X hvT huT (n := n) hadj
      have hInS : u ∈ activeBall X S v (n + 1) := hball.symm ▸ hInT
      have huS := activeBall_subset_active S v (n + 1) hInS
      have hlt : key u < key v := by simpa only [hkey u hInS, hroot] using hlt'
      exact hall u hadj hlt ((step hadj huS huT hlt hlt').mpr hu)
    · intro hall u hadj hlt hu
      have huS := ((accepted_iff X _ _ u).mp hu).1.1
      have hInS := activeBall_neighbour_mem X hvS huS (n := n) hadj
      have huT := activeBall_subset_active T v (n + 1) (hball ▸ hInS)
      have hlt' : key' u < key' v := by simpa only [hkey u hInS, hroot] using hlt
      exact hall u hadj hlt' ((step hadj huS huT hlt hlt').mp hu)

omit [Fintype V] in
theorem good_congr [Finite V] (qualified : V → Prop) {S T : Finset V} {v : V}
    {key key' : V → ℕ} {n : ℕ} (hvS : v ∈ S) (hvT : v ∈ T)
    (hball : activeBall X S v n = activeBall X T v n)
    (hkey : ∀ u ∈ activeBall X S v n, key u = key' u) :
    good X (fun u => u ∈ S ∧ qualified u) key v n ↔
      good X (fun u => u ∈ T ∧ qualified u) key' v n := by
  let _ := Fintype.ofFinite V
  have hpath := descending_congr X qualified hvS hvT hball hkey
  unfold good
  rw [and_comm, and_comm (a := accepted X _ key' v), not_congr hpath]
  refine and_congr_right fun hT => ?_
  exact accepted_congr_of_no_descending X qualified hvS hvT hball hkey
    (fun h => hT (hpath.mp h)) hT

end EN.Samplers
end

/- EN.Samplers.ShiftRule -/
section
/- Independence and locality of the rule in Section 4.4. -/

namespace EN.Samplers

open Rounding

variable {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
variable {Z : Type*} [LinearOrder Z]

/-- A vertex is eligible to be accepted with the other active vertices in its bin. -/
def inBin (S : Finset V) (bin : V → WithBot Z) (v : V) (u : V) : Prop :=
  u ∈ S ∧ bin u ≠ ⊥ ∧ bin u = bin v

/-- The second stage of a shift removes good vertices with a good neighbour in a higher bin. -/
noncomputable def shiftOutput (S : Finset V) (bin : V → WithBot Z) (key : V → ℕ) (L : ℕ) :
    Finset V := by
  classical
  exact S.filter fun v => good X (inBin S bin v) key v L ∧
    ∀ u, X.Adj v u → bin v < bin u → ¬good X (inBin S bin u) key u L

omit [DecidableEq V] in
theorem mem_shiftOutput_iff (S : Finset V) (bin : V → WithBot Z) (key : V → ℕ) (L : ℕ) (v : V) :
    v ∈ shiftOutput X S bin key L ↔
      v ∈ S ∧ good X (inBin S bin v) key v L ∧
        ∀ u, X.Adj v u → bin v < bin u → ¬good X (inBin S bin u) key u L := by
  classical
  simp only [shiftOutput, Finset.mem_filter]

omit [DecidableEq V] in
theorem shiftOutput_independent (S : Finset V) (bin : V → WithBot Z)
    {key : V → ℕ} (hkey : Function.Injective key) (L : ℕ) {u v : V}
    (hu : u ∈ shiftOutput X S bin key L) (hv : v ∈ shiftOutput X S bin key L) :
    ¬X.Adj u v := by
  classical
  intro hadj
  rw [mem_shiftOutput_iff] at hu hv
  rcases lt_trichotomy (bin u) (bin v) with h | h | h
  · exact hu.2.2 v hadj h hv.2.1
  · have hv' : accepted X (inBin S bin u) key v := by
      have heq : inBin S bin u = inBin S bin v := by funext w; unfold inBin; rw [h]
      rw [heq]
      exact hv.2.1.1
    exact accepted_independent X hkey hu.2.1.1 hv' hadj
  · exact hv.2.2 u hadj.symm h hu.2.1

theorem shiftOutput_local (bin : V → WithBot Z) {S T : Finset V} {v : V} {key key' : V → ℕ}
    {L : ℕ} (hvS : v ∈ S) (hvT : v ∈ T)
    (hball : activeBall X S v (L + 1) = activeBall X T v (L + 1))
    (hkey : ∀ u ∈ activeBall X S v (L + 1), key u = key' u) :
    v ∈ shiftOutput X S bin key L ↔ v ∈ shiftOutput X T bin key' L := by
  have hmono (A : Finset V) : activeBall X A v L ⊆ activeBall X A v (L + 1) := by
    intro z hz
    obtain ⟨p, hp, hs⟩ := (mem_activeBall_iff X A v z L).mp hz
    exact (mem_activeBall_iff X A v z (L + 1)).mpr ⟨p, hp.trans (Nat.le_succ _), hs⟩
  have hvball : activeBall X S v L = activeBall X T v L := by
    have step {A B : Finset V}
        (hAB : activeBall X A v (L + 1) ⊆ activeBall X B v (L + 1)) :
        activeBall X A v L ⊆ activeBall X B v L := by
      intro z hz
      obtain ⟨p, hp, hA⟩ := (mem_activeBall_iff X A v z L).mp hz
      apply (mem_activeBall_iff X B v z L).mpr
      refine ⟨p, hp, fun w hw => activeBall_subset_active B v (L + 1) (hAB ?_)⟩
      apply (mem_activeBall_iff X A v w (L + 1)).mpr
      exact ⟨p.takeUntil w hw, ((p.length_takeUntil_le_length hw).trans hp).trans (Nat.le_succ _),
        fun a ha => hA a (p.support_takeUntil_subset_support hw ha)⟩
    exact Finset.Subset.antisymm (step hball.le) (step hball.ge)
  rw [mem_shiftOutput_iff, mem_shiftOutput_iff]
  simp only [hvS, hvT, true_and]
  have hGoodRoot : good X (inBin S bin v) key v L ↔ good X (inBin T bin v) key' v L :=
    good_congr X (fun u => bin u ≠ ⊥ ∧ bin u = bin v)
      hvS hvT hvball (fun u hu => hkey u (hmono S hu))
  apply and_congr hGoodRoot
  have hNbr (u : V) (hadj : X.Adj v u) :
      good X (inBin S bin u) key u L ↔ good X (inBin T bin u) key' u L := by
    by_cases huS : u ∈ S
    · have huT := activeBall_subset_active T v (L + 1)
        (hball ▸ activeBall_neighbour_mem X hvS huS (n := L) hadj)
      exact good_congr X (fun w => bin w ≠ ⊥ ∧ bin w = bin u)
        huS huT (activeBall_neighbour_eq X hvS hvT hadj hball)
        (fun w hw => hkey w (activeBall_neighbour_subset X hvS hadj hw))
    · have huT : u ∉ T := fun h => huS (activeBall_subset_active S v (L + 1)
        (hball.symm ▸ activeBall_neighbour_mem X hvT h (n := L) hadj))
      exact ⟨fun h => (huS ((accepted_iff X _ _ u).mp h.1).1.1).elim,
        fun h => (huT ((accepted_iff X _ _ u).mp h.1).1.1).elim⟩
  exact forall_congr' fun u => imp_congr_right fun hadj =>
    imp_congr_right fun _ => not_congr (hNbr u hadj)

variable {M : Type*} [Fintype M]

/-- The deterministic output map of one shift, together with arbitrary
independent activation and mark laws. -/
noncomputable def shiftRule (L : ℕ) (bin : V → WithBot Z) (key : V → M → ℕ)
    (hkey : ∀ m : V → M, Function.Injective fun v => key v (m v))
    (α : V → ℝ) (hα₀ : ∀ v, 0 ≤ α v) (hα₁ : ∀ v, α v ≤ 1)
    (μ : V → FiniteLaw M) : LocalRule X M (L + 1) where
  activation := α
  activation_nonneg := hα₀
  activation_le_one := hα₁
  marks := μ
  out S m := shiftOutput X S bin (fun v => key v (m v)) L
  out_subset S _m _ h := ((mem_shiftOutput_iff X S bin _ L _).mp h).1
  independent S m _ _ := shiftOutput_independent X S bin (hkey m) L
  local_out _ _ _m _n _ hvS hvT hball hmark :=
    shiftOutput_local X bin hvS hvT hball (fun u hu => congrArg (key u) (hmark u hu))

end EN.Samplers
end

/- EN.Samplers.Slot -/
section
/- The deterministic update of the independent set in one slot of Section 4.3. -/

namespace EN.Samplers

variable {V : Type*} (X : SimpleGraph V)

open Finset

/-- A vertex is available if it is outside the accepted set and has no neighbour there. -/
def available (I : Finset V) (v : V) : Prop :=
  v ∉ I ∧ ∀ u ∈ I, ¬X.Adj v u

theorem available_of_subset {I J : Finset V} (hIJ : I ⊆ J) {v : V} :
    available X J v → available X I v :=
  fun h => ⟨fun hv => h.1 (hIJ hv), fun u hu => h.2 u (hIJ hu)⟩

theorem accepted_congr_below {P Q : V → Prop} {key : V → ℕ} {v : V}
    (h : ∀ u, key u ≤ key v → (P u ↔ Q u)) :
    accepted X P key v ↔ accepted X Q key v := by
  induction v using (measure key).wf.induction with
  | h v ih =>
    rw [accepted_iff, accepted_iff]
    exact and_congr (h v le_rfl) (forall_congr' fun u =>
      imp_congr_right fun _ => imp_congr_right fun hlt =>
        not_congr (ih u hlt (fun w hw => h w (hw.trans hlt.le))))

variable [Fintype V] [DecidableEq V]

/-- The independent set after a slot of flags, processed by increasing rank. -/
noncomputable def slotUpdate (I : Finset V) (flags : V → Bool) (rank : V → ℕ) : Finset V := by
  classical
  exact I ∪ (univ.filter fun v => accepted X (fun u => flags u = true ∧ available X I u) rank v)

theorem slotUpdate_iff (I : Finset V) (flags : V → Bool) (rank : V → ℕ) (v : V) :
    v ∈ slotUpdate X I flags rank ↔ v ∈ I ∨
      accepted X (fun u => flags u = true ∧ available X I u) rank v := by
  classical
  simp [slotUpdate]

theorem subset_slotUpdate (I : Finset V) (flags : V → Bool) (rank : V → ℕ) :
    I ⊆ slotUpdate X I flags rank := fun v h => (slotUpdate_iff X I flags rank v).mpr (Or.inl h)

theorem slotUpdate_independent {I : Finset V} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬X.Adj u v)
    (flags : V → Bool) {rank : V → ℕ} (hkey : Function.Injective rank) :
    ∀ u ∈ slotUpdate X I flags rank, ∀ v ∈ slotUpdate X I flags rank, ¬X.Adj u v := by
  intro u hu v hv
  rw [slotUpdate_iff] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hI u hu v hv
  · exact fun h => ((accepted_iff X _ _ v).mp hv).1.2.2 u hu h.symm
  · exact ((accepted_iff X _ _ u).mp hu).1.2.2 v hv
  · exact accepted_independent X hkey hu hv

/-- Availability before using a vertex's own flag in one slot. -/
def slotTurn (I : Finset V) (flags : V → Bool) (rank : V → ℕ) (v : V) : Prop :=
  available X I v ∧ ∀ u, X.Adj v u → rank u < rank v →
    ¬accepted X (fun w => flags w = true ∧ available X I w) rank u

omit [DecidableEq V] [Fintype V] in
theorem slotTurn_congr {I : Finset V} {f g : V → Bool} {rank : V → ℕ} {v : V}
    (h : ∀ u, rank u < rank v → f u = g u) :
    slotTurn X I f rank v ↔ slotTurn X I g rank v := by
  classical
  unfold slotTurn
  apply and_congr_right'
  refine forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun hu => ?_
  apply not_congr
  exact accepted_congr_below X (fun w hw => by rw [h w (hw.trans_lt hu)])

theorem mem_slotUpdate_not_mem {I : Finset V} (f : V → Bool) (rank : V → ℕ) {v : V}
    (hv : v ∉ I) :
    v ∈ slotUpdate X I f rank ↔ f v = true ∧ slotTurn X I f rank v := by
  rw [slotUpdate_iff, or_iff_right hv, accepted_iff]
  exact and_assoc

theorem available_slotUpdate_imp_slotTurn (I : Finset V) (f : V → Bool) (rank : V → ℕ) (v : V) :
    available X (slotUpdate X I f rank) v → slotTurn X I f rank v :=
  fun h => ⟨available_of_subset X (subset_slotUpdate X I f rank) h,
    fun u hadj _ ha => h.2 u ((slotUpdate_iff X I f rank u).mpr (.inr ha)) hadj⟩

omit [DecidableEq V] [Fintype V] in
theorem slotTurn_of_no_neighbour_flag {I : Finset V} {f : V → Bool} {rank : V → ℕ} {v : V}
    (h : available X I v) (hf : ∀ u, X.Adj v u → f u = false) :
    slotTurn X I f rank v :=
  ⟨h, fun u hadj _ hu => Bool.false_ne_true ((hf u hadj).symm.trans
    ((accepted_iff X _ _ u).mp hu).1.1)⟩

theorem slotUpdate_of_no_flag (I : Finset V) (f : V → Bool) (rank : V → ℕ)
    (hf : ∀ v, f v = false) : slotUpdate X I f rank = I := by
  ext v
  rw [slotUpdate_iff, or_iff_left]
  exact fun h => Bool.false_ne_true ((hf v).symm.trans ((accepted_iff X _ _ v).mp h).1.1)

open Classical in
theorem slotUpdate_of_one_flag {I : Finset V} {f : V → Bool} {rank : V → ℕ} {v : V}
    (hf : f v = true) (hf' : ∀ u, u ≠ v → f u = false) :
    slotUpdate X I f rank = if available X I v then insert v I else I := by
  classical
  ext u
  rw [slotUpdate_iff]
  have hflag (w : V) : f w = true ↔ w = v := by
    by_cases h : w = v
    · simp [h, hf]
    · simp [hf' w h, h]
  have he : accepted X (fun w => f w = true ∧ available X I w) rank u ↔
      u = v ∧ available X I v := by
    rw [accepted_iff]
    constructor
    · rintro ⟨⟨hfu, hu⟩, _⟩
      obtain rfl := (hflag u).mp hfu
      exact ⟨rfl, hu⟩
    · rintro ⟨rfl, hav⟩
      refine ⟨⟨hf, hav⟩, ?_⟩
      intro w hadj _ hw
      exact hadj.ne' ((hflag w).mp ((accepted_iff X _ _ w).mp hw).1.1)
  rw [he]
  by_cases h : available X I v <;> simp [h, or_comm]

end EN.Samplers
end

/- EN.Samplers.Equalization -/
section
/- The equalization argument in Section 4.5, parameterized by the
fixed-point theorem on the truncated simplex. -/

namespace EN.Samplers

open Finset Rounding

variable (V : Type*) [Fintype V]

/-- Weights with unit total and with each vertex receiving its share of η. -/
def truncatedSimplex (η : ℝ) : Set (V → ℝ) :=
  {w | (∑ v, w v) = 1 ∧ ∀ v, η / (Fintype.card V : ℝ) ≤ w v}

theorem truncatedSimplex_convex (η : ℝ) : Convex ℝ (truncatedSimplex V η) := by
  intro x hx y hy a b ha hb hab
  change (∑ v, x v) = 1 ∧ ∀ v, η / (Fintype.card V : ℝ) ≤ x v at hx
  change (∑ v, y v) = 1 ∧ ∀ v, η / (Fintype.card V : ℝ) ≤ y v at hy
  constructor
  · change (∑ v, (a * x v + b * y v)) = 1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.1, hy.1, mul_one, mul_one, hab]
  · intro v
    change η / (Fintype.card V : ℝ) ≤ a * x v + b * y v
    calc
      _ = a * (η / (Fintype.card V : ℝ)) + b * (η / (Fintype.card V : ℝ)) := by
        rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 v) ha)
        (mul_le_mul_of_nonneg_left (hy.2 v) hb)

theorem truncatedSimplex_nonempty [Nonempty V] {η : ℝ} (hη : η ≤ 1) :
    (truncatedSimplex V η).Nonempty := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := V))
  refine ⟨fun _ => 1 / n, ?_, fun _ => div_le_div_of_nonneg_right hη hn.le⟩
  simp [sum_const, nsmul_eq_mul, n, hn.ne']

theorem truncatedSimplex_compact {η : ℝ} (hη : 0 ≤ η) :
    IsCompact (truncatedSimplex V η) := by
  let normalized : Set (V → ℝ) := {w | (∑ v, w v) = 1}
  let lowerBounds : Set (V → ℝ) := ⋂ v : V, {w | η / (Fintype.card V : ℝ) ≤ w v}
  have hEq : truncatedSimplex V η = normalized ∩ lowerBounds := by
    ext w
    simp [truncatedSimplex, normalized, lowerBounds]
  have hNormalized : IsClosed normalized := isClosed_eq (by fun_prop) continuous_const
  have hLowerBounds : IsClosed lowerBounds :=
    isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  have hClosed : IsClosed (truncatedSimplex V η) :=
    hEq.symm ▸ hNormalized.inter hLowerBounds
  have hCompact : IsCompact (Set.Icc (0 : V → ℝ) 1) := isCompact_Icc
  refine hCompact.of_isClosed_subset hClosed ?_
  intro w hw
  change (∑ v, w v) = 1 ∧ ∀ v, η / (Fintype.card V : ℝ) ≤ w v at hw
  have hn (v : V) : 0 ≤ w v := (div_nonneg hη (by positivity)).trans (hw.2 v)
  refine ⟨hn, fun v => ?_⟩
  change w v ≤ (1 : ℝ)
  rw [← hw.1]
  exact Finset.single_le_sum (fun u _ => hn u) (Finset.mem_univ v)

variable {V} [Nonempty V]

/-- A uniform strict weighted gain over the truncated simplex gives a
point with all acceptance probabilities above the target. -/
theorem equalize_of_fixed_point (η p₀ ε B : ℝ)
    (hη : 0 < η ∧ η < 1) (hp₀ : 0 ≤ p₀) (hε : 0 < ε) (hB : 0 ≤ B) (hsmall : 2 * η * B < ε / 2)
    (hFix : ∀ f : C(truncatedSimplex V η, truncatedSimplex V η), ∃ w, f w = w)
    (p : truncatedSimplex V η → V → ℝ) (hCont : ∀ v, Continuous (fun w => p w v))
    (hUpper : ∀ w v, p w v ≤ B)
    (hGain : ∀ w, p₀ + ε ≤ ∑ v, w.val v * p w v) :
    ∃ w, ∀ v, p₀ ≤ p w v := by
  classical
  let n : ℝ := Fintype.card V
  let t := p₀ + ε / 2
  let ξ := η * ε / 4
  let δ (w : truncatedSimplex V η) (v : V) := max (t - p w v) 0
  let D (w : truncatedSimplex V η) := ∑ v, δ w v
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := V))
  have hξ : 0 < ξ := by unfold ξ; positivity [hη.1]
  have hδ (w : truncatedSimplex V η) (v : V) : 0 ≤ δ w v := le_max_right _ _
  have hD (w : truncatedSimplex V η) : 0 ≤ D w := sum_nonneg fun v _ => hδ w v
  have hden (w : truncatedSimplex V η) : 0 < D w + ξ := add_pos_of_nonneg_of_pos (hD w) hξ
  let update (w : truncatedSimplex V η) (v : V) :=
    η / n + (1 - η) * ((δ w v + ξ / n) / (D w + ξ))
  have hmem (w : truncatedSimplex V η) : update w ∈ truncatedSimplex V η := by
    refine ⟨?_, fun v => le_add_of_nonneg_right ?_⟩
    · have hηn : n * (η / n) = η := by field_simp [hn.ne']
      have hξn : n * (ξ / n) = ξ := by field_simp [hn.ne']
      unfold update
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hηn, ← mul_sum]
      rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hξn]
      change η + (1 - η) * ((D w + ξ) / (D w + ξ)) = 1
      rw [div_self (hden w).ne', mul_one]
      ring
    · exact mul_nonneg (sub_nonneg.mpr hη.2.le)
        (div_nonneg (add_nonneg (hδ w v) (div_nonneg hξ.le hn.le)) (hden w).le)
  have hδcont (v : V) : Continuous (fun w => δ w v) :=
    (continuous_const.sub (hCont v)).sup continuous_const
  have hDcont : Continuous D := continuous_finsetSum _ (fun v _ => hδcont v)
  let F : C(truncatedSimplex V η, truncatedSimplex V η) :=
    ⟨fun w => ⟨update w, hmem w⟩,
      (continuous_pi fun v => continuous_const.add (continuous_const.mul
        (((hδcont v).add continuous_const).div (hDcont.add continuous_const)
          (fun w => (hden w).ne')))).subtype_mk hmem⟩
  obtain ⟨w, hw⟩ := hFix F
  have hw₀ (v : V) : 0 ≤ w.val v :=
    (div_nonneg hη.1.le hn.le).trans (w.property.2 v)
  have hw' (v : V) : w.val v = update w v :=
    (congrArg (fun x : truncatedSimplex V η => x.val v) hw).symm
  have hDs : D w < ξ / η := by
    by_contra! hBig
    have hW (v : V) (hz : δ w v = 0) : w.val v ≤ 2 * η / n := by
      have hx : ξ / η ≤ D w + ξ := hBig.trans (le_add_of_nonneg_right hξ.le)
      have hq : (ξ / n) / (D w + ξ) ≤ η / n := by
        have hPos : 0 < ξ / η := div_pos hξ hη.1
        calc
          _ ≤ (ξ / n) / (ξ / η) := div_le_div_of_nonneg_left (div_nonneg hξ.le hn.le) hPos hx
          _ = _ := by field_simp [hn.ne', hξ.ne', hη.1.ne']
      have ht := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hη.2.le)
      have hb : (1 - η) * (η / n) ≤ η / n :=
        mul_le_of_le_one_left (div_nonneg hη.1.le hn.le) (by linarith only [hη.1])
      rw [hw', show update w v = η / n + (1 - η) * ((ξ / n) / (D w + ξ)) by simp [update, hz]]
      have h : 2 * η / n = η / n + η / n := by ring
      rw [h]
      exact add_le_add_right (ht.trans hb) _
    have ht₀ : 0 ≤ t := by unfold t; positivity
    have hpt (v : V) : w.val v * p w v ≤ w.val v * t + (2 * η / n) * B := by
      by_cases hz : δ w v = 0
      · have hh := mul_le_mul (hW v hz) (hUpper w v) (by
          have hMax := le_max_left (t - p w v) 0
          change t - p w v ≤ δ w v at hMax
          rw [hz] at hMax
          linarith only [hMax, ht₀]) (by positivity [hη.1])
        exact hh.trans (le_add_of_nonneg_left (mul_nonneg (hw₀ v) ht₀))
      · have hlt : p w v < t := by
          by_contra! hn
          exact hz (max_eq_right (sub_nonpos.mpr hn))
        exact (mul_le_mul_of_nonneg_left hlt.le (hw₀ v)).trans
          (le_add_of_nonneg_right (by positivity [hη.1]))
    have hh := sum_le_sum (s := (univ : Finset V)) (fun v _ => hpt v)
    rw [sum_add_distrib, ← sum_mul, w.property.1, one_mul, sum_const, card_univ, nsmul_eq_mul] at hh
    have hnB : n * (2 * η / n * B) = 2 * η * B := by field_simp [hn.ne']
    rw [hnB] at hh
    unfold t at hh
    linarith only [hGain w, hh, hsmall]
  refine ⟨w, fun v => ?_⟩
  have hsingle : δ w v ≤ D w := single_le_sum (fun u _ => hδ w u) (mem_univ v)
  have hmax := le_max_left (t - p w v) 0
  change t - p w v ≤ δ w v at hmax
  have hxi' : ξ / η = ε / 4 := by unfold ξ; field_simp [hη.1.ne']
  rw [hxi'] at hDs
  unfold t at hmax
  linarith only [hmax, hsingle, hDs, hε]

end EN.Samplers
end

/- EN.Samplers.ClockOrder -/
section
/- Keeping only first flags in the ordered slot process of Section 4.3. -/

namespace EN.Samplers

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V)

/-- The accepted set after the first n slots of a fixed flag assignment. -/
noncomputable def scanSlots (flags : ℕ → V → Bool) (rank : V → ℕ) : ℕ → Finset V
  | 0 => ∅
  | i + 1 => slotUpdate X (scanSlots flags rank i) (flags i) rank

theorem scanSlots_mono (f : ℕ → V → Bool) (rank : V → ℕ) : Monotone (scanSlots X f rank) := by
  apply monotone_nat_of_le_succ
  intro i
  exact subset_slotUpdate X _ _ _

theorem scanSlots_independent (f : ℕ → V → Bool) {rank : V → ℕ} (hr : Function.Injective rank)
    (i : ℕ) : ∀ u ∈ scanSlots X f rank i, ∀ v ∈ scanSlots X f rank i, ¬X.Adj u v := by
  induction i with
  | zero => simp [scanSlots]
  | succ i ih => exact slotUpdate_independent X ih (f i) hr

theorem mem_scanSlots_iff (f : ℕ → V → Bool) (rank : V → ℕ) (n : ℕ) (v : V) :
    v ∈ scanSlots X f rank n ↔ ∃ i < n, v ∉ scanSlots X f rank i ∧ v ∈ scanSlots X f rank (i + 1)
      := by
  constructor
  · induction n with
    | zero => simp [scanSlots]
    | succ n ih =>
      intro hv
      by_cases h : v ∈ scanSlots X f rank n
      · obtain ⟨i, hi, h₀, h₁⟩ := ih h
        exact ⟨i, hi.trans (Nat.lt_succ_self _), h₀, h₁⟩
      · exact ⟨n, Nat.lt_succ_self _, h, hv⟩
  · rintro ⟨i, hi, _, hv⟩
    exact scanSlots_mono X f rank hi hv

theorem available_scanSlots_no_flag {f : ℕ → V → Bool} {rank : V → ℕ} {i j : ℕ}
    {v : V} (hij : i < j) (h : available X (scanSlots X f rank j) v) :
    f i v = false := by
  have hj := available_of_subset X (scanSlots_mono X f rank hij) h
  change available X (slotUpdate X (scanSlots X f rank i) (f i) rank) v at hj
  have hturn := available_slotUpdate_imp_slotTurn X _ _ _ _ hj
  apply Bool.eq_false_iff.mpr
  intro hv
  exact hj.1 ((mem_slotUpdate_not_mem X (f i) rank hturn.1.1).mpr ⟨hv, hturn⟩)

/-- The first flagged slot. The value on never flagged vertices is unused. -/
noncomputable def firstFlag (f : ℕ → V → Bool) (v : V) : ℕ := by
  classical
  exact if h : ∃ i, f i v = true then Nat.find h else 0

omit [DecidableEq V] [Fintype V] in
theorem firstFlag_spec {f : ℕ → V → Bool} {v : V} (h : ∃ i, f i v = true) :
    f (firstFlag f v) v = true := by
  classical
  rw [firstFlag, dite_eq_left h]
  exact Nat.find_spec h

omit [DecidableEq V] [Fintype V] in
theorem firstFlag_le {f : ℕ → V → Bool} {v : V} {i : ℕ} (hi : f i v = true) :
    firstFlag f v ≤ i := by
  classical
  rw [firstFlag, dite_eq_left ⟨i, hi⟩]
  exact Nat.find_min' _ hi

theorem firstFlag_eq_of_inserted {f : ℕ → V → Bool} {rank : V → ℕ} {v : V} {i : ℕ}
    (h₀ : v ∉ scanSlots X f rank i) (h₁ : v ∈ scanSlots X f rank (i + 1)) :
    firstFlag f v = i ∧ f i v = true := by
  have hNew := (mem_slotUpdate_not_mem X (f i) rank h₀).mp h₁
  refine ⟨le_antisymm (firstFlag_le hNew.1) (le_of_not_gt ?_), hNew.1⟩
  intro hlt
  have hNo := available_scanSlots_no_flag X hlt hNew.2.1
  rw [firstFlag_spec ⟨i, hNew.1⟩] at hNo
  contradiction

/-- Encode a lexicographic pair consisting of the slot and a fixed finite rank. -/
def timeKey {n : ℕ} (r : V → Fin n) (t : V → ℕ) (v : V) : ℕ :=
  n * t v + (r v).val

omit [DecidableEq V] [Fintype V] in
theorem timeKey_lt_iff {n : ℕ} (r : V → Fin n) (t : V → ℕ) (v w : V) :
    timeKey r t v < timeKey r t w ↔ t v < t w ∨ (t v = t w ∧ r v < r w) := by
  classical
  have hlt (v w : V) (h : t v < t w) : timeKey r t v < timeKey r t w := by
    have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    unfold timeKey
    have hv := (r v).isLt
    omega
  rcases lt_trichotomy (t v) (t w) with h | h | h
  · simp [h, hlt v w h]
  · simp [timeKey, h]
  · exact iff_of_false (not_lt_of_gt (hlt w v h)) (by omega)

omit [DecidableEq V] [Fintype V] in
theorem timeKey_injective {n : ℕ} [Finite V] {r : V → Fin n} (hr : Function.Injective r) (t : V
  → ℕ) :
    Function.Injective (timeKey r t) := by
  classical
  let _ := Fintype.ofFinite V
  intro v w he
  apply hr
  apply Fin.ext
  have ht : t v = t w := by
    rcases lt_trichotomy (t v) (t w) with h | h | h
    · exact (ne_of_lt ((timeKey_lt_iff r t v w).mpr (.inl h)) he).elim
    · exact h
    · exact (ne_of_gt ((timeKey_lt_iff r t w v).mpr (.inl h)) he).elim
  unfold timeKey at he
  rw [ht] at he
  exact Nat.add_left_cancel he

/-- Scanning all flags gives exactly the greedy independent set taken in
lexicographic order of the vertices' first flagged slots. -/
theorem scanSlots_eq_firstFlag {n : ℕ} (r : V → Fin n) (hr : Function.Injective r)
    (f : ℕ → V → Bool) (m : ℕ) (v : V) :
    v ∈ scanSlots X f (fun u => (r u).val) m ↔
      accepted X (fun u => ∃ i < m, f i u = true) (timeKey r (firstFlag f)) v := by
  classical
  let rank (u : V) := (r u).val
  let I := scanSlots X f rank
  let key := timeKey r (firstFlag f)
  have hrank : Function.Injective rank := fun x y h => hr (Fin.ext h)
  have hRules (u : V) : u ∈ I m ↔ (∃ i < m, f i u = true) ∧
      ∀ w, X.Adj u w → key w < key u → w ∉ I m := by
    constructor
    · intro hu
      obtain ⟨i, hi, h₀, h₁⟩ := (mem_scanSlots_iff X f rank m u).mp hu
      exact ⟨⟨i, hi, (firstFlag_eq_of_inserted X h₀ h₁).2⟩,
        fun w hadj _ hw => scanSlots_independent X f hrank m u hu w hw hadj⟩
    · rintro ⟨⟨j, hj, hf⟩, hNo⟩
      by_contra hu
      let i := firstFlag f u
      have hi : i < m := (firstFlag_le hf).trans_lt hj
      have hfi : f i u = true := firstFlag_spec ⟨j, hf⟩
      have h₀ : u ∉ I i := fun h => hu (scanSlots_mono X f rank hi.le h)
      have h₁ : u ∉ I (i + 1) := fun h => hu (scanSlots_mono X f rank hi h)
      have hOld (w : V) (hw : w ∈ I i) : firstFlag f w < i := by
        obtain ⟨k, hk, h₀, h₁⟩ := (mem_scanSlots_iff X f rank i w).mp hw
        exact (firstFlag_eq_of_inserted X h₀ h₁).1.trans_lt hk
      have hA : available X (I i) u := by
        refine ⟨h₀, fun w hw hadj => ?_⟩
        exact hNo w hadj ((timeKey_lt_iff r (firstFlag f) w u).mpr (.inl (hOld w hw)))
          (scanSlots_mono X f rank hi.le hw)
      apply h₁
      refine (mem_slotUpdate_not_mem X (f i) rank h₀).mpr ⟨hfi, hA, ?_⟩
      intro w hadj hlt hNew
      have hw₀ : w ∉ I i := ((accepted_iff X _ _ w).mp hNew).1.2.1
      have hw₁ : w ∈ I (i + 1) := (slotUpdate_iff X _ _ _ _).mpr (Or.inr hNew)
      have ht := (firstFlag_eq_of_inserted X hw₀ hw₁).1
      exact hNo w hadj ((timeKey_lt_iff r (firstFlag f) w u).mpr (.inr ⟨ht, hlt⟩))
        (scanSlots_mono X f rank hi hw₁)
  change v ∈ I m ↔ accepted X _ key v
  induction v using (measure key).wf.induction with
  | h v ih =>
    rw [hRules v, accepted_iff]
    exact and_congr_right' (forall_congr' fun w => imp_congr_right fun _ =>
      imp_congr_right fun hlt => not_congr (ih w hlt))

end EN.Samplers
end

/- EN.Samplers.SlotLaw -/
section
/- Single-slot probability identities used in Section 4.3. -/

namespace EN.Rounding.FiniteLaw

open Finset

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

theorem mean_pair_iter (p : FiniteLaw Ω) (q : FiniteLaw Ξ) (f : Ω → Ξ → ℝ) :
    (p.pair q).mean (fun x => f x.1 x.2) = p.mean fun a => q.mean (f a) := by
  simp only [mean, pair, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem chance_map (p : FiniteLaw Ω) (f : Ω → Ξ) (A : Ξ → Prop) :
    (p.map f).chance A = p.chance (fun x => A (f x)) := by
  rw [chance_eq_mean_indicator, mean_map, chance_eq_mean_indicator]

theorem chance_pair_fst (p : FiniteLaw Ω) (q : FiniteLaw Ξ) (A : Ω → Prop) :
    (p.pair q).chance (fun a => A a.1) = p.chance A := by
  rw [chance_eq_mean_indicator, mean_pair_iter p q (fun a _ => eventIndicator (A a))]
  simp_rw [mean_const, ← chance_eq_mean_indicator]

theorem chance_pair_snd (p : FiniteLaw Ω) (q : FiniteLaw Ξ) (A : Ξ → Prop) :
    (p.pair q).chance (fun a => A a.2) = q.chance A := by
  rw [chance_eq_mean_indicator, mean_pair_iter p q (fun _ b => eventIndicator (A b)),
    mean_const, ← chance_eq_mean_indicator]

end EN.Rounding.FiniteLaw

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V)

/-- The independent flags in a slot with probabilities r. -/
noncomputable def flagLaw (r : V → ℝ) (h₀ : ∀ v, 0 ≤ r v) (h₁ : ∀ v, r v ≤ 1) :
    FiniteLaw (V → Bool) :=
  independent fun v => bernoulli (r v) (h₀ v) (h₁ v)

theorem flag_chance (r : V → ℝ) (h₀ : ∀ v, 0 ≤ r v) (h₁ : ∀ v, r v ≤ 1) (v : V) :
    (flagLaw r h₀ h₁).chance (fun f => f v = true) = r v := by
  rw [chance_eq_mean_indicator]
  unfold flagLaw
  rw [coordinate_mean _ v (fun a => eventIndicator (a = true))]
  exact bernoulli_chance _ _ _

theorem slotTurn_flag_independent (I : Finset V) (rank : V → ℕ) (v : V)
    (r : V → ℝ) (h₀ : ∀ v, 0 ≤ r v) (h₁ : ∀ v, r v ≤ 1) :
    (flagLaw r h₀ h₁).chance (fun f => f v = true ∧ slotTurn X I f rank v) =
      r v * (flagLaw r h₀ h₁).chance (fun f => slotTurn X I f rank v) := by
  classical
  let A (f : V → Bool) := eventIndicator (f v = true)
  let B (f : V → Bool) := eventIndicator (slotTurn X I f rank v)
  have hA : determinedBy {v} A := by
    intro f g h
    simp only [A, h v (mem_singleton_self v)]
  have hB : determinedBy (univ.erase v) B := by
    intro f g h
    exact congrArg eventIndicator (propext (slotTurn_congr X (fun u hu =>
      h u (mem_erase.mpr ⟨fun he => (lt_irrefl _) (he ▸ hu), mem_univ u⟩))))
  have hDis : Disjoint {v} (univ.erase v) := by simp
  have he (f : V → Bool) : eventIndicator (f v = true ∧ slotTurn X I f rank v) = A f * B f := by
    by_cases hf : f v = true <;> simp [eventIndicator, A, B, hf]
  rw [chance_eq_mean_indicator, show (fun f => eventIndicator (f v = true ∧ slotTurn X I f rank
    v)) =
    (fun f => A f * B f) from funext he]
  unfold flagLaw
  rw [independent_disjoint _ _ _ _ _ hA hB hDis]
  change (flagLaw r h₀ h₁).chance (fun f => f v = true) * _ = _
  rw [flag_chance]
  rfl

/-- Acceptance probability increases by the flag rate times the probability
of availability at the vertex's turn. -/
theorem slot_acceptance_increment (p : FiniteLaw (Finset V)) (rank : V → ℕ)
    (r : V → ℝ) (h₀ : ∀ v, 0 ≤ r v) (h₁ : ∀ v, r v ≤ 1) (v : V) :
    ((p.pair (flagLaw r h₀ h₁)).map (fun s => slotUpdate X s.1 s.2 rank)).chance (fun I => v ∈ I)
      - p.chance (fun I => v ∈ I) =
        r v * (p.pair (flagLaw r h₀ h₁)).chance (fun s => slotTurn X s.1 s.2 rank v) := by
  classical
  let q := flagLaw r h₀ h₁
  have he (I : Finset V) (f : V → Bool) :
      eventIndicator (v ∈ slotUpdate X I f rank) =
        eventIndicator (v ∈ I) + eventIndicator (f v = true ∧ slotTurn X I f rank v) := by
    by_cases hv : v ∈ I
    · have hfalse : ¬slotTurn X I f rank v := fun h => h.1.1 hv
      simp [eventIndicator, hv, hfalse, subset_slotUpdate X I f rank hv]
    · rw [propext (mem_slotUpdate_not_mem X f rank hv)]
      simp [eventIndicator, hv]
  change ((p.pair q).map (fun s => slotUpdate X s.1 s.2 rank)).chance (fun I => v ∈ I)
    - p.chance (fun I => v ∈ I) = r v * (p.pair q).chance (fun s => slotTurn X s.1 s.2 rank v)
  have hFixed (I : Finset V) : q.mean (fun f => eventIndicator (v ∈ slotUpdate X I f rank)) =
      eventIndicator (v ∈ I) + r v * q.chance (fun f => slotTurn X I f rank v) := by
    simp_rw [he, mean_add, mean_const]
    rw [← chance_eq_mean_indicator, slotTurn_flag_independent X I rank v r h₀ h₁]
  rw [chance_map, chance_eq_mean_indicator, mean_pair_iter p q
    (fun I f => eventIndicator (v ∈ slotUpdate X I f rank))]
  simp_rw [hFixed, mean_add, mean_smul]
  rw [← chance_eq_mean_indicator, add_sub_cancel_left,
    chance_eq_mean_indicator (p.pair q), mean_pair_iter p q
      (fun I f => eventIndicator (slotTurn X I f rank v))]
  rfl

/-- The chance that two given distinct slots' vertex flags are set. -/
theorem two_flags_chance (r : V → ℝ) (h₀ : ∀ v, 0 ≤ r v) (h₁ : ∀ v, r v ≤ 1)
    {v w : V} (hvw : v ≠ w) :
    (flagLaw r h₀ h₁).chance (fun f => f v = true ∧ f w = true) = r v * r w := by
  classical
  let A (v : V) (f : V → Bool) := eventIndicator (f v = true)
  have hA (v : V) : determinedBy {v} (A v) := by
    intro f g h
    simp only [A, h v (mem_singleton_self v)]
  have he (f : V → Bool) : eventIndicator (f v = true ∧ f w = true) = A v f * A w f := by
    by_cases hv : f v = true <;> simp [eventIndicator, A, hv]
  rw [chance_eq_mean_indicator, show (fun f => eventIndicator (f v = true ∧ f w = true)) =
    (fun f => A v f * A w f) from funext he]
  unfold flagLaw
  rw [independent_disjoint _ _ _ _ _ (hA v) (hA w) (disjoint_singleton.mpr hvw)]
  change (flagLaw r h₀ h₁).chance (fun f => f v = true) *
    (flagLaw r h₀ h₁).chance (fun f => f w = true) = _
  rw [flag_chance, flag_chance]

/-- A union bound for the probability of two or more flags in one slot. -/
theorem multiple_flags_le (r : V → ℝ) (h₀ : ∀ v, 0 ≤ r v) (h₁ : ∀ v, r v ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) (hr : ∀ v, r v ≤ s) :
    (flagLaw r h₀ h₁).chance (fun f => ∃ v w, v ≠ w ∧ f v = true ∧ f w = true) ≤
      (Fintype.card V : ℝ)^2 * s^2 := by
  classical
  let q := flagLaw r h₀ h₁
  let A (f : V → Bool) (vw : V × V) := f vw.1 = true ∧ f vw.2 = true
  let S : Finset (V × V) := univ.filter fun vw => vw.1 ≠ vw.2
  have he (f : V → Bool) : (∃ v w, v ≠ w ∧ f v = true ∧ f w = true) ↔ ∃ vw ∈ S, A f vw := by
    constructor
    · rintro ⟨v, w, hn, hfv, hfw⟩
      exact ⟨(v, w), by simp [S, hn], hfv, hfw⟩
    · rintro ⟨⟨v, w⟩, hn, hfv, hfw⟩
      exact ⟨v, w, (mem_filter.mp hn).2, hfv, hfw⟩
  rw [q.chance_congr he]
  apply (q.chance_finite_union_le S fun vw f => A f vw).trans
  calc
    (∑ vw ∈ S, q.chance (fun f => A f vw)) ≤ ∑ _vw ∈ S, s^2 := by
      refine sum_le_sum fun vw hw => ?_
      rw [show q.chance (fun f => A f vw) = r vw.1 * r vw.2 from
        two_flags_chance r h₀ h₁ (mem_filter.mp hw).2, pow_two]
      exact mul_le_mul (hr vw.1) (hr vw.2) (h₀ vw.2) hs
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
      have hcard : S.card ≤ Fintype.card (V × V) := card_le_univ _
      exact_mod_cast (show S.card ≤ Fintype.card V ^ 2 by simpa [pow_two] using hcard)

/-- The probability of availability at a vertex's turn is between its
availability probabilities at the start and at the end of the slot. -/
theorem slotTurn_bounds (p : FiniteLaw (Finset V)) (rank : V → ℕ)
    (q : FiniteLaw (V → Bool)) (v : V) :
    ((p.pair q).map (fun s => slotUpdate X s.1 s.2 rank)).chance (fun I => available X I v)
      ≤ (p.pair q).chance (fun s => slotTurn X s.1 s.2 rank v) ∧
    (p.pair q).chance (fun s => slotTurn X s.1 s.2 rank v) ≤
      p.chance (fun I => available X I v) := by
  rw [chance_map, ← chance_pair_fst p q (fun I => available X I v)]
  exact ⟨(p.pair q).chance_mono fun _ => available_slotUpdate_imp_slotTurn X _ _ _ _,
    (p.pair q).chance_mono (fun _ h => h.1)⟩

/-- Availability may be lost before a vertex's turn only if some other
vertex is flagged. -/
theorem slotTurn_loss_le (p : FiniteLaw (Finset V)) (rank : V → ℕ)
    (r : V → ℝ) (h₀ : ∀ v, 0 ≤ r v) (h₁ : ∀ v, r v ≤ 1) (v : V)
    (s : ℝ) (hs : 0 ≤ s) (hr : ∀ v, r v ≤ s) :
    p.chance (fun I => available X I v) -
      (p.pair (flagLaw r h₀ h₁)).chance (fun z => slotTurn X z.1 z.2 rank v) ≤
        (Fintype.card V : ℝ) * s := by
  classical
  let q := flagLaw r h₀ h₁
  let A (z : Finset V × (V → Bool)) := available X z.1 v
  let B (z : Finset V × (V → Bool)) := slotTurn X z.1 z.2 rank v
  let C (f : V → Bool) := ∃ u ∈ (univ : Finset V).erase v, f u = true
  have hAB (z : Finset V × (V → Bool)) : A z → B z ∨ C z.2 := by
    intro ha
    by_cases hc : C z.2
    · exact Or.inr hc
    · left
      apply slotTurn_of_no_neighbour_flag X ha
      intro u hadj
      cases hf : z.2 u
      · rfl
      · exact (hc ⟨u, mem_erase.mpr ⟨hadj.ne', mem_univ _⟩, hf⟩).elim
  have hBound : (p.pair q).chance A ≤ (p.pair q).chance B + q.chance C :=
    ((p.pair q).chance_mono hAB).trans (by rw [← chance_pair_snd p q C]; exact chance_or_le _ _ _)
  have hC : q.chance C ≤ (Fintype.card V : ℝ) * s := by
    refine (q.chance_finite_union_le _ _).trans ?_
    simp only [q, flag_chance]
    refine (sum_le_sum (fun u _ => hr u)).trans ?_
    simp only [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ ((univ : Finset V).erase v)) hs
  rw [← chance_pair_fst p q (fun I => available X I v)]
  change (p.pair q).chance A - (p.pair q).chance B ≤ _
  linarith only [hBound, hC]

end EN.Samplers
end

/- EN.Samplers.BinProcess -/
section
/- The bin process of Section 4.3 and its acceptance probability cap. -/

namespace EN.Rounding.FiniteLaw

open Finset

variable {Ω : Type*} [Fintype Ω]

/-- A finite probability law concentrated at a single outcome. -/
noncomputable def point (x : Ω) : FiniteLaw Ω := by
  classical
  exact ⟨fun y => if y = x then 1 else 0, fun y => by split <;> norm_num, by simp⟩

theorem mean_point (x : Ω) (f : Ω → ℝ) : (point x).mean f = f x := by
  classical
  simp [point, mean, ite_mul]

theorem chance_le_one (q : FiniteLaw Ω) (A : Ω → Prop) : q.chance A ≤ 1 :=
  (q.chance_mono (B := fun _ => True) (fun _ _ => trivial)).trans_eq
    (by simp [chance_eq_mean_indicator, eventIndicator])

end EN.Rounding.FiniteLaw

namespace EN.Samplers

open Rounding Rounding.FiniteLaw Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The bin parameters determining the time-dependent flag probabilities. -/
structure BinParameters (V : Type*) where
  /-- The weight assigned to each eligible vertex of this bin. -/
  weight : V → ℝ
  /-- The scale used to convert weights to flagging rates. -/
  scale : ℝ
  /-- The threshold used by the damping factor in this bin. -/
  cap : ℝ
  /-- A uniform upper bound on the vertex weights in this bin. -/
  upper : ℝ
  /-- The duration of one flagging slot. -/
  step : ℝ
  weight_nonneg : ∀ v, 0 ≤ weight v
  weight_le : ∀ v, weight v ≤ upper
  scale_pos : 0 < scale
  cap_pos : 0 < cap
  upper_pos : 0 < upper
  step_nonneg : 0 ≤ step
  step_le_scale : step ≤ scale
  step_le_cap : step ≤ cap

variable (params : BinParameters V)

/-- The deterministic flag rate obtained from the marginal law of the current set. -/
noncomputable def binRate (p : FiniteLaw (Finset V)) (v : V) : ℝ :=
  params.step * dampedWeight (params.weight v) params.scale params.cap
    (p.chance fun I => v ∈ I) / (params.scale * params.upper)

omit [DecidableEq V] in
theorem binRate_nonneg (p : FiniteLaw (Finset V)) (v : V) :
    0 ≤ binRate params p v :=
  div_nonneg (mul_nonneg params.step_nonneg (dampedWeight_nonneg (params.weight_nonneg v)))
    (mul_nonneg params.scale_pos.le params.upper_pos.le)

omit [DecidableEq V] in
theorem binRate_le_step_div_scale (p : FiniteLaw (Finset V)) (v : V) :
    binRate params p v ≤ params.step / params.scale := by
  classical
  have hw := dampedWeight_le (a := params.weight v) (N := params.scale) (C := params.cap)
    (p := p.chance fun I => v ∈ I) (params.weight_nonneg v) params.scale_pos.le
    params.cap_pos.le (p.chance_nonneg _)
  unfold binRate
  have h := mul_le_mul_of_nonneg_left (hw.trans (params.weight_le v)) params.step_nonneg
  have he : params.step / params.scale =
      params.step * params.upper / (params.scale * params.upper) := by
    field_simp [params.scale_pos.ne', params.upper_pos.ne']
  rw [he]
  exact div_le_div_of_nonneg_right h (mul_nonneg params.scale_pos.le params.upper_pos.le)

omit [DecidableEq V] in
theorem binRate_le_one (p : FiniteLaw (Finset V)) (v : V) : binRate params p v ≤ 1 :=
  (binRate_le_step_div_scale params p v).trans
    ((div_le_one params.scale_pos).mpr params.step_le_scale)

/-- The one-slot update on laws of independent sets. -/
noncomputable def binTransition (X : SimpleGraph V) (rank : V → ℕ) (p : FiniteLaw (Finset V)) :
    FiniteLaw (Finset V) :=
  (p.pair (flagLaw (binRate params p) (binRate_nonneg params p) (binRate_le_one params p))).map
      (fun s => slotUpdate X s.1 s.2 rank)

/-- The law of the accepted set at the start of slot i. -/
noncomputable def binLaw (X : SimpleGraph V) (rank : V → ℕ) : ℕ → FiniteLaw (Finset V)
  | 0 => point ∅
  | i + 1 => binTransition params X rank (binLaw X rank i)

variable (X : SimpleGraph V) (rank : V → ℕ)

/-- Acceptance probability at the start of slot i. -/
noncomputable def binProbability (i : ℕ) (v : V) : ℝ :=
  (binLaw params X rank i).chance (fun I => v ∈ I)

/-- Availability probability at the start of slot i. -/
noncomputable def binAvailability (i : ℕ) (v : V) : ℝ :=
  (binLaw params X rank i).chance (fun I => available X I v)

theorem binProbability_zero (v : V) : binProbability params X rank 0 v = 0 := by
  simp [binProbability, binLaw, chance_eq_mean_indicator, mean_point, eventIndicator]

theorem binProbability_le_cap (i : ℕ) (v : V) :
    binProbability params X rank i v ≤ params.cap / params.scale := by
  induction i with
  | zero =>
    rw [binProbability_zero]
    exact div_nonneg params.cap_pos.le params.scale_pos.le
  | succ i ih =>
    let p := binLaw params X rank i
    have hInc := slot_acceptance_increment X p rank (binRate params p)
      (binRate_nonneg params p) (binRate_le_one params p) v
    change binProbability params X rank (i + 1) v - binProbability params X rank i v =
      binRate params p v * _ at hInc
    refine slot_probability_le_cap (params.weight_le v) params.scale_pos params.cap_pos
      params.upper_pos params.step_nonneg params.step_le_cap ih ?_
    rw [hInc]
    exact mul_le_of_le_one_right (binRate_nonneg params p v) (chance_le_one _ _)

theorem binProbability_mono (v : V) : Monotone fun i => binProbability params X rank i v := by
  apply monotone_nat_of_le_succ
  intro i
  let p := binLaw params X rank i
  have hInc := slot_acceptance_increment X p rank (binRate params p)
    (binRate_nonneg params p) (binRate_le_one params p) v
  change binProbability params X rank (i + 1) v - binProbability params X rank i v =
    binRate params p v * _ at hInc
  exact sub_nonneg.mp (hInc ▸ mul_nonneg (binRate_nonneg params p v) (chance_nonneg _ _))

end EN.Samplers
end
