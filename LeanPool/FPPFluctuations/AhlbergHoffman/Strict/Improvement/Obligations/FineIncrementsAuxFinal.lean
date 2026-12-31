/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FineIncrementsAuxMain

/-!
# The fine increments of the comparison path: the conclusion

* `walk_cost_le`: the cost of the comparison path is at most `N/n + n N + ‖h‖`.
* `lower_bound`: the triangle inequality and endpoint rounding.
* `fineIncrements_aux`: the statement of `fineIncrements`.
-/

@[expose] public section

open AhlbergHoffman SimpleGraph

namespace AhlbergHoffman.Strict.Improvement.FineIncrementsAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The cost of the comparison path. -/
theorem walk_cost_le (f : FlatFace μ) {e : Plane} (hhe : f.h e = 1) (n : ℕ+) (N : ℕ) (hN : 1 ≤
  N) {z : ℤ × ℤ}
    (hz : ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ ≤ 1) (γ : grid.Walk 0 z) (ω : Config)
    (hexc : walkExcess f.h n ω γ ≤ (N : ℝ) / (n : ℝ)) :
    (walkCost ω γ : ℝ) ≤ (N : ℝ) / n + ((n : ℝ) * N + ‖f.h‖) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (walkCost ω γ : ℝ) = walkExcess f.h n ω γ + tilt n * f.h (toPlane z) := by
    unfold walkExcess
    rw [MarksOnPathAux.toPlane_zero, sub_zero]
    ring
  have h2 : f.h (toPlane z) = (n : ℝ) * N + f.h (toPlane z - ((n : ℝ) * N) • e) := by
    rw [map_sub, map_smul, hhe, smul_eq_mul]
    ring
  have h3 : f.h (toPlane z - ((n : ℝ) * N) • e) ≤ ‖f.h‖ := by
    calc _ ≤ ‖f.h (toPlane z - ((n : ℝ) * N) • e)‖ := Real.le_norm_self _
      _ ≤ ‖f.h‖ * ‖toPlane z - ((n : ℝ) * N) • e‖ := f.h.le_opNorm _
      _ ≤ ‖f.h‖ * 1 := by gcongr
      _ = ‖f.h‖ := mul_one _
  have t0 := tilt_nonneg' n
  have t1 := tilt_le_one' n
  have h4 : tilt n * f.h (toPlane z) ≤ (n : ℝ) * N + ‖f.h‖ := by
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 t0, mul_le_mul_of_nonneg_right t1 (norm_nonneg f.h),
      mul_le_mul_of_nonneg_right t1 (mul_pos hnpos hNpos).le]
  linarith

/-- The endpoint of the sum of the increments and the triangle inequality. -/
theorem lower_bound {e : Plane} (hμe : μ.val e = 1) {c₁ : ℝ} (hc0 : 0 ≤ c₁) (hc₁ : ∀ x : Plane,
  μ.val x ≤ c₁ * ‖x‖) (n : ℕ+) (N : ℕ)
    (hN : 1 ≤ N) {z : ℤ × ℤ} (hz : ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ ≤ 1) (incr : ℕ → Plane)
    (s : Finset ℕ) (hsum : ∑ i ∈ s, incr i = (1 / (n : ℝ)) • toPlane z) :
    ‖∑ i ∈ s, incr i - (N : ℝ) • e‖ ≤ 1 / (n : ℝ) ∧ (N : ℝ) - c₁ / n ≤ ∑ i ∈ s, μ.val (incr i) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hvec : ‖(∑ i ∈ s, incr i) - (N : ℝ) • e‖ ≤ 1 / (n : ℝ) := by
    have e1 : (1 / (n : ℝ)) * ((n : ℝ) * N) = N := by field_simp
    have : (∑ i ∈ s, incr i) - (N : ℝ) • e = (1 / (n : ℝ)) • (toPlane z - ((n : ℝ) * N) • e) := by
      rw [hsum, smul_sub, smul_smul, e1]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 1 / (n : ℝ) * ‖toPlane z - ((n : ℝ) * N) • e‖ ≤ 1 / (n : ℝ) * 1 := by gcongr
      _ = 1 / (n : ℝ) := mul_one _
  refine ⟨hvec, ?_⟩
  have h1 : μ.val ((N : ℝ) • e) ≤ μ.val (∑ i ∈ s, incr i) +
      μ.val ((N : ℝ) • e - ∑ i ∈ s, incr i) := by
    have hh : (N : ℝ) • e = (∑ i ∈ s, incr i) + ((N : ℝ) • e - ∑ i ∈ s, incr i) := by abel
    calc
      μ.val ((N : ℝ) • e) = μ.val ((∑ i ∈ s, incr i) + ((N : ℝ) • e - ∑ i ∈ s, incr i)) := by
          rw [← hh]
      _ ≤ _ := map_add_le_add _ _ _
  have h2 : μ.val ((N : ℝ) • e) = N := by
    rw [map_smul_eq_mul, hμe, Real.norm_eq_abs, abs_of_pos hNpos, mul_one]
  have h3 : μ.val ((N : ℝ) • e - ∑ i ∈ s, incr i) ≤ c₁ / n := by
    calc _ ≤ c₁ * ‖(N : ℝ) • e - ∑ i ∈ s, incr i‖ := hc₁ _
      _ = c₁ * ‖(∑ i ∈ s, incr i) - (N : ℝ) • e‖ := by rw [norm_sub_rev]
      _ ≤ c₁ * (1 / (n : ℝ)) := by
        gcongr
      _ = c₁ / n := by ring
  have h4 : μ.val (∑ i ∈ s, incr i) ≤ ∑ i ∈ s, μ.val (incr i) :=
    Finset.le_sum_of_subadditive μ.val (map_zero μ.val).le (map_add_le_add μ.val) _ _
  linarith

open Classical in
/-- The fine increments of the comparison path satisfy the two hypotheses of the extreme modulus
lemma (the statement of
`fineIncrements`). -/
theorem fineIncrements_aux (μ : PlaneNorm) (f : FlatFace μ) (g : RoadGeometry f) (e : Plane)
    (he : e = f.a ∨ e = f.b) (ϱ C₀ : ℝ) (hϱ : 0 < ϱ) (hC₀ : 0 ≤ C₀) (CK : ℕ) (hCK : ϱ + 1 ≤ (CK :
    ℝ)) :
    ∃ (A : ℕ) (C_d C_r c_μ : ℝ) (N₀ : ℕ+), 0 < C_d ∧ 0 < c_μ ∧
      ∀ n : ℕ+, N₀ ≤ n → ∀ N : ℕ, 1 ≤ N → ∀ z : ℤ × ℤ, ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ ≤ 1 →
      ∀ γ : grid.Walk 0 z, γ.IsPath → (γ.length : ℝ) ≤ C₀ * (n : ℝ) * (N : ℝ) →
      ∀ ω : Config, walkExcess f.h n ω γ ≤ (N : ℝ) / (n : ℝ) →
      ∀ τ : ℝ, 0 ≤ τ →
        maxMarkedCells g n CK ω (A * N) ≤ ENNReal.ofReal (τ * (N : ℝ) / (n : ℝ) ^ 3) →
      ∀ (r : ℕ) (m : ℕ → ℕ), (∀ i, i ≤ r → exitMark g n ϱ γ i = some (m i)) →
        exitMark g n ϱ γ (r + 1) = none →
      ∀ incr : ℕ → Plane, (∀ i, incr i = (1 / (n : ℝ)) •
          (toPlane (if i < r then γ.support.getD (m (i + 1)) 0 else z) - toPlane (γ.support.getD (m
          i) 0))) →
      ∀ d : ℝ, d = C_d * (1 / (n : ℝ) ^ 2 + 1 / ((n : ℝ) * (N : ℝ)) + (n : ℝ) ^ (-(1 / 10 : ℝ)) + τ
      / (n : ℝ)) →
        (r : ℝ) ≤ C_r * (N : ℝ) ∧ (∀ i, i < r → c_μ * ϱ ≤ μ.val (incr i)) ∧
        ‖∑ i ∈ Finset.range (r + 1), incr i - (N : ℝ) • e‖ ≤ d * (N : ℝ) ∧
        |∑ i ∈ Finset.range (r + 1), μ.val (incr i) - (N : ℝ)| ≤ d * (N : ℝ) := by
  obtain ⟨C₁, C₂, C₃, N₁, hC₁, hC₂, hmarks⟩ := marksOnPath μ f g ϱ hϱ
  obtain ⟨Cμ, hCμ0, hCμ⟩ := exists_mu_le_abCoord μ g
  obtain ⟨L, hL0, hL⟩ := exists_abCoord_le_mu μ g
  obtain ⟨c₁, hc₁0, hc₁⟩ := Convex.exists_le_mul_norm μ.val
  obtain ⟨hhe, hμe⟩ := h_eq_one_of_endpoint f he
  have hCr0 : 0 ≤ C₁ * C₀ := mul_nonneg hC₁.le hC₀
  have hBC : 0 ≤ Cμ * (CK : ℝ) := mul_nonneg hCμ0 (Nat.cast_nonneg _)
  have hBC2 : 0 ≤ Cμ * (CK : ℝ) * C₂ := mul_nonneg hBC hC₂.le
  have hh0 : 0 ≤ ‖f.h‖ := norm_nonneg _
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ, Cd = 1 + ‖f.h‖ + (C₁ * C₀ + 1) + Cμ * (CK : ℝ) * C₂ + c₁ := ⟨_, rfl⟩
  have hCd1 : 1 ≤ Cd := by rw [hCd]; linarith
  have hCd2 : ‖f.h‖ ≤ Cd := by rw [hCd]; linarith
  have hCd3 : C₁ * C₀ + 1 ≤ Cd := by rw [hCd]; linarith
  have hCd4 : Cμ * (CK : ℝ) * C₂ ≤ Cd := by rw [hCd]; linarith
  have hCd5 : c₁ ≤ Cd := by rw [hCd]; linarith
  refine ⟨⌈(C₃ : ℝ) * (C₁ * C₀ + 1)⌉₊, Cd, C₁ * C₀, 1 / L,
    ⟨(N₁ : ℕ) + ⌈MarksOnPathAux.stepConst g⌉₊, Nat.add_pos_left N₁.pos _⟩, by linarith, by
    positivity, ?_⟩
  intro n hn N hN z hz γ hγ hlen ω hexc τ hτ hmax r m hm hnone incr hincr d hd
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (N₁ : ℕ) + ⌈MarksOnPathAux.stepConst g⌉₊ ≤ (n : ℕ) := hn
  have hN₁ : N₁ ≤ n := by
    rw [← PNat.coe_le_coe]
    omega
  have hnM : MarksOnPathAux.stepConst g ≤ (n : ℝ) := by
    have h1 : (⌈MarksOnPathAux.stepConst g⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : ⌈MarksOnPathAux.stepConst g⌉₊ ≤ (n : ℕ))
    exact (Nat.le_ceil _).trans h1
  have hstep1 : MarksOnPathAux.stepConst g / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnpos]
    exact hnM
  -- the marks
  obtain ⟨hr, hper, y', β, hβlen, hβsupp⟩ := hmarks n hN₁ z γ hγ r m hm hnone
  have hr' : (r : ℝ) ≤ C₁ * C₀ * N := by
    calc (r : ℝ) ≤ C₁ * (γ.length : ℝ) / n := hr
      _ ≤ C₁ * (C₀ * n * N) / n := by gcongr
      _ = C₁ * C₀ * N := by field_simp
  have hr1 : (r : ℝ) + 1 ≤ (C₁ * C₀ + 1) * N := by
    have : (C₁ * C₀ + 1) * (N : ℝ) = C₁ * C₀ * N + N := by ring
    linarith
  have hβ' : β.length ≤ ⌈(C₃ : ℝ) * (C₁ * C₀ + 1)⌉₊ * N := by
    have h1 : (β.length : ℝ) ≤ C₃ * ((r : ℝ) + 1) := by exact_mod_cast hβlen
    have h2 : (C₃ : ℝ) * ((r : ℝ) + 1) ≤ ⌈(C₃ : ℝ) * (C₁ * C₀ + 1)⌉₊ * (N : ℝ) := by
      calc (C₃ : ℝ) * ((r : ℝ) + 1) ≤ C₃ * ((C₁ * C₀ + 1) * N) := by gcongr
        _ = (C₃ * (C₁ * C₀ + 1)) * N := by ring
        _ ≤ ⌈(C₃ : ℝ) * (C₁ * C₀ + 1)⌉₊ * (N : ℝ) := by
          gcongr
          exact Nat.le_ceil _
    exact_mod_cast h1.trans h2
  have hT : 0 ≤ τ * (N : ℝ) / (n : ℝ) ^ 3 := by positivity
  have hMcard := marked_marks_card_le g n CK ω γ r m hper β hβsupp _ hβ' hT hmax
  obtain ⟨hsum, hnS⟩ :=
    sum_incr_bound μ f g n CK ω hCμ0 hCμ ϱ hϱ hCK hstep1 γ r m hm hnone incr hincr
  have hwalk := walk_cost_le f hhe n N hN hz γ ω hexc
  obtain ⟨hvec, hlow⟩ := lower_bound hμe hc₁0 hc₁ n N hN hz incr _ hsum
  -- abbreviations for the error terms
  have h910 : (n : ℝ) ^ (9 / 10 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
    have : (9 / 10 : ℝ) = 1 + (-(1 / 10 : ℝ)) := by norm_num
    rw [this, Real.rpow_add hnpos, Real.rpow_one]
  have hx3 : 0 ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hnpos.le _
  generalize (n : ℝ) ^ (-(1 / 10 : ℝ)) = x3 at h910 hx3 hd
  rw [h910] at hnS
  have hSup := upper_arith hnpos hNpos hx3 hBC hr1 hwalk hnS hMcard
  have hx1 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  have hx2 : 0 ≤ 1 / ((n : ℝ) * N) := by positivity
  have hx4 : 0 ≤ τ / (n : ℝ) := by positivity
  have hdN : d * N = Cd * (N * (1 / (n : ℝ) ^ 2)) + Cd * (N * (1 / ((n : ℝ) * N))) + Cd * (N * x3) +
      Cd * (N * (τ / (n : ℝ))) := by
    rw [hd]
    ring
  have key : ∀ c x : ℝ, 0 ≤ x → c ≤ Cd → c * (N * x) ≤ Cd * (N * x) := fun c x hx hc =>
    mul_le_mul_of_nonneg_right hc (mul_nonneg hNpos.le hx)
  have hCd0 : 0 ≤ Cd := by linarith
  have hp1 : 0 ≤ Cd * (N * (1 / (n : ℝ) ^ 2)) := mul_nonneg hCd0 (mul_nonneg hNpos.le hx1)
  have hp2 : 0 ≤ Cd * (N * (1 / ((n : ℝ) * N))) := mul_nonneg hCd0 (mul_nonneg hNpos.le hx2)
  have hp3 : 0 ≤ Cd * (N * x3) := mul_nonneg hCd0 (mul_nonneg hNpos.le hx3)
  have hp4 : 0 ≤ Cd * (N * (τ / (n : ℝ))) := mul_nonneg hCd0 (mul_nonneg hNpos.le hx4)
  have hone : 1 / (n : ℝ) ≤ d * N := by
    have e : 1 / (n : ℝ) = 1 * (N * (1 / ((n : ℝ) * N))) := by field_simp
    have := key 1 _ hx2 hCd1
    rw [e, hdN]
    linarith
  have hc1d : c₁ / (n : ℝ) ≤ d * N := by
    have e : c₁ / (n : ℝ) = c₁ * (N * (1 / ((n : ℝ) * N))) := by field_simp
    have := key c₁ _ hx2 hCd5
    rw [e, hdN]
    linarith
  refine ⟨hr', incr_lower μ g n hL0 hL ϱ γ r m hm hnone incr hincr, hvec.trans hone, ?_⟩
  rw [abs_le]
  constructor
  · linarith
  · have h1 := key 1 _ hx1 hCd1
    have h2 := key ‖f.h‖ _ hx2 hCd2
    have h3 := key (C₁ * C₀ + 1) _ hx3 hCd3
    have h4 := key (Cμ * (CK : ℝ) * C₂) _ hx4 hCd4
    rw [hdN]
    linarith

end AhlbergHoffman.Strict.Improvement.FineIncrementsAux
