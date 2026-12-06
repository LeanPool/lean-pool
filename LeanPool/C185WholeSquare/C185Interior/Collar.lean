/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Native.NativeCell

/-! Exact equality of rare leading coefficients under arbitrary fixed
interior padding. The distinction between rarity and fourth-coefficient
equality matters: abundant cells need not have equal fourth coefficients. -/

@[expose] public section

noncomputable section
open Filter MeasureTheory C185Scan C185Square C185Native C185General
open scoped Topology
namespace C185Interior

theorem same_collar_order {L : ℕ} (u : Cell L) (hu : ∃ j, u j ≠ 0)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (H : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) :
    ∃ d ≤ 4, ∃ β : ℝ, (d<4 → 0<β) ∧
      ∀ a b, 8≤a → 8≤b →
        Tendsto (normAt s (fun n => collaredMass u a b μ (s n)) d) atTop (𝓝 β) := by
  obtain ⟨d, ⟨O⟩⟩ := concrete_collar_orders u hu H hs h0
  have hm : Monotone d := by
    intro k l kl
    exact order_antitone_scan (O k) (O l) hs h0 (fun n => collared_antitone u μ (s n) kl kl)
  obtain ⟨k,hk,he⟩ := equal_step_before_five d hm (O 0).lo (O 5).hi
  by_cases hd : d k≤4
  · have hd' : d (k+1)≤4 := he ▸ hd
    have hL : Tendsto (normAt s (fun n => collaredMass u k k μ (s n)) (d k))
        atTop (𝓝 (O k).rate) := by
      simpa [min_eq_left hd] using (O k).leading
    have hR : Tendsto (normAt s (fun n => collaredMass u (k+1) (k+1) μ (s n)) (d k))
        atTop (𝓝 (O (k+1)).rate) := by
      rw [he]; simpa [min_eq_left hd'] using (O (k+1)).leading
    have hsym (j : ℕ) (hj : 8≤j) :=
      radial_leading_persists u k j (by omega) H hs h0 hL hR
    refine ⟨d k,hd,(O (k+1)).rate,fun _ => (O (k+1)).positive hd',fun a b ha hb => ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hsym (max a b) (ha.trans (le_max_left ..)))
      (hsym 8 le_rfl)
      (fun n => div_le_div_of_nonneg_right (collared_antitone u μ (s n) (le_max_left ..)
        (le_max_right ..))
        (pow_nonneg (hs n).le _))
      (fun n => div_le_div_of_nonneg_right (collared_antitone u μ (s n) ha hb)
        (pow_nonneg (hs n).le _))
  · have d5 : d k=5 := by have := (O k).hi; omega
    have hZ : Tendsto (normAt s (fun n => collaredMass u k k μ (s n)) 4) atTop (𝓝 0) := by
      simpa [d5,(O k).vanish d5] using (O k).leading
    refine ⟨4,le_rfl,0,fun h=>False.elim (Nat.lt_irrefl _ h),fun a b ha hb=>?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZ
      (fun n=> div_nonneg measureReal_nonneg (pow_nonneg (hs n).le _))
      (fun n=> div_le_div_of_nonneg_right (collared_antitone u μ (s n) (by omega) (by omega))
        (pow_nonneg (hs n).le _))

theorem jets_of_finite_norm {m d : ℕ} (y : Cell m) (hd : d ≤ 4)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (H : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) {β : ℝ}
    (h : Tendsto (normAt s (fun n => cellMass m μ (s n) y) d) atTop (𝓝 β)) :
    (∀ j<d,(cellPoly μ c y).coeff j=0) ∧ (cellPoly μ c y).coeff d=β := by
  have hz (j : ℕ) (hj : j<d) : (cellPoly μ c y).coeff j=0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have A := (leading_cell y H j (hj.le.trans hd) (fun i hi=>ih i hi (hi.trans hj))).comp
        (positive_sequence_right hs h0)
      exact tendsto_nhds_unique A (norm_transfer hs h0 hj h)
  exact ⟨hz,tendsto_nhds_unique ((leading_cell y H d hd hz).comp (positive_sequence_right hs h0)) h⟩

/-- For true cell polynomials, once each side has eight measured zeros,
the shape is rare iff its expansion has no positive term below degree
four. In the rare case its degree-four coefficient is independent of
both padding lengths, even when it vanishes. -/
theorem pad_eight_rare_iff {L : ℕ} (u : Cell L) (hu : ∃ j, u j ≠ 0)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}
    (H : C185Physical.LinearTail μ c r) {a b : ℕ} (ha : 8 ≤ a) (hb : 8 ≤ b) :
    let p := cellPoly μ c (pad a b u)
    let e := eightPoly u μ c
    ((∀ j<4,p.coeff j=0) ↔ (∀ j<4,e.coeff j=0)) ∧
    ((∀ j<4,p.coeff j=0) → p.coeff 4=e.coeff 4) := by
  intro p e
  let s (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hs (n : ℕ) : 0<s n := by dsimp [s]; positivity
  have h0 : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  obtain ⟨d,hd,β,hβ,hh⟩ := same_collar_order u hu H hs h0
  have ⟨L₁,H₁⟩ := jets_of_finite_norm (pad a b u) hd H hs h0 (hh a b ha hb)
  have ⟨L₂,H₂⟩ := jets_of_finite_norm (pad 8 8 u) hd H hs h0 (hh 8 8 le_rfl le_rfl)
  change (∀ j<d,p.coeff j=0) at L₁
  change p.coeff d=β at H₁
  change (∀ j<d,e.coeff j=0) at L₂
  change e.coeff d=β at H₂
  by_cases d4 : d=4
  · subst d
    exact ⟨⟨fun _ => L₂,fun _ => L₁⟩,fun _ => H₁.trans H₂.symm⟩
  · have h : d<4 := lt_of_le_of_ne hd d4
    have v := (hβ h).ne'
    have x : ¬∀ j<4,p.coeff j=0 := fun g=>v (H₁.symm.trans (g d h))
    have y : ¬∀ j<4,e.coeff j=0 := fun g=>v (H₂.symm.trans (g d h))
    simp [x,y]

end C185Interior
