/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ParaJB

/-!
# Perturbed parabolic points, I: the sector estimate

Paper proof: notes-review/WakeRoot-proof.md, Section 3.3.
A map `u ↦ u' = u (1 + A)` with `A = s + a u^q + (small)`, `a ≠ 0`, `s` small with `|Im s| ≤ Re s
/ 20`, in the coordinate `W = 1/(a u^q)`. The map repels from `0`, with multiplier `1 + s`; for `s
= 0` it is a parabolic germ with `q` repelling directions.
* `back`: one step backwards is `W = W' + q (1 + s W') + e`, `|e| ≤ ε (1 + |s| |W'|)`;
* `Dm σ ρ`: the region `{ρ ≤ Re W, |Im W| ≤ Re W} ∪ {ρ ≤ |W|, 4 ≤ σ |W|}`, `σ = Re s`;
* `dm_step`: **one step backwards maps `Dm σ ρ` into `Dm σ (ρ + 1/2)`, for all small `s` at once.**
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.RootP

/-- the coordinate `1/(a u^q)` -/
noncomputable def Wf (a : ℂ) (q : ℕ) (u : ℂ) : ℂ := (a * u ^ q)⁻¹

/-- the region -/
def Dm (σ ρ : ℝ) : Set ℂ := {W | (ρ ≤ W.re ∧ |W.im| ≤ W.re) ∨ (ρ ≤ ‖W‖ ∧ 4 ≤ σ * ‖W‖)}

lemma dm_norm {σ ρ : ℝ} {W : ℂ} (h : W ∈ Dm σ ρ) : ρ ≤ ‖W‖ := by
  rcases h with h | h
  · exact h.1.trans (re_le_norm W)
  · exact h.1

lemma dm_mono {σ ρ ρ' : ℝ} (h : ρ ≤ ρ') : Dm σ ρ' ⊆ Dm σ ρ := fun _ hW =>
  hW.imp (fun h1 => ⟨h.trans h1.1, h1.2⟩) fun h1 => ⟨h.trans h1.1, h1.2⟩

variable {a : ℂ} {q : ℕ}

lemma wf_mul (ha : a ≠ 0) {u : ℂ} (hu : u ≠ 0) : Wf a q u * (a * u ^ q) = 1 :=
  inv_mul_cancel₀ (mul_ne_zero ha (pow_ne_zero _ hu))

lemma wf_norm (u : ℂ) : ‖Wf a q u‖ = (‖a‖ * ‖u‖ ^ q)⁻¹ := by rw [Wf, norm_inv, norm_mul, norm_pow]

lemma wf_step (u A : ℂ) : Wf a q (u * (1 + A)) = Wf a q u * ((1 + A) ^ q)⁻¹ := by
  rw [Wf, Wf, mul_pow, ← mul_assoc, mul_inv]

/-- a point is near `0` if its coordinate is large -/
lemma small_of_large (ha : a ≠ 0) (q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ∀ u : ℂ, R ≤ ‖Wf a q u‖ → ‖u‖ < δ :=
  by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h0 : 0 < ‖a‖ * δ ^ q := by positivity
  refine ⟨(‖a‖ * δ ^ q)⁻¹ + 1, by positivity, fun u h => ?_⟩
  by_contra! h1
  have h2 : ‖Wf a q u‖ ≤ (‖a‖ * δ ^ q)⁻¹ := by
    rw [wf_norm]; exact inv_anti₀ h0 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h1 q)
        ha0.le)
  linarith

/-- the error of one step, in terms of the point `W` -/
lemma back_aux (ha : a ≠ 0) (hq : 0 < q) {κ : ℝ} (hκ0 : 0 < κ) : ∃ η > 0, ∀ u s A : ℂ,
  u ≠ 0 → ‖s‖ < η → ‖a * u ^ q‖ < η → ‖A - s - a * u ^ q‖ ≤ η * (‖s‖ + ‖a * u ^ q‖) →
    ‖Wf a q u - Wf a q (u * (1 + A)) - q * (1 + s * Wf a q u)‖ ≤ 2 * κ * (1 + ‖s‖ * ‖Wf a q u‖) :=
      by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨δ₀, hδ₀, hinv⟩ := ParaJ.inv_pow_near q (half_pos hκ0)
  set η := min (κ / q) (min (δ₀ / 4) 1) with hη
  have e1 : η ≤ κ / q := min_le_left _ _
  have e2 : η ≤ δ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) one_pos)
  rw [le_div_iff₀ (by positivity)] at e1
  refine ⟨η, hη0, fun u s A hu hs hau hA => ?_⟩
  set x := a * u ^ q with hx
  set W := Wf a q u with hW
  set W' := Wf a q (u * (1 + A)) with hW'
  have hWx : W * x = 1 := wf_mul ha hu
  have hWn : ‖W‖ * ‖x‖ = 1 := by rw [← norm_mul, hWx, norm_one]
  have hs0 := norm_nonneg s; have hx0 := norm_nonneg x; have hW0 := norm_nonneg W
  -- the size of `A`
  have hA1 : ‖A‖ ≤ 2 * (‖s‖ + ‖x‖) := by
    have h1 : A = (A - s - x) + (s + x) := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le s x
    have h2 : η * (‖s‖ + ‖x‖) ≤ 1 * (‖s‖ + ‖x‖) := mul_le_mul_of_nonneg_right e3 (by positivity)
    linarith
  have hA2 : ‖A‖ < δ₀ := by linarith
  set t := ‖s‖ * ‖W‖ with ht
  have ht0 : 0 ≤ t := mul_nonneg hs0 hW0
  have hWA : ‖W * A‖ ≤ 2 * (1 + t) := by
    rw [norm_mul]
    calc ‖W‖ * ‖A‖ ≤ ‖W‖ * (2 * (‖s‖ + ‖x‖)) := mul_le_mul_of_nonneg_left hA1 hW0
      _ = 2 * (‖W‖ * ‖x‖ + t) := by rw [ht]; ring
      _ = 2 * (1 + t) := by rw [hWn]
  have h1 : ‖W' - W + q * (W * A)‖ ≤ κ * (1 + t) := by
    have h2 : W' - W + q * (W * A) = W * (((1 + A) ^ q)⁻¹ - 1 + q * A) := by rw [hW', wf_step]; ring
    rw [h2, norm_mul]
    calc ‖W‖ * ‖((1 + A) ^ q)⁻¹ - 1 + q * A‖ ≤ ‖W‖ * (κ / 2 * ‖A‖) :=
      mul_le_mul_of_nonneg_left (hinv A hA2) hW0
      _ = κ / 2 * ‖W * A‖ := by rw [norm_mul]; ring
      _ ≤ κ / 2 * (2 * (1 + t)) := mul_le_mul_of_nonneg_left hWA (by positivity)
      _ = κ * (1 + t) := by ring
  have h2 : ‖W * A - (1 + s * W)‖ ≤ η * (1 + t) := by
    have h3 : W * A - (1 + s * W) = W * (A - s - x) := by rw [← hWx]; ring
    rw [h3, norm_mul]
    calc ‖W‖ * ‖A - s - x‖ ≤ ‖W‖ * (η * (‖s‖ + ‖x‖)) := mul_le_mul_of_nonneg_left hA hW0
      _ = η * (‖W‖ * ‖x‖ + t) := by rw [ht]; ring
      _ = η * (1 + t) := by rw [hWn]
  have h4 : W - W' - q * (1 + s * W) = -(W' - W + q * (W * A)) + q * (W * A - (1 + s * W)) :=
    by ring
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_natCast]
  have h5 : (q : ℝ) * ‖W * A - (1 + s * W)‖ ≤ κ * (1 + t) := by
    calc (q : ℝ) * ‖W * A - (1 + s * W)‖ ≤ q * (η * (1 + t)) := mul_le_mul_of_nonneg_left h2 (by
      positivity)
      _ = η * q * (1 + t) := by ring
      _ ≤ κ * (1 + t) := mul_le_mul_of_nonneg_right e1 (by positivity)
  linarith

/-- `W` in terms of `W'` -/
lemma swap {q : ℝ} (hq : 0 ≤ q) {κ : ℝ} (hκ1 : κ ≤ 1 / 2) {s W W' : ℂ}
    (h1 : ‖s‖ * (q + 1) ≤ 1 / 4) (h2 : ‖s‖ * (q * (q + 1)) ≤ κ)
    (h3 : ‖W - W' - q * (1 + s * W)‖ ≤ 2 * κ * (1 + ‖s‖ * ‖W‖)) :
    ‖W - W' - q * (1 + s * W')‖ ≤ 6 * κ * (1 + ‖s‖ * ‖W'‖) :=
  by
  have hs0 := norm_nonneg s
  set t := ‖s‖ * ‖W‖ with ht
  set t' := ‖s‖ * ‖W'‖ with ht'
  have ht0 : 0 ≤ t := mul_nonneg hs0 (norm_nonneg _)
  have hκ0 : 0 ≤ κ := (by positivity : 0 ≤ ‖s‖ * (q * (q + 1))).trans h2
  have h4 : ‖W - W'‖ ≤ (q + 1) * (1 + t) :=
    by
    have h5 : W - W' = (W - W' - q * (1 + s * W)) + q * (1 + s * W) := by ring
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    have h6 : ‖(q : ℂ) * (1 + s * W)‖ ≤ q * (1 + t) :=
      by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hq]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hq
      rw [norm_one, norm_mul]
    have h7 : 2 * κ * (1 + t) ≤ 1 * (1 + t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h5 : ‖s‖ * ‖W - W'‖ ≤ ‖s‖ * (q + 1) * (1 + t) := by
    calc
      ‖s‖ * ‖W - W'‖ ≤ ‖s‖ * ((q + 1) * (1 + t)) := mul_le_mul_of_nonneg_left h4 hs0
      _ = _ := by ring
  have h7 : 1 + t ≤ 2 * (1 + t') :=
    by
    have h8 : ‖W‖ ≤ ‖W'‖ + ‖W - W'‖ := by have := norm_add_le W' (W - W'); rwa [add_sub_cancel]
        at this
    have h9 : t ≤ t' + ‖s‖ * ‖W - W'‖ := by
      rw [ht, ht', ← mul_add]
      exact mul_le_mul_of_nonneg_left h8 hs0
    have h10 : ‖s‖ * (q + 1) * (1 + t) ≤ 1 / 4 * (1 + t) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have : 0 ≤ t' := mul_nonneg hs0 (norm_nonneg _)
    linarith
  have h8 : W - W' - q * (1 + s * W') = (W - W' - q * (1 + s * W)) + q * (s * (W - W')) :=
    by ring
  rw [h8]
  refine (norm_add_le _ _).trans ?_
  have h9 : ‖(q : ℂ) * (s * (W - W'))‖ ≤ κ * (1 + t) :=
    by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hq, norm_mul]
    calc
      q * (‖s‖ * ‖W - W'‖) ≤ q * (‖s‖ * (q + 1) * (1 + t)) :=
        mul_le_mul_of_nonneg_left h5 hq
      _ = ‖s‖ * (q * (q + 1)) * (1 + t) := by ring
      _ ≤ κ * (1 + t) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h10 : 3 * κ * (1 + t) ≤ 3 * κ * (2 * (1 + t')) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  linarith

/-- **One step backwards.** -/
theorem back (ha : a ≠ 0) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0,
      ∀ u s A : ℂ,
        u ≠ 0 →
          ‖s‖ < η →
            ‖a * u ^ q‖ < η →
              ‖A - s - a * u ^ q‖ ≤ η * (‖s‖ + ‖a * u ^ q‖) →
                ‖Wf a q u - Wf a q (u * (1 + A)) - q * (1 + s * Wf a q (u * (1 + A)))‖ ≤
                  ε * (1 + ‖s‖ * ‖Wf a q (u * (1 + A))‖) :=
  by
  set κ := min (1 / 2) (ε / 6) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : 6 * κ ≤ ε := by have : κ ≤ ε / 6 := min_le_right _ _; linarith
  obtain ⟨η, hη, h⟩ := back_aux ha hq hκ0
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine
    ⟨min η (min (1 / (4 * (q + 1))) (κ / (q * (q + 1)))),
      lt_min hη (lt_min (by positivity) (by positivity)), fun u s A hu hs hau hA => ?_⟩
  have e1 := hs.trans_le (min_le_left _ _)
  have e2 := (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have e3 := (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  rw [le_div_iff₀ (by positivity)] at e2 e3
  have h1 :=
    h u s A hu e1 (hau.trans_le (min_le_left _ _))
      (hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
  have h2 := swap (q := q) hq0.le hκ1 (by linarith) e3 (by push_cast; exact h1)
  push_cast at h2
  exact h2.trans (mul_le_mul_of_nonneg_right hκ2 (by positivity))

/-- **The region is invariant under one step backwards**, and the points move to infinity.
-/
theorem dm_step (hq : 0 < q) {s W W' : ℂ} {ρ : ℝ} (hs : 0 < s.re) (hs' : |s.im| ≤ s.re / 20)
    (h : W' ∈ Dm s.re ρ) (he : ‖W - W' - q * (1 + s * W')‖ ≤ 1 / 100 * (1 + ‖s‖ * ‖W'‖)) :
    W ∈ Dm s.re (ρ + 1 / 2) :=
  by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set σ := s.re with hσ
  set e := W - W' - q * (1 + s * W') with hedef
  have hsn : ‖s‖ ≤ 21 / 20 * σ := by
    have := norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs] at this
    linarith
  have hW0 := norm_nonneg W'
  have eW : W = W' * (1 + q * s) + q + e := by rw [hedef]; ring
  by_cases h4 : 4 ≤ σ * ‖W'‖
  · -- the linear regime
    have hρ := dm_norm h
    have h1 : 1 + q * σ ≤ ‖1 + q * s‖ :=
      by
      have := re_le_norm (1 + q * s)
      simpa using this
    have h2 : ‖W'‖ * (1 + q * σ) ≤ ‖W' * (1 + q * s)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h1 hW0
    have h3 : ‖W' * (1 + q * s)‖ ≤ ‖W‖ + q + ‖e‖ :=
      by
      have h5 : W' * (1 + q * s) = W - q - e := by rw [eW]; ring
      rw [h5]
      refine (norm_sub_le _ _).trans ?_
      have := norm_sub_le W (q : ℂ)
      rw [norm_natCast] at this; linarith
    have h5 : ‖s‖ * ‖W'‖ ≤ 21 / 20 * (σ * ‖W'‖) := by nlinarith
    have h6 : (4 : ℝ) * q ≤ q * (σ * ‖W'‖) := by nlinarith
    have h7 : σ * ‖W'‖ ≤ q * (σ * ‖W'‖) := by nlinarith
    have h8 : ‖W'‖ + 1 / 2 ≤ ‖W‖ := by nlinarith
    exact Or.inr ⟨by linarith, h4.trans (mul_le_mul_of_nonneg_left (by linarith) hs.le)⟩
  · -- the parabolic regime
    push Not at h4
    obtain ⟨h1, h2⟩ := h.resolve_right fun h => absurd h.2 (not_le.2 h4)
    set X := W'.re; set Z := W'.im
    have hX : 0 ≤ X := (abs_nonneg _).trans h2
    have hσX : σ * X < 4 := (mul_le_mul_of_nonneg_left (re_le_norm W') hs.le).trans_lt h4
    have hσX0 : 0 ≤ σ * X := mul_nonneg hs.le hX
    have h5 : ‖e‖ ≤ 6 / 100 :=
      by
      have : ‖s‖ * ‖W'‖ ≤ 21 / 20 * (σ * ‖W'‖) := by nlinarith
      linarith
    have her := (abs_le.1 ((abs_re_le_norm e).trans h5));
    have hei := (abs_le.1 ((abs_im_le_norm e).trans h5))
    have hre : W.re = X + q * (σ * X - s.im * Z) + q + e.re := by
      rw [eW]; simp [X, Z, hσ]
      ring
    have him : W.im = Z + q * (σ * Z + s.im * X) + e.im := by rw [eW]; simp [X, Z, hσ]; ring
    have h6 : |s.im * Z| ≤ σ * X / 20 := by
      rw [abs_mul]
      calc
        |s.im| * |Z| ≤ σ / 20 * X := mul_le_mul hs' h2 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h7 : |s.im * X| ≤ σ * X / 20 :=
      by
      rw [abs_mul, abs_of_nonneg hX]
      calc
        |s.im| * X ≤ σ / 20 * X := mul_le_mul_of_nonneg_right hs' hX
        _ = _ := by ring
    have a6 := abs_le.1 h6; have a7 := abs_le.1 h7; have a2 := abs_le.1 h2
    have b1 : σ * Z ≤ σ * X := mul_le_mul_of_nonneg_left a2.2 hs.le
    have b2 : -(σ * X) ≤ σ * Z := by have := mul_le_mul_of_nonneg_left a2.1 hs.le; linarith
    refine Or.inl ⟨?_, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [hre]; nlinarith
    · rw [hre, him]; nlinarith
    · rw [hre, him]; nlinarith

end MLC.RootP
