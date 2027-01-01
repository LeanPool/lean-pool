/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZI
public import LeanPool.MandelbrotLocalConnectivity.PtZK
public import LeanPool.MandelbrotLocalConnectivity.ReB

/-! # The coordinates of the bushes: the fields of `Re.Side` that do not concern the paths

Packages B9 and B12 of `notes-review/PartB-blueprint.md`.

* `exists_coord`: the exterior coordinate `Θ` of a full continuum `K`, continued into `K`, with
  value `0` at a given point (`PBw.Chart`), and its disks `{|χ| < κ}`;
* `diam_lvl`: the curve `|χ| = κ` is not smaller than a set that it encloses;
* `Side₀`: the fields of `Re.Side` without the paths, and `ext`: `χ = Θ / (1 + 2s)` outside the
  bush;
* `Fam.side₀`: **`Side₀` for all small `s`, then all large `l`, then all large `R` and `δ₀`, for
  every choice of the exterior maps.** The exterior map is unique up to a rotation, so the mark `χ
  = 1` is free on its curve.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Cusp MLC.Annul MLC.PBw MLC.Re
open MLC.CoverFacts (AC)
open MLC.Delay (Om)

noncomputable section
namespace MLC.Pt

/-! ## 1. One continuum -/

/-- `χ` = the exterior coordinate, continued into `K` -/
structure Coord (K : Set ℂ) (φ Θ : ℂ → ℂ) (a : ℂ) (ρ₀ : ℝ) (χ : ℂ ≃ₜ ℂ) : Prop where
  qc : QcH χ
  zero : χ a = 0
  out : ∀ w : ℂ, ρ₀ ≤ ‖w‖ → χ (φ w) = w
  mem : ∀ κ, ρ₀ ≤ κ → ∀ z, ‖χ z‖ < κ ↔ (z ∉ K → ‖Θ z‖ < κ)

variable {K : Set ℂ} {φ Θ : ℂ → ℂ} {a : ℂ} {ρ₀ : ℝ} {χ : ℂ ≃ₜ ℂ}

theorem exists_coord (X : Ext K φ Θ) (ha : a ∈ K) (hρ : 1 < ρ₀) : ∃ χ, Coord K φ Θ a ρ₀ χ :=
  by
  have hset : (closedBall (0 : ℂ) 1)ᶜ = {w | 1 < ‖w‖} := by ext w; simp
  obtain ⟨χ, h1, h2, ε, ε0, l, -, h3⟩ :=
    chart φ a ρ₀ hρ (by rw [hset]; exact X.φ_diff) (by rw [hset]; exact X.inj)
      (by rw [← Metric.cobounded_eq_cocompact]; exact X.φ_inf)
      (by rw [hset]; rintro ⟨w, hw, rfl⟩; exact X.φ_notMem w hw ha)
  refine ⟨χ, h1, by rw [h3 a (mem_ball_self ε0), sub_self, mul_zero], h2, fun κ hκ z => ?_⟩
  by_cases h : z ∉ K ∧ ρ₀ ≤ ‖Θ z‖
  · have h4 := h2 _ h.2
    rw [X.φ_Θ z h.1] at h4
    rw [h4]; exact ⟨fun h _ => h, fun h' => h' h.1⟩
  · have h5 : ‖χ z‖ < ρ₀ := by
      by_contra! h6
      have h7 : φ (χ z) = z := χ.injective (h2 _ h6)
      have h8 : 1 < ‖χ z‖ := hρ.trans_le h6
      refine h ⟨h7 ▸ X.φ_notMem _ h8, ?_⟩
      have h9 := X.Θ_φ _ h8
      rw [h7] at h9; rw [h9]; exact h6
    exact ⟨fun _ hz => (not_le.1 fun h6 => h ⟨hz, h6⟩).trans_le hκ, fun _ => h5.trans_le hκ⟩

namespace Coord
variable (C : Coord K φ Θ a ρ₀ χ)
include C

lemma memD (X : Ext K φ Θ) {y : ℝ} (hy : ρ₀ ≤ Real.exp (2 * π * y)) {z : ℂ} :
    ‖χ z‖ < Real.exp (2 * π * y) ↔ z ∈ D K (Px φ) y :=
  (C.mem _ hy z).trans (mem_ext X).symm

lemma isl {z : ℂ} (hz : z ∈ K) : ‖χ z‖ < ρ₀ := (C.mem _ le_rfl z).2 fun h => absurd hz h

/-- where the coordinate is holomorphic -/
lemma eq {z : ℂ} (X : Ext K φ Θ) (hρ : 1 < ρ₀) (hz : ρ₀ ≤ ‖χ z‖) : z ∉ K ∧ χ z = Θ z := by
  have h1 : z ∉ K := fun h => absurd (C.isl h) (not_lt.2 hz)
  have h2 : φ (χ z) = z := χ.injective (C.out _ hz)
  have h3 := X.Θ_φ _ (hρ.trans_le hz)
  rw [h2] at h3; exact ⟨h1, h3.symm⟩

/-- the disks are not large -/
lemma upper (X : Ext K φ Θ) (hK : IsCompact K) {κ : ℝ} (hρ : 1 < ρ₀) (hκ : ρ₀ ≤ κ) {x z : ℂ}
    (hx : x ∈ K) (hz : ‖χ z‖ < κ) : ‖z - x‖ ≤ 4 * κ * diam K :=
  by
  have d0 : 0 ≤ diam K := diam_nonneg
  by_cases h : z ∈ K
  · have h1 := dist_le_diam_of_mem hK.isBounded h hx
    rw [dist_eq_norm] at h1; nlinarith
  · have h1 := (C.mem _ hκ z).1 hz h
    have h2 := ext_size X hK hx (X.Θ_norm z h)
    rw [X.φ_Θ z h] at h2
    exact h2.trans (by gcongr)

end Coord

/-- a level curve of a homeomorphism is not smaller than a set inside -/
theorem diam_lvl (χ : ℂ ≃ₜ ℂ) {κ : ℝ} {T : Set ℂ} (hT : ∀ z ∈ T, ‖χ z‖ < κ) :
    diam T ≤ diam {z | ‖χ z‖ = κ} :=
  by
  have hb : Bornology.IsBounded {z | ‖χ z‖ = κ} :=
    by
    have h1 : IsCompact (χ.symm '' closedBall (0 : ℂ) κ) :=
      (isCompact_closedBall _ _).image χ.symm.continuous
    exact
      h1.isBounded.subset fun z hz =>
        ⟨χ z, mem_closedBall_zero_iff.2 (le_of_eq hz), χ.symm_apply_apply z⟩
          -- a half-line leaves the disk
  have ray : ∀ x ∈ T, ∀ v : ℂ, v ≠ 0 → ∃ s : ℝ, 0 ≤ s ∧ ‖χ (x + s * v)‖ = κ :=
    fun x hx v hv =>
    by
    have h1 : Tendsto (fun s : ℝ => ‖χ (x + s * v)‖) atTop atTop :=
      by
      have h2 : Tendsto (fun s : ℝ => x + s * v) atTop (cocompact ℂ) :=
        by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine
          tendsto_atTop_mono (f := fun s : ℝ => s * ‖v‖ - ‖x‖) (fun s => ?_)
            (tendsto_atTop_add_const_right _ _
              (tendsto_id.atTop_mul_const (norm_pos_iff.2 hv)))
        have h3 : ‖(s : ℂ) * v‖ ≤ ‖x + s * v‖ + ‖x‖ := by
          have := norm_sub_le (x + s * v) x; rwa [add_sub_cancel_left] at this
        rw [norm_mul, norm_real, Real.norm_eq_abs] at h3
        have := mul_le_mul_of_nonneg_right (le_abs_self s) (norm_nonneg v)
        linarith
      exact
        tendsto_norm_cocompact_atTop.comp
          (χ.isClosedEmbedding.tendsto_cocompact.comp h2)
    obtain ⟨M, hM, hM0⟩ :=
      ((h1.eventually_ge_atTop κ).and (eventually_ge_atTop 0)).exists
    have hc : ContinuousOn (fun s : ℝ => ‖χ (x + s * v)‖) (Icc 0 M) :=
      (by fun_prop : Continuous fun s : ℝ => ‖χ (x + s * v)‖).continuousOn
    obtain ⟨s, hs, e⟩ :=
      intermediate_value_Icc hM0 hc ⟨by simpa using (hT x hx).le, hM⟩
    exact ⟨s, hs.1, e⟩
  refine diam_le_of_forall_dist_le diam_nonneg fun x hx y hy => ?_
  rcases eq_or_ne x y with rfl | hne
  · rw [dist_self]; exact diam_nonneg
  obtain ⟨s, s0, hs⟩ := ray x hx (x - y) (sub_ne_zero.2 hne)
  obtain ⟨s', s0', hs'⟩ := ray y hy (y - x) (sub_ne_zero.2 hne.symm)
  refine le_trans ?_ (dist_le_diam_of_mem hb hs hs')
  rw [dist_eq_norm, dist_eq_norm,
    show x + s * (x - y) - (y + s' * (y - x)) = ((1 + s + s' : ℝ) : ℂ) * (x - y) by
      push_cast; ring,
    norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (x - y)]

/-! ## 2. The fields -/

/--
**The fields of `Re.Side` without the paths**, for `r = 1 + s/2`, `Λ = (1 + 2s) / (1 + s)`; `φ N
i` = the exterior map of the bush `i` of the level `N`
-/
structure Side₀ (c : ℂ) (n : ℕ → ℕ) (l : ℕ) (s r Λ R δ₀ : ℝ) (φ : ℕ → ℕ → ℂ → ℂ) where
  /-- The homeomorphic coordinates of the holes at each depth. -/
  χ : ℕ → ℕ → ℂ ≃ₜ ℂ
  /-- The radii of the round holes used for the side construction. -/
  ρ : ℕ → ℕ → ℝ
  ext :
    ∀ j,
      ∀ i < n (l * j),
        ∀ w : ℂ, (1 + s) / r ≤ ‖w‖ → χ j i (φ (l * j) i w) = w / (1 + 2 * s : ℝ)
  qc : ∀ j, ∀ i < n (l * j), QcH (χ j i)
  hol :
    ∀ j,
      ∀ i < n (l * j),
        DifferentiableOn ℂ (χ j i) {z | 1 / r < Λ * ‖χ j i z‖ ∧ ‖χ j i z‖ < r}
  zero : ∀ j, ∀ i < n (l * j), χ j i (pt c (Re.mk (n (l * j)) i)) = 0
  sib : ∀ j, ∀ i < n (l * j), ∀ i' < n (l * j), i ≠ i' → ∀ z, ‖χ j i z‖ < r → r ≤ ‖χ j i' z‖
  nest :
    ∀ j,
      ∀ i < n (l * (j + 1)), ∀ z, ‖χ (j + 1) i z‖ < r → Λ * ‖χ j (i % n (l * j)) z‖ ≤ 1 / r
  orb : ∀ j, ∀ κ, 1 ≤ κ → Λ * ‖χ j (κ % n (l * j)) (pt c κ)‖ ≤ 1 / r
  root : ∀ z, ‖χ 0 0 z‖ < r → FinOrb.Gr c z < δ₀
  ρ_pos : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), 0 < ρ j κ
  ρ_sib :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        ∀ κ' ∈ Icc 1 (n (l * j + 1)),
          κ ≠ κ' → ∀ z, ‖z - pt c κ‖ < r * ρ j κ → r * ρ j κ' ≤ ‖z - pt c κ'‖
  ρ_nest :
    ∀ j,
      ∀ κ ∈ Icc 1 (n (l * j + 1)),
        ∀ z, ‖z - pt c κ‖ < r * ρ j κ → Λ * ‖χ j (κ % n (l * j)) z‖ ≤ 1 / r
  size :
    ∀ j,
      ∀ i < n (l * j),
        ∃ (x : ℂ) (d : ℝ),
          0 < d ∧
            (∀ z, Λ * ‖χ j i z‖ < r → ‖z - x‖ < R * d) ∧
              d / R ≤ diam {z | Λ * ‖χ j i z‖ = 1} ∧
                (∀ i' < n (l * (j + 1)),
                    i' % n (l * j) = i → d / R ≤ diam {z | ‖χ (j + 1) i' z‖ = 1}) ∧
                  ∀ κ ∈ Icc 1 (n (l * j + 1)), κ % n (l * j) = i → d / R ≤ ρ j κ

/-- numbers in `[1, m]` with one residue are equal -/
lemma icc_mod {m κ κ' : ℕ} (h : κ ∈ Icc 1 m) (h' : κ' ∈ Icc 1 m) (hne : κ ≠ κ') :
    κ % m ≠ κ' % m := fun e =>
  hne
    (by
      rcases h.2.lt_or_eq with a | a <;> rcases h'.2.lt_or_eq with b | b
      · rwa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at e
      · rw [Nat.mod_eq_of_lt a, b, Nat.mod_self] at e; have := h.1; omega
      · rw [Nat.mod_eq_of_lt b, a, Nat.mod_self] at e; have := h'.1; omega
      · rw [a, b])

lemma mk_mod (m i : ℕ) : Re.mk m i % m = i % m := by
  unfold Re.mk; split_ifs with h
  · rw [h, Nat.mod_self, Nat.zero_mod]
  · rfl

namespace Fam
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (F : Fam K b c n t t' ρ y)
include F

/-- the radii of the round holes, in disks around the points -/
theorem radii' {r a₂ : ℝ} (r0 : 0 < r) (b0 : 0 < a₂) :
    ∃ c₁ : ℝ,
      0 < c₁ ∧
        ∃ δ : ℝ,
          0 < δ ∧
            (∀ N κ κ' : ℕ,
                κ % n (N + 1) ≠ κ' % n (N + 1) →
                  ∀ z,
                    ‖z - (f c)^[κ] 0‖ < r * (c₁ * diam (Bs c n (N + 1) κ)) →
                      r * (c₁ * diam (Bs c n (N + 1) κ')) ≤ ‖z - (f c)^[κ'] 0‖) ∧
              (∀ N κ : ℕ, r * (c₁ * diam (Bs c n (N + 1) κ)) ≤ a₂ * diam (Bs c n N κ)) ∧
                ∀ N κ : ℕ, δ * diam (Bs c n N κ) ≤ c₁ * diam (Bs c n (N + 1) κ) :=
  by
  have K0 := F.Kpos
  obtain ⟨c₂, c0, δ₂, d0, h1, -, h3⟩ :=
    F.radii r0 (s := 1 / (4 * K)) (by positivity)
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have m0 : 0 < min c₂ (a₂ / r) := lt_min c0 (by positivity)
  refine
    ⟨min c₂ (a₂ / r), m0, min c₂ (a₂ / r) / c₂ * δ₂, by positivity, fun N κ κ' h z hz => ?_,
      fun N κ => ?_, fun N κ => ?_⟩
  · refine le_trans ?_ (h1 N κ κ' h z (hz.trans_le ?_)) <;> gcongr <;> exact min_le_left _ _
  · have e1 : r * min c₂ (a₂ / r) ≤ a₂ := by have := min_le_right c₂ (a₂ / r); rwa [le_div_iff₀
      r0, mul_comm] at this
    rw [← mul_assoc]
    exact mul_le_mul e1 (diam_mono (F.sub N κ) (F.cont N κ).cpt.isBounded) diam_nonneg b0.le
  · have := h3 N κ κ rfl
    calc
      _ = min c₂ (a₂ / r) / c₂ * (δ₂ * diam (Bs c n N κ)) := by ring
      _ ≤ min c₂ (a₂ / r) / c₂ * (c₂ * diam (Bs c n (N + 1) κ)) := by gcongr
      _ = _ := by field_simp

/-- **the fields without the paths** -/
theorem side₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ l₀ : ℕ, ∀ l ≥ l₀, ∃ R₀ : ℝ,
  ∀ R ≥ R₀, ∃ δ₁ : ℝ, ∀ δ₀ ≥ δ₁, ∀ φ Θ : ℕ → ℕ → ℂ → ℂ, (∀ N i, Ext (Bs c n N i) (φ N i) (Θ N i)) →
    Nonempty (Side₀ c n l s (1 + s / 2) ((1 + 2 * s) / (1 + s)) R δ₀ φ) := by
  have K0 := F.Kpos
  have pp := Real.pi_pos
  have hpi := Real.pi_gt_three
  have q1 : 1 / (4 * K) < 1 / K / 2 := by
    rw [div_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨y₀, y0, hlow⟩ := ext_low (h₁ := 1 / K) (t := 1 / (4 * K)) (by positivity) q1
  refine ⟨min 1 y₀, lt_min one_pos y0, min_le_left _ _, fun s s0 hs => ?_⟩
  have s1 : s ≤ 1 := hs.trans (min_le_left _ _)
  have sy : s ≤ y₀ := hs.trans (min_le_right _ _)
  set r := 1 + s / 2 with hr
  set M := 1 + 2 * s with hM
  set ρ₀ := (1 + s) / r with hρ₀
  have r1 : 1 < r := by rw [hr]; linarith
  have r0 : 0 < r := by linarith
  have M0 : 0 < M := by rw [hM]; linarith
  have t0 : 0 < 1 + s := by linarith
  have p1 : 1 < ρ₀ := by rw [hρ₀, lt_div_iff₀ r0, hr]; linarith
  have p0 : 0 < ρ₀ := by linarith
  have pM : ρ₀ ≤ 1 + s := div_le_self t0.le r1.le
  have pMr : ρ₀ ≤ M * r := by nlinarith
  have hexp : M * r ≤ Real.exp (2 * π * y₀) := by
    have h1 := Real.add_one_le_exp (2 * π * y₀)
    have h2 : M * r ≤ 1 + 4 * s := by rw [hM, hr]; nlinarith
    nlinarith
  -- the exterior collar of radius `ρ₀`
  set yy := Real.log ρ₀ / (2 * π) with hyy
  have yy0 : 0 < yy := div_pos (Real.log_pos p1) (by positivity)
  have eyy : Real.exp (2 * π * yy) = ρ₀ := by rw [hyy, mul_div_cancel₀ _ (by positivity),
    Real.exp_log p0]
  obtain ⟨c₀, c0, hin⟩ := ball_in yy yy0
  obtain ⟨c₁, c10, δ, d0, g1, g2, g3⟩ := F.radii' (r := r) (a₂ := c₀) r0 c0
  obtain ⟨l₀, hl₀⟩ := F.decay (ε := c₀ / (8 * (M * r))) (by positivity)
  refine ⟨l₀, fun l hl => ?_⟩
  obtain ⟨A, A1, hA⟩ := F.steps l
  have A0 : 0 < A := by linarith
  refine ⟨max (4 * ((1 + s) * r) + 1) (max A (1 / δ)), fun R hR => ?_⟩
  have R1 : 4 * ((1 + s) * r) + 1 ≤ R := (le_max_left _ _).trans hR
  have R2 : A ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have R3 : 1 / δ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have R0 : 0 < R := A0.trans_le R2
  -- the potential
  obtain ⟨B, hB⟩ := (isCompact_closedBall (pt c (Re.mk (n 0) 0)) (4 * (M * r) * diam (Bs c n 0
    0))).exists_bound_of_continuousOn (MLC.Delay.Gr_continuous c).continuousOn
  refine ⟨B + 1, fun δ₀ hδ₀ φ Θ hX => ?_⟩
  have mem_a : ∀ N i, pt c (Re.mk (n N) i) ∈ Bs c n N i := fun N i => congr (mk_mod (n N) i)
    ▸ F.orb N _
  choose C hC using fun N i => exists_coord (hX N i) (mem_a N i) p1
  have cc := fun N i => F.cont N i
  have dp := fun N i => F.diam_pos N i
  -- the disks around the points of a bush
  have inn : ∀ N i, ∀ x ∈ Bs c n N i, ∀ z, ‖z - x‖ < c₀ * diam (Bs c n N i) → ‖C N i z‖ < ρ₀ :=
    fun N i x hx z hz => by
    have h1 := hin _ _ (yy + 1) (ext_coll (hX N i) (cc N i).cpt (cc N i).conn _) (px_diff (hX N i)
      _) (by linarith) x hx (show z ∈ ball x _ by rwa [mem_ball, dist_eq_norm])
    rw [← eyy]; exact ((hC N i).memD (hX N i) eyy.ge).2 h1
  -- the scaled coordinates
  have Mc : ((M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
  set χ : ℕ → ℕ → ℂ ≃ₜ ℂ := fun j i => (C (l * j) i).trans (Homeomorph.mulLeft₀ ((M : ℂ)⁻¹)
    (inv_ne_zero Mc)) with hχ
  have e1 : ∀ j i z, χ j i z = C (l * j) i z / (M : ℂ) := fun j i z => by
    change (M : ℂ)⁻¹ * _ = _; rw [div_eq_inv_mul]; rfl
  have e2 : ∀ j i z, ‖χ j i z‖ = ‖C (l * j) i z‖ / M := fun j i z => by rw [e1, norm_div, norm_real,
    Real.norm_of_nonneg M0.le]
  have e3 : ∀ j i z, M / (1 + s) * ‖χ j i z‖ = ‖C (l * j) i z‖ / (1 + s) := fun j i z => by
    rw [e2]; field_simp
  have k1 : ∀ j i z, ‖χ j i z‖ < r ↔ ‖C (l * j) i z‖ < M * r := fun j i z => by rw [e2,
    div_lt_iff₀ M0, mul_comm r M]
  have k2 : ∀ j i z, ‖C (l * j) i z‖ < ρ₀ → M / (1 + s) * ‖χ j i z‖ ≤ 1 / r := fun j i z h => by
    rw [e3, div_le_div_iff₀ t0 r0, one_mul]; rw [hρ₀, lt_div_iff₀ r0] at h; exact h.le
  have k3 : ∀ j i z, 1 / r < M / (1 + s) * ‖χ j i z‖ → ρ₀ < ‖C (l * j) i z‖ := fun j i z h => by
    rw [e3, div_lt_div_iff₀ r0 t0, one_mul] at h; rwa [hρ₀, div_lt_iff₀ r0]
  -- the disks of two bushes of one level
  have low : ∀ N i, ∃ PX, IsRing c n N i PX ∧ ∀ z, ‖C N i z‖ < M * r → z ∈ D (Bs c n N i)
    PX (1 / (4 * K)) := fun N i => by
    obtain ⟨X', σ, E, hX', PX, G, -, h1, -⟩ := F.fill N i
    refine ⟨PX, ⟨_, G.ac⟩, fun z hz => ?_⟩
    exact hlow _ _ _ (hX N i) (cc N i).cpt (cc N i).conn _ _ _ G.ac (bsh_off (F.chain (N + 1)
      (by omega)) i) h1 (((hC N i).memD (hX N i) (pMr.trans hexp)).1 (hz.trans_le hexp))
  refine ⟨{ χ := χ, ρ := fun j κ => c₁ * diam (Bs c n (l * j + 1) κ), ext :=
        ?_, qc := ?_, hol := ?_, zero := ?_, sib := ?_, nest := ?_, orb :=
        ?_, root := ?_, ρ_pos := ?_, ρ_sib := ?_, ρ_nest := ?_, size := ?_ }⟩
  · exact fun j i _ w hw => by rw [e1, (hC _ i).out w hw]
  · intro j i _
    obtain ⟨k, hk⟩ := Rd.Qc.trans (hC (l * j) i).qc (qc_mul (inv_ne_zero Mc))
    exact ⟨k, hk⟩
  · intro j i _
    have h1 : ∀ z ∈ {z | 1 / r < M / (1 + s) * ‖χ j i z‖ ∧ ‖χ j i z‖ < r}, z ∉ Bs c n (l * j)
      i ∧ C (l * j) i z = Θ (l * j) i z := fun z hz => (hC _ i).eq (hX _ i) p1 (k3 j i z hz.1).le
    refine DifferentiableOn.congr (f := fun z => Θ (l * j) i z / (M : ℂ)) ((((hX _ i).Θ_diff (cc _
      i).cpt.isClosed).mono fun z hz => (h1 z hz).1).div_const _) fun z hz => ?_
    rw [e1, (h1 z hz).2]
  · exact fun j i _ => by rw [e1, (hC _ i).zero, zero_div]
  · intro j i hi i' hi' hne z hz
    by_contra! h
    obtain ⟨PX, A, h1⟩ := low (l * j) i
    obtain ⟨PX', A', h2⟩ := low (l * j) i'
    refine disjoint_left.1 (F.sib (by rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'])
      A A' (one_div_le_one_div_of_le (by positivity) (by linarith))) (h1 z ((k1 j i z).1 hz))
      (h2 z ((k1 j i' z).1 h))
  · intro j i _ z hz
    have h1 := (k1 _ _ _).1 hz
    have e : l * (j + 1) = l * j + l := by ring
    rw [e] at h1
    have ha := mem_a (l * j + l) i
    have h2 := (hC _ i).upper (hX _ i) (cc _ i).cpt p1 pMr ha h1
    have h3 := hl₀ l hl (l * j) i
    have eb : Bs c n (l * j) (i % n (l * j)) = Bs c n (l * j) i := congr (Nat.mod_mod _ _)
    refine k2 j _ z (inn _ _ _ (eb ▸ F.sub' (l * j) l i ha) z ?_)
    rw [eb]
    have h4 : 0 < c₀ * diam (Bs c n (l * j) i) := mul_pos c0 (dp _ i)
    calc _ ≤ _ := h2
      _ ≤ 4 * (M * r) * (c₀ / (8 * (M * r)) * diam (Bs c n (l * j) i)) := by gcongr
      _ = c₀ * diam (Bs c n (l * j) i) / 2 := by field_simp; ring
      _ < _ := by linarith
  · exact fun j κ _ => k2 j _ _ ((hC _ _).isl (congr (N := l * j) (Nat.mod_mod κ _) ▸ F.orb (l * j)
    κ))
  · intro z hz
    have h1 := (k1 _ _ _).1 hz
    rw [mul_zero] at h1
    have h2 := (hC 0 0).upper (hX 0 0) (cc 0 0).cpt p1 pMr (mem_a 0 0) h1
    have h3 := hB z (by rwa [mem_closedBall, dist_eq_norm])
    have h4 := (le_abs_self _).trans h3
    linarith
  · exact fun j κ _ => mul_pos c10 (dp _ _)
  · exact fun j κ h κ' h' hne z hz => g1 (l * j) κ κ' (icc_mod h h' hne) z hz
  · intro j κ _ z hz
    have eb : Bs c n (l * j) (κ % n (l * j)) = Bs c n (l * j) κ := congr (Nat.mod_mod _ _)
    exact k2 j _ z (inn _ _ _ (eb ▸ F.orb (l * j) κ) z (by rw [eb]; exact hz.trans_le (g2 (l * j)
      κ)))
  · intro j i hi
    have dX := dp (l * j) i
    refine ⟨pt c (Re.mk (n (l * j)) i), diam (Bs c n (l * j) i), dX, fun z hz => ?_, ?_,
      fun i' _ hi' => ?_, fun κ _ hκ => ?_⟩
    · rw [e3, div_lt_iff₀ t0, mul_comm r (1 + s)] at hz
      have h1 := (hC _ i).upper (hX _ i) (cc _ i).cpt p1 (pM.trans (le_mul_of_one_le_right t0.le
        r1.le)) (mem_a (l * j) i) hz
      nlinarith
    · have h1 : {z | M / (1 + s) * ‖χ j i z‖ = 1} = {z | ‖C (l * j) i z‖ = 1 + s} :=
      by ext z; simp only [mem_ofPred_eq, e3]; exact div_eq_one_iff_eq t0.ne'
      rw [h1]
      refine le_trans (div_le_self dX.le (A1.trans R2)) (diam_lvl _ fun z hz => ((hC _ i).isl
        hz).trans_le pM)
    · have h1 : {z | ‖χ (j + 1) i' z‖ = 1} = {z | ‖C (l * (j + 1)) i' z‖ = M} :=
      by ext z; simp only [mem_ofPred_eq, e2]; exact div_eq_one_iff_eq M0.ne'
      rw [h1]
      refine le_trans ?_ (diam_lvl _ fun z hz => ((hC _ i').isl hz).trans_le (pM.trans
        (by rw [hM]; linarith)))
      have h2 := hA (l * j) i i' (by rw [hi', Nat.mod_eq_of_lt hi])
      rw [show l * (j + 1) = l * j + l by ring, div_le_iff₀ R0]
      calc _ ≤ _ := h2
        _ ≤ R * _ := by gcongr
        _ = _ := mul_comm _ _
    · have eb : Bs c n (l * j) i = Bs c n (l * j) κ := congr (by rw [hκ, Nat.mod_eq_of_lt hi])
      have h2 := g3 (l * j) κ
      rw [← eb] at h2
      refine le_trans ?_ h2
      rw [div_le_iff₀ R0]
      rw [div_le_iff₀ d0] at R3
      nlinarith

end Fam
end MLC.Pt
