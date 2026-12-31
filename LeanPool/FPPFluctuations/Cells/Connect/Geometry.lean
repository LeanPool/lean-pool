/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.DyadicBoxes
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.OsTools
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometry of the trial-scale connection chain

Ported from nitromannitol/FPP-variance@95ee324:
IsotropicVariance/Paper/Proofs/Profiles/DyadicBoxes.lean
Ported from nitromannitol/FPP-variance@95ee324:
IsotropicVariance/Paper/Proofs/Profiles/DyadicTree.lean

The dyadic indexing is reused directly. The bounds here allow a box of radius
`t / 8` about its center and keep the projection error as a deterministic term.
-/

public section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Paper.Proofs.Profiles
open MeasureTheory Set Metric Finset
open scoped RealInnerProductSpace

namespace FPPFluctuations.Cells

variable {m : ℕ}

section Geometry

variable {g : Pt m ≃ᵃⁱ[ℝ] Pt m} {r₀ : ℝ} {r : Fin m → ℝ} {x e : Pt m} {t w : ℝ}

private lemma connect_norm_le_of_close (hrad : ∀ v ∈ stdBox r₀ r, ‖v‖ ≤ t / 8)
    {d : Pt m} {c : ℝ} (hc : 0 < c) (hd₀ : |Pt.lon d| ≤ c * r₀)
    (hd : ∀ k, |Pt.tr d k| ≤ c * r k) : ‖d‖ ≤ c * (t / 8) := by
  have hη : c⁻¹ • d ∈ stdBox r₀ r := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Pt.lon_smul, abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc]
      exact hd₀
    · rw [Pt.tr_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc,
        inv_mul_le_iff₀ hc]
      exact hd k
  have h := hrad _ hη
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc, inv_mul_le_iff₀ hc] at h
  exact h

/-- A point `v` of the box seen from `x`: its component along `e` is at least `7t/8`, its length
at most `9t/8`, and its length exceeds that component by at most `w²/t`. -/
private lemma connect_vertex_bounds (he : ‖e‖ = 1) (hg0 : g 0 = x + t • e)
    (hrad : ∀ v ∈ stdBox r₀ r, ‖v‖ ≤ t / 8)
    (hline : ∀ z ∈ g '' stdBox r₀ r, ‖perp e (z - x)‖ ≤ w) (ht : 0 < t) {v : Pt m}
    (hv : v ∈ stdBox r₀ r) :
    7 / 8 * t ≤ ⟪g v - x, e⟫ ∧ ‖g v - x‖ ≤ 9 / 8 * t ∧
      ‖g v - x‖ - ⟪g v - x, e⟫ ≤ w ^ 2 / t := by
  have hv0 := hrad _ hv
  set L := g.linearIsometryEquiv v with hL
  have hnorm : ‖L‖ = ‖v‖ := g.linearIsometryEquiv.norm_map v
  have hu : g v - x = L + t • e := by
    have h := g.map_vsub v 0
    simp only [vsub_eq_sub, sub_zero, hg0] at h
    rw [hL, h]
    abel
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hin : ⟪g v - x, e⟫ = ⟪L, e⟫ + t := by
    rw [hu, inner_add_left, real_inner_smul_left, hee, mul_one]
  have hLe : |⟪L, e⟫| ≤ t / 8 := (abs_real_inner_le_norm L e).trans (by
    rw [he, mul_one, hnorm]; exact hv0)
  have hlow : 7 / 8 * t ≤ ⟪g v - x, e⟫ := by
    rw [hin]
    linarith only [neg_abs_le ⟪L, e⟫, hLe]
  have hup : ‖g v - x‖ ≤ 9 / 8 * t := by
    rw [hu]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht, hnorm]
    linarith only [hv0]
  refine ⟨hlow, hup, ?_⟩
  have hpos : 0 < ⟪g v - x, e⟫ := lt_of_lt_of_le (by positivity) hlow
  refine (norm_sub_inner_le he hpos).trans ?_
  have hp := hline _ (mem_image_of_mem g hv)
  have hp2 : ‖perp e (g v - x)‖ ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [div_le_div_iff₀ (by positivity) ht]
  exact (mul_le_mul_of_nonneg_right hp2 ht.le).trans
    (mul_le_mul_of_nonneg_left (by linarith only [ht, hlow]) (sq_nonneg w))


/-- The dyadic step has length between one third and one times the generation
scale, and its projection error is quadratic in the transverse bound. -/
private lemma connect_attached_step (he : ‖e‖ = 1) (hg0 : g 0 = x + t • e)
    (hrad : ∀ v ∈ stdBox r₀ r, ‖v‖ ≤ t / 8)
    (hline : ∀ z ∈ g '' stdBox r₀ r, ‖perp e (z - x)‖ ≤ w) (ht : 0 < t) (hr₀ : 0 ≤ r₀)
    (hr : ∀ k, 0 ≤ r k) (j : ℕ) (μ : Fin (m + 1) → ℕ) {σ : Fin (m + 1) → ℕ}
    (hσ : ∀ κ, σ κ < 2) :
    1 / 3 * genScale t j ≤ dist (attachedPt g r₀ r e t j μ)
        (attachedPt g r₀ r e t (j + 1) fun κ => 2 * μ κ + σ κ) ∧
      dist (attachedPt g r₀ r e t j μ)
          (attachedPt g r₀ r e t (j + 1) fun κ => 2 * μ κ + σ κ) ≤ genScale t j ∧
      dist (attachedPt g r₀ r e t j μ)
          (attachedPt g r₀ r e t (j + 1) fun κ => 2 * μ κ + σ κ) -
        ⟪attachedPt g r₀ r e t (j + 1) (fun κ => 2 * μ κ + σ κ) - attachedPt g r₀ r e t j μ, e⟫ ≤
          ((2 : ℝ) ^ j)⁻¹ * (1 / 2 * w ^ 2 / t) := by
  obtain ⟨h1, h2, h3⟩ := connect_vertex_bounds he hg0 hrad hline ht (boxVertex_mem hr₀ hr hσ)
  rw [dist_comm, dist_eq_norm, attachedPt_child hg0, norm_smul, real_inner_smul_left]
  set h : ℝ := ((2 : ℝ) ^ (j + 1))⁻¹ with hh
  have hpos : 0 < h := by positivity
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  set u := g (boxVertex r₀ r σ) - x with hu
  have hle := inner_le_norm he u
  have hgen : genScale t j = 2 * h * t := by
    simp only [genScale, hh, inv_two_pow_succ]
    ring
  have hinv : ((2 : ℝ) ^ j)⁻¹ = 2 * h := by
    simp only [hh, inv_two_pow_succ]
    ring
  rw [hgen, hinv]
  have h4 := mul_le_mul_of_nonneg_left (h1.trans hle) hpos.le
  have h5 := mul_le_mul_of_nonneg_left h2 hpos.le
  have h6 := mul_le_mul_of_nonneg_left h3 hpos.le
  have hht : 0 < h * t := by positivity
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h4, hht]
  · linarith only [h5, hht]
  · have e1 : h * (w ^ 2 / t) = 2 * h * (1 / 2 * w ^ 2 / t) := by ring
    linarith only [h6, e1]

/-- A point of a subbox of generation `j` is within `(9/8) 2^{−j} t` of the attached point. -/
private lemma connect_dist_attached_le (he : ‖e‖ = 1)
    (hrad : ∀ v ∈ stdBox r₀ r, ‖v‖ ≤ t / 8) (ht : 0 < t)
    {j : ℕ} {μ : Fin (m + 1) → ℕ} {y : Pt m}
    (hy₀ : |Pt.lon (y - subboxCenter r₀ r j μ)| ≤ ((2 : ℝ) ^ j)⁻¹ * r₀)
    (hy : ∀ k, |Pt.tr (y - subboxCenter r₀ r j μ) k| ≤ ((2 : ℝ) ^ j)⁻¹ * r k) :
    dist (g y) (attachedPt g r₀ r e t j μ) ≤ 9 / 8 * genScale t j := by
  have h1 := connect_norm_le_of_close hrad (by positivity) hy₀ hy
  have hs : 0 < genScale t j := genScale_pos ht j
  have h2 : dist (g (subboxCenter r₀ r j μ)) (attachedPt g r₀ r e t j μ) = genScale t j := by
    rw [attachedPt, dist_eq_norm, sub_sub_cancel, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_pos hs]
  have h3 := dist_triangle (g y) (g (subboxCenter r₀ r j μ)) (attachedPt g r₀ r e t j μ)
  rw [h2, g.dist_map, dist_eq_norm y] at h3
  have h4 : ((2 : ℝ) ^ j)⁻¹ * (t / 8) = genScale t j / 8 := by
    simp only [genScale]
    ring
  rw [h4] at h1
  linarith only [h1, h3]

end Geometry

open scoped Classical in
/-- **The chain**: for a point `z = g y` of the box,
`T(x, z) − (z − x)·e` is at most the sum over `j < j₀` of the largest excess `X_j` of the pairs of
`𝒜_j` (any upper bounds `Y j`), plus the quadratic projection error, plus the last segment,
of length at most `9`. -/
private lemma connect_dyadic_chain (X : Setting m) {Bd : ℝ} (hBd : ∀ ω x, X.ρ ω x ≤ Bd) (hBd0 : 0 ≤
Bd)
    {g : Pt m ≃ᵃⁱ[ℝ] Pt m} {r₀ : ℝ} {r : Fin m → ℝ} {x e : Pt m} {t w : ℝ}
    (he : ‖e‖ = 1) (hg0 : g 0 = x + t • e)
    (hrad : ∀ v ∈ stdBox r₀ r, ‖v‖ ≤ t / 8)
    (hline : ∀ z ∈ g '' stdBox r₀ r, ‖perp e (z - x)‖ ≤ w) (ht : 16 ≤ t)
    (Y : ℕ → X.Ω → ℝ)
    (hY : ∀ j ω, ∀ pq ∈ treePairs g r₀ r e t j,
      X.passTime ω pq.1 pq.2 - dist pq.1 pq.2 ≤ Y j ω)
    (ω : X.Ω) {y : Pt m} (hy : y ∈ stdBox r₀ r) :
    X.passTime ω x (g y) - ⟪g y - x, e⟫ ≤
      ∑ j ∈ range (dyadicDepth t), max (Y j ω) 0 + (w ^ 2 / t + 9 * (Bd + 1)) := by
  have htpos : 0 < t := by linarith only [ht]
  have hr₀ : 0 ≤ r₀ := (abs_nonneg _).trans hy.1
  have hr : ∀ k, 0 ≤ r k := fun k => (abs_nonneg _).trans (hy.2 k)
  set J := dyadicDepth t with hJ
  set p : ℕ → Pt m := fun j => attachedPt g r₀ r e t j (chainIndex r₀ r y j) with hp
  have hp0 : p 0 = x := by
    have h0 : subboxCenter r₀ r 0 (chainIndex r₀ r y 0) = 0 := by
      apply pt_ext
      · simp [subboxCenter, chainIndex_zero, cellCenter]
      · ext k
        simp [subboxCenter, chainIndex_zero, cellCenter]
    simp [p, attachedPt, h0, hg0, genScale]
  -- each step lies in `𝒜_j` and satisfies `eq:treestep`
  have hstep : ∀ j, (p j, p (j + 1)) ∈ treePairs g r₀ r e t j ∧
      dist (p j) (p (j + 1)) - ⟪p (j + 1) - p j, e⟫ ≤
        ((2 : ℝ) ^ j)⁻¹ * (1 / 2 * w ^ 2 / t) := by
    intro j
    obtain ⟨σ, hσ, hchild⟩ := exists_chainIndex_succ r₀ r y j
    have hpj : p (j + 1) = attachedPt g r₀ r e t (j + 1)
        (fun κ => 2 * chainIndex r₀ r y j κ + σ κ) := by
      simp only [p, hchild]
    refine ⟨?_, ?_⟩
    · rw [treePairs, Finset.mem_image]
      refine ⟨(fun κ => ⟨_, chainIndex_lt hy j κ⟩, fun κ => ⟨_, hσ κ⟩), Finset.mem_univ _, ?_⟩
      rw [hpj]
    · rw [hpj]
      exact (connect_attached_step he hg0 hrad hline htpos hr₀ hr j _ hσ).2.2
  -- each step, in terms of the excess
  have hT : ∀ j, X.passTime ω (p j) (p (j + 1)) ≤
      max (Y j ω) 0 + ⟪p (j + 1) - p j, e⟫ + (1 / 2 * w ^ 2 / t) * ((2 : ℝ) ^ j)⁻¹ := by
    intro j
    obtain ⟨h1, h2⟩ := hstep j
    have h4 := hY j ω _ h1
    rw [mul_comm (1 / 2 * w ^ 2 / t)]
    linarith only [le_max_left (Y j ω) 0, h2, h4]
  have hsum : ∑ j ∈ range J, X.passTime ω (p j) (p (j + 1)) ≤
      ∑ j ∈ range J, max (Y j ω) 0 + ⟪p J - p 0, e⟫ + w ^ 2 / t := by
    refine (sum_le_sum fun j _ => hT j).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have htel : ∑ j ∈ range J, ⟪p (j + 1) - p j, e⟫ = ⟪p J - p 0, e⟫ := by
      simp only [inner_sub_left]
      exact sum_range_sub (fun j => ⟪p j, e⟫) J
    rw [htel, ← mul_sum]
    have h2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le J)
      (by positivity : 0 ≤ 1 / 2 * w ^ 2 / t)
    apply add_le_add_right
    calc
      _ ≤ _ := h2
      _ = _ := by ring
  -- the last segment
  have hlast : dist (g y) (p J) ≤ 9 := by
    obtain ⟨h1, h2⟩ := chainIndex_close hy J
    have H := connect_dist_attached_le (g := g) he hrad htpos h1 h2
    have h16 := genScale_depth_lt (by linarith only [ht] : 4 ≤ t)
    simp only [p]
    linarith only [H, h16]
  have hchain := passTime_le_sum_chain hBd hBd0 ω p J
  rw [hp0] at hchain
  have htri := passTime_triangle hBd ω x (p J) (g y)
  have hend := passTime_le_mul_dist hBd hBd0 ω (p J) (g y)
  rw [dist_comm] at hend
  have hinner : ⟪g y - x, e⟫ = ⟪g y - p J, e⟫ + ⟪p J - x, e⟫ := by
    rw [← inner_add_left]
    congr 1
    abel
  have hlow : -dist (g y) (p J) ≤ ⟪g y - p J, e⟫ := by
    have h := abs_real_inner_le_norm (g y - p J) e
    rw [he, mul_one, ← dist_eq_norm] at h
    linarith only [h, neg_abs_le ⟪g y - p J, e⟫]
  rw [hp0] at hsum
  have hB9 := mul_le_mul_of_nonneg_left hlast hBd0
  linarith only [hsum, hchain, htri, hend, hinner, hlow, hB9, hlast]


open Cited Infra.Os

open scoped Classical in
private lemma connect_isOs_generation {X : Setting m} {g : Pt m ≃ᵃⁱ[ℝ] Pt m} {r₀ : ℝ} {r : Fin m →
ℝ} {e : Pt m}
    {t θ : ℝ} (hθ : 0 < θ) {j : ℕ} (hF : ∀ pq ∈ treePairs g r₀ r e t j,
      IsOs X.P 1 θ fun ω => X.passTime ω pq.1 pq.2 - dist pq.1 pq.2) :
    IsOs X.P 1 (4 * (m + 1) * (j + 1) * θ)
      ((treePairs g r₀ r e t j).sup' (treePairs_nonempty g r₀ r e t j)
        fun pq ω => X.passTime ω pq.1 pq.2 - dist pq.1 pq.2) := by
  have hn := treePairs_nonempty g r₀ r e t j
  have H := isOs_finset_sup'_log one_pos hθ _ hn _ hF
  have hcard : 0 < Real.log (2 + ((treePairs g r₀ r e t j).card : ℝ)) := by
    refine Real.log_pos ?_
    have : (0 : ℝ) ≤ (treePairs g r₀ r e t j).card := Nat.cast_nonneg _
    linarith only [this]
  refine IsOs.mono_scale H zero_le_one (by
    simp only [div_one, Real.rpow_one]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity) ?_
  simp only [div_one, Real.rpow_one]
  have hu := union_factor_le m j ((card_treePairs_le g r₀ r e t j).trans
    (Nat.pow_le_pow_right (by norm_num) (by nlinarith only [])))
  calc 2 / Real.log 2 * θ *
        Real.log (2 + ((treePairs g r₀ r e t j).card : ℝ))
      = 2 / Real.log 2 * Real.log (2 + ((treePairs g r₀ r e t j).card : ℝ)) *
        θ := by ring
    _ ≤ 4 * (m + 1) * (j + 1) * θ :=
      mul_le_mul_of_nonneg_right hu hθ.le

/-- The summable generation weights, including the cost of the maximum at each generation. -/
@[expose] noncomputable def connectSeries (r : ℝ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) * r ^ j

lemma connect_sum_le_series {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (n : ℕ) :
    ∑ j ∈ range n, ((j : ℝ) + 1) * r ^ j ≤ connectSeries r := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h0 := summable_geometric_of_lt_one hr.le hr₁
  have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) * r ^ j) := by
    simpa only [add_mul, pow_one, one_mul] using h1.add h0
  exact hs.sum_le_tsum _ (fun j _ => by positivity)

open scoped Classical in
/-- A single random upper bound works for every endpoint in the box. Its scale includes
the terminal segment, while the accumulated projection error stays outside the scale. -/
lemma connect_box_bound (X : Setting m) {Bd : ℝ} (hBd : ∀ ω x, X.ρ ω x ≤ Bd) (hBd0 : 0 ≤ Bd)
    {g : Pt m ≃ᵃⁱ[ℝ] Pt m} {r₀ : ℝ} {r : Fin m → ℝ} {x e : Pt m} {t w κ a : ℝ}
    (ht : 16 ≤ t) (hκ : 1 ≤ κ) (ha : 0 < a) (ha₁ : a < 1)
    (he : ‖e‖ = 1) (hg0 : g 0 = x + t • e) (hr₀ : 0 ≤ r₀) (hr : ∀ k, 0 ≤ r k)
    (hrad : ∀ v ∈ stdBox r₀ r, ‖v‖ ≤ t / 8)
    (hline : ∀ z ∈ g '' stdBox r₀ r, ‖perp e (z - x)‖ ≤ w)
    (hstep : ∀ j : ℕ, 8 ≤ genScale t j → ∀ p q : Pt m,
      1 / 3 * genScale t j ≤ dist p q → dist p q ≤ genScale t j →
      IsOs X.P 1 (2 * a ^ j * κ) (fun ω => X.passTime ω p q - dist p q)) :
    ∃ V : X.Ω → ℝ,
      IsOs X.P 1 ((8 * (m + 1) * connectSeries a + (9 * (Bd + 1) + 1) / Real.log 2) * κ) V ∧
      (∀ ω, 0 ≤ V ω) ∧ ∀ ω y, y ∈ stdBox r₀ r →
        X.passTime ω x (g y) - ⟪g y - x, e⟫ ≤ V ω + w ^ 2 / t := by
  have htpos : 0 < t := by linarith only [ht]
  have ht₄ : 4 ≤ t := by linarith only [ht]
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let J := dyadicDepth t
  let F : Pt m × Pt m → X.Ω → ℝ := fun pq ω => X.passTime ω pq.1 pq.2 - dist pq.1 pq.2
  let Y : ℕ → X.Ω → ℝ := fun j => (treePairs g r₀ r e t j).sup' (treePairs_nonempty g r₀ r e t j) F
  have hY (j ω) (pq) (hpq : pq ∈ treePairs g r₀ r e t j) :
      X.passTime ω pq.1 pq.2 - dist pq.1 pq.2 ≤ Y j ω :=
    Finset.le_sup' F hpq ω
  let θ : ℕ → ℝ := fun j => 4 * (m + 1) * (j + 1) * (2 * a ^ j * κ)
  have hθ (j) : 0 < θ j := by dsimp [θ]; positivity
  have hYos (j) (hj : j ∈ range J) : IsOs X.P 1 (θ j) (Y j) := by
    refine connect_isOs_generation (by positivity) fun pq hpq => ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hpq
    obtain ⟨h1, h2, -⟩ := connect_attached_step (σ := fun k => q.2 k)
      he hg0 hrad hline htpos hr₀ hr j (fun k => q.1 k) (fun k => (q.2 k).isLt)
    exact hstep j (eight_le_genScale ht₄ (mem_range.mp hj)) _ _ h1 h2
  let Z : X.Ω → ℝ := fun ω => ∑ j ∈ range J, max (Y j ω) 0
  have hZ : IsOs X.P 1 (∑ j ∈ range J, θ j) Z :=
    isOs_sum_of_one_le le_rfl _ θ (fun j _ => hθ j) (fun j ω => max (Y j ω) 0)
      (fun j hj => isOs_pos (hYos j hj)) (fun _ _ => ae_of_all _ fun _ => le_max_right _ _)
  have hJ : 0 < J := by
    by_contra! h
    have hz : dyadicDepth t = 0 := Nat.eq_zero_of_le_zero h
    have hlt := genScale_depth_lt ht₄
    rw [hz] at hlt
    simp only [genScale, pow_zero, inv_one, mul_one] at hlt
    linarith only [ht, hlt]
  let b := 9 * (Bd + 1)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hΘ : 0 < ∑ j ∈ range J, θ j :=
    sum_pos (fun j _ => hθ j) ⟨0, mem_range.mpr hJ⟩
  have hscale : 0 < (∑ j ∈ range J, θ j) + (b + 1) / Real.log 2 := by positivity
  refine ⟨fun ω => Z ω + b, ?_, ?_, ?_⟩
  · apply (isOs_add_const hZ hΘ hb).mono_scale zero_le_one hscale
    have hs :
        ∑ j ∈ range J, θ j ≤ (8 * (m + 1) * κ) * connectSeries a := by
      calc
        _ = (8 * (m + 1) * κ) * ∑ j ∈ range J, ((j : ℝ) + 1) * a ^ j := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          dsimp [θ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (connect_sum_le_series ha ha₁ J) (by positivity)
    have hdet : (b + 1) / Real.log 2 ≤ ((b + 1) / Real.log 2) * κ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hκ (show 0 ≤ (b + 1) / Real.log 2 by positivity)
    calc
      _ ≤ (8 * (m + 1) * κ) * connectSeries a + ((b + 1) / Real.log 2) * κ := add_le_add hs hdet
      _ = _ := by dsimp [b]; ring
  · intro ω
    exact add_nonneg (sum_nonneg fun _ _ => le_max_right _ _) hb
  · intro ω y hy
    have h := connect_dyadic_chain X hBd hBd0 he hg0 hrad hline ht Y hY ω hy
    exact h.trans_eq (by dsimp [Z, b]; ring)

end FPPFluctuations.Cells
