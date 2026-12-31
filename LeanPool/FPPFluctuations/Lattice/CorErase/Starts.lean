/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorErase.Geometry
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry

/-! Locating the preference boundary and retaining strict types at two test starts. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem corErase_cast_natAbs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem corErase_coords_le_radius (k : ℤ) (p x : Vertex 1) :
    |(corColumn k x : ℝ) - corColumn k p| ≤ (corRadius k (x - p) : ℝ) ∧
    |(x.2 0 : ℝ) - p.2 0| ≤ (corRadius k (x - p) : ℝ) := by
  have hc : (((corColumn k x - corColumn k p).natAbs : ℕ) : ℝ) =
      |(corColumn k x : ℝ) - corColumn k p| := by rw [corErase_cast_natAbs, Int.cast_sub]
  have hj : (((x.2 0 - p.2 0).natAbs : ℕ) : ℝ) = |(x.2 0 : ℝ) - p.2 0| := by
    rw [corErase_cast_natAbs, Int.cast_sub]
  simp only [corRadius, corColumn_sub, Prod.snd_sub, Pi.sub_apply]
  rw [← hc, ← hj]
  exact ⟨by exact_mod_cast le_max_left _ _, by exact_mod_cast le_max_right _ _⟩

/-- After subtracting a Lipschitz offer, the usable lower bound for a start
has positive slope in its vertical separation from the center. -/
theorem corErase_used_start_bound {k N : ℤ} {μ : PtNorm 1} {ε C κ V : ℝ}
    {K r B W : ℕ} {ω : Config 1} {p x : Vertex 1} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (hK : 2 ≤ K) (hr : 1 ≤ r) (hε : 0 ≤ ε) (hε' : 2 * ε ≤ κ / 2)
    (hC : 0 ≤ C) (hκ : 0 < κ)
    (hV : corVertical μ k ≤ V) (hV' : μ.val (pt2 1 0) ≤ V)
    (hreg : corRegularAbove μ k N ε C K ω p (2 * r))
    (hB : (corColumn k p).natAbs ≤ B * r) (hx : x ∈ corBox k p (W * r))
    (hxs : corInStrip k 0 N x)
    (G : ℤ → ℝ) (c : ℝ)
    (hG : ∀ i j : ℤ, |G i - G j| ≤ (corVertical μ k - κ) * |(i : ℝ) - j|)
    (i : ℤ) (hi : G i + c + corEraseDist k N ω (corVtx k 0 i) x ≤
      G (p.2 0) + c + (2 * C * B + 1) * r)
    {L : ℕ} (hL : (2 * C * B + 1 + V * (B + 2 * W) + 2 * ε * (2 + B + W)) ≤ κ / 2 * L) :
    |(i : ℝ) - p.2 0| ≤ (L : ℝ) * r := by
  let j := p.2 0
  let s := (2 + B + W) * r + (i - j).natAbs
  have hscale {m : ℕ} (hm : m ≤ 2 + B + W) : m * r ≤ s :=
    (Nat.mul_le_mul_right r hm).trans (Nat.le_add_right _ _)
  have hs : 2 * r ≤ s := hscale (by omega)
  have hss : corVtx k 0 i ∈ corBox k p s := by
    change corRadius k (corVtx k 0 i - p) ≤ s
    rw [corErase_radius_vtx, zero_sub, Int.natAbs_neg]
    exact max_le (hB.trans (hscale (by omega))) (by dsimp [j, s]; omega)
  have hxx : x ∈ corBox k p s := corCoarse_box_mono (hscale (by omega)) hx
  obtain ⟨hl, _⟩ := corErase_regular_dist_bounds hk hN hK hε hC hreg hs (by omega)
    hss hxx (cor_contact_inStrip_left (by omega) i) hxs
  have hv := corErase_vertical_le_norm_add μ k (corVtx k 0 i) x
  rw [corVtx_height, corColumn_corVtx, Int.cast_zero, sub_zero] at hv
  have hm := corErase_coords_le_radius k p x
  have hx' : (corRadius k (x - p) : ℝ) ≤ (W : ℝ) * r := by exact_mod_cast hx
  have hcol : |(corColumn k x : ℝ)| ≤ ((B : ℝ) + W) * r := by
    have hc : |(corColumn k p : ℝ)| ≤ (B : ℝ) * r := by
      rw [← corErase_cast_natAbs]
      exact_mod_cast hB
    have ht := abs_add_le ((corColumn k x : ℝ) - corColumn k p) (corColumn k p : ℝ)
    rw [sub_add_cancel] at ht
    nlinarith only [ht, hc, hm.1, hx']
  have hrow : |(i : ℝ) - j| ≤ |(x.2 0 : ℝ) - i| + (W : ℝ) * r := by
    have ht := abs_add_le ((i : ℝ) - x.2 0) ((x.2 0 : ℝ) - j)
    rw [sub_add_sub_cancel,
      show |(i : ℝ) - x.2 0| = |(x.2 0 : ℝ) - i| from abs_sub_comm _ _] at ht
    linarith only [ht, hm.2, hx']
  have hv₀ := apply_nonneg μ.val (point (corVtx k 0 1))
  change 0 ≤ corVertical μ k at hv₀
  have hhor₀ := apply_nonneg μ.val (pt2 1 0)
  have hs' : (s : ℝ) = (2 + (B : ℝ) + W) * r + |(i : ℝ) - j| := by
    have he : (((i - j).natAbs : ℕ) : ℝ) = |(i : ℝ) - j| := by rw [corErase_cast_natAbs,
    Int.cast_sub]
    simp only [s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, he]
  have hG' := (le_abs_self (G j - G i)).trans (hG j i)
  rw [abs_sub_comm (j : ℝ)] at hG'
  have hbound : κ / 2 * |(i : ℝ) - j| ≤
      (2 * C * B + 1 + V * (B + 2 * W) + 2 * ε * (2 + B + W)) * r := by
    rw [hs'] at hl
    have hh := mul_le_mul_of_nonneg_left hcol hhor₀
    have hv' := mul_le_mul_of_nonneg_left hrow hv₀
    have hh' := mul_le_mul_of_nonneg_right hV' (show 0 ≤ ((B : ℝ) + W) * r by positivity)
    have hv'' := mul_le_mul_of_nonneg_right hV (show 0 ≤ (W : ℝ) * r by positivity)
    have he := mul_le_mul_of_nonneg_right hε' (abs_nonneg ((i : ℝ) - j))
    nlinarith only [hi, hl, hv, hh, hv', hh', hv'', he, hG']
  apply (le_of_mul_le_mul_left ?_ (by positivity : 0 < κ / 2))
  have h := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg r)
  nlinarith only [h, hbound]

theorem corErase_strict_at_start {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (ω : Config 1) {I : Finset ℤ} (G H : ℤ → ℝ) (c d : ℝ) {j : ℤ} (hj : j ∈ I)
    (hj' : G j + c < H j + d)
    (hgap : ∀ i ∈ I, H i + d ≤ G i + c →
      H j + d < H i + d + corEraseDist k N ω (corVtx k 0 i) (corVtx k 0 j)) :
    corArrival k N (↑I) G c ω (corVtx k 0 j) < corArrival k N (↑I) H d ω (corVtx k 0 j) := by
  have hjs := cor_contact_inStrip_left (k := k) (N := N) (by omega) j
  obtain ⟨i, hi, he⟩ := corErase_exists_arrival_eq_offer hk hN ω ⟨j, hj⟩ H d hjs
  have hG := corErase_arrival_le_offer hk hN ω G c hj hjs
  rw [corErase_dist_self, add_zero] at hG
  rw [he]
  by_cases hh : H i + d ≤ G i + c
  · exact hG.trans_lt (EReal.coe_lt_coe_iff.mpr (hj'.trans (hgap i hi hh)))
  · exact (corErase_arrival_le_offer hk hN ω G c hi hjs).trans_lt
      (EReal.coe_lt_coe_iff.mpr (by linarith [lt_of_not_ge hh]))

theorem corErase_start_dist_gt {k N : ℤ} {μ : PtNorm 1} {ε C κ M : ℝ}
    {K r L : ℕ} {ω ξ : Config 1} {p : Vertex 1} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (hK : 2 ≤ K) (hr : 1 ≤ r) (hL : 2 ≤ L)
    (hε : 0 ≤ ε) (hε' : 6 * ε ≤ κ / 2)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hM : M < κ / 4 * L)
    (hreg : corRegularAbove μ k N ε C K ω p (2 * r))
    (i j : ℤ) (hj : corVtx k 0 j ∈ corBox k p (L * r))
    (hij : (L : ℝ) * r / 2 ≤ |(i : ℝ) - j|)
    (hchange : corEraseDist k N ω (corVtx k 0 i) (corVtx k 0 j) ≤
      corEraseDist k N ξ (corVtx k 0 i) (corVtx k 0 j) + M * r) :
    (corVertical μ k - κ) * |(i : ℝ) - j| <
      corEraseDist k N ξ (corVtx k 0 i) (corVtx k 0 j) := by
  let l := (i - j).natAbs
  let s := L * r + l
  have hs : 2 * r ≤ s := by
    exact (Nat.mul_le_mul_right r hL).trans (Nat.le_add_right _ _)
  have hi : corVtx k 0 i ∈ corBox k p s := by
    change corRadius k (corVtx k 0 i - p) ≤ s
    have hh := corCoarse_radius_sub_le_add k p (corVtx k 0 j) (corVtx k 0 i)
    have he : corRadius k (corVtx k 0 i - corVtx k 0 j) = l := by
      rw [corErase_radius_vtx, corColumn_corVtx, corVtx_height]
      simp [l]
    rw [he] at hh
    exact hh.trans (by have hj' : corRadius k (corVtx k 0 j - p) ≤ L * r := hj; omega)
  have hj' : corVtx k 0 j ∈ corBox k p s := corCoarse_box_mono (Nat.le_add_right _ _) hj
  obtain ⟨hl, _⟩ := corErase_regular_dist_bounds hk hN hK hε hC hreg hs (by omega) hi hj'
    (cor_contact_inStrip_left (by omega) i) (cor_contact_inStrip_left (by omega) j)
  have hnorm := corErase_vertical_le_norm_add μ k (corVtx k 0 i) (corVtx k 0 j)
  simp only [corVtx_height, corColumn_corVtx, sub_self, abs_zero, mul_zero, add_zero,
    abs_sub_comm (j : ℝ)] at hnorm
  have he : (l : ℝ) = |(i : ℝ) - j| := by
    dsimp [l]
    rw [corErase_cast_natAbs, Int.cast_sub]
  have hs' : (s : ℝ) ≤ 3 * |(i : ℝ) - j| := by
    simp only [s, Nat.cast_add, Nat.cast_mul, he]
    linarith only [hij]
  have hεs := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 2 * ε by positivity)
  have hεl := mul_le_mul_of_nonneg_right hε' (abs_nonneg ((i : ℝ) - j))
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hm := mul_lt_mul_of_pos_right hM hr'
  have hkij := mul_le_mul_of_nonneg_left hij (show 0 ≤ κ / 2 by positivity)
  nlinarith only [hl, hnorm, hchange, hεs, hεl, hm, hkij]

theorem corErase_test_start_types {k N : ℤ} {μ : PtNorm 1} {ε C κ M : ℝ}
    {K r L A : ℕ} {ω ξ : Config 1} {p : Vertex 1} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (hK : 2 ≤ K) (hr : 1 ≤ r) (hL : 2 ≤ L) (hLA : 2 * A < L)
    (hε : 0 ≤ ε) (hε' : 6 * ε ≤ κ / 2)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hM : M < κ / 4 * L)
    (hreg : corRegularAbove μ k N ε C K ω p (2 * r))
    (hcol : (corColumn k p).natAbs ≤ L * r)
    {I : Finset ℤ} (G H : ℤ → ℝ) (c : ℝ)
    (hG : ∀ i j : ℤ, |G i - G j| ≤ (corVertical μ k - κ) * |(i : ℝ) - j|)
    (hH : ∀ i j : ℤ, |H i - H j| ≤ (corVertical μ k - κ) * |(i : ℝ) - j|)
    (hmono : StrictMonoOn (fun i => G i - H i) (↑I : Set ℤ))
    {i₁ i₂ : ℤ} (hi₁ : i₁ ∈ I) (hi₂ : i₂ ∈ I)
    (h₁ : G i₁ < H i₁ + c) (h₂ : H i₂ + c < G i₂)
    (hi₁' : |(i₁ : ℝ) - p.2 0| ≤ (A : ℝ) * r)
    (hi₂' : |(i₂ : ℝ) - p.2 0| ≤ (A : ℝ) * r)
    (hlo : p.2 0 - (L * r : ℕ) ∈ I) (hhi : p.2 0 + (L * r : ℕ) ∈ I)
    (hchange : ∀ x y, corInStrip k 0 N x → corInStrip k 0 N y →
      corEraseDist k N ω x y ≤ corEraseDist k N ξ x y + M * r) :
    ∃ x y, corInStrip k 0 N x ∧ corInStrip k 0 N y ∧
      x ∈ corBox k p (L * r) ∧ y ∈ corBox k p (L * r) ∧
      corArrival k N (↑I) G 0 ξ x < corArrival k N (↑I) H c ξ x ∧
      corArrival k N (↑I) H c ξ y < corArrival k N (↑I) G 0 ξ y := by
  let l : ℤ := p.2 0 - (L * r : ℕ)
  let u : ℤ := p.2 0 + (L * r : ℕ)
  have hlbox : corVtx k 0 l ∈ corBox k p (L * r) := by
    change corRadius k (corVtx k 0 l - p) ≤ _
    rw [corErase_radius_vtx, zero_sub, Int.natAbs_neg,
      show l - p.2 0 = -((L * r : ℕ) : ℤ) by dsimp [l]; omega, Int.natAbs_neg, Int.natAbs_natCast]
    exact max_le hcol le_rfl
  have hubox : corVtx k 0 u ∈ corBox k p (L * r) := by
    change corRadius k (corVtx k 0 u - p) ≤ _
    rw [corErase_radius_vtx, zero_sub, Int.natAbs_neg,
      show u - p.2 0 = ((L * r : ℕ) : ℤ) by dsimp [u]; omega, Int.natAbs_natCast]
    exact max_le hcol le_rfl
  have hLAr : (2 * (A : ℝ)) * r < L * r :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hLA) (by exact_mod_cast (show 0 < r by omega))
  have hlr : (l : ℝ) = (p.2 0 : ℝ) - (L : ℝ) * r := by
    dsimp [l]
    push_cast
    rfl
  have hur : (u : ℝ) = (p.2 0 : ℝ) + (L : ℝ) * r := by
    dsimp [u]
    push_cast
    rfl
  have hAr : 0 ≤ (A : ℝ) * r := by positivity
  have hl₁ : l < i₁ := by
    exact_mod_cast (show (l : ℝ) < i₁ by linarith only [hlr, hLAr, (abs_le.mp hi₁').1, hAr])
  have hu₂ : i₂ < u := by
    exact_mod_cast (show (i₂ : ℝ) < u by linarith only [hur, hLAr, (abs_le.mp hi₂').2, hAr])
  have hleft := hmono hlo hi₁ hl₁
  have hright := hmono hi₂ hhi hu₂
  have hs (i : ℤ) : corInStrip k 0 N (corVtx k 0 i) := cor_contact_inStrip_left (by omega) i
  refine ⟨_, _, hs l, hs u, hlbox, hubox, ?_, ?_⟩
  · apply corErase_strict_at_start hk hN ξ G H 0 c hlo (by linarith only [hleft, h₁])
    intro i hi hcomp
    have hli : i₁ < i := by
      by_contra! h
      exact (not_lt_of_ge hcomp)
        (by have hm := hmono.monotoneOn hi hi₁ h; linarith only [hm, h₁])
    have hli' : (i₁ : ℝ) < i := by exact_mod_cast hli
    have hsep : (L : ℝ) * r / 2 ≤ |(i : ℝ) - l| := by
      linarith only [hli', hlr, (abs_le.mp hi₁').1, hLAr, le_abs_self ((i : ℝ) - l)]
    have hd := corErase_start_dist_gt hk hN hK hr hL hε hε' hC hκ hM hreg i l
      hlbox hsep (hchange _ _ (hs i) (hs l))
    have hh := (le_abs_self (H l - H i)).trans (hH l i)
    rw [show |(l : ℝ) - i| = |(i : ℝ) - l| from abs_sub_comm _ _] at hh
    linarith only [hd, hh]
  · apply corErase_strict_at_start hk hN ξ H G c 0 hhi (by linarith only [hright, h₂])
    intro i hi hcomp
    have hli : i < i₂ := by
      by_contra! h
      exact (not_lt_of_ge hcomp)
        (by have hm := hmono.monotoneOn hi₂ hi h; linarith only [hm, h₂])
    have hli' : (i : ℝ) < i₂ := by exact_mod_cast hli
    have hsep : (L : ℝ) * r / 2 ≤ |(i : ℝ) - u| := by
      linarith only [hli', hur, (abs_le.mp hi₂').2, hLAr, neg_le_abs ((i : ℝ) - u)]
    have hd := corErase_start_dist_gt hk hN hK hr hL hε hε' hC hκ hM hreg i u
      hubox hsep (hchange _ _ (hs i) (hs u))
    have hh := (le_abs_self (G u - G i)).trans (hG u i)
    rw [show |(u : ℝ) - i| = |(i : ℝ) - u| from abs_sub_comm _ _] at hh
    linarith only [hd, hh]

end FPPLattice
