/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Cone.Estimate
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.PowPatch.Chords
import LeanPool.FPPFluctuations.Lattice.PowPatch.LastApproach
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A common support from an interior suffix chord (pl:1466). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph

/-- Select the last index of a walk before the cut that is at least the given radius
from the test center. The selected index is within one step of the radius. -/
theorem cone_last_radius {u v z : Vertex 1} (q : (latticeGraph 1).Walk u v)
    {r : ℕ} (hr : r ≤ q.length) {ρ : ℝ}
    (hcut : ‖point (q.getVert r) - point z‖ < ρ) (hstart : ρ ≤ ‖point u - point z‖) :
    ∃ k ≤ r, ρ ≤ ‖point (q.getVert k) - point z‖ ∧
      ‖point (q.getVert k) - point z‖ ≤ ρ + 1 ∧
      ∀ j, k < j → j ≤ r → ‖point (q.getVert j) - point z‖ < ρ := by
  classical
  have hex : ∃ k, ρ ≤ ‖point (q.getVert (r - k)) - point z‖ := ⟨r, by simpa using hstart⟩
  let k := Nat.find hex
  have hk : ρ ≤ ‖point (q.getVert (r - k)) - point z‖ := Nat.find_spec hex
  have hkr : k ≤ r := Nat.find_min' hex (by simpa using hstart)
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    exact hcut.not_ge (by simpa only [hz, Nat.sub_zero] using hk)
  have hprev : ∀ j < k, ‖point (q.getVert (r - j)) - point z‖ < ρ :=
    fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  have hs := q.adj_getVert_succ (i := r - k) (by omega)
  rw [show r - k + 1 = r - (k - 1) by omega] at hs
  have hstep := (norm_point_sub_point_of_adj hs).le
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (point (q.getVert (r - k))) (point (q.getVert (r - (k - 1)))) (point z)
  refine ⟨r - k, Nat.sub_le _ _, hk,
    by linarith only [hstep, htri, hprev (k - 1) (by omega)], ?_⟩
  intro j hj hjr
  simpa only [Nat.sub_sub_self hjr] using hprev (r - j) (by omega)

theorem cone_radius_ge_column {z : Vertex 1} (j : ℤ) :
    (z.1 : ℝ) ≤ ‖point (vtx 0 j) - point z‖ := by
  have h := stripCompare_abs_fst_le_norm (point (vtx 0 j) - point z)
  change |((0 : ℤ) : ℝ) - z.1| ≤ _ at h
  rw [Int.cast_zero, zero_sub, abs_neg] at h
  exact (le_abs_self _).trans h

private theorem cone_triangle_shift (μ : PtNorm 1) (a b c d : Pt 1) :
    μ.val (b - a) + μ.val (d - b) ≤ μ.val (c - a) + μ.val (d - c) + 2 * μ.val (c - b) := by
  have h₁ := map_add_le_add μ.val (c - a) (b - c)
  have h₂ := map_add_le_add μ.val (d - c) (c - b)
  rw [show c - a + (b - c) = b - a by abel,
    show b - c = -(c - b) by abel, map_neg_eq_map] at h₁
  rw [show d - c + (c - b) = d - b by abel] at h₂
  linarith only [h₁, h₂]

/-- In the interior, the same suffix chord gives the supports for both incoming
routes. A macroscopic incoming chord then transfers the bound to outgoing chords. -/
theorem cone_exists_interior_chord_bounds (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {A₀ a B ε : ℝ} (hA₀ : 0 < A₀) (ha : 0 < a) (hB : 2 ≤ B) (hε : 0 < ε) :
    ∃ M N : ℝ, 1 ≤ M ∧ 1 ≤ N ∧
    ∀ {S : ℝ} {n K : ℕ} {ω : Config 1} {f : ℤ → ℝ} {i j y : ℤ}
      (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y))
      (P : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) {r s : ℕ},
      M ≤ S → N * S ≤ (n : ℝ) → r < Q.length →
      let z := Q.getVert r
      S ≤ (z.1 : ℝ) → 2 * S < (n : ℝ) - z.1 →
      ‖point (P.getVert s) - point z‖ ≤ 1 →
      (∀ k, r < k → k ≤ Q.length → ∃ l, s ≤ l ∧ P.getVert l = Q.getVert k) →
      PowRegularFrom μ n z K A₀ a (Real.sqrt S) ω →
      PowNearTerminal n ω f j y Q 3 → PowNearTerminal n ω f i y P 3 →
      ∃ w : Pt 1, w ≠ 0 ∧
        (∀ k, k ≤ r → ‖point (Q.getVert k) - point z‖ ≤ B * S →
          μ.val (point z - point (Q.getVert k)) -
            fderiv ℝ (fun v => μ.val v) w (point z - point (Q.getVert k)) ≤ ε * S) ∧
        (∀ k, k ≤ s → ‖point (P.getVert k) - point z‖ ≤ B * S →
          μ.val (point (P.getVert s) - point (P.getVert k)) -
            fderiv ℝ (fun v => μ.val v) w (point (P.getVert s) - point (P.getVert k)) ≤ ε * S) ∧
        (∀ k, r ≤ k → ‖point (Q.getVert k) - point z‖ ≤ B * S →
          μ.val (point (Q.getVert k) - point z) -
            fderiv ℝ (fun v => μ.val v) w (point (Q.getVert k) - point z) ≤ ε * S) := by
  obtain ⟨_, L, _, hL, hμ⟩ := PtNorm.exists_bounds μ
  have hBp : 0 < B := by linarith only [hB]
  obtain ⟨δclose, hδclose, hclose⟩ := cone_exists_deriv_close μ hC1
    (show 0 < ε / (2 * B) by positivity)
  let ε₁ := min (ε / 2) δclose
  have hε₁ : 0 < ε₁ := lt_min (by positivity) hδclose
  obtain ⟨d₁, hd₁, hgap₁⟩ := cone_exists_gap_of_triangle μ hC1 hBp hε₁
  obtain ⟨d₂, hd₂, hgap₂⟩ := cone_exists_gap_of_triangle μ hC1 hBp (show 0 < ε / 2 by positivity)
  let δ := min d₁ d₂
  let d := δ / (6 * A₀ * B)
  have hδ : 0 < δ := lt_min hd₁ hd₂
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨M₀, hM₀, htriangle⟩ := powPatch_triangle_of_regularFrom μ A₀ a d hA₀ ha hd
  let M := max M₀ (max (2 * (3 + 2 * L) / δ) (4 * L / ε))
  let N := max 1 (10 * d * B)
  refine ⟨M, N, hM₀.trans (le_max_left _ _), le_max_left _ _, ?_⟩
  intro S n K ω f i j y Q P r s hMS hNS hr z hleft hface hps hshared hreg hQ hP
  have hS : 1 ≤ S := (hM₀.trans (le_max_left _ _)).trans hMS
  have hSp : 0 < S := zero_lt_one.trans_le hS
  have hBscale : S ≤ B * S := le_mul_of_one_le_left hSp.le (by linarith only [hB])
  have hrad : S + 1 ≤ B * S := by nlinarith only [hS, hB, hSp]
  have hz : InStrip 0 n z := contact_support_inStrip Q hQ.1
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support Q r)
  have hwidth : 10 * d * (B * S) ≤ (n : ℝ) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hSp.le).trans hNS
  have htri {i' : ℤ} {q : (latticeGraph 1).Walk (vtx 0 i') (vtx n y)} {j k l : ℕ} :=
    @htriangle n K z (Real.sqrt S) (B * S) ω f i' y q j k l hz hreg
      (((le_max_left M₀ _).trans hMS).trans hBscale)
      ((Real.sqrt_le_self_iff.mpr (Or.inr hS)).trans hBscale) hwidth
  have herr : 3 * (A₀ * d * (B * S)) + 3 + 2 * L ≤ δ * S := by
    have h := (div_le_iff₀ hδ).mp (((le_max_left (2 * (3 + 2 * L) / δ) _).trans (le_max_right M₀
    _)).trans hMS)
    have he : 3 * (A₀ * d * (B * S)) = δ * S / 2 := by dsimp only [d]; field_simp; ring
    linarith only [h, he]
  have hqcut : ‖point (Q.getVert r) - point z‖ ≤ B * S := by
    change ‖point z - point z‖ ≤ _
    rw [sub_self, norm_zero]
    positivity
  have hpend : ‖point (P.getVert s) - point z‖ ≤ B * S := hps.trans (hS.trans hBscale)
  have hEnd : S ≤ ‖point (Q.getVert (r + (Q.length - r))) - point z‖ := by
    rw [Nat.add_sub_of_le hr.le, Walk.getVert_length]
    have hh := stripCompare_abs_fst_le_norm (point (vtx n y) - point z)
    change |(n : ℝ) - z.1| ≤ _ at hh
    exact (by linarith only [hface, hS] : S ≤ (n : ℝ) - z.1).trans ((le_abs_self _).trans hh)
  obtain ⟨k, hk, hkl, hku, _⟩ := powPatch_first_radius
    (fun k : ℕ => point (Q.getVert (r + k)) - point z) hSp (by simp [z]) hEnd
    (fun k hk => by
      have hh := Q.adj_getVert_succ (i := r + k) (by omega)
      rw [← Nat.add_assoc, sub_sub_sub_cancel_right]
      exact (norm_point_sub_point_of_adj hh.symm).le)
  have hkpos : 0 < k := by
    by_contra! hk0
    rw [show k = 0 by omega, Nat.add_zero, show Q.getVert r = z from rfl, sub_self, norm_zero]
      at hkl
    exact hSp.not_ge hkl
  let w := point (Q.getVert (r + k)) - point z
  let D := fderiv ℝ (fun v => μ.val v) w
  have hw : w ≠ 0 := norm_pos_iff.mp (hSp.trans_le hkl)
  have hwR : ‖w‖ ≤ B * S := hku.trans hrad
  have hwL : S / 4 ≤ ‖w‖ := (by linarith only [hS] : S / 4 ≤ S).trans hkl
  have hpre (m : ℕ) (hm : m ≤ r) (hn : ‖point (Q.getVert m) - point z‖ ≤ B * S) :
      μ.val (point z - point (Q.getVert m)) - D (point z - point (Q.getVert m)) ≤ ε₁ * S := by
    have hh := htri hQ hm (Nat.le_add_right r k) hn hqcut hwR
    have he : point z - point (Q.getVert m) + w =
        point (Q.getVert (r + k)) - point (Q.getVert m) := by dsimp only [w]; abel
    apply hgap₁ hSp (by rwa [norm_sub_rev]) hwL
    rw [he]
    linarith only [hh, herr, hL, mul_le_mul_of_nonneg_right (min_le_left d₁ d₂) hSp.le]
  refine ⟨w, hw, fun m hm hn => (hpre m hm hn).trans
    (mul_le_mul_of_nonneg_right (le_trans (min_le_left _ _) (by linarith only [hε])) hSp.le), ?_,
    ?_⟩
  · intro m hm hn
    obtain ⟨l, hl, hle⟩ := hshared (r + k) (by omega) (by omega)
    have hh := htri hP hm hl hn hpend (by rw [hle]; exact hwR)
    rw [hle] at hh
    let u := point (P.getVert s) - point (P.getVert m)
    let u₀ := point z - point (P.getVert m)
    have he : u₀ + w = point (Q.getVert (r + k)) - point (P.getVert m) := by
      dsimp only [u₀, w]
      abel
    have hshift := cone_triangle_shift μ (point (P.getVert m)) (point z)
      (point (P.getVert s)) (point (Q.getVert (r + k)))
    have herror : μ.val (point (P.getVert s) - point z) ≤ L :=
      (hμ _).2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hps hL.le)
    have hg : μ.val u₀ + μ.val w - μ.val (u₀ + w) ≤ d₁ * S := by
      rw [he]
      have hSp' := mul_le_mul_of_nonneg_right (min_le_left d₁ d₂) hSp.le
      linarith only [hh, herr, hshift, herror, hSp']
    have hbase := hgap₁ hSp (show ‖u₀‖ ≤ B * S by rwa [norm_sub_rev]) hwL hg
    change μ.val u₀ - D u₀ ≤ _ at hbase
    let e := point (P.getVert s) - point z
    have hue : u = u₀ + e := by dsimp only [u, u₀, e]; abel
    have heD := fderiv_apply_le_norm μ hw (hC1.1 _ hw) (-e)
    change D (-e) ≤ _ at heD
    rw [map_neg, map_neg_eq_map] at heD
    change μ.val u - D u ≤ _
    rw [hue, D.map_add]
    have heps : ε₁ * S ≤ ε * S / 2 := by
      linarith only [mul_le_mul_of_nonneg_right (min_le_left (ε / 2) δclose) hSp.le]
    have hround : 2 * L ≤ ε * S / 2 := by
      have h := (div_le_iff₀ hε).mp
        (((le_max_right (2 * (3 + 2 * L) / δ) (4 * L / ε)).trans (le_max_right M₀ _)).trans hMS)
      linarith only [h]
    linarith only [map_add_le_add μ.val u₀ e, hbase, heD, herror, heps, hround]
  · intro m hm hn
    obtain ⟨j₀, hj₀, hjL, hjU, _⟩ := cone_last_radius Q hr.le
      (by simpa [z] using hSp) (hleft.trans (cone_radius_ge_column j))
    let v := point z - point (Q.getVert j₀)
    let u := point (Q.getVert m) - point z
    let F := fderiv ℝ (fun v => μ.val v) v
    have hvL : S / 4 ≤ ‖v‖ := (by linarith only [hS] : S / 4 ≤ S).trans
      (by simpa only [v, norm_sub_rev] using hjL)
    have hbase := hpre j₀ hj₀ (hjU.trans hrad)
    have hclose' : ‖F - D‖ ≤ ε / (2 * B) := hclose hSp hvL hw
      (hbase.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hSp.le))
    have hh := htri hQ hj₀ hm (hjU.trans hrad) hqcut hn
    have he : u + v = point (Q.getVert m) - point (Q.getVert j₀) := by dsimp only [u, v]; abel
    have hg : μ.val u + μ.val v - μ.val (u + v) ≤ d₂ * S := by
      rw [he]
      change μ.val (point (Q.getVert m) - point z) + μ.val v - _ ≤ _
      linarith only [hh, herr, hL, mul_le_mul_of_nonneg_right (min_le_right d₁ d₂) hSp.le]
    have hgap := hgap₂ hSp hn hvL hg
    change μ.val u - F u ≤ _ at hgap
    have hop : (F - D) u ≤ ε / (2 * B) * (B * S) :=
      (le_abs_self _).trans (((F - D).le_opNorm u).trans
        (mul_le_mul hclose' hn (norm_nonneg _) (by positivity)))
    rw [sub_apply, show ε / (2 * B) * (B * S) = ε * S / 2 by field_simp] at hop
    change μ.val u - D u ≤ _
    linarith only [hgap, hop]

end FPPCurvature
