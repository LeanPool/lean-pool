/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPatch.Defs
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPFluctuations.Lattice.PowPatch.Chords
import LeanPool.FPPFluctuations.Lattice.PowPatch.Direction
import LeanPool.FPPFluctuations.Lattice.PowDirect.Radial
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The common outgoing chord determines the interior switch rays. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem powPatch_shift_triangle (μ : PtNorm 1) {u v w z : Pt 1} {L : ℝ}
    (h : μ.val (v - z) ≤ L) :
    μ.val (z - u) + μ.val (w - z) - μ.val (w - u) ≤
      μ.val (v - u) + μ.val (w - v) - μ.val (w - u) + 2 * L := by
  have h₁ := map_add_le_add μ.val (v - u) (z - v)
  have h₂ := map_add_le_add μ.val (w - v) (v - z)
  have h₁' : v - u + (z - v) = z - u := by abel
  have h₂' : w - v + (v - z) = w - z := by abel
  rw [h₁', show z - v = -(v - z) by abel, map_neg_eq_map] at h₁
  rw [h₂'] at h₂
  linarith only [h, h₁, h₂]

private theorem powPatch_change_reference {u v e : Pt 1} {S ξ : ℝ}
    (hS : 0 < S) (hu : 4 * S ≤ ‖u‖) (hv : ‖v‖ ≤ 5 * S)
    (h₁ : ‖u - ‖u‖ • e‖ ≤ ξ * S)
    (h₂ : ‖v - ‖v‖ • (‖u‖⁻¹ • u)‖ ≤ ξ * S) :
    ‖v - ‖v‖ • e‖ ≤ 9 * ξ * S / 4 := by
  let e' := ‖u‖⁻¹ • u
  have hu_pos : 0 < ‖u‖ := (by positivity : 0 < 4 * S).trans_le hu
  have hscale : u - ‖u‖ • e = ‖u‖ • (e' - e) := by
    rw [smul_sub, show ‖u‖ • e' = u by simp [e', smul_smul, hu_pos.ne']]
  rw [hscale, norm_smul, norm_norm] at h₁
  have hdir : ‖e' - e‖ ≤ ξ / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hu (norm_nonneg (e' - e))
    have hh : S * (4 * ‖e' - e‖) ≤ S * ξ := by linarith only [hmul, h₁]
    have hh' := le_of_mul_le_mul_left hh hS
    linarith only [hh']
  have heq : v - ‖v‖ • e = (v - ‖v‖ • e') + ‖v‖ • (e' - e) := by rw [smul_sub]; abel
  rw [heq]
  have hnorm := norm_add_le (v - ‖v‖ • e') (‖v‖ • (e' - e))
  rw [norm_smul, norm_norm] at hnorm
  have hb := mul_le_mul hv hdir (norm_nonneg _) (by positivity : 0 ≤ 5 * S)
  linarith only [hnorm, h₂, hb]

/-- At an interior switch, both routes follow the direction of their common outgoing chord.
The two index parameters identify the switch and its successor on the respective routes. -/
theorem powPatch_interior_halfLines (μ : PtNorm 1)
    (hstrict : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (A a ε : ℝ) (hA : 0 < A) (ha : 0 < a) (hε : 0 < ε) :
    ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ {n K : ℕ} {S : ℝ} {ω : Config 1} {f : ℤ → ℝ} {i j y : ℤ}
      (q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y))
      (p : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) (r s : ℕ),
      r < q.length → S₀ ≤ S → 20 * S < ((q.getVert r).1 : ℝ) →
      10 * S ≤ (n : ℝ) - (q.getVert r).1 →
      PowRegularFrom μ n (q.getVert r) K A a (Real.sqrt S) ω →
      PowNearTerminal n ω f j y q 3 → PowNearTerminal n ω f i y p 3 →
      p.length = s + (q.length - (r + 1)) →
      (∀ k ≤ q.length - (r + 1), p.getVert (s + k) = q.getVert (r + 1 + k)) →
      ∃ e : Pt 1, ‖e‖ = 1 ∧ PowHalfLineNear q r (q.getVert r) e S ε ∧
        PowHalfLineNear p s (q.getVert r) e S ε := by
  obtain ⟨_, L, _, hL, hμ⟩ := PtNorm.exists_bounds μ
  let ξ := ε ^ 2 / 8
  have hξ : 0 < ξ := by positivity
  obtain ⟨δ, hδ, hray⟩ := powPatch_ray_of_triangle_excess μ hstrict hC1 hξ
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 4)
  let d := min (1 / 10) (δ / (60 * A))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  obtain ⟨M, hM, htriangle⟩ := powPatch_triangle_of_regularFrom μ A a d hA ha hd
  let S₀ := max M (2 * (3 + 2 * L) / δ)
  have hS₀ : 1 ≤ S₀ := hM.trans (le_max_left _ _)
  refine ⟨S₀, hS₀, ?_⟩
  intro n K S ω f i j y q p r s hr hlarge hzleft hface hreg hq hp hlen hshared
  let z := q.getVert r
  have hS : 1 ≤ S := hS₀.trans hlarge
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hsstep : ‖point (p.getVert s) - point z‖ ≤ 1 := by
    have he := hshared 0 (Nat.zero_le _)
    rw [Nat.add_zero, Nat.add_zero] at he
    rw [he, norm_sub_rev]
    exact (norm_point_sub_point_of_adj (q.adj_getVert_succ hr)).le
  have hz : InStrip 0 n z := contact_support_inStrip q hq.1
    ⟨le_rfl, Int.natCast_nonneg n⟩ (Walk.getVert_mem_support q r)
  have hwidth : 10 * d * (10 * S) ≤ (n : ℝ) := by
    have hd' := mul_le_mul_of_nonneg_right (min_le_left (1 / 10 : ℝ) (δ / (60 * A))) hSpos.le
    have hzn : (z.1 : ℝ) ≤ n := by exact_mod_cast hz.2
    linarith only [hd', hzleft, hzn, hS]
  have hMR : M ≤ 10 * S := (le_max_left _ _).trans (hlarge.trans (by linarith only [hS]))
  have hlR : Real.sqrt S ≤ 10 * S := (Real.sqrt_le_self_iff.mpr (Or.inr hS)).trans
    (by linarith only [hS])
  have herr : 3 * (A * d * (10 * S)) + 3 + 2 * L ≤ δ * S := by
    have hd' := (le_div_iff₀ (by positivity : 0 < 60 * A)).mp
      (min_le_right (1 / 10 : ℝ) (δ / (60 * A)))
    have hs' := (div_le_iff₀ hδ).mp ((le_max_right M _).trans hlarge)
    linarith only [mul_le_mul_of_nonneg_right hd' hSpos.le, hs']
  have hqcut : ‖point (q.getVert r) - point z‖ ≤ 10 * S := by simp [z, hSpos.le]
  have hnEnd : 8 * S ≤ ‖point (q.getVert (r + (q.length - r))) - point z‖ := by
    rw [Nat.add_sub_of_le hr.le, Walk.getVert_length]
    have hx := stripCompare_abs_fst_le_norm (point (vtx n y) - point z)
    change |(n : ℝ) - z.1| ≤ _ at hx
    exact (by linarith only [hface, hS] : 8 * S ≤ (n : ℝ) - z.1).trans ((le_abs_self _).trans hx)
  obtain ⟨k, hk, hk₁, hk₂⟩ := pow_direct_exists_first_exit
    (fun k : ℕ => point (q.getVert (r + k)) - point z) (by positivity : 0 < 8 * S)
    (by simp [z]) (fun k hk => by
      have h := q.adj_getVert_succ (i := r + k) (by omega)
      rw [← Nat.add_assoc, sub_sub_sub_cancel_right]
      exact (norm_point_sub_point_of_adj h.symm).le) hnEnd
  have hkpos : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.add_zero, show q.getVert r = z from rfl, sub_self, norm_zero]
    at hk₁
    linarith only [hk₁, hS]
  let b := point (q.getVert (r + k)) - point z
  have hb_pos : 0 < ‖b‖ := (by positivity : 0 < 8 * S).trans_le hk₁
  let e := ‖b‖⁻¹ • b
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hb_pos)
  have hbR : ‖b‖ ≤ 10 * S := hk₂.trans (by linarith only [hS])
  have hqpre (m : ℕ) (hm : m ≤ r) (hn : ‖point (q.getVert m) - point z‖ ≤ 5 * S) :
      let u := point z - point (q.getVert m)
      ‖u - ‖u‖ • e‖ ≤ ξ * S := by
    intro u
    have hu : ‖u‖ ≤ 5 * S := by
      rw [show u = point z - point (q.getVert m) from rfl, norm_sub_rev]
      exact hn
    have htri := htriangle hz hreg hMR hlR hwidth hq hm (Nat.le_add_right r k)
      (hn.trans (by linarith only [hS])) hqcut hbR
    have heq : u + b = point (q.getVert (r + k)) - point (q.getVert m) := by dsimp [u, b]; abel
    apply hray u b S hSpos hu ((by linarith only [hS] : 4 * S ≤ 8 * S).trans hk₁)
    rw [heq]
    change μ.val (point z - point (q.getVert m)) + μ.val b - _ ≤ _
    linarith only [htri, herr, hL]
  have hnStart : 4 * S ≤ ‖point (q.getVert (r - r)) - point z‖ := by
    rw [Nat.sub_self, Walk.getVert_zero]
    have hx := stripCompare_abs_fst_le_norm (point (vtx 0 j) - point z)
    change |((0 : ℤ) : ℝ) - z.1| ≤ _ at hx
    rw [Int.cast_zero] at hx
    have h := neg_abs_le ((0 : ℝ) - z.1)
    linarith only [hx, h, hS, hzleft]
  obtain ⟨aidx, haidx, ha₁, ha₂⟩ := pow_direct_exists_first_exit
    (fun k : ℕ => point (q.getVert (r - k)) - point z) (by positivity : 0 < 4 * S)
    (by simp [z]) (fun k hk => by
      have h := q.adj_getVert_succ (i := r - (k + 1)) (by omega)
      rw [show r - (k + 1) + 1 = r - k by omega] at h
      rw [sub_sub_sub_cancel_right]
      exact (norm_point_sub_point_of_adj h).le) hnStart
  let a₀ := point z - point (q.getVert (r - aidx))
  have ha₄ : 4 * S ≤ ‖a₀‖ := by simpa only [a₀, norm_sub_rev] using ha₁
  have ha₅ : ‖point (q.getVert (r - aidx)) - point z‖ ≤ 5 * S := ha₂.trans (by linarith only [hS])
  have ha_e := hqpre (r - aidx) (Nat.sub_le _ _) ha₅
  have hqpost (m : ℕ) (hm : r ≤ m) (hn : ‖point (q.getVert m) - point z‖ ≤ 5 * S) :
      let u := point (q.getVert m) - point z
      ‖u - ‖u‖ • e‖ ≤ 9 * ξ * S / 4 := by
    intro u
    have htri := htriangle hz hreg hMR hlR hwidth hq (Nat.sub_le r aidx) hm
      (ha₅.trans (by linarith only [hS])) hqcut (hn.trans (by linarith only [hS]))
    have heq : u + a₀ = point (q.getVert m) - point (q.getVert (r - aidx)) := by dsimp [u, a₀]; abel
    have hg : μ.val u + μ.val a₀ - μ.val (u + a₀) ≤ δ * S := by
      rw [heq, add_comm (μ.val u)]
      linarith only [htri, herr, hL]
    exact powPatch_change_reference hSpos ha₄ hn ha_e (hray u a₀ S hSpos hn ha₄ hg)
  have hξ₁ : ξ * S ≤ ε ^ 2 * S := by dsimp [ξ]; nlinarith only [sq_nonneg ε, hSpos]
  have hξ₂ : 9 * ξ * S / 4 ≤ ε ^ 2 * S := by dsimp [ξ]; nlinarith only [sq_nonneg ε, hSpos]
  have hpreDist (a b : Vertex 1) (h : ‖point b - point a - ‖point b - point a‖ • e‖ ≤ ξ * S) :
      ‖point a - (point b - ‖point b - point a‖ • e)‖ ≤ ε ^ 2 * S := by
    have heq : point a - (point b - ‖point b - point a‖ • e) =
        -(point b - point a - ‖point b - point a‖ • e) := by abel
    rw [heq, norm_neg]
    exact h.trans hξ₁
  have hpostDist (a b : Vertex 1) (h : ‖point a - point b - ‖point a - point b‖ • e‖ ≤ 9 * ξ * S /
  4) :
      ‖point a - (point b + ‖point a - point b‖ • e)‖ ≤ ε ^ 2 * S := by
    rw [← sub_sub]
    exact h.trans hξ₂
  refine ⟨e, he, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro m hm hn
    exact ⟨‖point z - point (q.getVert m)‖, norm_nonneg _, hpreDist _ _ (hqpre m hm hn)⟩
  · intro m hm _ hn
    exact ⟨‖point (q.getVert m) - point z‖, norm_nonneg _, hpostDist _ _ (hqpost m hm hn)⟩
  · intro m hm hn
    have hkk : k - 1 ≤ q.length - (r + 1) := by omega
    have hshared' := hshared (k - 1) hkk
    rw [show r + 1 + (k - 1) = r + k by omega] at hshared'
    have hsR : ‖point (p.getVert s) - point z‖ ≤ 10 * S := hsstep.trans (by linarith only [hS])
    have htri := htriangle hz hreg hMR hlR hwidth hp hm (Nat.le_add_right s (k - 1))
      (hn.trans (by linarith only [hS])) hsR (by rw [hshared']; exact hbR)
    rw [hshared'] at htri
    have hμs := (hμ (point (p.getVert s) - point z)).2.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsstep hL.le)
    have hg := powPatch_shift_triangle μ (u := point (p.getVert m))
      (w := point (q.getVert (r + k))) hμs
    let u := point z - point (p.getVert m)
    have heq : u + b = point (q.getVert (r + k)) - point (p.getVert m) := by dsimp [u, b]; abel
    have hgap : μ.val u + μ.val b - μ.val (u + b) ≤ δ * S := by
      rw [heq]
      linarith only [hg, htri, herr]
    have hu : ‖u‖ ≤ 5 * S := (norm_sub_rev _ _).trans_le hn
    have h := hray u b S hSpos hu ((by linarith only [hS] : 4 * S ≤ 8 * S).trans hk₁) hgap
    exact ⟨‖u‖, norm_nonneg _, hpreDist _ _ h⟩
  · intro m hm hmp hn
    have hshared' := hshared (m - s) (by omega)
    rw [Nat.add_sub_of_le hm] at hshared'
    rw [hshared'] at hn ⊢
    have hqge : r ≤ r + 1 + (m - s) := by omega
    exact ⟨‖point (q.getVert (r + 1 + (m - s))) - point z‖, norm_nonneg _,
      hpostDist _ _ (hqpost _ hqge hn)⟩

end FPPLattice
