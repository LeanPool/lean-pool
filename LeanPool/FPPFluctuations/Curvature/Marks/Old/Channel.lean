/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Geometry
import LeanPool.FPPFluctuations.Curvature.Marks.Old.Connections
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Assembling the original-weight tests from cut connections, layer ends and walk bounds. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem old_offset_near (t h H B : ℝ) (z : Vertex 1) (hh : |h| + B ≤ H)
    (hz : |lineOffset t 0 z - h| ≤ B) : |lineOffset t 0 z| ≤ H := by
  calc
    _ ≤ |lineOffset t 0 z - h| + |h| := by
      simpa only [sub_add_cancel] using abs_add_le (lineOffset t 0 z - h) h
    _ ≤ _ := by linarith only [hz, hh]

private theorem old_cost_nil (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (z : Vertex 1) :
    reducedCost μ t (deriv (slopeCost μ) t) ω (.nil : (latticeGraph 1).Walk z z) = 0 := by
  simp [reducedCost, walkCost, tangentLine]

private theorem old_channel_tests_at_origin_part1 (μ : PtNorm 1) (t : ℝ) (L ℓ K : ℕ)
    {D D₁ c PK W H U E B : ℝ} (hL : 2 ≤ L) (hdiv : K ∣ ℓ) (hc : 0 < c) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hPK : max U E ≤ PK) (hrange : B + (U + 2 * E) / c ≤ PK) (ω : Config 1)
    (hs : 16 * L ≤ shortLen L ℓ K) :
    let s : ℕ := shortLen L ℓ K
    let Q : ℝ := scaleR μ (↑s : ℝ) t
    let w : ℝ := scaleW μ (↑s : ℝ) t
    let Qm : ℕ → ℝ := fun (m : ℕ) ↦ scaleR μ ((↑m : ℝ) * (↑s : ℝ)) t
    ∀ (hw : 1 ≤ w) (hQ : ∀ (m : ℕ), 1 ≤ m → 0 < Qm m) (_hB : max (2 * D + 3) D₁ ≤ B)
      (_hH : (D + 1 / 2) * W + B * w ≤ H) (_hNear : (D + 1) * W ≤ H)
      (_hcut : ∀ (i j y v : ℤ), 0 ≤ i → j ≤ (↑ℓ : ℤ) → (↑s : ℝ) / 4 ≤ ((↑j : ℝ) - (↑i : ℝ)) * (↑L
          : ℝ) → ((↑j : ℝ) - (↑i : ℝ)) * (↑L : ℝ) ≤ (↑s : ℝ) → |lineOffset t 0 (cutSite L i y)| ≤
          H + w → |lineOffset t 0 (cutSite L j v)| ≤ H + w → |lineOffset t 0 (cutSite L j v -
          cutSite L i y)| ≤ (2 * B + 1) * w → ∃ (p : (latticeGraph 1).Walk (cutSite L i y)
          (cutSite L j v)), IsLayeredWalk L i j p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p ≤
          (U - 1) * Q)
      (_hends : ∀ (i : ℤ) (z : Vertex 1), |lineOffset t 0 z| ≤ H → 0 ≤ z.1 → z.1 ≤ (↑ℓ : ℤ) * (↑L
          : ℤ) → i * (↑L : ℤ) ≤ z.1 → z.1 ≤ (i + 1) * (↑L : ℤ) → (∃ (p : (latticeGraph 1).Walk
          (cutSite L i (round ((↑(z.2 0) : ℝ) - t * ((↑z.1 : ℝ) - (↑i : ℝ) * (↑L : ℝ))))) z),
          IsLayeredWalk L i (i + 1) p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ Q) ∧ ∃ (p :
          (latticeGraph 1).Walk z (cutSite L (i + 1) (round ((↑(z.2 0) : ℝ) - t * ((↑z.1 : ℝ) -
          ((↑i : ℝ) + 1) * (↑L : ℝ)))))), IsLayeredWalk L i (i + 1) p ∧ reducedCost μ t (deriv
          (slopeCost μ) t) ω p ≤ Q)
      (hlinear : ∀ (m j : ℕ), 1 ≤ m → j + m ≤ K → ∀ {x y : Vertex 1} (p : (latticeGraph 1).Walk x
          y), (↑j : ℝ) * (↑s : ℝ) ≤ (↑x.1 : ℝ) ∧ (↑x.1 : ℝ) ≤ ((↑j : ℝ) + (↑m : ℝ)) * (↑s : ℝ) →
          (↑j : ℝ) * (↑s : ℝ) ≤ (↑y.1 : ℝ) ∧ (↑y.1 : ℝ) ≤ ((↑j : ℝ) + (↑m : ℝ)) * (↑s : ℝ) →
          |lineOffset t 0 x| ≤ H ∨ |lineOffset t 0 y| ≤ H → c * |lineOffset t 0 (y - x)| / Qm m -
          E * Qm m ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p) (hQpos : 0 < Q)
      (_hLpos : 0 < (↑L : ℝ)) (_hspos : 0 < (↑s : ℝ)) (_hnon : ∀ (j : ℕ), 0 ≤ shortCut 0 ℓ K j)
      (_hend : ∀ j ≤ K, shortCut 0 ℓ K j ≤ (↑ℓ : ℤ))
      (hcol : ∀ (j : ℕ), (↑(shortCut 0 ℓ K j) : ℝ) * (↑L : ℝ) = (↑j : ℝ) * (↑s : ℝ))
      (hspan : ∀ (j m : ℕ) {x y : Vertex 1} (p : (latticeGraph 1).Walk x y), IsLayeredWalk L
          (shortCut 0 ℓ K j) (shortCut 0 ℓ K (j + m)) p → ¬p.Nil → ∀ z ∈ p.support, (↑j : ℝ) * (↑s
          : ℝ) ≤ (↑z.1 : ℝ) ∧ (↑z.1 : ℝ) ≤ ((↑j : ℝ) + (↑m : ℝ)) * (↑s : ℝ))
      (_hconf : ∀ j < K, ∀ {x y : Vertex 1} (p : (latticeGraph 1).Walk x y), IsLayeredWalk L
          (shortCut 0 ℓ K j) (shortCut 0 ℓ K (j + 1)) p → ∀ {g : ℝ}, |lineOffset t 0 x - g| ≤ B *
          w → |lineOffset t 0 x| ≤ H → |lineOffset t 0 y| ≤ H → reducedCost μ t (deriv (slopeCost
          μ) t) ω p ≤ U * Q → ∀ z ∈ p.support, |lineOffset t 0 z - g| ≤ PK * w),
    ChannelOldTests μ t L 0 ℓ 0 K D c PK w (D₁ * w) Q Qm W ω := by
  intro s Q w Qm hw hQ hB hH hNear hcut hends hlinear hQpos hLpos hspos hnon hend hcol hspan hconf
  refine ⟨?_, ?_⟩
  · intro j hj g hg z hz
    let a := shortCut 0 ℓ K j
    let b := shortCut 0 ℓ K (j + 1)
    let G : ℝ := g * ⌊w⌋
    have hg' : |G| ≤ (D + 1 / 2) * W := (Finset.mem_filter.mp hg).2
    have hz' : |lineOffset t 0 z - G| ≤ B * w := by
      have hh := hz.2.2
      rw [old_chanOffset_zero] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hB) (by linarith only
      [hw]))
    have hH' : |G| + B * w ≤ H := (add_le_add_left hg' _).trans hH
    have hzH := old_offset_near t G H (B * w) z hH' hz'
    obtain ⟨i, hiz, hzi, hai, hib⟩ := old_box_layer t (show 1 ≤ L by omega) hs g w (D₁ * w) hz
    have hai' : a < i := by
      by_contra! h
      have h' : (i : ℝ) ≤ a := by exact_mod_cast h
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hLpos.le
      linarith only [this, hai, hspos]
    have hib' : i + 1 < b := by
      by_contra! h
      have h' : (b : ℝ) ≤ i + 1 := by exact_mod_cast h
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hLpos.le
      linarith only [this, hib, hspos]
    have hsL : (b : ℝ) * L = (a : ℝ) * L + s := by
      dsimp only [a, b]
      rw [hcol, hcol, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hia : ((i : ℝ) - a) * L ≤ s := by
      rw [sub_mul]
      have h : (i : ℝ) ≤ b := by exact_mod_cast (show i ≤ b by omega)
      linarith only [mul_le_mul_of_nonneg_right h hLpos.le, hsL]
    have hbi : ((b : ℝ) - (i + 1)) * L ≤ s := by
      rw [sub_mul]
      have h : (a : ℝ) ≤ i + 1 := by exact_mod_cast (show a ≤ i + 1 by omega)
      linarith only [mul_le_mul_of_nonneg_right h hLpos.le, hsL]
    have hi0 : 0 ≤ i := (hnon j).trans hai'.le
    have hzb : z.1 ≤ (ℓ : ℤ) * L := hzi.trans
      (mul_le_mul_of_nonneg_right (hib'.le.trans (hend (j + 1) (by omega))) (by positivity))
    have hz0 : 0 ≤ z.1 := (mul_nonneg hi0 (by positivity)).trans hiz
    obtain ⟨⟨p, hp, hpC⟩, ⟨q, hq, hqC⟩⟩ := hends i z hzH hz0 hzb hiz hzi
    have hround (i' : ℤ) :
        let v := cutSite L i' (round ((z.2 0 : ℝ) - t * (z.1 - i' * L)))
        |lineOffset t 0 v - G| ≤ B * w + 1 / 2 ∧ |lineOffset t 0 v| ≤ H + w := by
      intro v
      have hv : |lineOffset t 0 v - lineOffset t 0 z| ≤ 1 / 2 := old_round_cut_offset t L i' z
      refine ⟨?_, ?_⟩
      · calc
          _ ≤ |lineOffset t 0 v - lineOffset t 0 z| + |lineOffset t 0 z - G| := by
            simpa only [sub_add_sub_cancel] using abs_add_le
              (lineOffset t 0 v - lineOffset t 0 z) (lineOffset t 0 z - G)
          _ ≤ _ := by linarith only [hv, hz']
      · exact old_offset_near t G (H + w) (B * w + 1 / 2) v
          (by linarith only [hH', hw]) (by
            calc
              _ ≤ |lineOffset t 0 v - lineOffset t 0 z| + |lineOffset t 0 z - G| := by
                simpa only [sub_add_sub_cancel] using abs_add_le
                  (lineOffset t 0 v - lineOffset t 0 z) (lineOffset t 0 z - G)
              _ ≤ _ := by linarith only [hv, hz'])
    have hchord (x y : Vertex 1) (hx : |lineOffset t 0 x - G| ≤ B * w)
        (hy : |lineOffset t 0 y - G| ≤ B * w + 1 / 2) :
        |lineOffset t 0 (y - x)| ≤ (2 * B + 1) * w := by
      rw [← lineOffset_sub t G x y]
      have ht (v : Vertex 1) : lineOffset t G v = lineOffset t 0 v - G := by
        unfold lineOffset
        ring
      rw [ht, ht]
      have htri := abs_add_le (lineOffset t 0 y - G) (-(lineOffset t 0 x - G))
      rw [← sub_eq_add_neg, abs_neg] at htri
      linarith only [htri, hx, hy, hw]
    constructor
    · intro v hv
      let x := cutSite L a v
      have hx : |lineOffset t 0 x - G| ≤ B * w := by
        rw [old_chanOffset_zero] at hv
        exact hv.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hB) (by linarith only
        [hw]))
      have hxH := old_offset_near t G H (B * w) x hH' hx
      obtain ⟨r, hr, hrC⟩ := hcut a i v _ (hnon j) ((show i ≤ b by omega).trans (hend (j + 1) (by
      omega))) hai hia (by linarith only [hxH, hw]) (hround i).2 (hchord _ _ hx (hround i).1)
      have hp' := hp.mono le_rfl hib'.le
      have hwalk := hr.append hai'.le (by omega : i ≤ b) hp'
      have hcost : reducedCost μ t (deriv (slopeCost μ) t) ω (r.append p) ≤ U * Q := by
        rw [reducedCost_append]
        linarith only [hrC, hpC]
      exact ⟨r.append p, hwalk, fun z hz => by
        rw [old_chanOffset_zero]
        exact hconf j hj _ hwalk hx hxH hzH hcost z hz,
        hcost.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hPK) hQpos.le)⟩
    · intro v hv
      let y := cutSite L b v
      have hy : |lineOffset t 0 y - G| ≤ B * w := by
        rw [old_chanOffset_zero] at hv
        exact hv.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hB) (by linarith only
        [hw]))
      have hyH := old_offset_near t G H (B * w) y hH' hy
      have hch : |lineOffset t 0 (y -
          cutSite L (i + 1) (round ((z.2 0 : ℝ) - t * (z.1 - (i + 1) * L))))| ≤ (2 * B + 1) * w :=
          by
        simpa only [← lineOffset_sub t 0, abs_sub_comm, Int.cast_add, Int.cast_one] using hchord y _
          hy (hround (i + 1)).1
      obtain ⟨r, hr, hrC⟩ := hcut (i + 1) b _ v (by omega) (hend (j + 1) (by omega))
        (by simpa only [Int.cast_add, Int.cast_one] using hib)
        (by simpa only [Int.cast_add, Int.cast_one] using hbi)
        (by simpa only [Int.cast_add, Int.cast_one] using (hround (i + 1)).2)
        (by linarith only [hyH, hw]) (by simpa only [Int.cast_add, Int.cast_one] using hch)
      have hwalk := (hq.mono hai'.le le_rfl).append (by omega : a ≤ i + 1) hib'.le hr
      have hcost : reducedCost μ t (deriv (slopeCost μ) t) ω (q.append r) ≤ U * Q := by
        rw [reducedCost_append]
        linarith only [hrC, hqC]
      exact ⟨q.append r, hwalk, fun v hv => by
        rw [old_chanOffset_zero]
        exact hconf j hj _ hwalk hz' hzH hyH hcost v hv,
        hcost.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hPK) hQpos.le)⟩
  · intro m j hm hj x y p hp hnear
    have hE' : E * Qm m ≤ PK * Qm m :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hPK) (hQ m hm).le
    by_cases hnil : p.Nil
    · cases p with
      | nil =>
        rw [old_cost_nil]
        simp only [sub_self, lineOffset, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, Prod.fst_zero,
          mul_zero, abs_zero, zero_div, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg (hE.trans ((le_max_right _ _).trans hPK)) (hQ m hm).le)
      | cons _ _ => exact (Walk.not_nil_cons hnil).elim
    refine (sub_le_sub_left hE' _).trans
      (hlinear m j hm hj p (hspan j m p hp hnil x p.start_mem_support)
        (hspan j m p hp hnil y p.end_mem_support) ?_)
    simpa only [old_chanOffset_zero] using hnear.imp (fun h => h.trans hNear) (fun h => h.trans
    hNear)

/-- Passing the upper tests, the layer-end and the all-walk estimates implies the original-weight
tests at the origin. -/
theorem old_channel_tests_at_origin (μ : PtNorm 1) (t : ℝ) (L ℓ K : ℕ) {D D₁ c PK W H U E B : ℝ}
    (hL : 2 ≤ L) (hdiv : K ∣ ℓ) (hc : 0 < c) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hPK : max U E ≤ PK) (hrange : B + (U + 2 * E) / c ≤ PK) (ω : Config 1)
    (hs : 16 * L ≤ shortLen L ℓ K) :
    let s := shortLen L ℓ K
    let Q := scaleR μ s t
    let w := scaleW μ s t
    let Qm := fun m : ℕ => scaleR μ (m * (s : ℝ)) t
    1 ≤ w →
    (∀ m : ℕ, 1 ≤ m → 0 < Qm m) →
    max (2 * D + 3) D₁ ≤ B →
    ((D + 1 / 2) * W + B * w ≤ H) →
    (D + 1) * W ≤ H →
    (∀ (i j y v : ℤ), 0 ≤ i → j ≤ ℓ → (s : ℝ) / 4 ≤ (j - i) * L → (j - i) * L ≤ (s : ℝ) →
      |lineOffset t 0 (cutSite L i y)| ≤ H + w → |lineOffset t 0 (cutSite L j v)| ≤ H + w →
      |lineOffset t 0 (cutSite L j v - cutSite L i y)| ≤ (2 * B + 1) * w →
      ∃ p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j v),
        IsLayeredWalk L i j p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ (U - 1) * Q) →
    (∀ (i : ℤ) (z : Vertex 1), |lineOffset t 0 z| ≤ H → 0 ≤ z.1 → z.1 ≤ (ℓ : ℤ) * L →
      i * (L : ℤ) ≤ z.1 → z.1 ≤ (i + 1) * (L : ℤ) →
      (∃ p : (latticeGraph 1).Walk
          (cutSite L i (round ((z.2 0 : ℝ) - t * (z.1 - i * L)))) z,
        IsLayeredWalk L i (i + 1) p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ Q) ∧
      (∃ p : (latticeGraph 1).Walk z
          (cutSite L (i + 1) (round ((z.2 0 : ℝ) - t * (z.1 - (i + 1) * L)))),
        IsLayeredWalk L i (i + 1) p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ Q)) →
    (∀ (m j : ℕ), 1 ≤ m → j + m ≤ K → ∀ {x y : Vertex 1} (p : (latticeGraph 1).Walk x y),
      (j * (s : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ (j + m) * s) →
      (j * (s : ℝ) ≤ y.1 ∧ (y.1 : ℝ) ≤ (j + m) * s) →
      (|lineOffset t 0 x| ≤ H ∨ |lineOffset t 0 y| ≤ H) →
      c * |lineOffset t 0 (y - x)| / Qm m - E * Qm m ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω p) →
    ChannelOldTests μ t L 0 ℓ 0 K D c PK w (D₁ * w) Q Qm W ω := by
  intro s Q w Qm hw hQ hB hH hNear hcut hends hlinear
  have hQpos : 0 < Q := by simpa only [Qm, Nat.cast_one, one_mul] using hQ 1 le_rfl
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hspos : 0 < (s : ℝ) := by
    exact_mod_cast (show 0 < s by omega)
  have hnon (j : ℕ) : 0 ≤ shortCut 0 ℓ K j := by
    unfold shortCut
    rw [zero_add]
    positivity
  have hend (j : ℕ) (hj : j ≤ K) : shortCut 0 ℓ K j ≤ ℓ := by
    have hh := Nat.mul_le_mul_right (ℓ / K) hj
    rw [mul_comm K, Nat.div_mul_cancel hdiv] at hh
    simpa only [shortCut, zero_add, Nat.cast_le] using (show (↑(j * (ℓ / K)) : ℤ) ≤ ℓ by
    exact_mod_cast hh)
  have hcol (j : ℕ) :
      (shortCut 0 ℓ K j : ℝ) * L = (j : ℝ) * s := by
    exact_mod_cast old_shortCut_column L ℓ K j
  have hspan (j m : ℕ) {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
      (hp : IsLayeredWalk L (shortCut 0 ℓ K j) (shortCut 0 ℓ K (j + m)) p)
      (hne : ¬p.Nil) (z : Vertex 1) (hz : z ∈ p.support) :
      j * (s : ℝ) ≤ z.1 ∧ (z.1 : ℝ) ≤ (j + m) * s := by
    obtain ⟨hl, hh⟩ := compact_walk_columns (show 1 ≤ L by omega) p hp hne z hz
    rw [← hcol j, ← Nat.cast_add, ← hcol (j + m)]
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩
  have hconf (j : ℕ) (hj : j < K) {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
      (hp : IsLayeredWalk L (shortCut 0 ℓ K j) (shortCut 0 ℓ K (j + 1)) p)
      {g : ℝ} (hx : |lineOffset t 0 x - g| ≤ B * w)
      (hxH : |lineOffset t 0 x| ≤ H) (hyH : |lineOffset t 0 y| ≤ H)
      (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ U * Q) :
      ∀ z ∈ p.support, |lineOffset t 0 z - g| ≤ PK * w := by
    by_cases hnil : p.Nil
    · cases p with
      | nil =>
        intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ hx.trans (mul_le_mul_of_nonneg_right
          (by have := div_nonneg (by positivity : 0 ≤ U + 2 * E) hc.le; linarith only [hrange,
          this])
          (zero_le_one.trans hw))
      | cons _ _ => exact (Walk.not_nil_cons hnil).elim
    have hwin : ∀ z ∈ p.support, j * (s : ℝ) ≤ z.1 ∧ (z.1 : ℝ) ≤ (j + 1) * s := by
      simpa only [Nat.cast_one] using hspan j 1 p hp hnil
    have hlin {a b : Vertex 1} (q : (latticeGraph 1).Walk a b)
        (ha : a ∈ p.support) (hb : b ∈ p.support)
        (hh : |lineOffset t 0 a| ≤ H ∨ |lineOffset t 0 b| ≤ H) :
        c * |lineOffset t 0 (b - a)| / Q - E * Q ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω q := by
      simpa only [Qm, Nat.cast_one, one_mul] using
        hlinear 1 j le_rfl (by omega) q (by simpa only [Nat.cast_one] using hwin a ha)
          (by simpa only [Nat.cast_one] using hwin b hb) hh
    have hwQ : w = Q ^ 2 := rfl
    have hr := old_walk_range p hQpos hc (by simpa only [hwQ] using hx) hcost (by
      intro z hz
      have ha := hlin (p.takeUntil z hz) p.start_mem_support hz (Or.inl hxH)
      have hb := hlin (p.dropUntil z hz) hz p.end_mem_support (Or.inr hyH)
      exact ⟨ha, le_trans (by linarith only [div_nonneg (mul_nonneg hc.le (abs_nonneg
        (lineOffset t 0 (y - z)))) hQpos.le]) hb⟩)
    rw [hwQ]
    exact fun z hz => (hr z hz).trans (mul_le_mul_of_nonneg_right hrange (by positivity))
  exact old_channel_tests_at_origin_part1 μ t L ℓ K hL hdiv hc hU hE hPK hrange ω hs hw hQ hB hH
    hNear hcut hends hlinear hQpos hLpos hspos hnon hend hcol hspan hconf

end FPPCurvature
