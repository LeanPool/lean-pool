/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Route
import LeanPool.FPPFluctuations.Lattice.PowRay
import LeanPool.FPPFluctuations.Lattice.PowPatch.Arrival
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! The direction criterion excludes a switch near the initial face and
excludes opposite-type vertices below its local detour (pl:1447–1448).
The argument adapts the ray lemmas in `Lattice/PowSave/Ray.lean` to `ForwardAt`. -/

public section

open SimpleGraph
open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem planarSave_far_column {u v : Vertex 1} (q : (latticeGraph 1).Walk u v)
    {m β : ℝ} {r : ℕ} (h : ForwardAt q r m β) (hu : u.1 = 0)
    (hfar : m ≤ |((q.getVert r).2 0 : ℝ) - u.2 0|) (hm : 0 ≤ m) (hβ : 0 ≤ β) :
    β * m ≤ ((q.getVert r).1 : ℝ) := by
  have hy := stripCompare_abs_snd_le_norm (point (q.getVert r) - point u)
  change |((q.getVert r).2 0 : ℝ) - u.2 0| ≤ _ at hy
  have hf := h 0 (Nat.zero_le _)
  simp only [max_eq_right (Nat.zero_le r), min_eq_left (Nat.zero_le r), Walk.getVert_zero] at hf
  have hh := hf (by linarith only [hm, hfar, hy])
  change β * ‖point (q.getVert r) - point u‖ ≤ ((q.getVert r).1 : ℝ) - u.1 at hh
  rw [hu, Int.cast_zero, sub_zero] at hh
  exact (mul_le_mul_of_nonneg_left (hfar.trans hy) hβ).trans hh

/-- Separation of the two active starts forces the switch away from the initial face. -/
theorem planarSave_switch_left {n r s : ℕ} {S m β D₀ : ℝ} {i j y : ℤ}
    (q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y))
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)) (hr : r < q.length)
    (hs : p.getVert s = q.getVert (r + 1))
    (hq : ForwardAt q r m β) (hp : ForwardAt p s m β)
    (hsep : 4 * m ≤ (j : ℝ) - i) (hm : 1 ≤ m) (hβ : 0 ≤ β) (hleft : D₀ * S + 1 ≤ β * m) :
    D₀ * S ≤ ((q.getVert r).1 : ℝ) := by
  have hstep := (norm_point_sub_point_of_adj (q.adj_getVert_succ hr).symm).le
  have hx := (stripCompare_abs_fst_le_norm _).trans hstep
  have hy := (stripCompare_abs_snd_le_norm _).trans hstep
  change |((q.getVert (r + 1)).1 : ℝ) - (q.getVert r).1| ≤ 1 at hx
  change |((q.getVert (r + 1)).2 0 : ℝ) - (q.getVert r).2 0| ≤ 1 at hy
  by_cases h : m ≤ |((q.getVert r).2 0 : ℝ) - j|
  · have hb := planarSave_far_column q hq rfl h (zero_le_one.trans hm) hβ
    linarith only [hb, hleft]
  · have hi : m ≤ |((p.getVert s).2 0 : ℝ) - i| := by
      rw [hs]
      have h₁ := (abs_lt.mp (lt_of_not_ge h)).1
      have h₂ := (abs_le.mp hy).1
      exact (by linarith only [h₁, h₂, hsep, hm] :
        m ≤ ((q.getVert (r + 1)).2 0 : ℝ) - i).trans (le_abs_self _)
    have hb := planarSave_far_column p hp rfl hi (zero_le_one.trans hm) hβ
    rw [hs] at hb
    linarith only [hb, hleft, (abs_le.mp hx).2]

private theorem planarSave_forward_abs_column {u v : Vertex 1} (q : (latticeGraph 1).Walk u v)
    {m β : ℝ} {r : ℕ} (hβ : 0 ≤ β) (hq : ForwardAt q r m β) {w : Vertex 1} (hw : w ∈ q.support)
    (hy : m / 4 ≤ |(w.2 0 : ℝ) - (q.getVert r).2 0|) :
    β * (m / 4) ≤ |(w.1 : ℝ) - (q.getVert r).1| := by
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have h := hq k hk
  dsimp only at h
  rcases le_total k r with hkr | hrk
  · simp only [max_eq_right hkr, min_eq_left hkr] at h
    have hv := stripCompare_abs_snd_le_norm (point (q.getVert r) - point (q.getVert k))
    change |((q.getVert r).2 0 : ℝ) - (q.getVert k).2 0| ≤ _ at hv
    rw [abs_sub_comm] at hv
    have hf := h (hy.trans hv)
    change _ ≤ ((q.getVert r).1 : ℝ) - (q.getVert k).1 at hf
    linarith only [hf, mul_le_mul_of_nonneg_left (hy.trans hv) hβ, neg_le_abs (((q.getVert k).1 :
      ℝ) - (q.getVert r).1)]
  · simp only [max_eq_left hrk, min_eq_right hrk] at h
    have hv := stripCompare_abs_snd_le_norm (point (q.getVert k) - point (q.getVert r))
    change |((q.getVert k).2 0 : ℝ) - (q.getVert r).2 0| ≤ _ at hv
    have hf := h (hy.trans hv)
    change _ ≤ ((q.getVert k).1 : ℝ) - (q.getVert r).1 at hf
    linarith only [hf, mul_le_mul_of_nonneg_left (hy.trans hv) hβ, le_abs_self (((q.getVert k).1 :
      ℝ) - (q.getVert r).1)]

/-- Translating a nearby vertex down by `m` places it strictly in the first region. -/
theorem planarSave_shift_strictFirst {n m r : ℕ} {R β : ℝ} (hn : 2 ≤ n)
    (hβ : 0 ≤ β) (hm : 2 * R ≤ (m : ℝ)) (hcol : R < β * ((m : ℝ) / 4))
    {μ : PtNorm 1} {κ lag : ℝ} {I J : Finset ℤ} {g₁ g₂ f : ℤ → ℝ} {ω : Config 1}
    (hord : PowOrderedOffers μ κ I J g₁ g₂ f) (hJ : J.Nonempty)
    {i y : ℤ} (hi : i ∈ I) (q : (latticeGraph 1).Walk (vtx 0 i) (vtx n y))
    (hq : IsStripWalk 0 n q) (hforward : ForwardAt q r m β)
    (hactive : famArrival n ω I g₁ (vtx 0 i) = (g₁ i : EReal))
    (hstrict : ∀ w ∈ q.support, PowStrictFirst n I J g₁ g₂ lag ω w)
    {x : Vertex 1} (hx : InStrip 0 n x) (hnear : ‖point x - point (q.getVert r)‖ ≤ R)
    (hnt : OfferNoTies 0 n ω (I.image (vtx 0)) (fun w => g₁ (w.2 0))
      (J.image (vtx 0)) (fun w => g₂ (w.2 0) + lag))
    (hgeo : ∀ u v : Vertex 1, InStrip 0 n u → InStrip 0 n v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk 0 n p ∧
        (walkCost ω p : ℝ≥0∞) = stripTime 0 n ω u v) :
    PowStrictFirst n I J g₁ g₂ lag ω (x + vtx 0 (-(m : ℤ))) := by
  classical
  let C := powCompetition n I J g₁ g₂ f
  let z := x + vtx 0 (-(m : ℤ))
  have hz : InStrip 0 n z := by simpa only [InStrip, z, Prod.fst_add, vtx, add_zero] using hx
  have hlag (v : Vertex 1) : C.A₂ ω lag v = famArrival n ω J g₂ v + (lag : EReal) :=
    powPatch_famArrival_add_lag n ω J g₂ lag v
  have hfirst (w : Vertex 1) (hw : w ∈ q.support) : C.A₁ ω w < C.A₂ ω lag w := by
    rw [hlag]
    exact hstrict w hw
  have hne : C.A₁ ω z ≠ C.A₂ ω lag z := by
    have h := hnt z z hz hz
    rw [powPatch_offerTime_eq_famArrival n ω I g₁ z,
      powPatch_offerTime_eq_famArrival n ω J (fun k => g₂ k + lag) z] at h
    exact h
  change C.A₁ ω z < _
  rw [← hlag]
  by_contra! hle
  have hsecond := hle.lt_of_ne hne.symm
  obtain ⟨j, hj, p, hp, _, hjactive, hpstrict⟩ :=
    powTransfer_strict_prefix ω C rfl lag false hJ hz hsecond hgeo
  have hiactive : (g₁ i : EReal) < C.A₂ ω lag (vtx 0 i) := by
    have h := hfirst (vtx 0 i) q.start_mem_support
    change famArrival n ω I g₁ (vtx 0 i) < _ at h
    rwa [hactive] at h
  have hij := powPatch_lt_of_active_ordered_starts hord hi hj hiactive hjactive
  have hdisj : Disjoint (↑q.support.toFinset : Set (Vertex 1)) (↑p.support.toFinset : Set (Vertex
    1)) :=
    Set.disjoint_left.mpr fun w hqw hpw =>
      (hfirst w (List.mem_toFinset.mp hqw)).not_gt (hpstrict w (List.mem_toFinset.mp hpw))
  obtain ⟨w, hw, hw₁, hw₂⟩ := pow_downward_ray_meets_of_disjoint n hn i j y hij z q p hq hp hdisj
  have hx₁ := (stripCompare_abs_fst_le_norm _).trans hnear
  have hx₂ := (stripCompare_abs_snd_le_norm _).trans hnear
  change |(x.1 : ℝ) - (q.getVert r).1| ≤ R at hx₁
  change |(x.2 0 : ℝ) - (q.getVert r).2 0| ≤ R at hx₂
  have hw₁' : w.1 = x.1 := by simpa only [z, Prod.fst_add, vtx, add_zero] using hw₁
  have hw₂' : (w.2 0 : ℝ) ≤ (x.2 0 : ℝ) - m := by
    change w.2 0 ≤ x.2 0 + -(m : ℤ) at hw₂
    exact_mod_cast hw₂
  have hvert : (m : ℝ) / 4 ≤ |(w.2 0 : ℝ) - (q.getVert r).2 0| := by
    linarith only [hw₂', hm, (abs_nonneg _).trans hx₂, (abs_le.mp hx₂).2,
      neg_le_abs ((w.2 0 : ℝ) - (q.getVert r).2 0)]
  have hgap := planarSave_forward_abs_column q hβ hforward hw hvert
  rw [hw₁'] at hgap
  exact (not_lt_of_ge (hgap.trans hx₁)) hcol

end FPPCurvature
