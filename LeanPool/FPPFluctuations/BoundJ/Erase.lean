/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
import LeanPool.FPPFluctuations.Gate.Coords
import LeanPool.FPPFluctuations.Gate.Locality
import LeanPool.FPPFluctuations.Gate.Curves
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric
import Mathlib.Tactic.Linarith

/-! # Stability of contacts under erasure

First-visit bounds control the contact's excess passage time. Strict witnesses persist at
points on the old near-optimal curves where arrival is too early to use the changed ball.
-/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.BoundJ

open Strip Gate

variable {m M : ℝ} {Fr Fr' : Frame m M} {p₀ : Pt 1} {R : ℝ}

private theorem erase_d_le_radius (F : Frame m M) {x y : Pt 1}
    (hx : x ∈ strip F.n) (hy : y ∈ strip F.n) (hxy : dist x y ≤ R) :
    F.d x y ≤ M * R :=
  (stripDist_le_mul_dist F.bounds hx hy).trans
    (mul_le_mul_of_nonneg_left hxy F.bounds.upper_pos.le)

private theorem erase_V_lower (hn : Fr'.n = Fr.n)
    (hagree : ∀ x ∉ closedBall p₀ R, Fr'.σ x = Fr.σ x)
    (hp : p₀ ∈ strip Fr.n) {z : Pt 1} (hz : z ∈ closedBall p₀ R ∩ strip Fr.n) :
    Fr.V p₀ - M * R ≤ Fr'.V z := by
  have hvisit (y : Pt 1) (hy : y ∈ closedBall p₀ R ∩ strip Fr.n) :
      Fr.V p₀ - M * R ≤ Fr.V y := by
    have htriangle : Fr.V p₀ ≤ Fr.d p₀ y + Fr.V y := toTerminal_le_add Fr.bounds hp hy.2
    have hdist : dist p₀ y ≤ R := (dist_comm _ _).le.trans (mem_closedBall.mp hy.1)
    have hshort := erase_d_le_radius Fr hp hy.2 hdist
    linarith only [htriangle, hshort]
  exact (le_min (hvisit z hz) le_rfl).trans
    (toTerminal_of_agree Fr Fr' hn isClosed_closedBall hagree hvisit hz.2).1

private theorem erase_D_lower (hn : Fr'.n = Fr.n) (ha : Fr'.a = Fr.a) (hb : Fr'.b = Fr.b)
    (hagree : ∀ x ∉ closedBall p₀ R, Fr'.σ x = Fr.σ x)
    (hp : p₀ ∈ strip Fr.n) (c : ℝ) {z : Pt 1} (hz : z ∈ closedBall p₀ R ∩ strip Fr.n) :
    Fr.D c p₀ - M * R ≤ Fr'.D c z := by
  have hvisit (y : Pt 1) (hy : y ∈ closedBall p₀ R ∩ strip Fr.n) :
      Fr.D c p₀ - M * R ≤ Fr.D c y := by
    have htriangle := Fr.D_le_add c hp hy.2
    have hshort := erase_d_le_radius Fr hy.2 hp (mem_closedBall.mp hy.1)
    linarith only [htriangle, hshort]
  have hlow {u : Pt 1} (hu : u ∈ strip Fr.n) (s : ℝ)
      (hs : ∀ y ∈ strip Fr.n, Fr.D c y ≤ Fr.d u y + s) :
      Fr.D c p₀ - M * R ≤ Fr'.d u z + s := by
    let T := Fr.D c p₀ - M * R
    have hbnd (y : Pt 1) (hy : y ∈ closedBall p₀ R ∩ strip Fr.n) : T - s ≤ Fr.d u y :=
      sub_le_iff_le_add.mpr ((hvisit y hy).trans (hs y hy.2))
    have hmin := min_stripDist_le_of_agree Fr Fr' hn isClosed_closedBall hagree hu hbnd hz.2
    exact sub_le_iff_le_add.mp ((le_min (hbnd z hz) le_rfl).trans hmin)
  unfold Frame.D Frame.A Frame.B
  rw [ha, hb]
  apply le_min
  · have hA := hlow (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.a) 0
      (fun y _ => by rw [add_zero]; exact min_le_left _ _)
    rwa [add_zero] at hA
  · exact hlow (pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.b) c
      (fun _ _ => min_le_right _ _)

private theorem erase_U_lower (hn : Fr'.n = Fr.n) (ha : Fr'.a = Fr.a) (hb : Fr'.b = Fr.b)
    (hagree : ∀ x ∉ closedBall p₀ R, Fr'.σ x = Fr.σ x)
    (hp : p₀ ∈ strip Fr.n) (hR : 0 ≤ R) (c : ℝ) :
    Fr.U c ≤ Fr'.U c + 2 * (M * R) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨i, γ, h0, h1, hstrip', hcost⟩ := exists_route Fr' c hε
  by_cases h : ∃ t ∈ Icc (0 : ℝ) 1, γ.toFun t ∈ closedBall p₀ R
  · obtain ⟨t, ht, htball⟩ := h
    have htstrip := hstrip' t ht
    rw [hn] at htstrip
    have hd := erase_D_lower hn ha hb hagree hp c ⟨htball, htstrip⟩
    have hv := erase_V_lower hn hagree hp ⟨htball, htstrip⟩
    have hprefix := D_le_startTime_add_arcCost Fr' c i γ h0 hstrip' ht
    have hsuffix := arcCost_add_V_le Fr' γ hstrip' h1 ht
    have hterminal := Fr.U_le_D_add_V c hp
    linarith only [hd, hv, hprefix, hsuffix, hcost, hterminal]
  · have hcostEq : curveCost Fr' γ = curveCost Fr γ := by
      rw [← arcCost_one Fr', ← arcCost_one Fr]
      exact arcCost_eq_of_agree Fr Fr' hn hagree γ (right_mem_Icc.mpr zero_le_one)
        (fun t ht hv => h ⟨t, ⟨ht.1, ht.2.le⟩, hv⟩)
    have hsource : source Fr' i = source Fr i := by
      cases i <;> simp only [source, ha, hb]
    have hterminal := U_le_startTime_add_curveCost Fr c i γ (h0.trans hsource)
      (hn ▸ h1) (hn ▸ hstrip')
    have hMR := mul_nonneg Fr.bounds.upper_pos.le hR
    linarith only [hcost, hcostEq, hterminal, hMR]

/-- At the sphere of radius `H`, the suffix to the old witness consumes enough cost to
put the prefix strictly below the first-visit bound. -/
private theorem erase_strict_witness
    (hn : Fr'.n = Fr.n) (hagree : ∀ x ∉ closedBall p₀ (R + 2), Fr'.σ x = Fr.σ x)
    {u v x : Pt 1} (hu : u ∈ strip Fr.n) (hv : v ∈ strip Fr.n) (hx : x ∈ strip Fr.n)
    {s t r H : ℝ} (hstart : H ≤ dist u p₀) (hxnear : dist x p₀ ≤ R) (hHR : R ≤ H)
    (hgap : M * R + 1 + M * (R + 2) < m * (H - R))
    (harrive : Fr.d u x + s ≤ r + M * R) (hstrict : Fr.d u x + s < Fr.d v x + t)
    (huvisit : ∀ z ∈ closedBall p₀ (R + 2) ∩ strip Fr.n, r - M * (R + 2) ≤ Fr.d u z + s)
    (hvvisit : ∀ z ∈ closedBall p₀ (R + 2) ∩ strip Fr.n, r - M * (R + 2) ≤ Fr.d v z + t) :
    ∃ y ∈ strip Fr'.n, dist y p₀ ≤ H ∧ Fr'.d u y + s < Fr'.d v y + t := by
  let δ := min 1 ((Fr.d v x + t - (Fr.d u x + s)) / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos (sub_pos.mpr hstrict))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : Fr.d u x + s + δ < Fr.d v x + t := by
    have hδhalf : δ ≤ (Fr.d v x + t - (Fr.d u x + s)) / 2 := min_le_right _ _
    linarith only [hδhalf, hstrict]
  obtain ⟨γ, h0, h1, hstrip, hcost⟩ := exists_curve_le Fr hu hx hδ
  let f := fun a => dist (γ.clamped a) p₀
  have hf : Continuous f := γ.continuous_clamped.dist continuous_const
  have hf0 : f 0 = dist u p₀ :=
    congrArg (dist · p₀) ((γ.clamped_eq (left_mem_Icc.mpr zero_le_one)).trans h0)
  have hf1 : f 1 = dist x p₀ :=
    congrArg (dist · p₀) ((γ.clamped_eq (right_mem_Icc.mpr zero_le_one)).trans h1)
  have hends : H ∈ Icc (f 1) (f 0) := ⟨hf1 ▸ hxnear.trans hHR, hf0 ▸ hstart⟩
  obtain ⟨a, ha, haH⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn hends
  let y := γ.toFun a
  have hy : y ∈ strip Fr.n := hstrip a ha
  have hyH : dist y p₀ = H := by simpa only [f, γ.clamped_eq ha] using haH
  have hprefix := arcCost_add_d_le Fr γ hstrip le_rfl ha.1 ha.2
  rw [arcCost_zero, zero_add, h0] at hprefix
  have hsuffix := arcCost_add_d_le Fr γ hstrip ha.1 ha.2 le_rfl
  rw [arcCost_one, h1] at hsuffix
  have hd : m * (H - R) ≤ Fr.d y x := by
    have htri := dist_triangle y x p₀
    rw [hyH] at htri
    exact (mul_le_mul_of_nonneg_left (by linarith only [htri, hxnear]) Fr.bounds.pos.le).trans
      (mul_dist_le_stripDist Fr.bounds hy hx)
  have hearly : Fr.d u y + s < r - M * (R + 2) := by
    change Fr.d u y ≤ arcCost Fr γ a at hprefix
    change arcCost Fr γ a + Fr.d y x ≤ curveCost Fr γ at hsuffix
    linarith only [hprefix, hsuffix, hcost, hd, hgap, hδ₁, harrive]
  have hprefer : Fr.d u y + s < Fr.d v y + t := by
    have htri : Fr.d v x ≤ Fr.d v y + Fr.d y x := stripDist_triangle Fr.bounds hv hy hx
    change Fr.d u y ≤ arcCost Fr γ a at hprefix
    change arcCost Fr γ a + Fr.d y x ≤ curveCost Fr γ at hsuffix
    linarith only [hprefix, hsuffix, hcost, htri, hδ₂]
  have huT (z : Pt 1) (hz : z ∈ closedBall p₀ (R + 2) ∩ strip Fr.n) :
      r - M * (R + 2) - s ≤ Fr.d u z := sub_le_iff_le_add.mpr (huvisit z hz)
  have hvT (z : Pt 1) (hz : z ∈ closedBall p₀ (R + 2) ∩ strip Fr.n) :
      r - M * (R + 2) - t ≤ Fr.d v z := sub_le_iff_le_add.mpr (hvvisit z hz)
  have heq := stripDist_eq_of_lt_of_agree Fr Fr' hn isClosed_closedBall hagree hu huT hy
    (lt_sub_iff_add_lt.mpr hearly)
  have hlow := min_stripDist_le_of_agree Fr Fr' hn isClosed_closedBall hagree hv hvT hy
  refine ⟨y, hn.symm ▸ hy, hyH.le, ?_⟩
  rw [heq]
  have hmin : Fr.d u y + s - t < min (Fr.d v y) (r - M * (R + 2) - t) :=
    lt_min (sub_lt_iff_lt_add.mpr hprefer) (sub_lt_sub_right hearly t)
  exact sub_lt_iff_lt_add.mp (hmin.trans_le hlow)

/-- **BOUNDJ-E** (eq. `erase`, l.765–775). Erasing the ball changes the excess terminal cost
by at most a constant times its radius. Both strict witnesses survive within the enlarged
contact radius when the label is sufficiently far from the initial face. -/
theorem isContact_of_agree_off_ball (m M : ℝ) :
    ∃ C₈ : ℝ, 1 ≤ C₈ ∧ ∀ (Fr Fr' : Frame m M), Fr'.n = Fr.n → Fr'.a = Fr.a → Fr'.b = Fr.b →
      ∀ (h c R₀ : ℝ) (p : ℤ × ℤ), 1 ≤ h → h ≤ R₀ → C₈ * R₀ ≤ Pt.lon (label p) →
        (∀ x ∉ closedBall (label p) (R₀ + 2), Fr'.σ x = Fr.σ x) →
        Fr.IsContact h c p → Fr'.IsContact (C₈ * R₀) c p := by
  let C₈ := max 1 (max (1 + (4 * M + 2) / m) (1 + 12 * M))
  have hC : 1 ≤ C₈ := le_max_left _ _
  refine ⟨C₈, hC, ?_⟩
  intro Fr Fr' hn ha hb h c R₀ p hh hhR hlon hagree hcontact
  let z := label p
  let H := C₈ * R₀
  obtain ⟨hp, hnear, ⟨xA, hxA, hxAd, hxAt⟩, ⟨xB, hxB, hxBd, hxBt⟩⟩ := hcontact
  have hp' : z ∈ strip Fr'.n := hn.symm ▸ hp
  have hR : 1 ≤ R₀ := hh.trans hhR
  have hRpos : 0 ≤ R₀ := zero_le_one.trans hR
  have hRball : 0 ≤ R₀ + 2 := by linarith only [hR]
  have hzball : z ∈ closedBall z (R₀ + 2) := mem_closedBall_self hRball
  have hrev : ∀ x ∉ closedBall z (R₀ + 2), Fr.σ x = Fr'.σ x :=
    fun x hx => (hagree x hx).symm
  have hD := erase_D_lower hn.symm ha.symm hb.symm hrev hp' c ⟨hzball, hp'⟩
  have hV := erase_V_lower hn.symm hrev hp' ⟨hzball, hp'⟩
  have hU := erase_U_lower hn ha hb hagree hp hRball c
  have hM : 0 ≤ M := Fr.bounds.upper_pos.le
  have hMR : M ≤ M * R₀ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hM
  have hCnear : 1 + 12 * M ≤ C₈ := (le_max_right _ _).trans (le_max_right _ _)
  have hscale := mul_le_mul_of_nonneg_right hCnear hRpos
  have hnear' : Fr'.D c z + Fr'.V z ≤ Fr'.U c + H := by
    change (1 + 12 * M) * R₀ ≤ H at hscale
    linarith only [hD, hV, hU, hnear, hhR, hMR, hscale]
  have hHR : R₀ ≤ H := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hRpos
  have hCcut : 1 + (4 * M + 2) / m ≤ C₈ := (le_max_left _ _).trans (le_max_right _ _)
  have hcut : (4 * M + 2) / m ≤ C₈ - 1 := by linarith only [hCcut]
  have hcut' := (div_le_iff₀ Fr.bounds.pos).mp hcut
  have hgap : M * R₀ + 1 + M * (R₀ + 2) < m * (H - R₀) := by
    have hbound := mul_le_mul_of_nonneg_right hcut' hRpos
    dsimp only [H]
    linarith only [hbound, hMR, hR]
  have hstart (y : ℝ) : H ≤ dist (pt 0 y) z := by
    have hcoord := gate_abs_lon_sub_le_dist z (pt 0 y)
    rw [dist_comm z] at hcoord
    have hzero : Pt.lon (pt 0 y) = 0 := rfl
    rw [hzero, sub_zero] at hcoord
    exact hlon.trans ((le_abs_self (Pt.lon z)).trans hcoord)
  have hvisit (y : Pt 1) (hy : y ∈ closedBall z (R₀ + 2) ∩ strip Fr.n) :
      Fr.D c z - M * (R₀ + 2) ≤ Fr.D c y := by
    have htriangle := Fr.D_le_add c hp hy.2
    have hshort := erase_d_le_radius Fr hy.2 hp (mem_closedBall.mp hy.1)
    linarith only [htriangle, hshort]
  have htop {y : Pt 1} (hy : y ∈ strip Fr.n) (hd : dist y z ≤ R₀) :
      Fr.D c y ≤ Fr.D c z + M * R₀ := by
    have htriangle := Fr.D_le_add c hy hp
    have hshort := erase_d_le_radius Fr hp hy ((dist_comm _ _).le.trans hd)
    exact htriangle.trans (add_le_add le_rfl hshort)
  have hu := pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.a
  have hv := pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) Fr.b
  have huvisit (y : Pt 1) (hy : y ∈ closedBall z (R₀ + 2) ∩ strip Fr.n) :
      Fr.D c z - M * (R₀ + 2) ≤ Fr.A y + 0 :=
    (hvisit y hy).trans (by rw [add_zero]; exact min_le_left _ _)
  have hvvisit (y : Pt 1) (hy : y ∈ closedBall z (R₀ + 2) ∩ strip Fr.n) :
      Fr.D c z - M * (R₀ + 2) ≤ Fr.B y + c :=
    (hvisit y hy).trans (min_le_right _ _)
  refine ⟨hp', hnear', ?_, ?_⟩
  · have hxAdR := hxAd.trans hhR
    have hxAt' : Fr.A xA < Fr.B xA + c := hxAt
    have hAx : Fr.A xA + 0 ≤ Fr.D c z + M * R₀ := by
      have h := htop hxA hxAdR
      rwa [Frame.D, min_eq_left hxAt'.le, ← add_zero (Fr.A xA)] at h
    obtain ⟨y, hy, hyd, htype⟩ :=
      erase_strict_witness hn hagree hu hv hxA (hstart Fr.a) hxAdR hHR hgap hAx
        (by simpa only [Frame.A, Frame.B, add_zero] using hxAt') huvisit hvvisit
    exact ⟨y, hy, hyd, by simpa only [Frame.IsTypeA, Frame.A, Frame.B, ha, hb, add_zero]
      using htype⟩
  · have hxBdR := hxBd.trans hhR
    have hxBt' : Fr.B xB + c < Fr.A xB := hxBt
    have hBx : Fr.B xB + c ≤ Fr.D c z + M * R₀ := by
      have h := htop hxB hxBdR
      rwa [Frame.D, min_eq_right hxBt'.le] at h
    obtain ⟨y, hy, hyd, htype⟩ :=
      erase_strict_witness hn hagree hv hu hxB (hstart Fr.b) hxBdR hHR hgap hBx
        (by simpa only [Frame.A, Frame.B, add_zero] using hxBt') hvvisit huvisit
    exact ⟨y, hy, hyd, by simpa only [Frame.IsTypeB, Frame.A, Frame.B, ha, hb, add_zero]
      using htype⟩

end FPPFluctuations.BoundJ
