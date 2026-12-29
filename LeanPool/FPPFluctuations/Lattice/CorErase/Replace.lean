/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorErase.Fresh
public import LeanPool.FPPFluctuations.Lattice.CorErase.Geometry
import LeanPool.FPPFluctuations.Lattice.CorErase.Prefix
import LeanPool.FPPFluctuations.Lattice.CorErase.Starts
import LeanPool.FPPFluctuations.Lattice.CorContact.Coercivity
import LeanPool.FPPFluctuations.Lattice.CorChart.Refill
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry

/-! Deterministic replacement of a regular contact away from the endpoints of
its starting interval or its two singleton starts. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance SimpleGraph

private theorem corErase_endpoint_margin {k : ℤ} {p : Vertex 1} {r B L : ℕ}
    (hBL : B ≤ L) {a b i : ℤ} (hi : i ∈ Finset.Icc a b)
    (hbox : corVtx k 0 i ∈ corBox k p (B * r))
    (ha : p ∉ corBox k (corVtx k 0 a) (L * r))
    (hb : p ∉ corBox k (corVtx k 0 b) (L * r)) :
    p.2 0 - (L * r : ℕ) ∈ Finset.Icc a b ∧
      p.2 0 + (L * r : ℕ) ∈ Finset.Icc a b := by
  have hBLr := Nat.mul_le_mul_right r hBL
  have hBLz : ((B * r : ℕ) : ℤ) ≤ ((L * r : ℕ) : ℤ) := by exact_mod_cast hBLr
  have hbox' : corRadius k (corVtx k 0 i - p) ≤ B * r := hbox
  rw [corErase_radius_vtx, zero_sub, Int.natAbs_neg, max_le_iff] at hbox'
  have ha' : ¬ corRadius k (p - corVtx k 0 a) ≤ L * r := ha
  have hb' : ¬ corRadius k (p - corVtx k 0 b) ≤ L * r := hb
  rw [corErase_radius_symm, corErase_radius_vtx, zero_sub, Int.natAbs_neg, max_le_iff] at ha' hb'
  have hcol := hbox'.1.trans hBLr
  have ha'' : L * r < (a - p.2 0).natAbs := lt_of_not_ge fun h => ha' ⟨hcol, h⟩
  have hb'' : L * r < (b - p.2 0).natAbs := lt_of_not_ge fun h => hb' ⟨hcol, h⟩
  have hi' := Finset.mem_Icc.mp hi
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;> omega

private theorem cor_erase_self_box (k : ℤ) (p : Vertex 1) (s : ℕ) : p ∈ corBox k p s := by
  change corRadius k (p - p) ≤ s
  rw [corErase_radius_self]
  exact Nat.zero_le _

private theorem cor_erase_old_box_bound {k N : ℤ} {μ : PtNorm 1} {ε C₀ M : ℝ}
    {K₀ K r : ℕ} {ω : Config 1} {p : Vertex 1} (hk : |k| ≤ 1) (hK₀ : 2 ≤ K₀)
    (hε : 0 ≤ ε) (hC₀ : 0 ≤ C₀) (hreg : corRegularAbove μ k N ε C₀ K₀ ω p (2 * r))
    (hM : 2 * C₀ * (max 2 K : ℕ) ≤ M) (hr : 1 ≤ r)
    (x y : Vertex 1) (hxs : corInStrip k 0 N x) (hys : corInStrip k 0 N y)
    (hx : x ∈ corBox k p (K * r)) (hy : y ∈ corBox k p (K * r)) :
    corTime k 0 N ω x y ≤ ENNReal.ofReal (M * r) := by
  let s := max 2 K * r
  have hsK : K * r ≤ s := Nat.mul_le_mul_right r (le_max_right _ _)
  have hs₂ : 2 * r ≤ s := Nat.mul_le_mul_right r (le_max_left 2 K)
  have hu := (corRegularAbove_time_bounds hk hK₀ hε hC₀ hreg hs₂ (by omega)
    (corCoarse_box_mono hsK hx) (corCoarse_box_mono hsK hy) hxs hys).2
  refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
  simpa only [s, Nat.cast_mul, mul_assoc] using mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg r)

private theorem cor_erase_fresh_box_bound {k N : ℤ} {p : Vertex 1} {s : ℕ}
    {M : ℝ≥0∞} {ξ : Config 1} (hfresh : corEraseFresh k N p s M ξ)
    (x y : Vertex 1) (hxs : corInStrip k 0 N x) (hys : corInStrip k 0 N y)
    (hx : x ∈ corBox k p s) (hy : y ∈ corBox k p s) : corTime k 0 N ξ x y ≤ M :=
  (corTimeIn_anti Set.inter_subset_left ξ x y).trans (hfresh x hx y hy hxs hys)

private theorem cor_erase_refill_dist {k N : ℤ} {B : Set (Vertex 1)} {M : ℝ}
    {ω ξ : Config 1} (hk : |k| ≤ 1) (hN : 2 ≤ N) (hM : 0 ≤ M)
    (hout : ∀ e ∉ corInternalEdges B, ω e = ξ e)
    (hfresh : ∀ x y, corInStrip k 0 N x → corInStrip k 0 N y → x ∈ B → y ∈ B →
      corTime k 0 N ξ x y ≤ ENNReal.ofReal M)
    (x y : Vertex 1) (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y) :
    corEraseDist k N ξ x y ≤ corEraseDist k N ω x y + M :=
  corErase_dist_le_add hk hN hx hy hM (corErase_time_le_add_of_exterior hout hfresh hx)

private theorem cor_erase_refill_time {k N : ℤ} {M : ℝ} {ω ξ : Config 1}
    (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (hreal : ∀ x y, corInStrip k 0 N x → corInStrip k 0 N y →
      corEraseDist k N ξ x y ≤ corEraseDist k N ω x y + M)
    (x y : Vertex 1) (hx : corInStrip k 0 N x) (hy : corInStrip k 0 N y) :
    (corTime k 0 N ξ x y : EReal) ≤ (corTime k 0 N ω x y : EReal) + (M : EReal) := by
  rw [← corErase_dist_coe hk hN ξ hx hy, ← corErase_dist_coe hk hN ω hx hy, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.mpr (hreal x y hx hy)

private theorem corErase_contact_of_refill_part1 {k N : ℤ} {μ : PtNorm 1} {ε C₀ a M : ℝ}
    {K₀ K r W B : ℕ} (_A : ℕ) {L : ℕ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (hr : 1 ≤ r) (_hK₀ : 2 ≤ K₀)
    (_hW : 2 ≤ W) (hBW : W ≤ B) (hBL : B ≤ L) (_hε : 0 ≤ ε) (hεa : 2 * ε ≤ a / 2) (ha : 0 < a)
    (_hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M)
    (haμ : ∀ (z : Vertex 1), a * (↑(corRadius k z) : ℝ) ≤ ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ)
        (point z)) (_hWa : 1 < a / 2 * (↑W : ℝ)) (hBa : M + 1 + a * (↑W : ℝ) < a / 2 * (↑B : ℝ))
    (_hM : 2 * C₀ * (↑(max 2 K) : ℝ) ≤ M) {S T : Finset ℤ} {G H f : ℤ → ℝ} {h c : ℝ}
    (hhr : h ≤ (↑r : ℝ)) {p : Vertex 1} {ω ξ : Config 1} (_hp : corContact k N S T G H f h c ω p)
    (_hreg : corRegularAbove μ k N ε C₀ K₀ ω p (2 * r))
    (hgeo : ∀ (D : Set (Edge 1)) (u v : Vertex 1), corTimeIn D ω u v < ∞ → ∃ (γ : (latticeGraph
        1).Walk u v), γ.IsPath ∧ corWalkIn D γ ∧ (↑(walkCost ω γ) : ℝ≥0∞) = corTimeIn D ω u v)
    (hout : ∀ e ∉ corInternalEdges (corBox k p (K * r)), ω e = ξ e)
    (hpbox : ∀ (s : ℕ), p ∈ corBox k p s) (hr' : 0 < (↑r : ℝ)) (hB : 2 ≤ B)
    (hscale : ∀ {m : ℕ}, 2 ≤ m → 2 * r ≤ m * r)
    (hbounds : ∀ {s : ℕ}, 2 * r ≤ s → ∀ {x y : Vertex 1}, x ∈ corBox k p s → y ∈ corBox k p s →
        corInStrip k 0 N x → corInStrip k 0 N y → ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (point (y
        - x)) - 2 * ε * (↑s : ℝ) ≤ corEraseDist k N ω x y ∧ corEraseDist k N ω x y ≤ 2 * C₀ * (↑s
        : ℝ))
    (holdU : ∀ (x y : Vertex 1), corInStrip k 0 N x → corInStrip k 0 N y → x ∈ corBox k p (K * r)
        → y ∈ corBox k p (K * r) → corTime k 0 N ω x y ≤ ENNReal.ofReal (M * (↑r : ℝ)))
    (hps : corInStrip k 0 N p) (x y : Vertex 1) (hxs : corInStrip k 0 N x)
    (hys : corInStrip k 0 N y) (_hx : corEraseDist k N ω p x ≤ h) (_hy : corEraseDist k N ω p y ≤ h)
    (hxstrict : corArrival k N (↑S : Set ℤ) G 0 ω x < corArrival k N (↑T : Set ℤ) H c ω x)
    (hystrict : corArrival k N (↑T : Set ℤ) H c ω y < corArrival k N (↑S : Set ℤ) G 0 ω y)
    (_hwit : ∀ (z : Vertex 1), corInStrip k 0 N z → corEraseDist k N ω p z ≤ h → z ∈ corBox k p (W
        * r)) (hxW : x ∈ corBox k p (W * r)) (hyW : y ∈ corBox k p (W * r)) (hS : S.Nonempty)
    (hT : T.Nonempty) (i : ℤ) (hi : i ∈ S)
    (hix : corArrival k N (↑S : Set ℤ) G 0 ω x = (↑(G i + 0 + corEraseDist k N ω (corVtx k 0 i) x)
        : EReal)) (j : ℤ) (hj : j ∈ T)
    (hjy : corArrival k N (↑T : Set ℤ) H c ω y = (↑(H j + c + corEraseDist k N ω (corVtx k 0 j) y)
        : EReal)) (u : ℤ)
    (_hu : corArrival k N (↑S : Set ℤ) G 0 ω p = (↑(G u + 0 + corEraseDist k N ω (corVtx k 0 u) p)
        : EReal)) (v : ℤ)
    (_hv : corArrival k N (↑T : Set ℤ) H c ω p = (↑(H v + c + corEraseDist k N ω (corVtx k 0 v) p)
        : EReal)) :
    let d : ℝ := min (G u + 0 + corEraseDist k N ω (corVtx k 0 u) p) (H v + c + corEraseDist k N ω
        (corVtx k 0 v) p)
    ∀ (_hd : corArrivalMin k N (↑S : Set ℤ) (↑T : Set ℤ) G H c ω p = (↑d : EReal))
      (_hDx : corArrival k N (↑S : Set ℤ) G 0 ω x ≤ (↑(d + h) : EReal))
      (_hDy : corArrival k N (↑T : Set ℤ) H c ω y ≤ (↑(d + h) : EReal))
      (_hfar : B * r ≤ corRadius k (corVtx k 0 i - p) ∧ B * r ≤ corRadius k (corVtx k 0 j - p)),
    ∃ (z : Vertex 1) (t : Vertex 1), corInStrip k 0 N z ∧ corInStrip k 0 N t ∧ z ∈ corBox k p (L *
        r) ∧ t ∈ corBox k p (L * r) ∧ corArrival k N (↑S : Set ℤ) G 0 ξ z < corArrival k N (↑T :
        Set ℤ) H c ξ z ∧ corArrival k N (↑T : Set ℤ) H c ξ t < corArrival k N (↑S : Set ℤ) G 0 ξ t
          := by
  intro d hd hDx hDy hfar
  let t := d - M * r
  have hfirst (z : Vertex 1) (hz : z ∈ corBox k p (K * r)) (hzs : corInStrip k 0 N z) :
      (t : EReal) ≤ corArrivalMin k N (↑S) (↑T) G H c ω z := by
    have hh := corArrivalMin_le_add k N S T G H c ω z p
    rw [hd] at hh
    have hu := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (holdU z p hzs hps hz (hpbox _))
    rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hM₀ hr'.le)] at hu
    have h := hh.trans (add_le_add_right hu _)
    apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top
    _))).mpr at h
    simpa only [t, EReal.coe_sub] using h
  have hlate (w : Vertex 1) (hws : corInStrip k 0 N w) (hw : w ∈ corBox k p (W * r))
      (z : Vertex 1) (hzs : corInStrip k 0 N z) (hz : corRadius k (z - p) = B * r) :
      h + M * r < corEraseDist k N ω z w := by
    have hWB := Nat.mul_le_mul_right r hBW
    have hlow := (hbounds (hscale hB) (show z ∈ corBox k p (B * r) from hz.le)
      (corCoarse_box_mono hWB hw) hzs hws).1
    have hsep := corCoarse_radius_sub_le_add k p w z
    rw [hz, corErase_radius_symm k z w] at hsep
    have hsep' : (B : ℝ) * r ≤ corRadius k (w - z) + (W : ℝ) * r := by
      exact_mod_cast hsep.trans (Nat.add_le_add_left (show corRadius k (w - p) ≤ W * r from hw) _)
    have hh := mul_le_mul_of_nonneg_left hsep' ha.le
    have he := mul_le_mul_of_nonneg_right hεa (show 0 ≤ (B : ℝ) * r by positivity)
    have hb := mul_lt_mul_of_pos_right hBa hr'
    push_cast at hlow
    nlinarith only [hh, he, hb, hlow, haμ (w - z), hhr]
  have hwalk (I : Finset ℤ) (F : ℤ → ℝ) (b : ℝ) (s : ℤ) (w : Vertex 1)
      (hws : corInStrip k 0 N w)
      (hw : corArrival k N (↑I) F b ω w =
        ((F s + b + corEraseDist k N ω (corVtx k 0 s) w : ℝ) : EReal)) :
      ∃ γ : (latticeGraph 1).Walk (corVtx k 0 s) w,
        corWalkIn (corStripEdges k 0 N) γ ∧
        ((F s + b + (walkCost ω γ : ℝ) : ℝ) : EReal) = corArrival k N (↑I) F b ω w := by
    have hss := cor_contact_inStrip_left (k := k) (N := N) (by omega) s
    obtain ⟨γ, _, hg, he⟩ := hgeo _ _ _ (corTime_lt_top hk (by simpa using hN) ω hss hws)
    refine ⟨γ, hg, ?_⟩
    change (walkCost ω γ : ℝ≥0∞) = corTime k 0 N ω (corVtx k 0 s) w at he
    simp only [hw, EReal.coe_add, corErase_dist_coe hk hN ω hss hws, ← he,
      EReal.coe_nnreal_eq_coe_real]
  obtain ⟨γ, hγ, hγmin⟩ := hwalk S G 0 i x hxs hix
  obtain ⟨η, hη, hηmin⟩ := hwalk T H c j y hys hjy
  have hWB := Nat.mul_le_mul_right r hBW
  have hBL' := Nat.mul_le_mul_right r hBL
  obtain ⟨z, hzs, hz, hztype⟩ := corErase_prefix_survives hk hN hS hT G H 0 c t hi γ hγ hγmin
    hxstrict (corCoarse_box_mono hWB hxW) hfar.1 hout hfirst
    (fun q hqs hq => hDx.trans_lt (EReal.coe_lt_coe_iff.mpr (by
      have hlate' := hlate x hxs hxW q hqs hq
      linarith only [hlate'])))
  obtain ⟨w, hws, hw, hwtype⟩ := corErase_prefix_survives hk hN hT hS H G c 0 t hj η hη hηmin
    hystrict (corCoarse_box_mono hWB hyW) hfar.2 hout
    (fun q hq hqs => by simpa only [corArrivalMin, min_comm] using hfirst q hq hqs)
    (fun q hqs hq => hDy.trans_lt (EReal.coe_lt_coe_iff.mpr (by
      have hlate' := hlate y hys hyW q hqs hq
      linarith only [hlate'])))
  exact ⟨z, w, hzs, hws, corCoarse_box_mono hBL' hz, corCoarse_box_mono hBL' hw, hztype, hwtype⟩

/-- Uniform deterministic comparison of the old regular contact with a refill
satisfying the internal upper bound. -/
theorem corErase_contact_of_refill {k N : ℤ} {μ : PtNorm 1} {ε C₀ κ a V M C : ℝ}
    {K₀ K r W B A L : ℕ} (hk : |k| ≤ 1) (hN : 2 ≤ N)
    (hr : 1 ≤ r) (hK₀ : 2 ≤ K₀) (hW : 2 ≤ W) (hBW : W ≤ B)
    (hBL : B ≤ L) (hLA : 2 * A < L)
    (hε : 0 ≤ ε) (hεa : 2 * ε ≤ a / 2) (hεκ : 6 * ε ≤ κ / 2)
    (ha : 0 < a) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M)
    (haμ : ∀ z : Vertex 1, a * corRadius k z ≤ μ.val (point z))
    (hV : corVertical μ k ≤ V) (hV' : μ.val (pt2 1 0) ≤ V)
    (hWa : 1 < a / 2 * W) (hBa : M + 1 + a * W < a / 2 * B)
    (hM : 2 * C₀ * (max 2 K : ℕ) ≤ M) (hML : M < κ / 4 * L)
    (hA : 2 * C₀ * B + 1 + V * (B + 2 * W) + 2 * ε * (2 + B + W) ≤ κ / 2 * A)
    (hC : max (1 + 4 * M) (2 * C₀ * L + M) ≤ C)
    {S T : Finset ℤ} {G H f : ℤ → ℝ} (hST : corOrderedOffers S T G H (corVertical μ k - κ))
    {h c : ℝ} (hhr : h ≤ r) {p : Vertex 1} {ω ξ : Config 1}
    (hp : corContact k N S T G H f h c ω p)
    (hreg : corRegularAbove μ k N ε C₀ K₀ ω p (2 * r))
    (hgeo : ∀ (D : Set (Edge 1)) (u v : Vertex 1), corTimeIn D ω u v < ⊤ →
      ∃ γ : (latticeGraph 1).Walk u v, γ.IsPath ∧ corWalkIn D γ ∧
        (walkCost ω γ : ℝ≥0∞) = corTimeIn D ω u v)
    (hends : ∀ i j : ℤ, (S = Finset.Icc i j ∧ T = S ∧ i ≤ j) ∨ (S = {i} ∧ T = {j}) →
      p ∉ corBox k (corVtx k 0 i) (L * r) ∧ p ∉ corBox k (corVtx k 0 j) (L * r))
    (hout : ∀ e ∉ corInternalEdges (corBox k p (K * r)), ω e = ξ e)
    (hfresh : corEraseFresh k N p (K * r) (ENNReal.ofReal (M * r)) ξ) :
    corContact k N S T G H f (C * r) c ξ p := by
  have hpbox := cor_erase_self_box k p
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hL : 2 ≤ L := hW.trans (hBW.trans hBL)
  have hB : 2 ≤ B := hW.trans hBW
  have hεloc : 2 * ε ≤ κ / 2 := by linarith
  have hscale {m : ℕ} (hm : 2 ≤ m) : 2 * r ≤ m * r := Nat.mul_le_mul_right r hm
  have hbounds {s : ℕ} (hs : 2 * r ≤ s) {x y : Vertex 1}
      (hx : x ∈ corBox k p s) (hy : y ∈ corBox k p s)
      (hxs : corInStrip k 0 N x) (hys : corInStrip k 0 N y) :=
    corErase_regular_dist_bounds hk hN hK₀ hε hC₀ hreg hs (by omega) hx hy hxs hys
  have hMnonneg := mul_nonneg hM₀ hr'.le
  have holdU := cor_erase_old_box_bound hk hK₀ hε hC₀ hreg hM hr
  have hfreshU := cor_erase_fresh_box_bound hfresh
  have hreal := cor_erase_refill_dist hk hN hMnonneg hout hfreshU
  have hreal' := cor_erase_refill_dist hk hN hMnonneg (fun e he => (hout e he).symm) holdU
  have hE := cor_erase_refill_time hk hN hreal
  have hE' := cor_erase_refill_time hk hN hreal'
  refine ⟨hp.1, corErase_route_condition_of_change (by omega) hE hE' hp ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC) hr'.le
    nlinarith only [hh, hhr]
  have hps := hp.1
  obtain ⟨x, y, hxs, hys, hx, hy, hxstrict, hystrict⟩ := hp.2.2
  rw [← corErase_dist_coe hk hN ω hps hxs, EReal.coe_le_coe_iff] at hx
  rw [← corErase_dist_coe hk hN ω hps hys, EReal.coe_le_coe_iff] at hy
  have hwit (z : Vertex 1) (hzs : corInStrip k 0 N z) (hz : corEraseDist k N ω p z ≤ h) :
      z ∈ corBox k p (W * r) := by
    change corRadius k (z - p) ≤ W * r
    by_contra! hbad
    let s := corRadius k (z - p)
    have hs : 2 * r ≤ s := (hscale hW).trans hbad.le
    have hh := (hbounds hs (hpbox s) (show z ∈ corBox k p s from (show corRadius k (z - p) ≤ s from
    le_rfl)) hps hzs).1
    have hh' := mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg s)
    have hs' : (W : ℝ) * r < s := by exact_mod_cast hbad
    have hs'' := mul_lt_mul_of_pos_left hs' (show 0 < a / 2 by positivity)
    have hw := mul_lt_mul_of_pos_right hWa hr'
    nlinarith only [hh, hh', hs'', hw, haμ (z - p), hz, hhr]
  have hxW := hwit x hxs hx
  have hyW := hwit y hys hy
  obtain ⟨hS, hT⟩ := corOrderedOffers_nonempty hST
  obtain ⟨i, hi, hix⟩ := corErase_exists_arrival_eq_offer hk hN ω hS G 0 hxs
  obtain ⟨j, hj, hjy⟩ := corErase_exists_arrival_eq_offer hk hN ω hT H c hys
  obtain ⟨u, _, hu⟩ := corErase_exists_arrival_eq_offer hk hN ω hS G 0 hps
  obtain ⟨v, _, hv⟩ := corErase_exists_arrival_eq_offer hk hN ω hT H c hps
  let d := min (G u + 0 + corEraseDist k N ω (corVtx k 0 u) p)
    (H v + c + corEraseDist k N ω (corVtx k 0 v) p)
  have hd : corArrivalMin k N (↑S) (↑T) G H c ω p = (d : EReal) := by
    rw [corArrivalMin, hu, hv]
    exact (Monotone.map_min (fun _ _ hle => EReal.coe_le_coe_iff.mpr hle)).symm
  have hDx : corArrival k N (↑S) G 0 ω x ≤ ((d + h : ℝ) : EReal) := by
    have hh := corArrivalMin_le_add k N S T G H c ω p x
    rw [corArrivalMin, min_eq_left hxstrict.le] at hh
    rw [hd, ← corErase_dist_coe hk hN ω hps hxs, ← EReal.coe_add] at hh
    exact hh.trans (EReal.coe_le_coe_iff.mpr (by linarith only [hx]))
  have hDy : corArrival k N (↑T) H c ω y ≤ ((d + h : ℝ) : EReal) := by
    have hh := corArrivalMin_le_add k N S T G H c ω p y
    rw [corArrivalMin, min_eq_right hystrict.le] at hh
    rw [hd, ← corErase_dist_coe hk hN ω hps hys, ← EReal.coe_add] at hh
    exact hh.trans (EReal.coe_le_coe_iff.mpr (by linarith only [hy]))
  suffices Hwit : ∃ z t, corInStrip k 0 N z ∧ corInStrip k 0 N t ∧
      z ∈ corBox k p (L * r) ∧ t ∈ corBox k p (L * r) ∧
      corArrival k N (↑S) G 0 ξ z < corArrival k N (↑T) H c ξ z ∧
      corArrival k N (↑T) H c ξ t < corArrival k N (↑S) G 0 ξ t by
    obtain ⟨z, t, hzs, hts, hz, ht, h₁, h₂⟩ := Hwit
    have hdist (q) (hqs : corInStrip k 0 N q) (hq : q ∈ corBox k p (L * r)) :
        (corTime k 0 N ξ p q : EReal) ≤ ((C * r : ℝ) : EReal) := by
      have hh := (hbounds (hscale hL) (hpbox _) hq hps hqs).2
      have hc := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) hr'.le
      rw [← corErase_dist_coe hk hN ξ hps hqs, EReal.coe_le_coe_iff]
      push_cast at hh
      nlinarith only [hreal p q hps hqs, hh, hc]
    exact ⟨z, t, hzs, hts, hdist z hzs hz, hdist t hts ht, h₁, h₂⟩
  by_cases hfar : B * r ≤ corRadius k (corVtx k 0 i - p) ∧
      B * r ≤ corRadius k (corVtx k 0 j - p)
  · exact corErase_contact_of_refill_part1 A hk hN hr hK₀ hW hBW hBL hε hεa ha hC₀ hM₀ haμ hWa hBa
      hM hhr hp hreg hgeo hout hpbox hr' hB hscale hbounds holdU hps x y hxs hys hx hy hxstrict
      hystrict hwit hxW hyW hS hT i hi hix j hj hjy u hu v hv hd hDx hDy hfar
  · have hnear : corVtx k 0 i ∈ corBox k p (B * r) ∨ corVtx k 0 j ∈ corBox k p (B * r) := by
      change corRadius k (corVtx k 0 i - p) ≤ _ ∨ corRadius k (corVtx k 0 j - p) ≤ _
      omega
    rcases hST with ⟨l, u', hlu, hSl, hTS, hG, hH, hmono⟩ | ⟨l, u', _, hSl, hTu⟩
    · obtain ⟨hl, hh⟩ := hends l u' (Or.inl ⟨hSl, hTS, hlu⟩)
      have hi' : i ∈ Finset.Icc l u' := hSl ▸ hi
      have hj' : j ∈ Finset.Icc l u' := hSl ▸ hTS ▸ hj
      have hmargin := hnear.elim (fun h => corErase_endpoint_margin hBL hi' h hl hh)
        (fun h => corErase_endpoint_margin hBL hj' h hl hh)
      rw [← hSl] at hmargin
      have hcol : (corColumn k p).natAbs ≤ B * r := by
        rcases hnear with h | h <;>
          change corRadius k (corVtx k 0 _ - p) ≤ _ at h <;>
          rw [corErase_radius_vtx, zero_sub, Int.natAbs_neg, max_le_iff] at h <;>
          exact h.1
      have hcenter : corVtx k 0 (p.2 0) ∈ corBox k p (B * r) := by
        change corRadius k (corVtx k 0 (p.2 0) - p) ≤ _
        rw [corErase_radius_vtx, zero_sub, Int.natAbs_neg, sub_self, Int.natAbs_zero, max_zero]
        exact hcol
      have hctrI : p.2 0 ∈ S := by
        rw [hSl] at hmargin ⊢
        obtain ⟨hl', _⟩ := Finset.mem_Icc.mp hmargin.1
        obtain ⟨_, hh'⟩ := Finset.mem_Icc.mp hmargin.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hctrS := cor_contact_inStrip_left (k := k) (N := N) (by omega) (p.2 0)
      have hup := (hbounds (hscale hB) hcenter (hpbox _) hctrS hps).2
      have hdx' : G i + 0 + corEraseDist k N ω (corVtx k 0 i) x ≤
          G (p.2 0) + 0 + (2 * C₀ * B + 1) * r := by
        have hctr := (min_le_left (corArrival k N (↑S) G 0 ω p) (corArrival k N (↑T) H c ω p)).trans
          (corErase_arrival_le_offer hk hN ω G 0 hctrI hps)
        rw [← corArrivalMin, hd, EReal.coe_le_coe_iff] at hctr
        rw [hix, EReal.coe_le_coe_iff] at hDx
        push_cast at hup
        nlinarith only [hctr, hup, hDx, hhr]
      have hdy' : H j + c + corEraseDist k N ω (corVtx k 0 j) y ≤
          H (p.2 0) + c + (2 * C₀ * B + 1) * r := by
        have hctr := (min_le_right (corArrival k N (↑S) G 0 ω p) (corArrival k N (↑T) H c ω
        p)).trans
          (corErase_arrival_le_offer hk hN ω H c (hTS ▸ hctrI) hps)
        rw [← corArrivalMin, hd, EReal.coe_le_coe_iff] at hctr
        rw [hjy, EReal.coe_le_coe_iff] at hDy
        push_cast at hup
        nlinarith only [hctr, hup, hDy, hhr]
      have h1 := hxstrict.trans_le (corErase_arrival_le_offer hk hN ω H c (hTS ▸ hi) hxs)
      have h2 := hystrict.trans_le (corErase_arrival_le_offer hk hN ω G 0 (hTS ▸ hj) hys)
      rw [hix, EReal.coe_lt_coe_iff] at h1
      rw [hjy, EReal.coe_lt_coe_iff] at h2
      rw [hTS] at hj ⊢
      exact corErase_test_start_types hk hN hK₀ hr hL hLA hε hεκ hC₀ hκ hML hreg
        (hcol.trans (Nat.mul_le_mul_right r hBL)) G H c hG hH hmono hi hj
        (by linarith only [h1]) (by linarith only [h2])
        (corErase_used_start_bound hk hN hK₀ hr hε hεloc hC₀ hκ hV hV' hreg hcol hxW hxs G 0 hG i
        hdx' hA)
        (corErase_used_start_bound hk hN hK₀ hr hε hεloc hC₀ hκ hV hV' hreg hcol hyW hys H c hH j
        hdy' hA)
        hmargin.1 hmargin.2 hreal'
    · obtain ⟨hl, hu'⟩ := hends l u' (Or.inr ⟨hSl, hTu⟩)
      have hil : i = l := Finset.mem_singleton.mp (hSl ▸ hi)
      have hju : j = u' := Finset.mem_singleton.mp (hTu ▸ hj)
      rcases hnear with h | h
      · exact (hl (by
          change corRadius k (p - corVtx k 0 l) ≤ _
          rw [corErase_radius_symm]
          exact corCoarse_box_mono (Nat.mul_le_mul_right r hBL) (hil ▸ h))).elim
      · exact (hu' (by
          change corRadius k (p - corVtx k 0 u') ≤ _
          rw [corErase_radius_symm]
          exact corCoarse_box_mono (Nat.mul_le_mul_right r hBL) (hju ▸ h))).elim

end FPPLattice
