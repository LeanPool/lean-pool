/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzU
public import LeanPool.MandelbrotLocalConnectivity.YzS
public import LeanPool.MandelbrotLocalConnectivity.YzT

/-! # The zeros of `c - Y_c(y)` and the count over the ring, II

Paper proof: `notes-review/Yoccoz-proof.md`, 10.3 to 10.5.
* `Stg.exists_L`: the lifts form a motion over `V = Q_{n+k}`;
* `Stg.one`: **`c - Y_c(y)` has at most one zero in `V`, and only a simple one**;
* `Stg.count`, `Stg.simple`: for `x` in the ring there are at most as many `c ∈ V` with `f_c^k(c)
  = H_c(x)` as points of `P_{n+k}(d)` over `x`, and these zeros are simple.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (rayG)

lemma Base.bdd {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} (B : Base Θ W α) :
    Bornology.IsBounded W :=
  isBounded_iff_forall_norm_le.2
    ⟨2 + 2 * Real.exp (2 * 1), fun c hc => bdd_of_Gr (by have := B.gr_zero hc; linarith)⟩

namespace Stg
variable {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {d : ℂ} {n r k j : ℕ} {ψ : ℂ → ℂ}
  {N : Transport.Motion} (T : Stg Θ W α d n r k ψ N)
include T

omit T in
/-- the lifted ring in the plane of `f_d` -/
def _root_.MLC.Yoc.At (Θ : Finset ℝ) (d : ℂ) (n r k : ℕ) : Set ℂ :=
  P Θ (n + k) d d ∩ (f d)^[k] ⁻¹' Rg Θ d n r k

lemma dV : d ∈ Q Θ W (n + k) d := T.B.Q_mem T.hd T.hm _

lemma lft_congr {x : ℂ} {g g' : ℂ → ℂ} (h : T.Lft x g) (e : EqOn g' g (Q Θ W (n + k) d)) :
    T.Lft x g' :=
  ⟨h.1.congr e, fun c hc => by rw [e hc]; exact h.2.1 c hc, fun c hc => by
    rw [e hc]
    exact h.2.2 c hc⟩

/-- **the motion of the lifts** -/
theorem exists_L :
    ∃ (φ' ψ' : ℂ → ℂ) (L : Transport.Motion),
      Unif φ' (Q Θ W (n + k) d) d ∧
        DifferentiableOn ℂ ψ' (Q Θ W (n + k) d) ∧
          MapsTo ψ' (Q Θ W (n + k) d) (ball 0 1) ∧
            (∀ z ∈ ball (0 : ℂ) 1, ψ' (φ' z) = z) ∧
              (∀ c ∈ Q Θ W (n + k) d, φ' (ψ' c) = c) ∧
                ∀ y ∈ At Θ d n r k,
                  T.Lft ((f d)^[k] y) (fun c => L.H (ψ' c) y) ∧ L.H (ψ' d) y = y :=
  by
  obtain ⟨φ', hφ⟩ :=
    riem Tn.hyps.riem (T.B.Q_open (n + k)) (T.B.Q_sc T.hd T.hm (n + k)) (T.B.Q_ne (n + k))
      T.dV
  obtain ⟨ψ', h1, h2, h3, h4⟩ := hφ.exists_inv
  have hm : ∀ w ∈ ball (0 : ℂ) 1, φ' w ∈ Q Θ W (n + k) d := fun w hw =>
    hφ.image ▸ mem_image_of_mem φ' hw
  have key : ∀ y, ∃ g : ℂ → ℂ, y ∈ At Θ d n r k → T.Lft ((f d)^[k] y) g ∧ g d = y :=
    fun y => by
    by_cases hy : y ∈ At Θ d n r k
    · obtain ⟨g, hg⟩ := T.exists_lift hy.2 T.dV (x₀ := y) (T.X.id_at _).symm hy.1
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose g hg using key
  have I : Slod.IsMot (At Θ d n r k) fun w y => g y (φ' w) :=
    by
    refine
      ⟨fun y hy => by rw [hφ.zero]; exact (hg y hy).2, fun y hy =>
        (hg y hy).1.1.comp hφ.diff hm, fun w hw y hy y' hy' e => ?_⟩
    have hc := hm w hw
    have e : g y (φ' w) = g y' (φ' w) := e
    have h5 := (hg y hy).1.2.1 _ hc
    rw [e, (hg y' hy').1.2.1 _ hc] at h5
    have h6 : (f d)^[k] y' = (f d)^[k] y := (N.H (ψ (φ' w))).injective h5
    have h7 := T.uniq hy.2 (hg y hy).1 (h6 ▸ (hg y' hy').1) hc e T.dV
    rw [(hg y hy).2, (hg y' hy').2] at h7; exact h7
  obtain ⟨L, hL⟩ := Slod.exists_motion (Near.schottky Uz.planeUnif) I
  have hψd : ψ' d = 0 := by rw [← hφ.zero]; exact h3 0 (mem_ball_self one_pos)
  refine
    ⟨φ', ψ', L, hφ, h1, h2, h3, h4, fun y hy =>
      ⟨T.lft_congr (hg y hy).1 fun c hc => ?_, by rw [hψd]; exact L.start y⟩⟩
  show L.H (ψ' c) y = _
  rw [hL _ (h2 hc) y hy, h4 c hc]

/-- a boundary point of `V` is on its own graph -/
lemma bdy {c : ℂ} (hc : c ∈ closure (Q Θ W (n + k) d)) (hc' : c ∉ Q Θ W (n + k) d) :
    (f c)^[k] c ∈ G Θ n c := by
  rw [← Pz.G_add]
  by_contra h
  have hO := T.B.open_off (n + k)
  have hcO : c ∈ {c | c ∈ W ∧ c ∉ G Θ (n + k) c} := ⟨Base.Q_W _ (T.cl hc), h⟩
  obtain ⟨w, hw1, hw2⟩ :=
    mem_closure_iff.1 hc _ (hO.connectedComponentIn (x := c)) (mem_connectedComponentIn hcO)
  exact
    hc' (by
      change c ∈ connectedComponentIn _ d
      rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
      exact mem_connectedComponentIn hcO)

/-- **at most one zero, and only a simple one** -/
theorem one_L {φ' ψ' : ℂ → ℂ} {L : Transport.Motion} (hφ : Unif φ' (Q Θ W (n + k) d) d)
    (h1 : DifferentiableOn ℂ ψ' (Q Θ W (n + k) d)) (h2 : MapsTo ψ' (Q Θ W (n + k) d) (ball 0 1))
    (h3 : ∀ z ∈ ball (0 : ℂ) 1, ψ' (φ' z) = z) (hL : ∀ y ∈ At Θ d n r k, T.Lft ((f d)^[k] y)
        (fun c => L.H (ψ' c) y) ∧ L.H (ψ' d) y = y) {y : ℂ} (hy : y ∈ At Θ d n r k) :
    One (fun u => φ' u - L.H u y) (ball 0 1) := by
  have hm : ∀ w ∈ ball (0 : ℂ) 1, φ' w ∈ Q Θ W (n + k) d := fun w hw => hφ.image ▸
      mem_image_of_mem φ' hw
  obtain ⟨φ, t, ht1, ht2, hmem⟩ := T.pz.good (n := n) (r := r) (k := k) T.fd T.orb hy.1 hy.2
  have hpos : (0 : ℝ) < (1 / 2) ^ (n + k) := by positivity
  have ht : 0 < t := by linarith
  have hsub : connectedComponentIn (At Θ d n r k) y ⊆ At Θ d n r k := connectedComponentIn_subset
      _ _
  refine count_const (F := fun y u => φ' u - L.H u y) isPreconnected_connectedComponentIn ?_ (fun
      y _ => hφ.diff.sub (L.hol y)) (fun y hy => ?_) hmem ?_ (mem_connectedComponentIn hy)
  · refine (hφ.diff.continuousOn.comp (t := ball 0 1) continuousOn_snd fun (x : ℂ × ℂ)
      (hx : x ∈ connectedComponentIn (At Θ d n r k) y ×ˢ ball (0 : ℂ) 1) => hx.2).sub ?_
    exact L.cont.comp (f := fun x : ℂ × ℂ => (x.2, x.1)) (by fun_prop) fun x hx => ⟨hx.2,
        mem_univ _⟩
  · -- the zeros stay in a compact part
    have hyA := hsub hy
    by_contra! hcon
    have hseq : ∀ m : ℕ, ∃ y' ∈ At Θ d n r k, ∃ u ∈ ball (0 : ℂ) 1, dist y' y < 1 / ((m : ℝ) + 1)
        ∧ φ' u = L.H u y' ∧ 1 - 1 / ((m : ℝ) + 1) ≤ ‖u‖ := fun m => by
      have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have h5 := (hcon (1 - 1 / ((m : ℝ) + 1)) (by linarith)).and_eventually (inter_mem
          self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hm0)))
      obtain ⟨y', ⟨u, hu, h6, h7⟩, h8, h9⟩ := h5.exists
      exact ⟨y', hsub h8, u, hu, h9, sub_eq_zero.1 h6, h7⟩
    choose z hz u hu hzy hzu hub using hseq
    have hcV : ∀ m, φ' (u m) ∈ Q Θ W (n + k) d := fun m => hm _ (hu m)
    have hcpt : IsCompact (closure (Q Θ W (n + k) d)) := Metric.isCompact_of_isClosed_isBounded
        isClosed_closure (T.B.bdd.subset (Base.Q_W _)).closure
    obtain ⟨c, hc, s, hs, hlim⟩ := hcpt.tendsto_subseq fun m => subset_closure (hcV m)
    have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hzl : Tendsto (fun m => z (s m)) atTop (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hzy (s m)).le) (h0.comp hs.tendsto_atTop)
    by_cases hcVm : c ∈ Q Θ W (n + k) d
    · have h5 : Tendsto (fun m => ψ' (φ' (u (s m)))) atTop (𝓝 (ψ' c)) :=
        ((h1.continuousOn.continuousAt ((T.B.Q_open _).mem_nhds hcVm)).tendsto).comp hlim
      have h6 : Tendsto (fun m => ‖u (s m)‖) atTop (𝓝 ‖ψ' c‖) := (h5.congr fun m => h3 _ (hu
          _)).norm
      have h7 : (1 : ℝ) ≤ ‖ψ' c‖ := by
        have h8 : Tendsto (fun m => 1 - 1 / ((s m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
            (h0.comp hs.tendsto_atTop).const_sub 1
        rw [sub_zero] at h8
        exact le_of_tendsto_of_tendsto' h8 h6 fun m => hub _
      exact absurd (mem_ball_zero_iff.1 (h2 hcVm)) (not_lt.2 h7)
    · have hcU := T.cl hc
      have hUo := T.X.opn
      -- the limit of the equation `f_c^k(c) = H_c(f_d^k(y'))`
      have h5 : ∀ m, (f (φ' (u (s m))))^[k] (φ' (u (s m))) = N.H (ψ (φ' (u (s m)))) ((f d)^[k]
          (z (s m))) := fun m => by
        have h6 := (hL _ (hz (s m))).1.2.1 _ (hcV (s m))
        simp only [h3 _ (hu (s m)), ← hzu (s m)] at h6; exact h6
      have h6 : Tendsto (fun m => (f (φ' (u (s m))))^[k] (φ' (u (s m)))) atTop (𝓝 ((f c)^[k] c))
          := ((iter_cont' k continuous_id).tendsto c).comp hlim
      have h7 : Tendsto (fun m => N.H (ψ (φ' (u (s m)))) ((f d)^[k] (z (s m)))) atTop (𝓝 (N.H (ψ
          c) ((f d)^[k] y))) := by
        have a1 : Tendsto (fun m => ψ (φ' (u (s m)))) atTop (𝓝 (ψ c)) :=
            ((T.X.diff.continuousOn.continuousAt (hUo.mem_nhds hcU)).tendsto).comp hlim
        have a2 : Tendsto (fun m => (f d)^[k] (z (s m))) atTop (𝓝 ((f d)^[k] y)) :=
            ((iter_cont d k).tendsto y).comp hzl
        have a3 : ContinuousAt (fun p : ℂ × ℂ => N.H p.1 p.2) (ψ c, (f d)^[k] y) :=
            N.cont.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨T.X.ball hcU, mem_univ _⟩)
        exact a3.tendsto.comp (a1.prodMk_nhds a2)
      have h8 := tendsto_nhds_unique h6 (h7.congr fun m => (h5 m).symm)
      exact T.off hyA.2.1 hcU (h8 ▸ T.bdy hc hcVm)
  · -- the high point
    have hy₀ := hsub hmem
    have hdM := T.hm.1
    have eR : Rb d φ t = top Yb d φ t := by rw [← dyr_eq hdM φ ht,
        dyr_top hYb (by rw [Gr_eq_zero hdM]; exact ht)]
    have hlow : ∀ c ∈ Q Θ W (n + k) d, Gr c 0 < t := fun c hc => by
      have := T.B.Q_low T.hd T.hm hc; rw [gr_self] at this; linarith
    have hkt : (1 / 2 : ℝ) ^ (n + r + 1) ≤ 2 ^ k * t := by
      have e1 : (1 / 2 : ℝ) ^ n = 2 ^ k * (1 / 2) ^ (n + k) :=
        by rw [pow_add, mul_left_comm, ← mul_pow]; norm_num
      have e2 : (2 : ℝ) ^ k * (3 / 4 * (1 / 2) ^ (n + k)) ≤ 2 ^ k * t := mul_le_mul_of_nonneg_left
          ht1 (by positivity)
      have e3 : (1 / 2 : ℝ) ^ (n + r + 1) ≤ (1 / 2) ^ (n + 1) := pow_le_pow_of_le_one (by
          norm_num) (by norm_num) (by omega)
      rw [pow_succ (1 / 2 : ℝ) n] at e3
      have e4 : (0 : ℝ) < (1 / 2) ^ n := by positivity
      calc (1 / 2 : ℝ) ^ (n + r + 1) ≤ 3 / 4 * (1 / 2) ^ n := by linarith
        _ = 2 ^ k * (3 / 4 * (1 / 2) ^ (n + k)) := by rw [e1]; ring
        _ ≤ _ := e2
    have hg1 : ContinuousOn (fun c => top Yb c φ t) (Q Θ W (n + k) d) := fun c hc => (top_diff
        (hlow c hc)).continuousAt.continuousWithinAt
    have hg2 : ∀ c ∈ Q Θ W (n + k) d, (f c)^[k] (top Yb c φ t) = N.H (ψ c) ((f d)^[k] (Rb d φ t))
        := fun c hc => by
      rw [top_iter hYb (hlow c hc) k, eR, top_iter hYb (hlow d T.dV) k]
      exact (T.X.mot.top c (T.sub hc) _ _ hkt).symm
    have hg : T.Lft ((f d)^[k] (Rb d φ t)) fun c => top Yb c φ t :=
      ⟨fun c hc => (top_diff (hlow c hc)).differentiableWithinAt, hg2, (T.avoid hy₀.2 (j := 0)
          (Nat.zero_le _) hg1 (fun c hc => by rw [Nat.sub_zero]; exact hg2 c hc) T.dV (by
        change top Yb d φ t ∈ P Θ (n + k) d d; rw [← eR]; exact hy₀.1)).1⟩
    have hE := T.uniq hy₀.2 (hL _ hy₀).1 hg T.dV ((hL _ hy₀).2.trans eR)
    have hE' : ∀ u ∈ ball (0 : ℂ) 1, L.H u (Rb d φ t) = top Yb (φ' u) φ t := fun u hu => by
      have := hE (hm u hu); simp only [h3 u hu] at this; exact this
    have hz : ∀ u ∈ ball (0 : ℂ) 1, φ' u - L.H u (Rb d φ t) = 0 → φ' u = rayG Phi φ t :=
        fun u hu h => by
      rw [hE' u hu] at h; exact own_ray (hlow _ (hm u hu)) (sub_eq_zero.1 h).symm
    refine ⟨fun u hu u' hu' h h' => hφ.inj hu hu' ((hz u hu h).trans (hz u' hu' h').symm),
        fun u hu h => ?_⟩
    have a1 := (hφ.diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    have a2 := (top_diff (φ := φ) (hlow _ (hm u hu))).hasDerivAt.comp u a1
    have a3 : HasDerivAt (fun u => φ' u - L.H u (Rb d φ t)) (deriv φ' u - deriv (fun c => top Yb c
        φ t) (φ' u) * deriv φ' u) u :=
      (a1.sub a2).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hu] with v hv
        rw [hE' v hv]
        rfl)
    change deriv (fun u => φ' u - L.H u (Rb d φ t)) u ≠ 0
    rw [a3.deriv, hz u hu h]
    have a4 := own_ray_deriv (φ := φ) ht
    have a5 : deriv φ' u ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hφ.diff hφ.inj hu
    intro h9
    exact a4 (mul_right_cancel₀ a5 (by linear_combination -h9))

/-- **at most one zero, and only a simple one**, for all lifts -/
theorem one {x : ℂ} (hx : x ∈ Rg Θ d n r k) {g : ℂ → ℂ} (h : T.Lft x g) :
    (∀ c ∈ Q Θ W (n + k) d, ∀ c' ∈ Q Θ W (n + k) d, g c = c → g c' = c' → c = c') ∧
      ∀ c ∈ Q Θ W (n + k) d, g c = c → deriv g c ≠ 1 :=
  by
  obtain ⟨φ', ψ', L, hφ, h1, h2, h3, h4, hL⟩ := T.exists_L
  have hm : ∀ w ∈ ball (0 : ℂ) 1, φ' w ∈ Q Θ W (n + k) d := fun w hw =>
    hφ.image ▸ mem_image_of_mem φ' hw
  have e0 : (f d)^[k] (g d) = x := by rw [h.2.1 d T.dV]; exact T.X.id_at x
  have hy : g d ∈ At Θ d n r k :=
    ⟨h.2.2 d T.dV, by change (f d)^[k] (g d) ∈ Rg Θ d n r k; rw [e0]; exact hx⟩
  have hE := T.uniq hx (e0 ▸ (hL _ hy).1) h T.dV (hL _ hy).2
  have hE' : ∀ u ∈ ball (0 : ℂ) 1, L.H u (g d) = g (φ' u) := fun u hu => by
    have := hE (hm u hu); simp only [h3 u hu] at this; exact this
  obtain ⟨o1, o2⟩ := T.one_L hφ h1 h2 h3 hL hy
  have hz : ∀ c ∈ Q Θ W (n + k) d, g c = c → φ' (ψ' c) - L.H (ψ' c) (g d) = 0 :=
    fun c hc e => by rw [hE' _ (h2 hc), h4 c hc, e, sub_self]
  refine ⟨fun c hc c' hc' e e' => ?_, fun c hc e h5 => ?_⟩
  · rw [← h4 c hc, ← h4 c' hc', o1 _ (h2 hc) _ (h2 hc') (hz c hc e) (hz c' hc' e')]
  · refine o2 _ (h2 hc) (hz c hc e) ?_
    have a1 := (hφ.diff.differentiableAt (isOpen_ball.mem_nhds (h2 hc))).hasDerivAt
    have a0 : HasDerivAt g 1 (φ' (ψ' c)) := by rw [h4 c hc, ← h5]; exact (h.1.differentiableAt
        ((T.B.Q_open _).mem_nhds hc)).hasDerivAt
    have a3 :
      HasDerivAt (fun u => φ' u - L.H u (g d)) (deriv φ' (ψ' c) - 1 * deriv φ' (ψ' c))
        (ψ' c) :=
      (a1.sub (a0.comp _ a1)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds (h2 hc)] with v hv; rw [hE' v hv]; rfl)
    rw [a3.deriv]; ring

/-- a parameter with `f_c^k(c) = H_c(x)` is the zero of a lift -/
lemma lift_at {x : ℂ} (hx : x ∈ Rg Θ d n r k) {c₁ : ℂ} (h1 : c₁ ∈ Q Θ W (n + k) d)
    (h0 : (f c₁)^[k] c₁ = N.H (ψ c₁) x) : ∃ g, T.Lft x g ∧ g c₁ = c₁ :=
  T.exists_lift hx h1 h0
    (mem_connectedComponentIn fun h => T.B.Q_not T.hd T.hm h1 le_rfl (G_sub_E h))

/-- **the count** -/
theorem count {x : ℂ} (hx : x ∈ Rg Θ d n r k) :
    {c | c ∈ Q Θ W (n + k) d ∧ (f c)^[k] c = N.H (ψ c) x}.encard ≤
      {y ∈ P Θ (n + k) d d | (f d)^[k] y = x}.encard :=
  by
  have key :
    ∀ c,
      ∃ g : ℂ → ℂ,
        c ∈ {c | c ∈ Q Θ W (n + k) d ∧ (f c)^[k] c = N.H (ψ c) x} → T.Lft x g ∧ g c = c :=
    fun c =>
    by
    by_cases hc : c ∈ {c | c ∈ Q Θ W (n + k) d ∧ (f c)^[k] c = N.H (ψ c) x}
    · obtain ⟨g, hg⟩ := T.lift_at hx hc.1 hc.2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose g hg using key
  refine
    encard_le_encard_of_injOn (f := fun c => g c d)
      (fun c hc => ⟨(hg c hc).1.2.2 d T.dV, ?_⟩) fun c hc c' hc' e => ?_
  · rw [(hg c hc).1.2.1 d T.dV]; exact T.X.id_at x
  · have h1 := T.uniq hx (hg c hc).1 (hg c' hc').1 T.dV e
    exact
      (T.one hx (hg c hc).1).1 c hc.1 c' hc'.1 (hg c hc).2 ((h1 hc'.1).trans (hg c' hc').2)

/-- **simple zeros** -/
theorem simple {x : ℂ} (hx : x ∈ Rg Θ d n r k) {c₁ : ℂ} (h1 : c₁ ∈ Q Θ W (n + k) d)
    (h0 : (f c₁)^[k] c₁ = N.H (ψ c₁) x) :
    deriv (fun c => (f c)^[k] c - N.H (ψ c) x) c₁ ≠ 0 :=
  by
  obtain ⟨g, hg, e⟩ := T.lift_at hx h1 h0
  have hO := (T.B.Q_open (d := d) (n + k)).mem_nhds h1
  obtain ⟨l, hl0, hl⟩ :=
    iter_deriv_ne (c := c₁) (z := c₁) (k := k) fun i hi h =>
      by
      have h2 := T.lft_ne hx hg (j := i + 1) (by omega) (by omega) h1
      rw [e, Function.iterate_succ_apply', h] at h2
      exact h2 (by simp [f])
  have hL := (iter_an k (c₁, c₁)).differentiableAt.hasFDerivAt
  set L := fderiv ℂ (fun p : ℂ × ℂ => (f p.1)^[k] p.2) (c₁, c₁)
  have hg' := (hg.1.differentiableAt hO).hasDerivAt
  have d1 : HasDerivAt (fun c => (f c)^[k] c) (L (1, 1)) c₁ :=
    by
    have : HasFDerivAt (fun p : ℂ × ℂ => (f p.1)^[k] p.2) L ((fun c : ℂ => (c, c)) c₁) := hL
    exact
      HasFDerivAt.comp_hasDerivAt (f := fun c : ℂ => (c, c)) c₁ this
        ((hasDerivAt_id c₁).prodMk (hasDerivAt_id c₁))
  have d2 : HasDerivAt (fun c => (f c)^[k] (g c)) (L (1, deriv g c₁)) c₁ :=
    by
    have : HasFDerivAt (fun p : ℂ × ℂ => (f p.1)^[k] p.2) L ((fun c => (c, g c)) c₁) := by
      simp only [e]; exact hL
    exact this.comp_hasDerivAt c₁ ((hasDerivAt_id c₁).prodMk hg')
  have d3 : HasDerivAt (fun z => (f c₁)^[k] z) (L (0, 1)) c₁ :=
    by
    have : HasFDerivAt (fun p : ℂ × ℂ => (f p.1)^[k] p.2) L ((fun z => (c₁, z)) c₁) := hL
    exact this.comp_hasDerivAt c₁ ((hasDerivAt_const c₁ c₁).prodMk (hasDerivAt_id c₁))
  have e3 : L (0, 1) = l := d3.unique hl
  have e4 : L (1, 1) - L (1, deriv g c₁) = (1 - deriv g c₁) * l := by
    rw [← e3, ← smul_eq_mul, ← L.map_smul, ← L.map_sub]; congr 1; ext <;> simp
  have d4 :
    HasDerivAt (fun c => (f c)^[k] c - N.H (ψ c) x) (L (1, 1) - L (1, deriv g c₁)) c₁ :=
    (d1.sub d2).congr_of_eventuallyEq
      (by filter_upwards [hO] with c hc; simp only [Pi.sub_apply, hg.2.1 c hc])
  rw [d4.deriv, e4]
  exact mul_ne_zero (sub_ne_zero.2 ((T.one hx hg).2 c₁ h1 e).symm) hl0

end Stg
end MLC.Yoc
