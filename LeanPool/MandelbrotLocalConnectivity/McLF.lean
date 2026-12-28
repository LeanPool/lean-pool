/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.McLE
public import LeanPool.MandelbrotLocalConnectivity.ParaJE

/-! # Two filled Julia sets of the same map have a connected intersection

`g` is entire, `K₁`, `K₂` are filled Julia sets of two quadratic-like restrictions `g : Uᵢ → Vᵢ`
(with critical points `eᵢ ∈ Kᵢ`).
* `Sh`, `QE.shadow`: from every point `y` near `K₁`, a connected set outside of `K₁`, with
  diameter at most a constant times the distance of `y` to `K₁`, leads to a preimage of a given
  point `q ∈ V₁ \ K₁`.
* `inter_conn`: `K₁ ∩ K₂` is connected ([McM94], Theorem 7.1 uses this for two small filled Julia
  sets). -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.McL
open MLC.HC MLC.Lit MLC.LitRen

variable {g : ℂ → ℂ} {U V : Set ℂ} {e : ℂ}

/--
the shadow property at `a`, with constant `C`: every `y` with `g^k(y) = a` is joined to a point of
`g^(-k)(q)` outside of `K`, by a connected set of size `≤ C dist(y, K)`
-/
def Sh (g : ℂ → ℂ) (U : Set ℂ) (q : ℂ) (C : ℝ) (a : ℂ) : Prop :=
  ∀ (k : ℕ) (y : ℂ),
    (∀ j < k, g^[j] y ∈ U) →
      g^[k] y = a →
        ∃ T : Set ℂ,
          IsPreconnected T ∧
            y ∈ T ∧
              T ⊆ (Kf g U)ᶜ ∧
                (∀ x ∈ T, dist x y ≤ C * infDist y (Kf g U)) ∧ ∃ q' ∈ T, g^[k] q' = q

/--
Koebe: a univalent map of the disk that omits `K` moves the points of the half disk by at most `8
dist(H(0), K)`
-/
lemma koebe_omit {K : Set ℂ} (hK : K.Nonempty) {H : ℂ → ℂ}
    (hd : DifferentiableOn ℂ H (ball 0 1)) (hi : InjOn H (ball 0 1))
    (ho : ∀ t ∈ ball (0 : ℂ) 1, H t ∉ K) {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    dist (H t) (H 0) ≤ 8 * infDist (H 0) K :=
  by
  have h1 : ‖deriv H 0‖ / 4 ≤ infDist (H 0) K :=
    by
    refine (le_infDist hK).2 fun p hp => ?_
    by_contra! h2
    obtain ⟨s, hs, rfl⟩ :=
      Chart.Koebe.quarter_unit koebe hd hi
        (show p ∈ ball (H 0) (‖deriv H 0‖ / 4) by rwa [mem_ball, dist_comm])
    exact ho s hs hp
  have h2 := Koebe.growth hd hi (z := t) (by linarith)
  have h3 : 0 ≤ ‖deriv H 0‖ := norm_nonneg _
  have h4 : 1 / 4 ≤ (1 - ‖t‖) ^ 2 := by nlinarith [norm_nonneg t]
  rw [dist_eq_norm]
  refine h2.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg t, mul_nonneg h3 (norm_nonneg t),
    infDist_nonneg (x := H 0) (s := K)]

section
variable (h : QE g U V e)
include h

/-- one disk of the chain -/
lemma QE.sh_step (he : e ∈ Kf g U) {q : ℂ} {C : ℝ} (hC : 0 ≤ C) {b b' : ℂ} {r : ℝ}
    (hr : 0 < r) (hb : ball b r ⊆ V \ Kf g U) (hbb : dist b' b ≤ r / 2)
    (hs : Sh g U q C b') : Sh g U q (8 + 9 * C) b :=
  by
  intro k y hy hyb
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ∀ t ∈ ball (0 : ℂ) 1, b + r * t ∈ ball b r := fun t ht =>
    by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 ht)
  obtain ⟨H, h1, h2, h3, h4⟩ :=
    QE.lift_iter h he (k := fun t => b + r * t) (by fun_prop) (fun t ht => (hb (hm t ht)).1)
      (fun t ht => (hb (hm t ht)).2) k y hy (by simpa using hyb)
  have hi : InjOn H (ball 0 1) := fun s hs' t ht hst =>
    by
    have := (h3 s hs').2.2.symm.trans ((congrArg g^[k] hst).trans (h3 t ht).2.2)
    exact mul_left_cancel₀ hrC (add_left_cancel this)
  have hne : (Kf g U).Nonempty := ⟨e, he⟩
  have hkb := fun t ht => koebe_omit hne h1 hi (fun t ht => (h3 t ht).1) (t := t) ht
  rw [h4] at hkb
  set d := infDist y (Kf g U)
  have hd : 0 ≤ d := infDist_nonneg
  set t₁ : ℂ := (b' - b) / r with ht₁
  have ht₁n : ‖t₁‖ ≤ 1 / 2 := by
    rw [ht₁, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr, ←
      dist_eq_norm];
    linarith
  have hb1 : ∀ t : ℂ, ‖t‖ ≤ 1 / 2 → t ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff]; linarith
  have h5 : g^[k] (H t₁) = b' := by rw [(h3 _ (hb1 _ ht₁n)).2.2, ht₁]; field_simp; ring
  have hU : ∀ t ∈ ball (0 : ℂ) 1, ∀ j < k, g^[j] (H t) ∈ U := fun t ht => (h3 t ht).2.1
  obtain ⟨T, a1, a2, a3, a4, q', a5, a6⟩ := hs k (H t₁) (hU t₁ (hb1 _ ht₁n)) h5
  have hd1 : infDist (H t₁) (Kf g U) ≤ 9 * d :=
    by
    have := infDist_le_infDist_add_dist (s := Kf g U) (x := H t₁) (y := y)
    linarith [hkb t₁ ht₁n]
  refine
    ⟨H '' closedBall 0 (1 / 2) ∪ T, ?_, .inl ⟨0, by simp, h4⟩, union_subset ?_ a3, ?_, q',
      .inr a5, a6⟩
  · exact
      ((convex_closedBall (0 : ℂ) (1 / 2)).isPreconnected.image H
            (h1.continuousOn.mono fun t ht => hb1 t (mem_closedBall_zero_iff.1 ht))).union
        (H t₁) ⟨t₁, mem_closedBall_zero_iff.2 ht₁n, rfl⟩ a2 a1
  · rintro _ ⟨t, ht, rfl⟩; exact (h3 t (hb1 t (mem_closedBall_zero_iff.1 ht))).1
  · rintro x (⟨t, ht, rfl⟩ | hx)
    · refine (hkb t (mem_closedBall_zero_iff.1 ht)).trans ?_
      nlinarith [mul_nonneg hC hd]
    · have b1 := a4 x hx
      have b2 := dist_triangle x (H t₁) y
      have b3 := mul_le_mul_of_nonneg_left hd1 hC
      nlinarith [hkb t₁ ht₁n]

lemma QE.diff_conn (hg : Continuous g) (ho : IsOpenMap g) (he : e ∈ Kf g U)
    (hn : (Kf g U).Nontrivial) : IsPreconnected (V \ Kf g U) :=
  by
  have hc := QE.compact h hg
  obtain ⟨φ, Θ, X⟩ :=
    MLC.extRiemann ParaJ.riemann _ hc ⟨⟨e, he⟩, QE.conn h hg ho he⟩
      (Sides.full_iff hc (QE.full h hg ho)) hn
  exact
    CoverFacts.conn_sdiff X hc.isClosed (QE.opV h)
      (QE.scV h).isPathConnected.isConnected.isPreconnected (Kf_subset.trans (QE.sub h))

omit h in
lemma Sh.mono {q a : ℂ} {C C' : ℝ} (hs : Sh g U q C a) (hC : C ≤ C') : Sh g U q C' a :=
  fun k y hy hya => by
  obtain ⟨T, a1, a2, a3, a4, a5⟩ := hs k y hy hya
  exact
    ⟨T, a1, a2, a3, fun x hx =>
      (a4 x hx).trans (mul_le_mul_of_nonneg_right hC infDist_nonneg), a5⟩

/-- **The shadow lemma**: one constant for all points of a compact subset of `V \ K`. -/
theorem QE.shadow (hg : Continuous g) (ho : IsOpenMap g) (he : e ∈ Kf g U) (hn : (Kf g
    U).Nontrivial) {q : ℂ} (hq : q ∈ V \ Kf g U) {A : Set ℂ} (hA : IsCompact A) (hAV : A ⊆ V \ Kf
    g U) :
    ∃ C, 0 ≤ C ∧ ∀ a ∈ A, Sh g U q C a := by
  set P := V \ Kf g U with hP
  have hPo : IsOpen P := (QE.opV h).sdiff (QE.compact h hg).isClosed
  -- the good points are open and closed in `V \ K`
  set G : Set ℂ := {a | ∃ C, 0 ≤ C ∧ ∃ r > 0, ∀ b ∈ ball a r, Sh g U q C b} with hG
  have spread : ∀ a ∈ P, ∃ r > 0, ∀ b' ∈ ball a r, ∀ C, 0 ≤ C → Sh g U q C b' → ∀ b ∈ ball a r,
      Sh g U q (8 + 9 * C) b := fun a ha => by
    obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hPo a ha
    refine ⟨r / 8, by positivity, fun b' hb' C hC hs b hb => QE.sh_step h he hC (r := r / 2)
        (by positivity) (fun x hx => h1 ?_) ?_ hs⟩
    · rw [mem_ball] at *; have := dist_triangle x b a; linarith
    · rw [mem_ball] at *; have := dist_triangle_right b' b a; linarith
  have hGo : IsOpen G := Metric.isOpen_iff.2 fun a ⟨C, hC, r, hr, h1⟩ => ⟨r / 2, by positivity,
      fun b hb => ⟨C, hC, r / 2, by positivity, fun x hx => h1 x (by
    rw [mem_ball] at *; have := dist_triangle x b a; linarith)⟩⟩
  have hqs : Sh g U q 0 q := fun k y _ hyq => ⟨{y}, isPreconnected_singleton, rfl,
      singleton_subset_iff.2 fun hyK => hq.2 (hyq ▸ by
    have : ∀ k, g^[k] y ∈ Kf g U := fun k => by
      induction k with
      | zero => exact hyK
      | succ k ih => rw [Function.iterate_succ_apply']; exact Kf_maps ih
    exact this k), by rintro x rfl; simp, y, rfl, hyq⟩
  have hPG : P ⊆ G := by
    refine (QE.diff_conn h hg ho he hn).subset_of_closure_inter_subset hGo ⟨q, hq, ?_⟩ ?_
    · obtain ⟨r, hr, h1⟩ := spread q hq
      exact ⟨_, by norm_num, r, hr, h1 q (mem_ball_self hr) 0 le_rfl hqs⟩
    · rintro a ⟨ha, haP⟩
      obtain ⟨r, hr, h1⟩ := spread a haP
      obtain ⟨b, ⟨C, hC, s, hs, h2⟩, hb⟩ := Metric.mem_closure_iff.1 ha r hr
      exact ⟨8 + 9 * C, by positivity, r, hr, h1 b (by rwa [mem_ball, dist_comm])
          C hC (h2 b (mem_ball_self hs))⟩
  refine hA.induction_on (p := fun S => ∃ C, 0 ≤ C ∧ ∀ a ∈ S, Sh g U q C a) ⟨0, le_rfl, by simp⟩
      (fun S S' hS ⟨C, hC, h1⟩ => ⟨C, hC, fun a ha => h1 a (hS ha)⟩) ?_ fun a ha => ?_
  · rintro S S' ⟨C, hC, h1⟩ ⟨C', hC', h2⟩
    exact ⟨max C C', le_max_of_le_left hC, fun a ha => ha.elim (fun ha => (h1 a ha).mono
        (le_max_left _ _)) fun ha => (h2 a ha).mono (le_max_right _ _)⟩
  · obtain ⟨C, hC, r, hr, h1⟩ := hPG (hAV ha)
    exact ⟨ball a r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr), C, hC, h1⟩

end

section
variable {U₁ V₁ U₂ V₂ : Set ℂ} {e₁ e₂ : ℂ}

/-- the image of a hole of `K₁ ∪ K₂` does not meet `K₁` -/
lemma hole_image (h₁ : QE g U₁ V₁ e₁) (h₂ : QE g U₂ V₂ e₂) (hg : Differentiable ℂ g)
    (ho : IsOpenMap g) {x : ℂ}
    (hx : x ∈ TauCeti.filledHull (Kf g U₁ ∪ Kf g U₂) \ (Kf g U₁ ∪ Kf g U₂)) : g x ∉ Kf g U₁ := by
  intro hgx
  have c₁ := QE.compact h₁ hg.continuous
  have c₂ := QE.compact h₂ hg.continuous
  set B := Kf g U₁ ∪ Kf g U₂ with hB
  have cB : IsCompact B := c₁.union c₂
  have hmB : MapsTo g B B := fun z hz => hz.imp Kf_maps Kf_maps
  have hinv := hull_inv hg.continuous ho cB hmB
  set W := connectedComponentIn Bᶜ x with hW
  have hWo : IsOpen W := cB.isClosed.isOpen_compl.connectedComponentIn
  have hxW : x ∈ W := mem_connectedComponentIn hx.2
  have hWB : W ⊆ Bᶜ := connectedComponentIn_subset _ _
  have hWH : W ⊆ TauCeti.filledHull B := isPreconnected_connectedComponentIn.subset_filledHull
      (disjoint_left.2 fun z hz => hWB hz) ⟨x, hxW, hx.1⟩
  have hfr : frontier W ⊆ B := MLC.frontier_comp_subset cB.isClosed x
  -- a boundary point in `K₁`
  obtain ⟨z, hz, hz₁⟩ : ∃ z ∈ frontier W, z ∈ Kf g U₁ := by
    by_contra! h1
    have h2 : frontier W ⊆ Kf g U₂ := fun z hz => (hfr hz).resolve_left (h1 z hz)
    exact hx.2 (.inr (QE.full h₂ hg.continuous ho (TauCeti.subset_filledHull_of_frontier_subset
        (TauCeti.mem_filledHull_iff.1 hx.1) h2 hxW)))
  obtain ⟨w, hwU, hwW⟩ := mem_closure_iff_nhds.1 hz.1 _ ((QE.opU h₁).mem_nhds (hz₁ 0))
  have hgw : g w ∉ Kf g U₁ := fun h1 => hWB hwW (.inl fun n => by
    rcases n with _ | n
    · exact hwU
    · rw [Function.iterate_succ_apply]; exact h1 n)
  obtain ⟨y, hyW, hy⟩ := (isPreconnected_connectedComponentIn.image g
      hg.continuous.continuousOn).inter_frontier_nonempty (S := g '' W) (V := Kf g U₁) ⟨g x, ⟨x,
      hxW, rfl⟩, hgx⟩ ⟨g w, ⟨w, hwW, rfl⟩, hgw⟩
  refine hy.2 (QE.int_of_bdd h₁ hg (TauCeti.isBounded_filledHull.2 cB.isBounded) ((ho W
      hWo).mem_nhds hyW) (fun k => ?_) (c₁.isClosed.frontier_subset hy))
  have h3 : MapsTo g^[k] (TauCeti.filledHull B) (TauCeti.filledHull B) := hinv.iterate k
  rintro _ ⟨v, hv, rfl⟩
  exact h3 (hinv (hWH hv))

/-- `K₁ ∪ K₂` is full -/
theorem union_full (h₁ : QE g U₁ V₁ e₁) (h₂ : QE g U₂ V₂ e₂) (hg : Differentiable ℂ g)
    (ho : IsOpenMap g) (k₁ : e₁ ∈ Kf g U₁) (k₂ : e₂ ∈ Kf g U₂) (hn : (Kf g U₁).Nontrivial)
    (hne : (Kf g U₁ ∩ Kf g U₂).Nonempty) (hs : ¬Kf g U₂ ⊆ Kf g U₁) :
    TauCeti.filledHull (Kf g U₁ ∪ Kf g U₂) ⊆ Kf g U₁ ∪ Kf g U₂ :=
  by
  have c₁ := QE.compact h₁ hg.continuous
  have c₂ := QE.compact h₂ hg.continuous
  set B := Kf g U₁ ∪ Kf g U₂ with hB
  have cB : IsCompact B := c₁.union c₂
  have hinv := hull_inv hg.continuous ho cB fun z hz => hz.imp Kf_maps Kf_maps
  by_contra hcon
  obtain ⟨x, hx, hxB⟩ := not_subset.1 hcon
  set S := TauCeti.filledHull B \ B with hS
  have hSS : MapsTo g S S := fun z hz =>
    ⟨hinv hz.1, fun h1 =>
      h1.elim (hole_image h₁ h₂ hg ho hz)
        (hole_image h₂ h₁ hg ho (by rw [union_comm]; exact hz))⟩
      -- a point `q ∈ V₁` of `K₂ \ K₁`
  obtain ⟨q, hq₂, hqV, hq₁⟩ : (Kf g U₂ ∩ (V₁ ∩ (Kf g U₁)ᶜ)).Nonempty :=
    by
    obtain ⟨a, ha, ha'⟩ := not_subset.1 hs
    obtain ⟨b, hb, hb'⟩ := hne
    exact
      QE.conn h₂ hg.continuous ho k₂ V₁ _ (QE.opV h₁) c₁.isClosed.isOpen_compl
        (fun z _ => (em (z ∈ Kf g U₁)).imp (fun h => QE.sub h₁ (h 0)) id)
        ⟨b, hb', QE.sub h₁ (hb 0)⟩
        ⟨a, ha, ha'⟩
          -- the fundamental annulus
  set A := closure U₁ \ (U₁ ∩ g ⁻¹' U₁) with hA
  have hAc : IsCompact A :=
    h₁.2.1.diff ((QE.opU h₁).inter ((QE.opU h₁).preimage hg.continuous))
  obtain ⟨C, hC, hsh⟩ :=
    QE.shadow h₁ hg.continuous ho k₁ hn ⟨hqV, hq₁⟩ hAc fun a ha =>
      ⟨h₁.2.2 ha.1, fun h1 => ha.2 ⟨h1 0, h1 1⟩⟩
        -- a boundary point of the hole in `K₁ \ K₂`
  set W := connectedComponentIn Bᶜ x with hW
  have hxW : x ∈ W := mem_connectedComponentIn hxB
  have hWB : W ⊆ Bᶜ := connectedComponentIn_subset _ _
  have hWH : W ⊆ TauCeti.filledHull B :=
    isPreconnected_connectedComponentIn.subset_filledHull
      (disjoint_left.2 fun z hz => hWB hz) ⟨x, hxW, hx⟩
  obtain ⟨z, hz, hz₂⟩ : ∃ z ∈ frontier W, z ∉ Kf g U₂ :=
    by
    by_contra! h1
    exact
      hxB
        (.inr
          (QE.full h₂ hg.continuous ho
            (TauCeti.subset_filledHull_of_frontier_subset (TauCeti.mem_filledHull_iff.1 hx)
              h1 hxW)))
  have hz₁ : z ∈ Kf g U₁ := (MLC.frontier_comp_subset cB.isClosed x hz).resolve_right hz₂
  obtain ⟨ε, hε, hεs⟩ :=
    Metric.isOpen_iff.1 ((QE.opU h₁).inter c₂.isClosed.isOpen_compl) z ⟨hz₁ 0, hz₂⟩
  obtain ⟨w, hwW, hwz⟩ := Metric.mem_closure_iff.1 hz.1 (ε / (1 + C)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hwz
  have hwz0 : 0 ≤ dist z w := dist_nonneg
  have hwε : dist z w < ε := by nlinarith
  have hwU : w ∈ U₁ := (hεs (by rwa [mem_ball, dist_comm])).1
  have hw₁ : w ∉ Kf g U₁ := fun h1 =>
    hWB hwW
      (.inl h1)
        -- the last time in `U₁`
  obtain ⟨j, hj1, hj2⟩ : ∃ j, (∀ i ≤ j, g^[i] w ∈ U₁) ∧ g^[j + 1] w ∉ U₁ :=
    by
    have h1 : ∃ n, g^[n] w ∉ U₁ := by by_contra! h2; exact hw₁ h2
    classical
    have h3 : Nat.find h1 ≠ 0 := fun h4 => by
      have := Nat.find_spec h1; rw [h4] at this
      exact this hwU
    refine ⟨Nat.find h1 - 1, fun i hi => ?_, ?_⟩
    · by_contra h4; exact Nat.find_min h1 (by omega) h4
    · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h3)]; exact Nat.find_spec h1
  obtain ⟨T, t1, t2, t3, t4, q', t5, t6⟩ :=
    hsh (g^[j] w)
      ⟨subset_closure (hj1 j le_rfl), fun h1 =>
        hj2 (by rw [Function.iterate_succ_apply']; exact h1.2)⟩
      j w (fun i hi => hj1 i hi.le) rfl
  have h5 : infDist w (Kf g U₁) ≤ dist z w := by rw [dist_comm]; exact infDist_le_dist_of_mem hz₁
  have hT₂ : ∀ v ∈ T, v ∉ Kf g U₂ := fun v hv =>
    (hεs
        (by
          have h6 := t4 v hv
          have h7 := dist_triangle v w z
          rw [dist_comm w z] at h7
          have h8 := mul_le_mul_of_nonneg_left h5 hC
          rw [mem_ball]; nlinarith)).2
  have hTB : Disjoint T B := disjoint_left.2 fun v hv hvB => hvB.elim (t3 hv) (hT₂ v hv)
  have hTS : q' ∈ S :=
    ⟨t1.subset_filledHull hTB ⟨w, t2, hWH hwW⟩ t5, fun h1 => disjoint_left.1 hTB t5 h1⟩
  have h9 := (hSS.iterate j) hTS
  rw [t6] at h9
  exact h9.2 (.inr hq₂)

/--
**The intersection of two filled Julia sets of one map is connected**, for quadratic-like
restrictions with critical points in the filled Julia sets.
-/
theorem inter_conn (h₁ : QE g U₁ V₁ e₁) (h₂ : QE g U₂ V₂ e₂) (hg : Differentiable ℂ g)
    (ho : IsOpenMap g) (k₁ : e₁ ∈ Kf g U₁) (k₂ : e₂ ∈ Kf g U₂) :
    IsPreconnected (Kf g U₁ ∩ Kf g U₂) :=
  by
  have c₁ := QE.compact h₁ hg.continuous
  have c₂ := QE.compact h₂ hg.continuous
  rcases (Kf g U₁ ∩ Kf g U₂).eq_empty_or_nonempty with h0 | hne
  · rw [h0]; exact isPreconnected_empty
  by_cases hs : Kf g U₂ ⊆ Kf g U₁
  · rw [inter_eq_right.2 hs]; exact QE.conn h₂ hg.continuous ho k₂
  rcases (Kf g U₁).subsingleton_or_nontrivial with hn | hn
  · exact (hn.anti inter_subset_left).isPreconnected
  exact
    RayL.janiszewski _ _ c₁ c₂ (QE.conn h₁ hg.continuous ho k₁)
      (QE.conn h₂ hg.continuous ho k₂)
      (Sides.full_iff (c₁.union c₂) (union_full h₁ h₂ hg ho k₁ k₂ hn hne hs))

end

end MLC.McL
