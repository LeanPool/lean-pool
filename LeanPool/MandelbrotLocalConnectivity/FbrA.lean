/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.McLG
public import LeanPool.MandelbrotLocalConnectivity.OneCycle
public import LeanPool.MandelbrotLocalConnectivity.LitA
public import LeanPool.MandelbrotLocalConnectivity.RectFactC

/-!
# Infinitely renormalizable parameters: all cycles repel, and the critical orbit is not preperiodic

`repelling_off`: a periodic point of `f_c` outside a compact set `B` that contains the critical
orbit `f^i(0)`, `i ≥ 1`, and does not separate the plane is repelling. (Inverse branches of the
iterates, precomposed with the universal covering of `ℂ \ B`, form a normal family.)

`ren_repels`, `ren_orbit`: if `f_c` is simply renormalizable of period `p`, every cycle of period
`< p` repels, and `f^i(0)` is not periodic with a period `n < p`, for `i ≤ p`.
So the parts of [McM94, Theorem 8.1 (1), (4)] that `Fib.itin_mem_Mrep` uses hold (`mcM81`).
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Fbr
open MLC.Lit MLC.LitRen MLC.McL MLC.HC
open MLC.Vertex (m)
open MLC.Thurston (z)

/-! ## 1. Expansion outside the critical orbit -/

/-- inverse branches along a holomorphic map of a disk that avoids the critical orbit -/
lemma branch (c : ℂ) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1))
    (hav : ∀ i, 1 ≤ i → ∀ t ∈ ball (0 : ℂ) 1, k t ≠ (f c)^[i] 0) (j : ℕ) :
    ∀ w : ℂ,
      (f c)^[j] w = k 0 →
        ∃ G : ℂ → ℂ,
          DifferentiableOn ℂ G (ball 0 1) ∧
            (∀ t ∈ ball (0 : ℂ) 1, (f c)^[j] (G t) = k t) ∧ G 0 = w :=
  by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  induction j with
  | zero => exact fun w hw => ⟨k, hk, fun t _ => rfl, hw.symm⟩
  | succ j ih =>
    intro w hw
    rw [iterate_succ_apply] at hw
    obtain ⟨G, hG, hGr, hGw⟩ := ih (f c w) hw
    have h0 : ∀ t ∈ ball (0 : ℂ) 1, G t - c ≠ 0 := fun t ht h =>
      by
      refine hav (j + 1) (by omega) t ht ?_
      have e : f c 0 = G t := by change (0 : ℂ) ^ 2 + c = _; linear_combination -h
      rw [iterate_succ_apply, e, hGr t ht]
    obtain ⟨l, hl, hl2⟩ :=
      Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) 1) ⟨0, h00⟩ (hG.sub_const c) h0
    have hs2 : ∀ t ∈ ball (0 : ℂ) 1, exp (l t / 2) ^ 2 = G t - c := fun t ht => by
      rw [← exp_natCast_mul, ← hl2 t ht]; congr 1; push_cast; ring
    have hstep :
      ∀ t ∈ ball (0 : ℂ) 1, ∀ y, y ^ 2 = exp (l t / 2) ^ 2 → (f c)^[j + 1] y = k t :=
      fun t ht y hy => by
      rw [iterate_succ_apply]; change (f c)^[j] (y ^ 2 + c) = _
      rw [hy, hs2 t ht, sub_add_cancel, hGr t ht]
    have hsw : exp (l 0 / 2) ^ 2 = w ^ 2 := by rw [hs2 0 h00, hGw]; change w ^ 2 + c - c = _; ring
    have hs : DifferentiableOn ℂ (fun t => exp (l t / 2)) (ball 0 1) :=
      (hl.div_const 2).cexp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsw with h | h
    · exact ⟨_, hs, fun t ht => hstep t ht _ rfl, h⟩
    · exact
        ⟨_, hs.neg, fun t ht => hstep t ht _ (neg_sq _), by
          simp only [Pi.neg_apply, h, neg_neg]⟩

/-- **A periodic point outside a nonseparating compact set that contains the critical orbit is
repelling** (a variant of Fatou's theorem; the proof is in notes-review/Fibers-proof.md, 2.1). -/
theorem repelling_off {c x : ℂ} {p : ℕ} {B : Set ℂ} (hB : IsCompact B) (hBn : B.Nontrivial)
  (hBc : IsPreconnected Bᶜ) (h0 : ∀ i, 1 ≤ i → (f c)^[i] 0 ∈ B) (hp : 0 < p) (hx : (f c)^[p] x = x)
  (hxB : x ∉ B) :
    1 < ‖deriv (f c)^[p] x‖ := by
  by_contra! hle
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hcont : ∀ r, Continuous (f c)^[r] := fun r => (Pseudo.f_iter_diff c r).continuous
  -- the universal covering
  obtain ⟨P, hP0, hP'⟩ := RectF.uniformization Bᶜ hB.isClosed.isOpen_compl (by rwa [compl_compl])
    x hxB
  have hP : Cusp.Univ Bᶜ P := ⟨hP'.diff, hP'.maps, hP'.der, hP'.lift⟩
  -- a point with an unbounded orbit
  obtain ⟨R₀, hR₀⟩ := hB.isBounded.exists_norm_le
  obtain ⟨q, hqn, hqB⟩ : ∃ q : ℂ, 2 + ‖c‖ < ‖q‖ ∧ q ∉ B := by
    refine ⟨((max (2 + ‖c‖) R₀ + 1 : ℝ) : ℂ), ?_, fun h => ?_⟩
    all_goals have h1 : (0 : ℝ) ≤ max (2 + ‖c‖) R₀ + 1 :=
            by have := le_max_left (2 + ‖c‖) R₀; have := norm_nonneg c; linarith
    · rw [norm_real, Real.norm_of_nonneg h1]; linarith [le_max_left (2 + ‖c‖) R₀]
    · have := hR₀ _ h; rw [norm_real, Real.norm_of_nonneg h1] at this; linarith [le_max_right (2 +
      ‖c‖) R₀]
  obtain ⟨s, hs, hsq⟩ := hP.surj hB.isClosed.isOpen_compl hBc q hqB
  -- the inverse branches
  have hbr : ∀ j : ℕ, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1,
    (f c)^[p * j] (G t) = P t) ∧ G 0 = x := fun j =>
    branch c hP.diff (fun i hi t ht e => hP.maps ht (by rw [e]; exact h0 i hi)) (p * j)
      x (by rw [iterate_mul, iterate_fixed hx, hP0])
  choose G g1 g2 g3 using hbr
  have hback : ∀ (N : ℕ) (y : ℂ) (R : ℝ), 2 + ‖c‖ ≤ R → ‖(f c)^[N] y‖ ≤ R → ‖y‖ ≤ R :=
    fun N y R hR hy => by
    by_contra! hc
    exact absurd (hy.trans_lt hc) (not_lt.2 (Vertex.escape (hR.trans hc.le) N))
  have horb : ∀ j N : ℕ, N ≤ p * j → ∀ t ∈ ball (0 : ℂ) 1, ‖(f c)^[N] (G j t)‖ ≤ max (2 + ‖c‖)
    ‖P t‖ := fun j N hN t ht => by
    refine hback (p * j - N) _ _ (le_max_left _ _) ?_
    rw [← iterate_add_apply, Nat.sub_add_cancel hN, g2 j t ht]; exact le_max_right _ _
  set 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨g, hg, hgT⟩ := Ident.montel (𝒰 := 𝒰) isOpen_ball (F := G) fun t ht => by
    obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds ht)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall t r).image_of_continuousOn (hP.diff.continuousOn.mono
      hrU)).isBounded.exists_norm_le
    refine ⟨r, hr, max (2 + ‖c‖) C, Eventually.of_forall fun j => ⟨(g1 j).mono
      (ball_subset_closedBall.trans hrU), fun w hw => ?_⟩⟩
    have hw' := ball_subset_closedBall hw
    exact (horb j 0 (Nat.zero_le _) w (hrU hw')).trans (max_le_max_left _ (hC _ (mem_image_of_mem P
      hw')))
  -- the orbits of the points of the image of `g` are bounded
  have hgorb : ∀ t ∈ ball (0 : ℂ) 1, ∀ N, ‖(f c)^[N] (g t)‖ ≤ max (2 + ‖c‖) ‖P t‖ :=
    fun t ht N => by
    refine le_of_tendsto (((hcont N).tendsto _).comp (hgT.tendsto_at ht)).norm (hU ?_)
    filter_upwards [eventually_ge_atTop N] with j hj
    exact horb j N (hj.trans (Nat.le_mul_of_pos_left _ hp)) t ht
  -- `g` is open
  have hb0 := isOpen_ball.mem_nhds h00
  have hdG : ∀ j, ‖deriv P 0‖ ≤ ‖deriv (G j) 0‖ := fun j => by
    have d1 := ((g1 j).differentiableAt hb0).hasDerivAt
    have hF : HasDerivAt (f c)^[p] (deriv (f c)^[p] x) x := (Pseudo.f_iter_diff c p x).hasDerivAt
    have d2 : HasDerivAt (f c)^[p * j] (deriv (f c)^[p] x ^ j) (G j 0) := by
      rw [g3, iterate_mul]; exact HasDerivAt.iterate x hF hx j
    have d3 : HasDerivAt (fun t => (f c)^[p * j] (G j t)) (deriv (f c)^[p] x ^ j * deriv (G j) 0)
      0 := HasDerivAt.comp (h₂ := (f c)^[p * j]) (h := G j) 0 d2 d1
    have e := d3.unique ((hP.diff.differentiableAt hb0).hasDerivAt.congr_of_eventuallyEq (by
      filter_upwards [hb0] with t ht using g2 j t ht))
    rw [← e, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)
  have hdg : 0 < ‖deriv g 0‖ := (norm_pos_iff.2 (hP.deriv_ne 0 h00)).trans_le
    (ge_of_tendsto ((hgT.deriv (Eventually.of_forall g1) isOpen_ball).tendsto_at h00).norm
      (Eventually.of_forall hdG))
  have hopen : IsOpen (g '' ball 0 1) := by
    rcases (hg.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball (0 : ℂ)
      1).isPreconnected with ⟨a, ha⟩ | h1
    · exfalso
      have : g =ᶠ[𝓝 0] fun _ => a := Filter.eventually_of_mem hb0 ha
      rw [this.deriv_eq] at hdg
      simp at hdg
    · exact h1 _ subset_rfl isOpen_ball
  obtain ⟨j, ⟨y, hy, hye⟩⟩ := ((hgT.tendsto_at hs).eventually (hopen.mem_nhds ⟨s, hs, rfl⟩)).exists
  have h2 : ‖q‖ ≤ 2 + ‖c‖ := AMap.isBounded_of_iter (n := 1) one_pos (R := max (2 + ‖c‖) ‖P y‖)
    fun N => by
    rw [iterate_one, ← hsq, ← g2 j s hs, ← iterate_add_apply, ← hye]
    exact hgorb y hy _
  linarith

/-! ## 2. The small filled Julia sets of a simple renormalization -/

section
variable {c : ℂ} {p : ℕ} {U V : Set ℂ}

/-- the union of the small filled Julia sets -/
def Un (c : ℂ) (p : ℕ) (U : Set ℂ) : Set ℂ := ⋃ i ∈ Finset.Icc 1 p, (f c)^[i] '' Kf (f c)^[p] U

lemma image_add (hp : 0 < p) (h : TopQL c p U V) (i : ℕ) :
    (f c)^[i + p] '' Kf (f c)^[p] U = (f c)^[i] '' Kf (f c)^[p] U :=
  by
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨_, Kf_maps hu, by rw [← iterate_add_apply]⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := K_surj ParaJ.riemann hp h hu
    exact ⟨v, hv, by rw [iterate_add_apply]⟩

lemma image_mod (hp : 0 < p) (h : TopQL c p U V) (i : ℕ) :
    (f c)^[i % p] '' Kf (f c)^[p] U = (f c)^[i] '' Kf (f c)^[p] U :=
  by
  have key : ∀ k r : ℕ, (f c)^[r + p * k] '' Kf (f c)^[p] U = (f c)^[r] '' Kf (f c)^[p] U :=
    fun k => by
    induction k with
    | zero => intro r; rfl
    | succ k ih => intro r; rw [Nat.mul_succ, ← add_assoc, image_add hp h, ih]
  conv_rhs => rw [← Nat.mod_add_div i p]
  exact (key _ _).symm

lemma image_sub (hp : 0 < p) (h : TopQL c p U V) (i : ℕ) :
    (f c)^[i] '' Kf (f c)^[p] U ⊆ Un c p U :=
  by
  intro y hy
  rcases Nat.eq_zero_or_pos (i % p) with h0 | h0
  · refine mem_iUnion₂.2 ⟨p, Finset.mem_Icc.2 ⟨hp, le_rfl⟩, ?_⟩
    rw [← image_mod hp h, Nat.mod_self, ← h0, image_mod hp h]; exact hy
  · refine mem_iUnion₂.2 ⟨i % p, Finset.mem_Icc.2 ⟨h0, (Nat.mod_lt _ hp).le⟩, ?_⟩
    rw [image_mod hp h]; exact hy

/-- the sets meet only at the points `f^i(β)` -/
def Touch (c : ℂ) (p : ℕ) (K : Set ℂ) (β : ℂ) : Prop :=
  ∀ i k,
    i < k → k < p → ∀ z ∈ (f c)^[i] '' K ∩ (f c)^[k] '' K, z = (f c)^[i] β ∧ z = (f c)^[k] β

lemma Touch.eq {β y : ℂ} (hT : Touch c p (Kf (f c)^[p] U) β) (hp : 0 < p)
    (h : TopQL c p U V) {i k : ℕ} (hik : i % p ≠ k % p)
    (h1 : y ∈ (f c)^[i] '' Kf (f c)^[p] U) (h2 : y ∈ (f c)^[k] '' Kf (f c)^[p] U) :
    y = (f c)^[i % p] β := by
  rw [← image_mod hp h] at h1 h2
  rcases lt_or_gt_of_ne hik with h3 | h3
  · exact (hT _ _ h3 (Nat.mod_lt _ hp) y ⟨h1, h2⟩).1
  · exact (hT _ _ h3 (Nat.mod_lt _ hp) y ⟨h2, h1⟩).2

/--
a finite union of nonseparating compact sets, each of which meets all the others in at most one
common point, does not separate the plane
-/
lemma union_nonsep {S : ℕ → Set ℂ} (hS : ∀ i, 1 ≤ i → IsCompact (S i))
    (hc : ∀ i, 1 ≤ i → IsPreconnected (S i)ᶜ) {n : ℕ} (b : ℕ → ℂ)
    (hb : ∀ i k, 1 ≤ i → i < k → k ≤ n → ∀ y ∈ S i ∩ S k, y = b k) :
    ∀ r ≤ n,
      IsCompact (⋃ i ∈ Finset.Icc 1 r, S i) ∧ IsPreconnected (⋃ i ∈ Finset.Icc 1 r, S i)ᶜ :=
  by
  intro r
  induction r with
  | zero => intro _; simp [isPreconnected_univ]
  | succ r ih =>
    intro hr
    obtain ⟨a1, a2⟩ := ih (by omega)
    have e : (⋃ i ∈ Finset.Icc 1 (r + 1), S i) = (⋃ i ∈ Finset.Icc 1 r, S i) ∪ S (r + 1) :=
      by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ r + 1),
        Finset.set_biUnion_insert, union_comm]
    have b1 := hS (r + 1) (by omega)
    rw [e]
    refine ⟨a1.union b1, isPreconnected_of_forall_pair fun x hx y hy => ?_⟩
    rw [compl_union] at hx hy
    have h1 :=
      TauCeti.janiszewski (a := x) (b := y) a1.isClosed b1.isClosed a1.isBounded
        b1.isBounded
        (Set.Subsingleton.isPreconnected fun u hu v hv =>
          by
          obtain ⟨i, hi, hu1⟩ := mem_iUnion₂.1 hu.1
          obtain ⟨j, hj, hv1⟩ := mem_iUnion₂.1 hv.1
          rw [Finset.mem_Icc] at hi hj
          rw [hb i (r + 1) hi.1 (by omega) hr u ⟨hu1, hu.2⟩,
            hb j (r + 1) hj.1 (by omega) hr v ⟨hv1, hv.2⟩])
        (a2.subset_connectedComponentIn hx.1 subset_rfl hy.1)
        ((hc (r + 1) (by omega)).subset_connectedComponentIn hx.2 subset_rfl hy.2)
    exact
      ⟨_, connectedComponentIn_subset _ _,
        mem_connectedComponentIn (by rw [compl_union]; exact hx), h1,
        isPreconnected_connectedComponentIn⟩

lemma un_nonsep (hp : 0 < p) (h : TopQL c p U V) (hK : IsConnected (Kf (f c)^[p] U)) {β : ℂ}
    (hT : Touch c p (Kf (f c)^[p] U) β) :
    IsCompact (Un c p U) ∧ IsPreconnected (Un c p U)ᶜ :=
  by
  have h0 := zero_mem_Kf ParaJ.riemann hp h hK
  have hg := Pseudo.f_iter_diff c p
  have ho := isOpenMap_iter c p
  have hKc : IsCompact (Kf (f c)^[p] U) := (ql_of_top ParaJ.riemann hp h).isCompact_Kf
  have key : ∀ i, 1 ≤ i → IsPreconnected ((f c)^[i] '' Kf (f c)^[p] U)ᶜ := fun i hi =>
    by
    obtain ⟨i', h1, h2, h3⟩ :
      ∃ i', 1 ≤ i' ∧ i' ≤ p ∧ (f c)^[i'] '' Kf (f c)^[p] U = (f c)^[i] '' Kf (f c)^[p] U :=
      by
      rcases Nat.eq_zero_or_pos (i % p) with h0 | h0
      · exact ⟨p, hp, le_rfl, by rw [← image_mod hp h, Nat.mod_self, ← h0, image_mod hp h]⟩
      · exact ⟨i % p, h0, (Nat.mod_lt _ hp).le, image_mod hp h i⟩
    obtain ⟨U₁, V₁, e₁, q1, k1, -, -⟩ := img_ql hp h h0 h1 h2
    rw [← h3, ← k1]
    exact Sides.full_iff (QE.compact q1 hg.continuous) (QE.full q1 hg.continuous ho)
  refine
    union_nonsep (S := fun i => (f c)^[i] '' Kf (f c)^[p] U)
      (fun i _ => hKc.image (Pseudo.f_iter_diff c i).continuous) key
      (fun k => (f c)^[k % p] β) (fun i k hi hik hk y hy => ?_) p le_rfl
  refine hT.eq hp h (fun e => ?_) hy.2 hy.1
  rcases hk.eq_or_lt with rfl | hk'
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hik] at e; omega
  · rw [Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt (hik.trans hk')] at e; omega

end

/-! ## 3. The two assertions -/

variable {c : ℂ} {p : ℕ}

/-- the multiplier of a periodic point for another period -/
lemma one_lt_of {x : ℂ} {n k : ℕ} (hn : (f c)^[n] x = x) (hk : (f c)^[k] x = x)
    (_hn0 : 0 < n) (hk0 : 0 < k) (h : 1 < ‖deriv (f c)^[n] x‖) : 1 < ‖deriv (f c)^[k] x‖ :=
  by
  have h1 := (HasDerivAt.iterate x (Pseudo.f_iter_diff c n x).hasDerivAt hn k).deriv
  have h2 := (HasDerivAt.iterate x (Pseudo.f_iter_diff c k x).hasDerivAt hk n).deriv
  rw [← iterate_mul] at h1 h2
  rw [mul_comm k n, h1] at h2
  have h3 := congrArg norm h2
  rw [norm_pow, norm_pow] at h3
  by_contra! hle
  have h4 := one_lt_pow₀ h hk0.ne'
  rw [h3] at h4
  exact absurd (pow_le_one₀ (norm_nonneg _) hle) (not_le.2 h4)

/--
**If `f_c` is simply renormalizable of period `p`, its cycles of period `< p` repel** [McM94,
Theorem 8.1 (1)]
-/
theorem ren_repels (h : Renorm c p) {n : ℕ} (hn : 0 < n) (hnp : n < p) {x : ℂ}
    (hx : (f c)^[n] x = x) : 1 < ‖deriv (f c)^[n] x‖ :=
  by
  obtain
    ⟨h1, U, V, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5⟩ :=
    h
  have q : TopQL c p U V := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  have hK : IsConnected (Kf (f c)^[p] U) := b1
  have hT : Touch c p (Kf (f c)^[p] U) β := b5
  have hp : 0 < p := by omega
  have h0 := zero_mem_Kf ParaJ.riemann hp q hK
  obtain ⟨u1, u2⟩ := un_nonsep hp q hK hT
  have hor : ∀ i, (f c)^[i] 0 ∈ Un c p U := fun i =>
    image_sub hp q i
      ⟨0, h0, rfl⟩
        -- `K` has more than one point, and so have its images
  have hKn : (Kf (f c)^[p] U).Nontrivial :=
    by
    obtain ⟨y, hy, hyβ⟩ := b4.nonempty
    exact ⟨y, hy, β, b2, hyβ⟩
  have himn : ∀ i ≤ p, ((f c)^[i] '' Kf (f c)^[p] U).Nontrivial := fun i hi =>
    by
    by_contra hcon
    rw [Set.not_nontrivial_iff] at hcon
    have h2 : (f c)^[p] '' Kf (f c)^[p] U = Kf (f c)^[p] U := by
      have := image_add hp q 0; simpa using this
    have h3 : ((f c)^[p] '' Kf (f c)^[p] U).Subsingleton :=
      by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hi
      have h4 :
        (f c)^[p] '' Kf (f c)^[p] U = (f c)^[j] '' ((f c)^[i] '' Kf (f c)^[p] U) := by
        rw [image_image];
        exact image_congr fun y _ => by rw [← iterate_add_apply, ← hj]
      rw [h4]; exact hcon.image _
    rw [h2] at h3
    exact Set.not_nontrivial_iff.2 h3 hKn
  by_cases hxU : x ∈ Un c p U
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxU
    have h2 : x ∈ (f c)^[n + i] '' Kf (f c)^[p] U :=
      by
      obtain ⟨u, hu, rfl⟩ := hxi
      exact ⟨u, hu, by rw [iterate_add_apply, hx]⟩
    have hmod : i % p ≠ (n + i) % p := fun e =>
      by
      have h3 : (0 + i) ≡ (n + i) [MOD p] := by rw [zero_add]; exact e
      have h4 := Nat.ModEq.add_right_cancel' i h3
      have h5 := (Nat.modEq_zero_iff_dvd.1 h4.symm)
      exact absurd (Nat.le_of_dvd hn h5) (not_le.2 hnp)
    rw [← image_mod hp q] at hxi h2
    obtain ⟨h3, h4⟩ :=
      almost c p U V hp q hK (i % p) ((n + i) % p) (Nat.mod_lt _ hp).le
        (Nat.mod_lt _ hp).le
        (fun e => by
          -- equal images would consist of one point
          obtain ⟨y, hy, y', hy', hne⟩ := himn (i % p) (Nat.mod_lt _ hp).le
          have e1 :=
            hT.eq hp q (i := i) (k := n + i) hmod (by rw [← image_mod hp q]; exact hy)
              (by rw [← image_mod hp q, ← e]; exact hy)
          have e2 :=
            hT.eq hp q (i := i) (k := n + i) hmod
              (by rw [← image_mod hp q]; exact hy')
              (by rw [← image_mod hp q, ← e]; exact hy')
          exact hne (e1.trans e2.symm))
        x ⟨hxi, h2⟩
    exact one_lt_of h3 hx hp hn h4
  · exact
      repelling_off u1 ((himn p le_rfl).mono (image_sub hp q p)) u2 (fun i _ => hor i)
        hn hx hxU

/-- **If `f_c` is simply renormalizable of period `p`, no point `f^i(0)`, `i ≤ p`, is periodic
with a period `n < p`** -/
theorem ren_orbit (h : Renorm c p) {n i : ℕ} (hn : 0 < n) (hnp : n < p) (hip : i ≤ p) : (f c)^[n]
  ((f c)^[i] 0) ≠ (f c)^[i] 0 := by
  intro hx
  have hrep := fun x => ren_repels h hn hnp (x := x)
  obtain ⟨h1, U, V, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5⟩ := h
  have q : TopQL c p U V := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  have hK : IsConnected (Kf (f c)^[p] U) := b1
  have hT : Touch c p (Kf (f c)^[p] U) β := b5
  have hp : 0 < p := by omega
  have h0 := zero_mem_Kf ParaJ.riemann hp q hK
  -- `f^p(0)` is in the cycle, so it is `β`
  have hv : (f c)^[n] ((f c)^[p] 0) = (f c)^[p] 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hip
    rw [iterate_add_apply (f c) j i, ← iterate_add_apply, add_comm n j, iterate_add_apply, hx]
  have hβ : (f c)^[p] 0 = β := by
    have h2 := hT.eq hp q (i := 0) (k := n) (y := (f c)^[p] 0)
      (by rw [Nat.zero_mod, Nat.mod_eq_of_lt hnp]; omega) ⟨_, Kf_maps h0, rfl⟩ ⟨_, Kf_maps h0, hv⟩
    rwa [Nat.zero_mod] at h2
  have hβ0 : β = 0 := Primitive.ql_crit (ql_of_top ParaJ.riemann hp q) β (b2 0) (by rw [hβ]; exact
    b3)
  -- so `0` is periodic with the period `n`, and superattracting
  rw [hβ, hβ0] at hv
  have h2 := hrep _ hv
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h3 : HasDerivAt (f c) 0 0 := by
    have h4 : HasDerivAt (fun x : ℂ => x ^ 2 + c) (((2 : ℕ) : ℂ) * 0 ^ (2 - 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℂ)).add_const c
    rw [show ((2 : ℕ) : ℂ) * 0 ^ (2 - 1) = 0 by simp] at h4
    exact h4
  rw [iterate_succ, ((Pseudo.f_iter_diff c j (f c 0)).hasDerivAt.comp (0 : ℂ) h3).deriv, mul_zero,
    norm_zero] at h2
  linarith

/--
**[McM94, Theorem 8.1]**, the parts that are used: at an infinitely renormalizable parameter all
cycles repel, and no point of the critical orbit is periodic
-/
theorem mcM81 (h : (renPeriods c).Infinite) :
    Fib.AllRep c ∧ ∀ i n, 0 < n → (f c)^[n] (z c i) ≠ z c i :=
  by
  refine ⟨fun n hn w hw => ?_, fun i n hn => ?_⟩
  · obtain ⟨p, hp, hnp⟩ := h.exists_gt n
    exact ren_repels hp hn hnp hw
  · obtain ⟨p, hp, hnp⟩ := h.exists_gt (max n i)
    exact ren_orbit hp hn ((le_max_left _ _).trans_lt hnp) ((le_max_right _ _).trans hnp.le)

end MLC.Fbr
