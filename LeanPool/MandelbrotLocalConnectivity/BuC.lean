/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuB

/-! # Which strip does an arc end in? II: the cycle of lines of one bush

Data: `Wd` (MLC/PtF.lean), one bush `X = ⋃ Q j` in the disk with the next bushes `Y j ⊆ Q j`, and
the petals `Q j` (`Ptl`): full continua with the common point `0`, permuted by the map.

* `CL j`: the strips at `Y j` in which the arcs from `0` to `Y j` near `Q j` end. All have the
  same middle line (`cl_line`), there is one (`exists_cl`), and every such arc ends in it
  (`cl_arc`);
* `cyc_foll`: **the return map `G` takes `CL (j + 1)` to `CL j`**, in the sense of `Foll`. So the
  middle lines form a cycle of length `q`;
* `lines_near`: **they pass within `C(b, K)` of the base point `0`** (Lemma L of
  `notes-review/PartB-widths.md`, for the arcs `δ`). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt

noncomputable section
namespace MLC.Bus

/--
**the petals of a bush**: the little sets `Q j`, with the common point `0`; `Y j ⊆ Q j` is the
next bush in it
-/
structure Ptl {q : ℕ} (X : Set ℂ) (Y : ZMod q → Set ℂ) (v : ℂ) (k : ZMod q) (ι : ℂ → ℂ)
    (Q : ZMod q → Set ℂ) : Prop where
  cont : ∀ j, Cont (Q j)
  zero : ∀ j, (0 : ℂ) ∈ Q j
  sub : ∀ j, Q j ⊆ X
  hole : ∀ j, Y j ⊆ Q j
  meet : ∀ i j, i ≠ j → Q i ∩ Q j ⊆ {0}
  step : ∀ j, gg v '' Yt ι (Q j) = Q (j + 1)
  /-- the petal with the critical point is a full preimage -/
  crit : ∀ x, ‖x‖ < 1 → gg v x ∈ Q (k + 1) → ι x ∈ Q k

lemma disk_log {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D (ball 0 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, D z ≠ 0) :
    ∃ l : ℂ → ℂ, ContinuousOn l (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, exp (l z) = D z :=
  by
  obtain ⟨l, -, h1, h2⟩ := Koebe.exists_log hD h0
  have hD0 := h0 0 (mem_ball_self one_pos)
  exact
    ⟨fun z => l z + log (D 0),
      (show ContinuousOn l (ball 0 1) from fun z hz =>
            (h1 z hz).continuousAt.continuousWithinAt).add
        continuousOn_const,
      fun z hz => by rw [exp_add, h2 z hz, exp_log hD0, div_mul_cancel₀ _ hD0]⟩

lemma exp_half (x : ℂ) : (exp (x / 2)) ^ 2 = exp x :=
  by rw [← exp_natCast_mul]; congr 1; push_cast; ring

lemma sq_near {x : ℂ} (hx : x ≠ 0) : ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn (fun x : ℂ => x ^ 2) V :=
  by
  have hn := norm_pos_iff.2 hx
  refine
    ⟨ball x ‖x‖, isOpen_ball, mem_ball_self hn, fun a ha b hb e =>
      (sq_eq_sq_iff_eq_or_eq_neg.1 e).resolve_right fun h => ?_⟩
  rw [mem_ball, dist_eq_norm] at ha hb
  have h1 := norm_sub_le (a - x) (-(b - x))
  rw [show a - x - -(b - x) = -(2 * x) by rw [h]; ring, norm_neg, norm_neg, norm_mul] at h1
  norm_num at h1; linarith

/-- `ι x - ι x₀ = (x - x₀) exp (l x)` -/
lemma diff_log {ι : ℂ → ℂ} (hι : DifferentiableOn ℂ ι (ball 0 1)) {x₀ : ℂ} (hx : ‖x₀‖ < 1)
    (h1 : ∀ x, ‖x‖ < 1 → ι x = ι x₀ → x = x₀) (h2 : deriv ι x₀ ≠ 0) :
    ∃ l : ℂ → ℂ,
      ContinuousOn l (ball 0 1) ∧ ∀ x, ‖x‖ < 1 → (x - x₀) * exp (l x) = ι x - ι x₀ :=
  by
  have hD : DifferentiableOn ℂ (dslope ι x₀) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball1.2 hx))).2 hι
  obtain ⟨l, l1, l2⟩ :=
    disk_log hD fun z hz => by
      rcases eq_or_ne z x₀ with rfl | hne
      · rwa [dslope_same]
      · rw [dslope_of_ne _ hne, slope_def_field]
        exact
          div_ne_zero (sub_ne_zero.2 fun h => hne (h1 z (mem_ball1.1 hz) h))
            (sub_ne_zero.2 hne)
  exact
    ⟨l, l1, fun x hx' => by
      have := sub_smul_dslope ι x₀ x; rw [smul_eq_mul] at this
      rw [l2 x (mem_ball1.2 hx'), this]⟩

section
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ}
  {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q}
  {ι e : ℂ → ℂ}

/-- the disk without the other holes -/
def Uo (Y : ZMod q → Set ℂ) (j : ZMod q) : Set ℂ := ball 0 1 \ ⋃ i ∈ {i | i ≠ j}, Y i

/-- the strips at `Y j` that are reached from `0` near `Q j` -/
def CL (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (p : ℂ → ℂ) (j : ZMod q)
    (l : ℂ → ℂ) : Prop :=
  ∃ W, Nd W ∧ Q j ⊆ W ∧ W ⊆ Uo Y j ∧ Can p (P j) (h j) (Y j) W 0 l

omit [NeZero q] in
lemma CL.lf {j : ZMod q} {l : ℂ → ℂ} (hl : CL Y Q h P p j l) : l ∈ Lfs p (P j) (h j) := by
  obtain ⟨W, -, -, -, h⟩ := hl; exact h.1

variable (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e) (T : Ptl X Y v k ι Q)

omit [NeZero q] in
lemma uo_sub {W : Set ℂ} {j : ZMod q} (hW : W ⊆ Uo Y j) : W \ Y j ⊆ ball 0 1 \ ⋃ i, Y i :=
  fun x hx =>
  ⟨(hW hx.1).1, fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    by_cases hij : i = j
    · exact hx.2 (hij ▸ hi)
    · exact (hW hx.1).2 (mem_biUnion (show i ∈ {i | i ≠ j} from hij) hi)⟩

include H

lemma uo_open (j : ZMod q) : IsOpen (Uo Y j) :=
  isOpen_ball.sdiff ((toFinite _).isClosed_biUnion fun i _ => (H.bd.ycont i).cpt.isClosed)

lemma acP (j : ZMod q) : AC (Y j) (ball 0 1 \ ⋃ i, Y i) (P j) (h j) :=
  FunnelFacts.AC_of (H.bd.inner j) H.bd.holes.isOpen
    ⟨⟨_, (H.bd.af_in hER j).maps (Funnel.mid_mem (H.bd.af_in hER j).h_pos)⟩,
      H.bd.holes.preconn hER⟩

omit H [NeZero q] in
lemma dis (j : ZMod q) : Disjoint (Y j) (ball 0 1 \ ⋃ i, Y i) :=
  disjoint_left.2 fun _ hx h => h.2 (mem_iUnion.2 ⟨j, hx⟩)

lemma zero_mem (j : ZMod q) : (0 : ℂ) ∉ Y j := fun h => H.zero_Y (mem_iUnion.2 ⟨j, h⟩)

include T

lemma q_uo (j : ZMod q) : Q j ⊆ Uo Y j := fun x hx => ⟨H.sub (T.sub j hx), fun h => by
  obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 h
  obtain rfl : x = 0 := T.meet i j hi ⟨T.hole i hx', hx⟩
  exact zero_mem H i hx'⟩

lemma exists_cv' {j : ZMod q} {W : Set ℂ} (hW : Nd W) (h1 : Q j ⊆ W) (h2 : W ⊆ Uo Y j) :
    ∃ m M Λ z₀, Cv p (Y j) W 0 m M Λ z₀ :=
  exists_cv H.bd.univ H.bd.holes.isOpen hW (H.bd.ycont j) ((T.hole j).trans h1) (uo_sub h2)
    (by simp) (by rw [H.base]; exact ⟨h1 (T.zero j), zero_mem H j⟩)

/-- **there is a strip** -/
theorem exists_cl (j : ZMod q) : ∃ l, CL Y Q h P p j l :=
  by
  obtain ⟨W, w1, w2, w3⟩ := exists_nd (T.cont j) (uo_open H j) (q_uo H T j)
  obtain ⟨m, M, Λ, z₀, C⟩ := exists_cv' H T w1 w2 w3
  obtain ⟨l, hl⟩ :=
    exists_can H.bd.univ w1 (H.bd.ycont j) ((T.hole j).trans w2) (acP H j) (dis j) C
      (H.bd.af_in hER j)
  exact ⟨l, W, w1, w2, w3, hl⟩

/-- **it is unique** -/
theorem cl_shift {j : ZMod q} {l l' : ℂ → ℂ} (hl : CL Y Q h P p j l)
    (hl' : CL Y Q h P p j l') : ∃ n : ℤ, ∀ z ∈ S (h j), l' z = l (z + n) :=
  by
  obtain ⟨W, w1, w2, w3, w4⟩ := hl
  obtain ⟨W', w1', w2', w3', w4'⟩ := hl'
  exact
    can_two H.bd.univ H.bd.holes.isOpen (T.cont j) (by simp)
      (by rw [H.base]; exact ⟨T.zero j, zero_mem H j⟩) (H.bd.ycont j) (T.hole j)
      (H.bd.af_in hER j) (acP H j) (dis j) (H.bd.hole_nhd hER j) w1 w1' w2 w2' (uo_sub w3)
      (uo_sub w3') w4 w4'

theorem cl_line {j : ZMod q} {l l' : ℂ → ℂ} (hl : CL Y Q h P p j l)
    (hl' : CL Y Q h P p j l') : line l' (h j) = line l (h j) :=
  by
  have key :
    ∀ {l l' : ℂ → ℂ}, CL Y Q h P p j l → CL Y Q h P p j l' → line l' (h j) ⊆ line l (h j) :=
    fun {l l'} hl hl' => by
    obtain ⟨n, hn⟩ := cl_shift H T hl hl'
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z + n, by simpa using hz, (hn z (mid_mem' (H.bd.inner j).pos hz)).symm⟩
  exact (key hl hl').antisymm (key hl' hl)

/--
**the arcs end there**: `γ` = the lift from `0` of any arc from `0` to `Y j` in a simply connected
domain `W ⊇ Q j` that meets no other hole; `l` = any strip of `CL j`
-/
theorem cl_arc {j : ZMod q} {l : ℂ → ℂ} (hl : CL Y Q h P p j l) {W : Set ℂ} (hW : Nd W)
    (h1 : Q j ⊆ W) (h2 : W ⊆ Uo Y j) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ico 0 1))
    (h0 : γ 0 = 0) (h3 : ∀ t ∈ Ico (0 : ℝ) 1, ‖γ t‖ < 1 ∧ p (γ t) ∈ W)
    (h4 : ∀ O, IsOpen O → Y j ⊆ O → ∃ t₀ < 1, ∀ t ∈ Ico t₀ 1, p (γ t) ∈ O) :
    ∀ ε > 0, ∃ t₀ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico t₀ 1, γ t ∈ l '' (S (h j) ∩ {z | z.im < ε}) :=
  fun ε hε => by
  obtain ⟨m, M, Λ, z₀, C⟩ := exists_cv' H T hW h1 h2
  obtain ⟨l', hl'⟩ :=
    exists_can H.bd.univ hW (H.bd.ycont j) ((T.hole j).trans h1) (acP H j) (dis j) C
      (H.bd.af_in hER j)
  obtain ⟨n, hn⟩ := cl_shift H T hl ⟨W, hW, h1, h2, hl'⟩
  obtain ⟨t₀, a1, a2⟩ :=
    arc_end H.bd.univ hW (H.bd.ycont j) ((T.hole j).trans h1) (acP H j) (dis j)
      (H.bd.hole_nhd hER j) C hl' hγ h0
      (fun t ht => ⟨(h3 t ht).1, (h3 t ht).2, H.p_ne (h3 t ht).1 j⟩) h4 ε hε
  refine ⟨t₀, a1, fun t ht => ?_⟩
  obtain ⟨z, ⟨z1, z2⟩, e⟩ := a2 t ht
  exact ⟨z + n, ⟨add_int_S z1 n, by simpa using z2⟩, by rw [← e, hn z z1]⟩

/-! ## The strips follow each other -/

omit T in
lemma deriv_ι {x₀ : ℂ} (hx : ‖x₀‖ < 1) (h : ι x₀ ∈ X) : deriv ι x₀ ≠ 0 :=
  Koebe.deriv_ne_zero_of_injOn H.N_open (H.ι_holo.mono H.N_sub) H.ι_inj (.inl (H.pre_sub hx h))

omit T in
lemma ι_log {x₀ : ℂ} (hx : ‖x₀‖ < 1) (h : ι x₀ ∈ X) :
    ∃ l : ℂ → ℂ,
      ContinuousOn l (ball 0 1) ∧ ∀ x, ‖x‖ < 1 → (x - x₀) * exp (l x) = ι x - ι x₀ :=
  diff_log H.ι_holo hx (fun x hx' e => H.inj_X hx' hx (by rwa [e]) e) (deriv_ι H hx h)

omit T in
/-- a factor of `w - v` -/
lemma den_log :
    ∃ l : ℂ → ℂ,
      ContinuousOn l (ball 0 1) ∧ ∀ w, ‖w‖ < 1 → (w - v) * exp (l w) = mob (-v) w :=
  by
  have hv := H.v_lt
  have hv' : ‖-v‖ < 1 := by rwa [norm_neg]
  have mi : InjOn (mob (-v)) (ball 0 1) := fun x hx y hy e => by
    have := congrArg (mob v) e;
    rwa [mob_neg_mob hv (mem_ball1.1 hx), mob_neg_mob hv (mem_ball1.1 hy)] at this
  have m0 : mob (-v) v = 0 := by simp [mob]
  obtain ⟨l, l1, l2⟩ :=
    diff_log (differentiableOn_mob hv') hv
      (fun x hx e => mi (mem_ball1.2 hx) (mem_ball1.2 hv) e)
      (Koebe.deriv_ne_zero_of_injOn isOpen_ball (differentiableOn_mob hv') mi
        (mem_ball1.2 hv))
  exact ⟨l, l1, fun w hw => by rw [l2 w hw, m0, sub_zero]⟩

omit T in
lemma pr_sq {pr : ℂ → ℂ} (h1 : Self pr) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) {u : ℂ}
    (hu : ‖u‖ < 1) : (pr u) ^ 2 = mob (-v) (p u) := by
  rw [← h3 u hu, gg, mob_mob_neg H.v_lt (Wd.sq_lt (h1.lt hu))]

/-- the critical petal -/
lemma foll_k {G pr : ℂ → ℂ} (g1 : Self G) (g0 : G 0 = 0) (h1 : Self pr)
    (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) {l₂ : ℂ → ℂ}
    (hl : CL Y Q h P p k l₂) :
    ∃ l₁, CL Y Q h P p (k + 1) l₁ ∧ Foll G l₁ l₂ (h (k + 1)) (h k) 2 :=
  by
  obtain ⟨W₂, w1, w2, w3, w4⟩ := hl
  have hv := H.v_lt
  have hv' : ‖-v‖ < 1 := by
    rwa [norm_neg]
      -- the points all of whose preimages go to `W₂`
  set Z : Set ℂ := {x | ‖x‖ < 1 ∧ ι x ∉ W₂}
  have hO : IsOpen (Uo Y (k + 1) ∩ {w | ∀ x, ‖x‖ < 1 → gg v x = w → ι x ∈ W₂}) :=
    by
    refine Metric.isOpen_iff.2 fun w hw => ?_
    by_contra! hno
    have hw1 := mem_ball1.1 hw.1.1
    choose u u1 u2 using fun n : ℕ => not_subset.1 (hno (1 / (n + 1)) (by positivity))
    have ut : Tendsto u atTop (𝓝 w) :=
      tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (u1 n)).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    have ev : ∀ᶠ n in atTop, ∃ x, ‖x‖ < 1 ∧ gg v x = u n ∧ ι x ∉ W₂ :=
      by
      filter_upwards [ut.eventually ((uo_open H (k + 1)).mem_nhds hw.1)] with n hn
      by_contra! h; exact u2 n ⟨hn, fun x hx e => h x hx e⟩
    have sq : ∀ {x w : ℂ}, ‖x‖ < 1 → gg v x = w → x ^ 2 = mob (-v) w := fun hx e => by
      rw [← e, gg, mob_mob_neg hv (Wd.sq_lt hx)]
    have mc : Tendsto (fun n => mob (-v) (u n)) atTop (𝓝 (mob (-v) w)) :=
      ((differentiableOn_mob hv').continuousOn.continuousAt
            (isOpen_ball.mem_nhds (mem_ball1.2 hw1))).tendsto.comp
        ut
    choose! x x1 x2 x3 using fun n (h : ∃ x, ‖x‖ < 1 ∧ gg v x = u n ∧ ι x ∉ W₂) => h
    obtain ⟨y, -, φ, φ1, φ2⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq' (x := x)
        (ev.mono fun n hn => by simpa using (x1 n hn).le).frequently
    have evφ := φ1.tendsto_atTop.eventually ev
    have y2 : y ^ 2 = mob (-v) w :=
      tendsto_nhds_unique (φ2.pow 2)
        ((mc.comp φ1.tendsto_atTop).congr'
          (evφ.mono fun n hn => (sq (x1 _ hn) (x2 _ hn)).symm))
    have y1 : ‖y‖ < 1 := by
      have := norm_mob_lt hv' hw1; rw [← y2, norm_pow] at this
      by_contra! h; exact absurd this (not_lt.2 (one_le_pow₀ h))
    have y3 : gg v y = w := by rw [gg, y2]; exact mob_neg_mob hv hw1
    have :=
      φ2.eventually
        ((H.ι_holo.continuousOn.isOpen_inter_preimage isOpen_ball w1.opn).mem_nhds
          ⟨mem_ball1.2 y1, hw.2 y y1 y3⟩)
    obtain ⟨n, n1, n2⟩ := (this.and evφ).exists
    exact x3 _ n2 n1.2
  obtain ⟨W₁, v1, v2, v3⟩ :=
    exists_nd (T.cont (k + 1)) hO fun w hw =>
      ⟨q_uo H T _ hw, fun x hx e => w2 (T.crit x hx (e ▸ hw))⟩
  have v3' := v3.trans inter_subset_left
  obtain ⟨m₁, M₁, Λ₁, z₁, C₁⟩ := exists_cv' H T v1 v2 v3'
  obtain ⟨m₂, M₂, Λ₂, z₂, C₂⟩ := exists_cv' H T w1 w2 w3
  obtain ⟨l₁, hl₁⟩ :=
    exists_can H.bd.univ v1 (H.bd.ycont (k + 1)) ((T.hole _).trans v2) (acP H _) (dis _) C₁
      (H.bd.af_in hER _)
  refine
    ⟨l₁, ⟨W₁, v1, v2, v3', hl₁⟩, ?_⟩
      -- the loop and its logarithms
  have M1 : ∀ z ∈ S m₁, ‖M₁ z‖ < 1 := fun z hz => mem_ball1.1 (v3' (C₁.ac.maps hz).1).1
  have cs : ∀ z ∈ S m₁, (pr (Λ₁ z)) ^ 2 = mob (-v) (M₁ z) := fun z hz => by
    rw [pr_sq H h1 (fun u hu => (h3 u hu).1) (C₁.lt z hz), C₁.eq z hz]
  have cl : ∀ z ∈ S m₁, ‖pr (Λ₁ z)‖ < 1 := fun z hz => h1.lt (C₁.lt z hz)
  obtain ⟨L, l1, l2, l3⟩ :=
    ac_log C₁.ac (H.bd.ycont (k + 1)) disjoint_sdiff_right
      (by rw [union_sdiff_cancel ((T.hole _).trans v2)]; exact v1.opn) H.crit
  obtain ⟨E, e1, e2⟩ := den_log H
  obtain ⟨D, d1, d2⟩ := ι_log H (x₀ := 0) (by simp) (H.holes k H.ι_crit)
  obtain ⟨N, n1, n2⟩ :=
    disk_log h1.1 fun u hu h0 =>
      (H.p_ne (mem_ball1.1 hu) (k + 1))
        (by rw [← (h3 u (mem_ball1.1 hu)).1, h0, Wd.gg_zero]; exact H.crit)
  have LΛ : ∀ z ∈ S m₁, Λ₁ z ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball1.2 (C₁.lt z hz)
  have ad : ∀ z ∈ S m₁, z + 1 ∈ S m₁ := fun z hz => by simpa using add_int_S hz 1
  have ad2 : ∀ z ∈ S m₁, z + (2 : ℕ) ∈ S m₁ := fun z hz => by simpa using add_int_S hz 2
  have Mp : ∀ z ∈ S m₁, M₁ (z + (2 : ℕ)) = M₁ z := fun z hz => by
    rw [show z + (2 : ℕ) = z + 1 + 1 by push_cast; ring, C₁.ac.period _ (ad z hz),
      C₁.ac.period z hz]
  have Lp : ∀ z ∈ S m₁, L (z + (2 : ℕ)) = L z - 4 * π * I := fun z hz => by
    rw [show z + (2 : ℕ) = z + 1 + 1 by push_cast; ring, l3 _ (ad z hz), l3 z hz]; ring
  have Np : ∀ z ∈ S m₁, N (Λ₁ (z + (2 : ℕ))) = N (Λ₁ z) - 2 * π * I := fun z hz =>
    by
    have :=
      log_incr (convex_S m₁).isPreconnected (L := fun z => 2 * N (Λ₁ z)) (L' := fun z =>
        L z + E (M₁ z)) (continuousOn_const.mul (n1.comp C₁.cont LΛ))
        (l1.add (e1.comp C₁.ac.diff.continuousOn fun z hz => mem_ball1.2 (M1 z hz)))
        (fun z hz => by
          rw [two_mul, exp_add, exp_add, n2 _ (LΛ z hz), l2 z hz, e2 _ (M1 z hz), ←
            cs z hz];
          ring)
        hz (ad2 z hz)
    simp only [Mp z hz, Lp z hz] at this
    linear_combination this / 2
  have cp : ∀ z ∈ S m₁, pr (Λ₁ (z + (2 : ℕ))) = pr (Λ₁ z) := fun z hz => by
    rw [← n2 _ (LΛ z hz), ← n2 _ (LΛ _ (ad2 z hz)), Np z hz, exp_sub, exp_two_pi_mul_I,
      div_one]
  refine
    follow (LB := fun z => N (Λ₁ z) + D (pr (Λ₁ z))) (y := ι 0) H.bd.univ (dis _) (dis _)
      (H.bd.hole_nhd hER _) (H.bd.hole_nhd hER _) v1 w1 (H.bd.ycont _) (H.bd.ycont _)
      ((T.hole _).trans v2) ((T.hole _).trans w2) (acP H _) (acP H _) C₁ C₂ hl₁ w4 g1 g0
      H.ι_crit (fun z hz => ⟨?_, H.p_ne (g1.lt (C₁.lt z hz)) k⟩) (fun z hz => ?_)
      ((n1.comp C₁.cont LΛ).add
        (d1.comp (h1.1.continuousOn.comp C₁.cont LΛ) fun z hz => mem_ball1.2 (cl z hz)))
      (fun z hz => ?_) fun z hz => ?_
  · rw [(h3 _ (C₁.lt z hz)).2]
    exact (v3 (C₁.ac.maps hz).1).2 _ (cl z hz) (by rw [(h3 _ (C₁.lt z hz)).1, C₁.eq z hz])
  · rw [(h3 _ (C₁.lt z hz)).2, (h3 _ (C₁.lt _ (ad2 z hz))).2, cp z hz]
  · have := d2 _ (cl z hz)
    rw [sub_zero] at this
    rw [exp_add, n2 _ (LΛ z hz), (h3 _ (C₁.lt z hz)).2, this]
  · simp only [Np z hz, cp z hz]; ring

/-- the other petals -/
lemma foll_ne {j : ZMod q} (hj : j ≠ k) {G pr : ℂ → ℂ} (g1 : Self G) (g0 : G 0 = 0)
    (h1 : Self pr) (h2 : pr 0 = a)
    (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) {l₂ : ℂ → ℂ}
    (hl : CL Y Q h P p j l₂) :
    ∃ l₁, CL Y Q h P p (j + 1) l₁ ∧ Foll G l₁ l₂ (h (j + 1)) (h j) 1 :=
  by
  obtain ⟨W₂, w1, w2, w3, w4⟩ := hl
  have hv := H.v_lt
  have hv' : ‖-v‖ < 1 := by rwa [norm_neg]
  have hv0 : v ≠ 0 := fun h0 => zero_mem H (k + 1) (h0 ▸ H.crit)
  have hvQ : v ∉ Q (j + 1) := fun h =>
    hv0
      (T.meet (k + 1) (j + 1) (fun e => hj (add_right_cancel e).symm) ⟨T.hole _ H.crit, h⟩)
        -- the branch `s` of the square root
  obtain ⟨W₀, o1, o2, o3⟩ :=
    exists_nd (T.cont (j + 1)) ((uo_open H (j + 1)).sdiff (isClosed_singleton (x := v)))
      fun w hw => ⟨q_uo H T _ hw, fun h => hvQ (h ▸ hw)⟩
  have b0 : ∀ w ∈ W₀, ‖w‖ < 1 := fun w hw => mem_ball1.1 (o3 hw).1.1
  obtain ⟨J, j1, j2⟩ :=
    o1.exists_log (g := mob (-v))
      ((differentiableOn_mob hv').continuousOn.mono fun w hw => mem_ball1.2 (b0 w hw))
      fun w hw h0 =>
      (o3 hw).2
        (by
          have heq := congrArg (mob v) h0
          rwa [mob_neg_mob hv (b0 w hw), mob_zero] at heq)
  obtain ⟨σ, hσ, s0⟩ : ∃ σ : ℂ, σ ^ 2 = 1 ∧ σ * exp (J 0 / 2) = a :=
    by
    have h4 : (exp (J 0 / 2)) ^ 2 = a ^ 2 := by
      rw [exp_half, H.a_sq, j2 0 (o2 (T.zero _))]
      simp [mob]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
    · exact ⟨1, by norm_num, by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  set s : ℂ → ℂ := fun w => σ * exp (J w / 2) with hs
  have sc : ContinuousOn s W₀ :=
    continuousOn_const.mul (continuous_exp.comp_continuousOn (j1.div_const 2))
  have sq : ∀ w ∈ W₀, s w ^ 2 = mob (-v) w := fun w hw => by
    simp only [hs, mul_pow, hσ, one_mul, exp_half, j2 w hw]
  have sn : ∀ w ∈ W₀, s w ≠ 0 := fun w hw h0 => by
    have hsq := sq w hw
    rw [h0, ← j2 w hw] at hsq
    exact exp_ne_zero _ (by rw [← hsq]; norm_num)
  have sl : ∀ w ∈ W₀, ‖s w‖ < 1 := fun w hw =>
    by
    have := norm_mob_lt hv' (b0 w hw); rw [← sq w hw, norm_pow] at this
    by_contra! h; exact absurd this (not_lt.2 (one_le_pow₀ h))
  have sg : ∀ w ∈ W₀, gg v (s w) = w := fun w hw => by
    rw [gg, sq w hw]
    exact
      mob_neg_mob hv
        (b0 w hw)
          -- on the petal it is the inverse of `gg v`
  have ιN := H.ι_holo.mono H.N_sub
  have hψ := inv_holo ιN H.ι_inj H.N_open
  have hT : IsPreconnected (Yt ι (Q j)) :=
    by
    have hQN : Q j ⊆ ι '' (Xt v X ∪ e '' S (1 / K)) := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := H.ι_img (T.sub j hy);
      exact ⟨x, .inl (H.pre_sub (mem_ball1.1 hx) (T.sub j hy)), rfl⟩
    have e1 : Function.invFunOn ι (Xt v X ∪ e '' S (1 / K)) '' Q j = Yt ι (Q j) :=
      by
      refine
        Subset.antisymm ?_ fun x hx =>
          ⟨ι x, hx.2, H.inv_eq (.inl (H.pre_sub hx.1 (T.sub j hx.2)))⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := H.ι_img (T.sub j hy)
      rw [H.inv_eq (.inl (H.pre_sub (mem_ball1.1 hx) (T.sub j hy)))]
      exact ⟨mem_ball1.1 hx, hy⟩
    rw [← e1]
    exact (T.cont j).conn.isPreconnected.image _ (hψ.continuousOn.mono hQN)
  have ssg : ∀ x ∈ Yt ι (Q j), s (gg v x) = x :=
    by
    have gm : ∀ x ∈ Yt ι (Q j), gg v x ∈ W₀ := fun x hx =>
      o2 (T.step j ▸ mem_image_of_mem _ hx)
    have haT : a ∈ Yt ι (Q j) := ⟨H.a_lt, by rw [H.a_zero]; exact T.zero j⟩
    exact
      lift_eq hT (q := fun x : ℂ => x ^ 2) (f := fun x => s (gg v x)) (g := id)
        (sc.comp (H.gg_holo.continuousOn.mono fun x hx => mem_ball1.2 hx.1) gm)
        continuousOn_id (fun x hx => sq_near (sn _ (gm x hx)))
        (fun x hx => by
          change s (gg v x) ^ 2 = x ^ 2
          rw [sq _ (gm x hx), gg, mob_mob_neg hv (Wd.sq_lt hx.1)])
        haT (by simp only [H.gg_a, id]; exact s0)
  have W1o : IsOpen (W₀ ∩ (fun w => ι (s w)) ⁻¹' W₂) :=
    (H.ι_holo.continuousOn.comp sc fun w hw => mem_ball1.2 (sl w hw)).isOpen_inter_preimage
      o1.opn w1.opn
  obtain ⟨W₁, v1, v2, v3⟩ :=
    exists_nd (T.cont (j + 1)) W1o fun w hw =>
      ⟨o2 hw, by
        rw [← T.step j] at hw; obtain ⟨x, hx, rfl⟩ := hw
        change ι (s (gg v x)) ∈ W₂
        rw [ssg x hx]; exact w2 hx.2⟩
  have v0 : W₁ ⊆ W₀ := v3.trans inter_subset_left
  have v3' : W₁ ⊆ Uo Y (j + 1) := v0.trans (o3.trans sdiff_subset)
  obtain ⟨m₁, M₁, Λ₁, z₁, C₁⟩ := exists_cv' H T v1 v2 v3'
  obtain ⟨m₂, M₂, Λ₂, z₂, C₂⟩ := exists_cv' H T w1 w2 w3
  obtain ⟨l₁, hl₁⟩ :=
    exists_can H.bd.univ v1 (H.bd.ycont (j + 1)) ((T.hole _).trans v2) (acP H _) (dis _) C₁
      (H.bd.af_in hER _)
  refine ⟨l₁, ⟨W₁, v1, v2, v3', hl₁⟩, ?_⟩
  have M0 : ∀ z ∈ S m₁, M₁ z ∈ W₀ := fun z hz => v0 (C₁.ac.maps hz).1
  have Mc : ContinuousOn M₁ (S m₁) := C₁.ac.diff.continuousOn
  have LΛ : ∀ z ∈ S m₁, Λ₁ z ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball1.2 (C₁.lt z hz)
  have cM : ∀ z ∈ S m₁, s (M₁ z) = pr (Λ₁ z) :=
    lift_eq (convex_S m₁).isPreconnected (q := fun x : ℂ => x ^ 2) (sc.comp Mc M0)
      (h1.1.continuousOn.comp C₁.cont LΛ) (fun z hz => sq_near (sn _ (M0 z hz)))
      (fun z hz => by
        simp only [sq _ (M0 z hz), pr_sq H h1 (fun u hu => (h3 u hu).1) (C₁.lt z hz),
          C₁.eq z hz])
      C₁.mem
      (by rw [C₁.base, h2, ← C₁.eq _ C₁.mem, C₁.base, H.base]; exact s0)
        -- the loop and its logarithms
  obtain ⟨y, hy⟩ := (H.bd.ycont j).conn.nonempty
  obtain ⟨x₀, hx₀, rfl⟩ : y ∈ ι '' Yt ι (Y j) := by rw [H.ι_Yt j]; exact hy
  have hx₀Q : x₀ ∈ Yt ι (Q j) := ⟨hx₀.1, T.hole j hx₀.2⟩
  have hy' := H.gg_Yt hx₀
  have hy0 : gg v x₀ ∈ W₀ := o2 (T.hole _ hy')
  have x0 : x₀ ≠ 0 := by have := sn _ hy0; rwa [ssg x₀ hx₀Q] at this
  have sp : ∀ w ∈ W₀, s w + x₀ ≠ 0 := fun w hw h0 =>
    by
    have e1 : s w = -x₀ := eq_neg_of_add_eq_zero_left h0
    have e2 : w = gg v x₀ := by rw [← sg w hw, e1, Wd.gg_neg]
    rw [e2, ssg x₀ hx₀Q] at e1
    exact x0 (self_eq_neg.1 e1)
  obtain ⟨F, f1, f2⟩ := o1.exists_log (sc.add continuousOn_const) sp
  have mi : InjOn (mob (-v)) (ball 0 1) := fun x hx y hy e => by
    have hm := congrArg (mob v) e
    rwa [mob_neg_mob hv (mem_ball1.1 hx), mob_neg_mob hv (mem_ball1.1 hy)] at hm
  obtain ⟨E, e1, e2⟩ :=
    diff_log (differentiableOn_mob hv') (b0 _ hy0)
      (fun x hx e => mi (mem_ball1.2 hx) (mem_ball1.2 (b0 _ hy0)) e)
      (Koebe.deriv_ne_zero_of_injOn isOpen_ball (differentiableOn_mob hv') mi
        (mem_ball1.2 (b0 _ hy0)))
  obtain ⟨D, d1, d2⟩ := ι_log H hx₀.1 (H.holes j hx₀.2)
  obtain ⟨L, l1, l2, l3⟩ :=
    ac_log C₁.ac (H.bd.ycont (j + 1)) disjoint_sdiff_right
      (by rw [union_sdiff_cancel ((T.hole _).trans v2)]; exact v1.opn) hy'
  have fac : ∀ w ∈ W₀, (w - gg v x₀) * exp (E w) = (s w - x₀) * exp (F w) := fun w hw => by
    rw [e2 w (b0 w hw), f2 w hw, ← sq w hw, ← sq _ hy0, ssg x₀ hx₀Q];
    simp only [Pi.add_apply]; ring
  refine
    follow (d := 1) (LB := fun z => L z + E (M₁ z) - F (M₁ z) + D (s (M₁ z))) (y := ι x₀)
      H.bd.univ (dis _) (dis _) (H.bd.hole_nhd hER _) (H.bd.hole_nhd hER _) v1 w1
      (H.bd.ycont _) (H.bd.ycont _) ((T.hole _).trans v2) ((T.hole _).trans w2) (acP H _)
      (acP H _) C₁ C₂ hl₁ w4 g1 g0 hx₀.2 (fun z hz => ⟨?_, H.p_ne (g1.lt (C₁.lt z hz)) j⟩)
      (fun z hz => ?_)
      (((l1.add (e1.comp Mc fun z hz => mem_ball1.2 (b0 _ (M0 z hz)))).sub
            (f1.comp Mc M0)).add
        (d1.comp (sc.comp Mc M0) fun z hz => mem_ball1.2 (sl _ (M0 z hz))))
      (fun z hz => ?_) fun z hz => ?_
  · rw [(h3 _ (C₁.lt z hz)).2, ← cM z hz]
    exact (v3 (C₁.ac.maps hz).1).2
  · have hz1 : z + (1 : ℕ) ∈ S m₁ := by simpa using add_int_S hz 1
    rw [(h3 _ (C₁.lt z hz)).2, (h3 _ (C₁.lt _ hz1)).2, ← cM z hz, ← cM _ hz1, Nat.cast_one,
      C₁.ac.period z hz]
  · rw [(h3 _ (C₁.lt z hz)).2, ← cM z hz, ← d2 _ (sl _ (M0 z hz)), exp_add, exp_sub,
      exp_add, l2 z hz, fac _ (M0 z hz), mul_div_assoc, div_self (exp_ne_zero _), mul_one]
  · simp only [Nat.cast_one, C₁.ac.period z hz, l3 z hz]; ring

omit T H in
lemma foll_shift {G l₁ l₁' l₂ : ℂ → ℂ} {h₁ h₂ : ℝ} {d : ℕ} {n : ℤ}
    (hn : ∀ z ∈ S h₁, l₁' z = l₁ (z + n)) (hf : Foll G l₁ l₂ h₁ h₂ d) :
    Foll G l₁' l₂ h₁ h₂ d := fun z hz =>
  by
  obtain ⟨ζ, z1, z2, z3⟩ := hf _ (add_int_S hz n)
  have hzd : z + d ∈ S h₁ := by simpa using add_int_S hz (d : ℤ)
  exact ⟨ζ, z1, by rw [z2, hn z hz], by rw [z3, hn _ hzd]; congr 2; ring⟩

/--
**The cycle of lines**: the return map takes the strips `CL (j + 1)` to the strips `CL j`.
-/
theorem cyc_foll {G pr : ℂ → ℂ} (g1 : Self G) (g0 : G 0 = 0) (h1 : Self pr) (h2 : pr 0 = a)
    (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) (j : ZMod q)
    {l₁ l₂ : ℂ → ℂ} (hl₁ : CL Y Q h P p (j + 1) l₁) (hl₂ : CL Y Q h P p j l₂) :
    Foll G l₁ l₂ (h (j + 1)) (h j) (if j = k then 2 else 1) :=
  by
  by_cases hj : j = k
  · subst hj
    obtain ⟨l, a1, a2⟩ := foll_k H T g1 g0 h1 h3 hl₂
    obtain ⟨n, hn⟩ := cl_shift H T a1 hl₁
    rw [ite_eq_left rfl]; exact foll_shift hn a2
  · obtain ⟨l, a1, a2⟩ := foll_ne H T hj g1 g0 h1 h2 h3 hl₂
    obtain ⟨n, hn⟩ := cl_shift H T a1 hl₁
    rw [ite_eq_right hj]; exact foll_shift hn a2

end

/--
**Lemma L for the lines**: the middle lines of the strips in which the arcs from `0` to `Y j` end
pass near `0`, with a constant from `b` and `K`
-/
theorem lines_near (b : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ,
      ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ)
        (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ)
        (k : ZMod q) (ι e : ℂ → ℂ),
        q ≤ b →
          Wd K X Y h P h₀ P₀ p hX R v a k ι e →
            Ptl X Y v k ι Q → ∀ j, ∀ l, CL Y Q h P p j l → ∃ e ∈ line l (h j), dd 0 e ≤ C :=
  by
  obtain ⟨C, θ, C0, t0, t1, hC⟩ := oneBush b K hK
  obtain ⟨B, hB⟩ := mid (2 * (π * K)) C
  refine
    ⟨3 * max C B / (1 - θ) + 1, fun q _ X Y Q h P h₀ P₀ p hX R v a k ι e hq H T j l hl =>
      ?_⟩
  obtain ⟨c1, -, ⟨o, ho, hoC⟩, -, G, pr, g1, g0, p1, p0, gp, gc, -⟩ :=
    hC q X Y h P h₀ P₀ p hX R v a k ι e hq H
  choose L hL using fun j => exists_cl H T j
  have hc : ∀ i : ℕ, ((i + q : ℕ) : ZMod q) = i := fun i => by simp
  have pK : 0 < π * K := by positivity
  have key :=
    cycL (n := q) (C := max C B) (L := fun i : ℕ => line (L i) (h i)) (H :=
      Hull h P h₀ P₀ p) (NeZero.pos q) g1 g0 t0 t1 ho (hoC.trans (le_max_left _ _))
      (fun u hu => mem_ball1.2 hu.1) ?_ (fun i => ⟨?_, ?_⟩) (fun i => by simp only [hc])
      fun i => ?_
  · obtain ⟨e, he, he'⟩ := key j.val
    simp only [ZMod.natCast_val, ZMod.cast_id', id] at he
    exact ⟨e, cl_line H T hl (hL j) ▸ he, he'⟩
  · exact fun x hx y hy =>
      lipConv g1 (hullConv (fun j => (H.bd.inner j).pos) H.bd.outer.pos) t0 gc hx hy
  · exact H.bd.line_hull hER (e := some (i : ZMod q)) (hL i).lf
  · exact ⟨_, ((h i : ℝ) / 2 * I : ℂ), by simp, rfl⟩
  · have h5 := cyc_foll H T g1 g0 p1 p0 gp (i : ZMod q) (hL _) (hL _)
    have e1 : ((i + 1 : ℕ) : ZMod q) = i + 1 := by push_cast; rfl
    simp only [e1]
    have hh := (H.bd.inner ((i : ZMod q) + 1)).pos
    refine
      foll_near (C := 2 * (π * K)) g1 hh (hL _).lf.1 h5 ?_ fun z hz hd =>
        (hB _ (H.bd.inner i).pos (c1 i).2 _ (hL i).lf.1 z hz hd).trans (le_max_right _ _)
    have k1 : π / h ((i : ZMod q) + 1) ≤ π * K :=
      by
      have := H.high ((i : ZMod q) + 1)
      rw [div_le_iff₀ hK] at this
      rw [div_le_iff₀ hh]; nlinarith [Real.pi_pos]
    have k2 : (((if (i : ZMod q) = k then 2 else 1 : ℕ)) : ℝ) ≤ 2 := by
      split_ifs <;> norm_num
    calc
      _ ≤ π * K * 2 := mul_le_mul k1 k2 (Nat.cast_nonneg _) pK.le
      _ = _ := by ring

end MLC.Bus
