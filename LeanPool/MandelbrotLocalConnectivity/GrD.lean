/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcE
public import LeanPool.MandelbrotLocalConnectivity.UnifC
public import LeanPool.MandelbrotLocalConnectivity.Lemniscate
public import LeanPool.MandelbrotLocalConnectivity.Schoen
public import LeanPool.MandelbrotLocalConnectivity.UzD
public import LeanPool.MandelbrotLocalConnectivity.GrB

/-! # The arc of a star: package T10 of `notes-review/AL-blueprint-B.md`, IV

* `cell_sdiff`: the cell of a flower without the flower is connected. `arm`: from the flower to a
  center that it faces there is a path in the cell, off the flower.
* `starArc`: **two flowers that face the center `z` are joined by a curve through `z` that meets
  no ray of a center and no center besides `z`; its class is aligned.**

*Proof.* The arm starts at a point of a petal that can be reached from outside along a segment,
goes on in the cell, and ends beside the ray at `z` that has the ray of the flower as a neighbour.
The cell contains only rays of its own flower, so the word of an arm has only letters of its
flower.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Gr
open MLC.StarRot MLC.Prim MLC.Nc

variable {c : ℂ} {r : ℝ → ℝ → ℂ} {p q : ℕ} [NeZero p] [NeZero q] {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

/-! ## 1. Words -/
/-- the letters of one flower -/
def Ltr (p q : ℕ) (j : ZMod p) : Subgroup (FL p q) :=
  Subgroup.closure (FreeGroup.of '' {l : Pt p q | fl l = j})

/-- a curve that meets only rays of the flower `j` is read with letters of this flower -/
lemma word_sub {F : Set ℂ} (E : Ex r F) {G : ℝ → ℂ} {W : ℝ → FL p q} {t : Set ℝ}
    (hW : Rdr r θ G t W) (ht : IsPreconnected t) {j : ZMod p}
    (h : ∀ x ∈ t, ∀ l, On r θ l (G x) → fl l = j) {x y : ℝ} (hx : x ∈ t) (hy : y ∈ t) :
    (W x)⁻¹ * W y ∈ Ltr p q j := by
  rw [rdr_iff E] at hW
  refine
    ht.induction₂ (fun x y => (W x)⁻¹ * W y ∈ Ltr p q j) (fun x hx => ?_)
      (fun x y z _ _ _ h1 h2 => ?_) (fun x y _ _ h => ?_) hx hy
  · filter_upwards [hW x hx] with y hy
    by_cases ho : ∃ l, On r θ l (G x)
    · obtain ⟨l, hl⟩ := ho
      rw [hy.1 l hl]; split_ifs
      · rw [inv_mul_cancel_left]; exact Subgroup.subset_closure ⟨l, h x hx l hl, rfl⟩
      · rw [inv_mul_cancel]; exact one_mem _
    · push Not at ho; rw [hy.2 ho, inv_mul_cancel]; exact one_mem _
  · have := mul_mem h1 h2; rwa [mul_assoc, mul_inv_cancel_left] at this
  · have := inv_mem h; rwa [mul_inv_rev, inv_inv] at this

omit [NeZero p] [NeZero q] in
lemma proj_ltr (s : ZMod p → Pt p q) {j : ZMod p} {w : FL p q} (h : w ∈ Ltr p q j) :
    ∃ m : ℤ, proj s w = FreeGroup.of j ^ m :=
  by
  have : Ltr p q j ≤ (Subgroup.zpowers (FreeGroup.of j)).comap (proj s) :=
    (Subgroup.closure_le _).2
      (by
        rintro _ ⟨l, hl, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_comap, proj, FreeGroup.lift_apply_of]
        split_ifs
        · rw [show fl l = j from hl]; exact Subgroup.mem_zpowers _
        · exact one_mem _)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (this h)
  exact ⟨m, hm.symm⟩

/-! ## 2. The cell without the flower -/
section
variable (N : Nest c r p q K a θ Z)
include N

/-- a petal has a point besides the cusp -/
lemma k_two (k : Pt p q) : ∃ w ∈ K k, w ≠ a (fl k) := by
  by_contra! h
  obtain ⟨g, X⟩ := N.dyn
  have h1 : ∀ n : ℕ, (K (k + n)).Subsingleton := fun n => by
    induction n with
    | zero =>
      have h0 : (K k).Subsingleton := fun x hx y hy => (h x hx).trans (h y hy).symm
      simpa using h0
    | succ n ih =>
      have key : ∀ y ∈ K (k + (n + 1 : ℕ)), ∃ x ∈ K (k + n), f c x = y := fun y hy => by
        obtain ⟨x, rfl⟩ := Rg.f_surj (c := c) y
        rw [Nat.cast_succ, ← add_assoc] at hy
        rcases (N.pre _).le hy with h | h
        exacts [⟨x, h, rfl⟩, ⟨-x, h, Rg.f_neg x⟩]
      rintro y hy y' hy'
      obtain ⟨x, hx, rfl⟩ := key y hy
      obtain ⟨x', hx', rfl⟩ := key y' hy'
      rw [ih hx hx']
  have h2 := h1 (-k).val
  rw [ZMod.natCast_val, ZMod.cast_id, add_neg_cancel] at h2
  have h3 : a (fl (0 : Pt p q)) = 0 := h2 (N.mem 0) N.crit
  have h4 := X.ld_neg (N.land 0)
  rw [h3, neg_zero, ← h3] at h4
  obtain ⟨i, -, n, hn⟩ := N.all _ _ h4
  obtain ⟨m, hm⟩ := N.dbl 0
  obtain ⟨m', hm'⟩ := N.dbl i
  have h5 := N.ang_inj (i + 1) (0 + 1) (1 - 2 * n + m' - m) (by push_cast; linarith)
  obtain rfl : i = 0 := by simpa using h5
  have h6 : (1 : ℝ) = 2 * n := by linarith
  have h6 : (1 : ℤ) = 2 * n := by exact_mod_cast h6
  omega

lemma flw_compl (j : ZMod p) : IsPreconnected (Ga.Flw K j)ᶜ := by
  classical
  have :=
    Rg.full_biUnion (K := K) (a := a j) (Finset.univ.filter fun i : Pt p q => fl i = j)
      (fun i _ => N.cpt i) (fun i _ => N.full i)
      (fun i hi => (Finset.mem_filter.1 hi).2 ▸ N.mem i)
      (fun i hi k hk hik => by
        rw [N.touch i k hik
            ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hk).2.symm),
          (Finset.mem_filter.1 hi).2])
  simpa [Ga.Flw] using this

/-- the cell of the flower `j` -/
def Cell (r : ℝ → ℝ → ℂ) (a : ZMod p → ℂ) (Z : Set ℂ) (j : ZMod p) : Set ℂ :=
  connectedComponentIn (Stars r Z)ᶜ (a j)

lemma flw_cell (j : ZMod p) : Ga.Flw K j ⊆ Cell r a Z j :=
  by
  obtain ⟨i, rfl⟩ := Ga.fl_surj (p := p) (q := q) j
  refine
    (Ga.flw_conn N.toNestP _).subset_connectedComponentIn (Ga.mem_flw.2 ⟨i, rfl, N.mem i⟩)
      fun w hw => ?_
  obtain ⟨k, -, hk⟩ := Ga.mem_flw.1 hw
  exact petal_star N hk

lemma cell_open (j : ZMod p) : IsOpen (Cell r a Z j) :=
  (stars_closed N).isOpen_compl.connectedComponentIn

lemma cell_on {j : ZMod p} {w : ℂ} (hw : w ∈ Cell r a Z j) {l : Pt p q} (h : On r θ l w) :
    fl l = j := by
  obtain ⟨i, rfl⟩ := Ga.fl_surj (p := p) (q := q) j
  exact cell_ray N (N.mem i) hw h

lemma cell_petal {j : ZMod p} {w : ℂ} (hw : w ∈ Cell r a Z j) {l : Pt p q} (h : w ∈ K l) :
    fl l = j := by
  have h1 := cell_own N h one_pos
  rw [← connectedComponentIn_eq hw] at h1
  exact cell_on N h1 ⟨1, one_pos, rfl⟩

lemma cell_sdiff (j : ZMod p) : IsPreconnected (Cell r a Z j \ Ga.Flw K j) :=
  by
  obtain ⟨i, rfl⟩ := Ga.fl_surj (p := p) (q := q) j
  have H := N.toNestP
  obtain ⟨w, hw, hw'⟩ := k_two N i
  have hm : a (fl i) ∈ Ga.Flw K (fl i) := Ga.mem_flw.2 ⟨i, rfl, N.mem i⟩
  obtain ⟨φ, Θ, X⟩ :=
    extRiemann (Unif.riemannMapping Uz.planeUnif schoenflies) (Ga.Flw K (fl i))
      (Ga.flw_cpt H _) ⟨⟨_, hm⟩, Ga.flw_conn H _⟩ (flw_compl N _)
      ⟨w, Ga.mem_flw.2 ⟨i, rfl, hw⟩, _, hm, hw'⟩
  exact
    CoverFacts.conn_sdiff X (Ga.flw_cpt H _).isClosed (cell_open N _)
      isPreconnected_connectedComponentIn (flw_cell N _)

/-! ## 3. The arm -/
/-- a point of a petal that is seen from outside -/
lemma arm_start (j : ZMod p) :
    ∃ (k : Pt p q) (w u : ℂ),
      fl k = j ∧
        w ∈ K k ∧
          w ≠ a j ∧ ∀ s ∈ Ioc (0 : ℝ) 1, w + s * (u - w) ∈ Cell r a Z j \ Ga.Flw K j :=
  by
  obtain ⟨k, rfl⟩ := Ga.fl_surj (p := p) (q := q) j
  obtain ⟨w₀, h0, h0'⟩ := k_two N k
  set b :=
    a
      (fl k)
        -- a direction that avoids the cusp
  obtain ⟨v, v1, v2⟩ : ∃ v : ℂ, (∀ s : ℝ, w₀ + s * v ≠ b) ∧ w₀ + v ∉ K k :=
    by
    have hv : b - w₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h0')
    obtain ⟨R, hR⟩ := (N.cpt k).isBounded.subset_ball w₀
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (|R| + 1) / ‖b - w₀‖ := ⟨_, rfl⟩
    refine ⟨T * I * (b - w₀), fun s e => ?_, fun h => ?_⟩
    · have h1 : ((s * T : ℝ) * I - 1) * (b - w₀) = 0 := by push_cast; linear_combination e
      have h2 := (mul_eq_zero.1 h1).resolve_right hv
      have := congrArg Complex.re h2
      rw [sub_re, re_ofReal_mul, I_re] at this; norm_num at this
    · have := hR h
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_eq_abs, hT, abs_div, abs_norm,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv), abs_of_pos (by positivity)] at this
      linarith [le_abs_self R]
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℂ, ∀ s, γ s = w₀ + s * v := ⟨_, fun _ => rfl⟩
  have cγ : Continuous γ := by rw [funext hγ]; fun_prop
  have hb : ∀ s, γ s ≠ b := fun s => hγ s ▸ v1 s
  have h1 : γ 1 ∉ K k := by rw [hγ, ofReal_one, one_mul]; exact v2
  obtain ⟨s₀, ⟨s1, s2⟩, s3⟩ :=
    (isCompact_Icc.inter_right ((N.cpt k).isClosed.preimage cγ)).exists_isGreatest (s :=
      Icc (0 : ℝ) 1 ∩ γ ⁻¹' K k)
      ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mem_preimage, hγ, ofReal_zero, zero_mul, add_zero]; exact
          h0⟩
  have s4 : s₀ < 1 := lt_of_le_of_ne s1.2 fun e => h1 (e ▸ s2)
  have hopen : IsOpen (Cell r a Z (fl k) \ ⋃ l ∈ {l | l ≠ k}, K l) :=
    (cell_open N _).sdiff ((toFinite _).isClosed_biUnion fun l _ => (N.cpt l).isClosed)
  have hin : γ s₀ ∈ Cell r a Z (fl k) \ ⋃ l ∈ {l | l ≠ k}, K l :=
    by
    refine ⟨flw_cell N _ (Ga.mem_flw.2 ⟨k, rfl, s2⟩), fun h => ?_⟩
    obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 h
    by_cases e : fl k = fl l
    · exact hb s₀ ((N.touch k l (Ne.symm hl) e).le ⟨s2, h⟩)
    · exact disjoint_left.1 (N.disj k l e) s2 h
  obtain ⟨ε, hε, h2⟩ :=
    Metric.mem_nhds_iff.1 (cγ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hin))
  obtain ⟨δ, δ0, δ1⟩ : ∃ δ, 0 < δ ∧ δ < min ε (1 - s₀) :=
    exists_between (lt_min hε (by linarith))
  obtain ⟨δ1, δ2⟩ := lt_min_iff.1 δ1
  refine ⟨k, γ s₀, γ (s₀ + δ), rfl, s2, hb s₀, fun s hs => ?_⟩
  have e : γ s₀ + s * (γ (s₀ + δ) - γ s₀) = γ (s₀ + s * δ) := by
    rw [hγ, hγ, hγ]; push_cast
    ring
  have h3 : 0 < s * δ := mul_pos hs.1 δ0
  have h4 : s * δ ≤ δ := mul_le_of_le_one_left δ0.le hs.2
  have h5 :=
    @h2 (s₀ + s * δ)
      (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos h3]; linarith)
  rw [e]
  refine ⟨h5.1, fun h => ?_⟩
  obtain ⟨l, hl, h6⟩ := Ga.mem_flw.1 h
  by_cases e : l = k
  · subst e
    have :=
      s3
        (show s₀ + s * δ ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' K l from
          ⟨⟨by linarith [s1.1], by linarith⟩, h6⟩)
    linarith
  · exact h5.2 (mem_iUnion₂.2 ⟨l, e, h6⟩)

omit [NeZero p] [NeZero q] N in
/-- a continuous choice of points near to a line -/
lemma beside {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    ∃ g : C(ℝ, ℝ), ∀ s, 0 < g s ∧ g s < 1 ∧ dist (F (g s, s)) (F (0, s)) ≤ Real.exp s :=
  by
  obtain ⟨g, hg⟩ :
    ∃ g : C(ℝ, ℝ),
      ∀ s,
        g s ∈
          {δ : ℝ |
            0 < δ ∧ δ < 1 ∧ ∀ δ' ∈ Icc 0 δ, dist (F (δ', s)) (F (0, s)) ≤ Real.exp s} :=
    by
    refine exists_continuous_forall_mem_convex_of_local_const (fun s => ?_) fun s => ?_
    · exact
        OrdConnected.convex
          ⟨fun δ h δ' h' δ'' h'' =>
            ⟨h.1.trans_le h''.1, h''.2.trans_lt h'.2.1, fun u hu =>
              h'.2.2 u ⟨hu.1, hu.2.trans h''.2⟩⟩⟩
    · have h1 : Continuous fun u : ℝ × ℝ => Real.exp u.2 - dist (F u) (F (0, u.2)) := by
        fun_prop
      obtain ⟨ε, hε, h3⟩ :=
        Metric.isOpen_iff.1 (isOpen_lt (continuous_const (y := (0 : ℝ))) h1) ((0 : ℝ), s)
          (show 0 < Real.exp s - dist (F (0, s)) (F (0, s)) by
            rw [dist_self, sub_zero]
            exact Real.exp_pos s)
      refine ⟨min (ε / 2) (1 / 2), ?_⟩
      filter_upwards [ball_mem_nhds s hε] with s' hs'
      refine ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num), fun δ' hδ => ?_⟩
      have h4 : (δ', s') ∈ ball ((0 : ℝ), s) ε :=
        by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
            linarith [hδ.2, min_le_left (ε / 2) (1 / 2)], hs'⟩
      have h5 := h3 h4
      rw [mem_ofPred_eq] at h5
      linarith
  exact ⟨g, fun s => ⟨(hg s).1, (hg s).2.1, (hg s).2.2 _ (right_mem_Icc.2 (hg s).1.le)⟩⟩

/-- the end of the arm: beside a ray at `z` -/
lemma arm_end {z : ℂ} {j : ZMod p} (hj : Adj r a θ Z z j) :
    ∃ e : ℝ → ℂ,
      ContinuousOn e (Icc 0 1) ∧
        e 1 = z ∧ ∀ t ∈ Ico (0 : ℝ) 1, e t ∈ Cell r a Z j \ Ga.Flw K j :=
  by
  have E := N.ex
  obtain ⟨x, l, hx, rfl, n, hn⟩ := hj
  set y := θ l + n with hy
  obtain ⟨g, hg⟩ :=
    beside (F := fun u : ℝ × ℝ => r (x + u.1 * (y - x)) (Real.exp u.2))
      (E.cont.comp_continuous (f := fun u : ℝ × ℝ => (x + u.1 * (y - x), Real.exp u.2))
        (by fun_prop) fun u => ⟨mem_univ _, Real.exp_pos _⟩)
  simp only [zero_mul, add_zero] at hg
  set e₀ : ℝ → ℂ := fun t => r (x + g (Real.log (1 - t)) * (y - x)) (1 - t) with he₀
  have c0 : ContinuousOn e₀ (Iio 1) :=
    by
    have h1 :
      ContinuousOn (fun t : ℝ => (x + g (Real.log (1 - t)) * (y - x), 1 - t)) (Iio 1) :=
      by
      have h2 : ContinuousOn (fun t : ℝ => Real.log (1 - t)) (Iio 1) :=
        ContinuousOn.log (by fun_prop) fun t ht => (sub_pos.2 ht).ne'
      exact
        (continuousOn_const.add
              ((g.continuous.comp_continuousOn h2).mul continuousOn_const)).prodMk
          (by fun_prop)
    exact E.cont.comp h1 fun t ht => ⟨mem_univ _, sub_pos.2 (mem_Iio.1 ht)⟩
  have hD : ∀ t < 1, e₀ t ∈ Cell r a Z (fl l) \ Ga.Flw K (fl l) := fun t ht =>
    by
    have ht' : 0 < 1 - t := sub_pos.2 ht
    obtain ⟨g1, g2, -⟩ := hg (Real.log (1 - t))
    set δ := g (Real.log (1 - t))
    refine ⟨?_, fun h => E.esc _ _ ht' (Ga.flw_sub N.toNestP _ h)⟩
    have h5 : IsPreconnected ((fun δ : ℝ => r (x + δ * (y - x)) (1 - t)) '' Icc δ 1) :=
      isPreconnected_Icc.image _
        (E.cont.comp (f := fun s : ℝ => (x + s * (y - x), 1 - t)) (by fun_prop) fun s _ =>
          ⟨mem_univ _, ht'⟩)
    have h6 : r y (1 - t) ∈ Cell r a Z (fl l) := by
      rw [hy, E.add _ _ ht']
      exact cell_own N (N.mem l) ht'
    rw [Cell, connectedComponentIn_eq h6]
    refine
      h5.subset_connectedComponentIn ⟨1, right_mem_Icc.2 g2.le, by simp⟩ ?_
        ⟨δ, left_mem_Icc.2 g2.le, rfl⟩
    rintro _ ⟨s, hs, rfl⟩ hs'
    obtain ⟨z', hz', h7⟩ := ray_star N ht' hs'
    have s0 : 0 < s := g1.trans_le hs.1
    rcases hs.2.eq_or_lt with rfl | s1
    · rw [one_mul, add_sub_cancel] at h7
      exact N.z_off z' hz' l (tendsto_nhds_unique (E.ld_add n (N.land l)) h7 ▸ N.mem l)
    · rcases lt_trichotomy x y with h | h | h
      · refine hn _ (Or.inr ⟨z', hz', h7⟩) ?_
        rw [min_eq_left h.le, max_eq_right h.le]; constructor <;> nlinarith
      · rw [← h, sub_self, mul_zero, add_zero] at h7
        exact
          N.z_off z' hz' l (tendsto_nhds_unique (E.ld_add n (N.land l)) (h ▸ h7) ▸ N.mem l)
      · refine hn _ (Or.inr ⟨z', hz', h7⟩) ?_
        rw [min_eq_right h.le, max_eq_left h.le]; constructor <;> nlinarith
  refine
    ⟨Function.update e₀ 1 z, ?_, by simp, fun t ht => by
      rw [Function.update_of_ne ht.2.ne]
      exact hD t ht.2⟩
  intro t ht
  rcases ht.2.eq_or_lt with rfl | h
  · rw [continuousWithinAt_update_same]
    have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[Icc 0 1 \ { 1 }] 1) (𝓝[>] 0) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
          (by fun_prop : Continuous fun t : ℝ => 1 - t).tendsto 1
        rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using
          sub_pos.2 (lt_of_le_of_ne ht.1.2 ht.2)
    have h2 : Tendsto (fun t : ℝ => r x (1 - t)) (𝓝[Icc 0 1 \ { 1 }] 1) (𝓝 z) := hx.comp h1
    refine
      h2.congr_dist
        (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
          (h1.mono_right nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne ht.1.2 ht.2)
    have h3 := (hg (Real.log (1 - t))).2.2
    rw [Real.exp_log ht'] at h3
    rw [dist_comm]; exact h3
  · refine ((c0.continuousAt (Iio_mem_nhds h)).congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [Function.update_of_ne (ne_of_lt hs)]

/-- **the arm of a star**: from the flower to the center, in the cell -/
theorem arm {z : ℂ} {j : ZMod p} (hj : Adj r a θ Z z j) :
    ∃ (k : Pt p q) (γ : ℝ → ℂ),
      fl k = j ∧
        ContinuousOn γ (Icc 0 1) ∧
          γ 0 ∈ K k ∧
            γ 0 ≠ a j ∧ γ 1 = z ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ Cell r a Z j \ Ga.Flw K j :=
  by
  obtain ⟨k, w, u, hk, hw, hwa, h1⟩ := arm_start N j
  obtain ⟨e, e1, e2, e3⟩ := arm_end N hj
  have hu : u ∈ Cell r a Z j \ Ga.Flw K j := by
    have hpoint := h1 1 ⟨one_pos, le_rfl⟩
    rwa [ofReal_one, one_mul, add_sub_cancel] at hpoint
  have he := e3 0 ⟨le_rfl, one_pos⟩
  have hP :=
    ((cell_open N j).sdiff
            (Ga.flw_cpt N.toNestP j).isClosed).isConnected_iff_isPathConnected.1
      ⟨⟨u, hu⟩, cell_sdiff N j⟩
  obtain ⟨P, hP⟩ := hP.joinedIn u hu _ he
  set s : ℝ → ℂ := fun t => w + t * (u - w)
  have s1 : s 1 = u := by simp [s]
  have P0 : P.extend 0 = u := P.extend_zero
  have P1 : P.extend 1 = e 0 := P.extend_one
  have hPe : ∀ t ∈ Icc (0 : ℝ) 1, P.extend t ∈ Cell r a Z j \ Ga.Flw K j := fun t ht => by
    rw [P.extend_apply ht]; exact hP _
  have f1 : cat s P.extend 1 = e 0 := by rw [cat_one, P1]
  refine
    ⟨k, cat (cat s P.extend) e, hk,
      cat_cont f1
        (cat_cont (s1.trans P0.symm) (by fun_prop) P.continuous_extend.continuousOn) e1,
      by rw [cat_zero, cat_zero]; simpa [s] using hw,
      by rw [cat_zero, cat_zero]; simpa [s] using hwa, by rw [cat_one, e2], ?_⟩
  exact
    cat_int (P := (· ∈ Cell r a Z j \ Ga.Flw K j))
      (cat_int (P := (· ∈ Cell r a Z j \ Ga.Flw K j)) (fun t ht => h1 t ⟨ht.1, ht.2.le⟩)
        (by rw [s1]; exact hu) fun t ht => hPe t (Ioo_subset_Icc_self ht))
      (by rw [f1]; exact he) fun t ht => e3 t ⟨ht.1.le, ht.2⟩

/-- **StarArc.** The arc of the star `z` between two flowers that it faces -/
theorem starArc {z : ℂ} (hz : z ∈ Z) {i j : ZMod p} (hi : Adj r a θ Z z i) (hj : Adj r a θ Z z j) :
    ∃ σ : Cl p q, fl σ.k = i ∧ fl σ.k' = j ∧ Okay σ ∧ ∃ γ, InC r K a θ γ σ ∧ γ (1 / 2) =
        z ∧ ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 / 2 → γ t ≠ z ∧ ∀ y ∈ Z, ∀ x u, Ld r x y → 0 < u → γ t ≠ r
        x u := by
  have E := N.ex
  obtain ⟨k, γ, rfl, g1, g2, g3, g4, g5⟩ := arm N hi
  obtain ⟨k', γ', rfl, g1', g2', g3', g4', g5'⟩ := arm N hj
  -- the second arm backwards
  set β : ℝ → ℂ := fun t => γ' (1 - t)
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2],
      by linarith [ht.1]⟩
  have b1 : ContinuousOn β (Icc 0 1) := g1'.comp (by fun_prop) hm
  have b0 : β 0 = z := by simp [β, g4']
  have bb : β 1 = γ' 0 := by simp [β]
  have e : γ 1 = β 0 := g4.trans b0.symm
  have c0 : ∀ {k : Pt p q} {w : ℂ}, w ∈ K k → w ∈ Cell r a Z (fl k) := fun h => flw_cell N _
      (Ga.mem_flw.2 ⟨_, rfl, h⟩)
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, t < 1 / 2 → cat γ β t ∈ Cell r a Z (fl k) := fun t ht h => by
    rw [cat_left h.le]
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [mul_zero]; exact c0 g2
    · exact (g5 _ ⟨by linarith, by linarith⟩).1
  have m2 : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 < t → cat γ β t ∈ Cell r a Z (fl k') := fun t ht h => by
    rw [cat_right e h.le]
    change γ' (1 - (2 * t - 1)) ∈ _
    rcases ht.2.eq_or_lt with rfl | h0
    · rw [show (1 : ℝ) - (2 * 1 - 1) = 0 by norm_num]; exact c0 g2'
    · exact (g5' _ ⟨by linarith, by linarith⟩).1
  have mz : cat γ β (1 / 2) = z := by rw [cat_left le_rfl]; norm_num [g4]
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, cat γ β t ∉ K i := by
    have off : ∀ {j : ZMod p} {w}, w ∈ Cell r a Z j \ Ga.Flw K j → ∀ i, w ∉ K i :=
        fun h i hi => h.2 (Ga.mem_flw.2 ⟨i, cell_petal N h.1 hi, hi⟩)
    exact cat_int (P := fun w => ∀ i, w ∉ K i) (fun t ht => off (g5 t ht)) (g4 ▸ N.z_off z hz)
        fun t ht => off (g5' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have crv : Crv K a k k' (cat γ β) := by
    refine ⟨cat_cont e g1 b1, by rw [cat_zero]; exact g2, by rw [cat_one, bb]; exact g2',
        fun t ht j h => ?_, hoff⟩
    have key : ∀ {k : Pt p q} {w}, w ∈ K k → w ≠ a (fl k) → w ≠ a j := fun {k w} hw hne h => by
      obtain ⟨l, rfl⟩ := Ga.fl_surj (p := p) (q := q) j
      by_cases h1 : fl k = fl l
      · exact hne (h1 ▸ h)
      · exact disjoint_left.1 (N.disj k l h1) hw (h ▸ N.mem l)
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [cat_zero] at h; exact key g2 g3 h
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [cat_one, bb] at h; exact key g2' g3' h
    obtain ⟨l, rfl⟩ := Ga.fl_surj (p := p) (q := q) j
    exact hoff t ⟨h0, h1⟩ l (h ▸ N.mem l)
  obtain ⟨W₀, hW₀⟩ := readerE N.toNestP (convex_Icc (0 : ℝ) 1) crv.cont crv.cusp
  set W : ℝ → FL p q := fun t => (W₀ 0)⁻¹ * W₀ t with hWdef
  have hW : Rdr r θ (cat γ β) (Icc 0 1) W := hW₀.mul _
  have W0 : W 0 = 1 := inv_mul_cancel _
  have zon : ∀ l, ¬ On r θ l z := fun l ⟨t, ht, h⟩ => E.esc _ _ ht (h ▸ N.z_sub hz)
  have w1 := word_sub E (hW.mono (Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1)))
      isPreconnected_Icc (j := fl k) (fun t ht l hl => by
    rcases ht.2.eq_or_lt with rfl | h
    · exact absurd (mz ▸ hl) (zon l)
    · exact cell_on N (m1 t ⟨ht.1, by linarith⟩ h) hl) (x := 0) (y := 1 / 2) ⟨le_rfl, by norm_num⟩
        ⟨by norm_num, le_rfl⟩
  have w2 := word_sub E (hW.mono (Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)))
      isPreconnected_Icc (j := fl k') (fun t ht l hl => by
    rcases ht.1.eq_or_lt with rfl | h
    · exact absurd (mz ▸ hl) (zon l)
    · exact cell_on N (m2 t ⟨by linarith, ht.2⟩ h) hl) (x := 1 / 2) (y := 1) ⟨le_rfl, by norm_num⟩
        ⟨by norm_num, le_rfl⟩
  rw [W0, inv_one, one_mul] at w1
  refine ⟨⟨k, W 1, k'⟩, rfl, rfl, fun s _ => ?_, cat γ β, ⟨crv, W, hW, W0, rfl⟩, mz,
      fun t ht hne => ?_⟩
  · obtain ⟨m, h1⟩ := proj_ltr s w1
    obtain ⟨n, h2⟩ := proj_ltr s w2
    refine ⟨m, n, ?_⟩
    rw [← h1, ← h2, ← map_mul, mul_inv_cancel_left]
  · have h1 : cat γ β t ∉ Stars r Z := by
      rcases lt_or_gt_of_ne hne with h | h
      exacts [connectedComponentIn_subset _ _ (m1 t ht h), connectedComponentIn_subset _ _ (m2 t
          ht h)]
    exact ⟨fun h => h1 ⟨z, hz, Or.inl h⟩, fun y hy x u hx hu h => h1 ⟨y, hy, Or.inr ⟨x, u, hx, hu,
        h⟩⟩⟩
end
end MLC.Gr
