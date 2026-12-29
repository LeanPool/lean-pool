/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Wr5B
public import LeanPool.MandelbrotLocalConnectivity.Wr5F
public import LeanPool.MandelbrotLocalConnectivity.WyM
public import LeanPool.MandelbrotLocalConnectivity.WvG

/-!
# Waves, E5, part H: a curve that passes an obstacle has an arc over one of its sides

`C : Wy.Dsk c D r A P h`; `W ⊆ r '' A` is an obstacle with two sides `θ i < θ' i`: the two rays
land at different points of `W`, and nothing of `r '' A` is attached between them (`Wv.Side`).

* `mark_off`: near a point that is not a mark of the ray `θ`, the low strip does not meet the ray;
* `mark_end`: a curve in the strip that ends at a mark of `θ` ends in `D` over the end point of
  the ray;
* `mark_side`: a mark `v` of the first ray of a side has a mark `u` of the second ray with `u < v
  < u + 1`;
* `arc_side`: an arc whose ends are not in one component of the complement of `W` and the first
  rays goes over a side;
* **`pass`**: a curve in `D` with both ends in `A`, that does not meet `W` and passes from one
  side of the first rays to the other, has an arc over a side.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wr5
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Wy MLC.FinOrb MLC.StarRot MLC.Wv
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c : ℂ} {D A : Set ℂ} {r P : ℂ → ℂ} {h : ℝ}

/-! ## 1. The low strip near a point that is not a mark -/

/-- the low strip goes near `A` -/
lemma low_near (C : Dsk c D r A P h) {O : Set ℂ} (hO : IsOpen O) (hAO : A ⊆ O) (s : ℝ) :
    ∀ᶠ w in 𝓝[S h] (s : ℂ), P w ∈ O :=
  by
  obtain ⟨ε, e1, e2⟩ := C.ac.low O hO hAO
  have : ∀ᶠ w in 𝓝 (s : ℂ), w.im < ε :=
    (continuous_im.tendsto _).eventually_lt_const (by simpa using e1)
  filter_upwards [self_mem_nhdsWithin, this.filter_mono nhdsWithin_le_nhds] with w hw
    hw' using e2 w hw hw'

/-- the low strip does not meet `r '' A` -/
lemma low_off (C : Dsk c D r A P h) (s : ℝ) : ∀ᶠ w in 𝓝[S h] (s : ℂ), r (P w) ∉ r '' A := by
  obtain ⟨O, o1, o2, o3, o4⟩ := C.near
  filter_upwards [low_near C o1 o2 s, self_mem_nhdsWithin] with w hw hwS
  rintro ⟨a, ha, e⟩
  exact (C.ac.maps hwS).2 (o4 (o2 ha) hw e ▸ ha)

lemma im_zero {g : ℝ → ℂ} {l : Filter ℝ} {x : ℝ} (H : Tendsto g l (𝓝 (x : ℂ))) :
    Tendsto (fun s => (g s).im) l (𝓝 0) :=
  by
  have := (continuous_im.tendsto _).comp H
  rw [ofReal_im] at this; exact this

/-- **Off the marks the low strip does not meet the ray.** -/
theorem mark_off (hc : c ∈ M) (C : Dsk c D r A P h) {θ : ℝ} {z : ℂ} (hz : z ∈ r '' A)
    (l : Ld (Rb c) θ z) {s : ℝ} (hs : ¬ Rm c r P h θ s) : ∀ᶠ w in 𝓝[S h] (s : ℂ), r (P w)
    ∉ ry (Rb c) z θ := by
  obtain ⟨x, hx⟩ := C.exists_mark hc hz l
  have hx' := hx
  obtain ⟨ε, h0, g, g1, g2, g3⟩ := hx
  obtain ⟨O, o1, o2, o3, o4⟩ := C.near
  obtain ⟨ε₁, e1, e2⟩ := C.ac.low O o1 o2
  -- `s - x` is not an integer
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ > 0, ∀ n : ℤ, ρ ≤ |s - x - n| := by
    have hne : ∀ n : ℤ, s - x - n ≠ 0 := fun n hn => hs (by
      have := Rm.shift C.ac.period hx' n
      rwa [show x + (n : ℝ) = s by linarith] at this)
    exact ⟨|s - x - round (s - x)|, abs_pos.2 (hne _), fun n => round_le _ n⟩
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 ε ∧ (g t).im < ε₁ ∧ dist (g t) x < ρ / 2 :=
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 ε from Ioo_mem_nhdsGT h0).and (((im_zero
        g3).eventually_lt_const e1).and (Metric.tendsto_nhds.1 g3 _ (half_pos ρ0)))
  obtain ⟨τ, t1, t2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 e3
  have hAτ : A ⊆ O ∩ r ⁻¹' {q | Gr c q < τ} := fun a ha => ⟨o2 ha, by
    have h1 := C.fill (mem_image_of_mem r ha)
    rw [Tn.fill_eq] at h1
    change Gr c (r a) < τ
    rw [show Gr c (r a) = 0 from h1]; exact t1⟩
  have hop : IsOpen (O ∩ r ⁻¹' {q | Gr c q < τ}) := (C.holo.mono
      o3).continuousOn.isOpen_inter_preimage o1 (isOpen_lt (Delay.Gr_continuous c) continuous_const)
  filter_upwards [low_near C hop hAτ s, low_off C s, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (s : ℂ) (half_pos ρ0))] with w h1 h2 hwS h3
  rintro (h4 | ⟨t, ht, h4⟩)
  · exact h2 (h4 ▸ hz)
  have ht : 0 < t := ht
  have h5 : t < τ := by have h6 : Gr c (r (P w)) < τ := h1.2; rwa [← h4, Btt.Rb_gr hc _ ht] at h6
  obtain ⟨k1, k2, k3⟩ := t2 ⟨ht, h5⟩
  obtain ⟨m1, m2⟩ := g2 t k1
  obtain ⟨n, hn⟩ := C.fib _ m1 _ hwS (o4 (e2 _ m1 k2) h1.1 (by rw [m2, h4]))
  have h6 : ‖(s : ℂ) - x - n‖ < ρ := by
    have : (s : ℂ) - x - n = -(w - s) + (g t - x) := by rw [hn]; ring
    rw [this]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_neg, ← dist_eq_norm, ← dist_eq_norm]; linarith [mem_ball.1 h3]
  have h7 : ‖(s : ℂ) - x - n‖ = |s - x - n| :=
    by rw [← Real.norm_eq_abs, ← norm_real]; push_cast; rfl
  exact absurd (hρ n) (not_le.2 (h7 ▸ h6))

/-! ## 2. The ends of curves -/

/-- the lift of a ray in `D`, near its end -/
lemma ray_down (C : Dsk c D r A P h) {θ s : ℝ} (H : Rm c r P h θ s) {z : ℂ}
    (hz : z ∈ r '' A) (l : Ld (Rb c) θ z) :
    ∃ a ∈ A,
      r a = z ∧
        ∃ ε > 0,
          ∃ g : ℝ → ℂ,
            ContinuousOn g (Ioo (-ε) 0) ∧
              (∀ t ∈ Ioo (-ε) 0, g t ∈ S h) ∧
                Tendsto g (𝓝[<] 0) (𝓝 (s : ℂ)) ∧
                  Tendsto (fun t => P (g t)) (𝓝[<] 0) (𝓝 a) :=
  by
  obtain ⟨ε, h0, g, g1, g2, g3⟩ := H
  obtain ⟨O, o1, o2, o3, o4⟩ := C.near
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := Fl.exists_inv o1 (C.holo.mono o3) o4
  obtain ⟨a', ha', rfl⟩ := hz
  have hs : Tendsto g (𝓝[>] 0) (𝓝[S h] (s : ℂ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨g3, by filter_upwards [Ioo_mem_nhdsGT h0] with t ht using (g2 t ht).1⟩
  have h1 : Tendsto (fun t => P (g t)) (𝓝[>] 0) (𝓝 a') :=
    by
    have h2 : Tendsto (fun t => σ (Rb c θ t)) (𝓝[>] 0) (𝓝 a') :=
      by
      have :=
        ((s2.continuousOn.continuousAt (s1.mem_nhds ⟨a', o2 ha', rfl⟩)).tendsto).comp l
      rwa [s5 a' (o2 ha')] at this
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h0, hs.eventually (low_near C o1 o2 s)] with t ht h3
    rw [← (g2 t ht).2, s5 _ h3]
  have nm : ∀ t ∈ Ioo (-ε) 0, -t ∈ Ioo 0 ε := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
  exact
    ⟨a', ha', rfl, ε, h0, fun t => g (-t), g1.comp continuousOn_neg nm, fun t ht =>
      (g2 _ (nm t ht)).1, g3.comp hn, h1.comp hn⟩

/-- **A curve that ends at the mark of a ray ends over the end point of the ray.** -/
theorem mark_end (C : Dsk c D r A P h) {θ s : ℝ} (H : Rm c r P h θ s) {z a : ℂ}
    (hz : z ∈ r '' A) (l : Ld (Rb c) θ z) {k : ℝ → ℂ} {p q : ℝ} (hpq : p < q)
    (kc : ContinuousOn k (Ioo p q)) (km : ∀ t ∈ Ioo p q, k t ∈ S h)
    (kx : Tendsto k (𝓝[<] q) (𝓝 (s : ℂ))) (kP : Tendsto (fun t => P (k t)) (𝓝[<] q) (𝓝 a)) :
    r a = z := by
  obtain ⟨B, hB⟩ := C.bdd.exists_norm_le
  obtain ⟨a', ha', rfl, ε, h0, g, g1, g2, g3, g4⟩ := ray_down C H hz l
  rw [lim_uniq C.ac.h_pos C.ac.diff (fun z hz => hB _ (C.ac.maps hz).1) C.fib hpq
      (show -ε < 0 by linarith) kc g1 km g2 kx g3 kP g4]

/-- two rays with one mark have one end point -/
lemma mark_one (C : Dsk c D r A P h) {θ θ' s : ℝ} (H : Rm c r P h θ s)
    (H' : Rm c r P h θ' s) {z z' : ℂ} (hz : z ∈ r '' A) (hz' : z' ∈ r '' A)
    (l : Ld (Rb c) θ z) (l' : Ld (Rb c) θ' z') : z = z' :=
  by
  obtain ⟨a', ha', rfl, ε, h0, g, g1, g2, g3, g4⟩ := ray_down C H' hz' l'
  exact (mark_end C H hz l (show -ε < 0 by linarith) g1 g2 g3 g4).symm

/-- the two marks of a side -/
theorem mark_side (hc : c ∈ M) (C : Dsk c D r A P h) {θ θ' v : ℝ} (h1 : θ < θ')
    (h2 : θ' < θ + 1) {z z' : ℂ} (hz : z ∈ r '' A) (hz' : z' ∈ r '' A)
    (l : Ld (Rb c) θ z) (l' : Ld (Rb c) θ' z') (hne : z ≠ z') (H : Rm c r P h θ v) :
    ∃ u, Rm c r P h θ' u ∧ u < v ∧ v < u + 1 :=
  by
  obtain ⟨L, L1, L2, L3, -⟩ := marks hc C
  obtain ⟨u₀, hu₀⟩ := C.exists_mark hc hz' l'
  obtain ⟨k, hk⟩ := L1 _ _ H
  obtain ⟨j, hj⟩ := L1 _ _ hu₀
  have h3 := L2 _ _ (k - j) hj
  have h4 := L2 _ _ (k - j - 1) hj
  push_cast at h3 h4
  have h5 := L3 _ _ _ _ hk h3 (by linarith)
  have h6 := L3 _ _ _ _ h4 hk (by linarith)
  have h7 : Rm c r P h θ' (u₀ - (k - j)) := by
    have := Rm.shift C.ac.period hu₀ (j - k); push_cast at this; convert this using 1;
    ring
  have h8 : Rm c r P h θ' (u₀ - (k - j) + 1) := by
    have := Rm.shift C.ac.period h7 1
    push_cast at this; exact this
  refine
    ⟨_, h7, lt_of_le_of_ne h5 fun e => hne (mark_one C H (e ▸ h7) hz hz' l l'),
      lt_of_le_of_ne (by linarith) fun e => hne (mark_one C H (e ▸ h8) hz hz' l l')⟩

/-- **No end is between the marks of a side.** -/
theorem end_side (hc : c ∈ M) (C : Dsk c D r A P h) {W T : Set ℂ} (hW : W ⊆ r '' A)
    (hT : r '' A ⊆ T) {θ θ' u v : ℝ} (h1 : θ < θ') (h2 : θ' < θ + 1) {z z' : ℂ} (hz : z ∈ W)
    (hz' : z' ∈ W) (hWc : IsClosed W) (l : Ld (Rb c) θ z) (l' : Ld (Rb c) θ' z')
    (hd : Disjoint T (Rgn c W z z' θ θ')) (H2 : Rm c r P h θ' u) (H1 : Rm c r P h θ v)
    (h3 : u < v) (h4 : v < u + 1) {ι : Type*} {f : Filter ι} [f.NeBot] {k : ι → ℂ} {x : ℝ}
    {a : ℂ} (km : ∀ᶠ t in f, k t ∈ S h) (kx : Tendsto k f (𝓝 (x : ℂ))) (ha : a ∈ A)
    (haW : r a ∉ W) (kP : Tendsto (fun t => P (k t)) f (𝓝 a)) : x ∉ Ioo u v := fun hx =>
  by
  have h5 :=
    (tendsto_nhdsWithin_iff.2 ⟨kx, km⟩ : Tendsto k f (𝓝[S h] (x : ℂ))).eventually
      (between hc C hW hz hz' h1 h2 H2 H1 h3 h4 x hx)
  have Y := dynM hc
  have hcl : IsClosed (W ∪ (ry (Rb c) z θ ∪ ry (Rb c) z' θ')) :=
    hWc.union ((Y.ry_closed l).union (Y.ry_closed l'))
  have hrf := C.fill (mem_image_of_mem r ha)
  have ha' : r a ∈ (W ∪ (ry (Rb c) z θ ∪ ry (Rb c) z' θ'))ᶜ :=
    by
    rintro (h | (h | ⟨t, ht, h⟩) | (h | ⟨t, ht, h⟩))
    · exact haW h
    · exact haW (by rw [h]; exact hz)
    · exact Y.esc _ _ ht (h ▸ hrf)
    · exact haW (by rw [h]; exact hz')
    · exact Y.esc _ _ ht (h ▸ hrf)
  have hr : Tendsto (fun t => r (P (k t))) f (𝓝 (r a)) :=
    ((C.holo.continuousOn.continuousAt
            (C.opn.mem_nhds
              (by obtain ⟨O, -, o2, o3, -⟩ := C.near; exact o3 (o2 ha)))).tendsto).comp
      kP
  have hn :=
    (hcl.isOpen_compl.connectedComponentIn (x := r a)).mem_nhds
      (mem_connectedComponentIn ha')
  obtain ⟨t, h6, h7⟩ := (h5.and (hr.eventually hn)).exists
  have h8 : r a ∈ Rgn c W z z' θ θ' :=
    by
    unfold Rgn at h6 ⊢
    rw [connectedComponentIn_eq h6, ← connectedComponentIn_eq h7];
    exact mem_connectedComponentIn ha'
  exact disjoint_left.1 hd (hT (mem_image_of_mem r ha)) h8

/-! ## 3. The arcs -/

/-- the two sides of an obstacle: `θ i < θ' i`, the end points -/
structure Sds (c : ℂ) (W T : Set ℂ) (θ θ' : Bool → ℝ) (z z' : Bool → ℂ) : Prop where
  cl : IsClosed W
  lt : ∀ i, θ i < θ' i
  lt1 : ∀ i, θ' i < θ i + 1
  hz : ∀ i, z i ∈ W
  hz' : ∀ i, z' i ∈ W
  l : ∀ i, Ld (Rb c) (θ i) (z i)
  l' : ∀ i, Ld (Rb c) (θ' i) (z' i)
  ne : ∀ i, z i ≠ z' i
  disj : ∀ i, Disjoint T (Rgn c W (z i) (z' i) (θ i) (θ' i))

/-- the complement of the obstacle and of its first rays -/
noncomputable def Cut (c : ℂ) (W : Set ℂ) (θ : Bool → ℝ) (z : Bool → ℂ) : Set ℂ :=
  (W ∪ (ry (Rb c) (z false) (θ false) ∪ ry (Rb c) (z true) (θ true)))ᶜ

/-- an arc in the strip -/
structure Ark (A : Set ℂ) (P : ℂ → ℂ) (h : ℝ) (k : ℝ → ℂ) (p q x y : ℝ) (a b : ℂ) : Prop where
  lt : p < q
  kc : ContinuousOn k (Ioo p q)
  km : ∀ t ∈ Ioo p q, k t ∈ S h
  kx : Tendsto k (𝓝[>] p) (𝓝 (x : ℂ))
  ky : Tendsto k (𝓝[<] q) (𝓝 (y : ℂ))
  ha : a ∈ A
  hb : b ∈ A
  kP : Tendsto (fun t => P (k t)) (𝓝[>] p) (𝓝 a)
  kQ : Tendsto (fun t => P (k t)) (𝓝[<] q) (𝓝 b)

lemma Ark.rev {k : ℝ → ℂ} {p q x y : ℝ} {a b : ℂ} (K : Ark A P h k p q x y a b) :
    Ark A P h (fun t => k (-t)) (-q) (-p) y x b a :=
  by
  have n1 : ∀ t ∈ Ioo (-q) (-p), -t ∈ Ioo p q := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact
    ⟨neg_lt_neg K.lt, K.kc.comp continuousOn_neg n1, fun t ht => K.km _ (n1 t ht),
      K.ky.comp tendsto_neg_nhdsGT_neg, K.kx.comp tendsto_neg_nhdsLT_neg, K.hb, K.ha,
      K.kQ.comp tendsto_neg_nhdsGT_neg, K.kP.comp tendsto_neg_nhdsLT_neg⟩

lemma cut_mem (hc : c ∈ M) {W T : Set ℂ} {θ θ' : Bool → ℝ} {z z' : Bool → ℂ}
    (X : Sds c W T θ θ' z z') {w : ℂ} (hw : w ∈ fill c) (hW : w ∉ W) : w ∈ Cut c W θ z :=
  by
  have Y := dynM hc
  rintro (h | (h | ⟨t, ht, h⟩) | (h | ⟨t, ht, h⟩))
  · exact hW h
  · exact hW (by rw [h]; exact X.hz _)
  · exact Y.esc _ _ ht (h ▸ hw)
  · exact hW (by rw [h]; exact X.hz _)
  · exact Y.esc _ _ ht (h ▸ hw)

/-- an arc between two parts of the complement passes a mark of a first ray -/
theorem arc_mark (hc : c ∈ M) (C : Dsk c D r A P h) {W T : Set ℂ} (hW : W ⊆ r '' A)
    {θ θ' : Bool → ℝ} {z z' : Bool → ℂ} (X : Sds c W T θ θ' z z') {V₁ V₂ : Set ℂ}
    (o1 : IsOpen V₁) (o2 : IsOpen V₂) (hV : Disjoint V₁ V₂) (hc' : Cut c W θ z ⊆ V₁ ∪ V₂)
    {k : ℝ → ℂ} {p q x y : ℝ} {a b : ℂ} (K : Ark A P h k p q x y a b) (ha : r a ∈ V₁)
    (hb : r b ∈ V₂) : ∃ i, ∃ s ∈ uIcc x y, Rm c r P h (θ i) s :=
  by
  by_contra! hno
  have key : ∀ s ∈ uIcc x y, ∀ᶠ w in 𝓝[S h] (s : ℂ), r (P w) ∈ Cut c W θ z := fun s hs =>
    by
    filter_upwards [low_off C s,
      mark_off hc C (hW (X.hz false)) (X.l false) (hno false s hs),
      mark_off hc C (hW (X.hz true)) (X.l true) (hno true s hs)] with w h1 h2 h3
    rintro (h | h | h)
    exacts [h1 (hW h), h2 h, h3 h]
      -- a low box
  set J : Set ℂ := (fun s : ℝ => (s : ℂ)) '' uIcc x y with hJ
  have Jc : IsCompact J := isCompact_uIcc.image continuous_ofReal
  set O : Set ℂ := interior {w | w ∈ S h → r (P w) ∈ Cut c W θ z} with hO
  have JO : J ⊆ O := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (mem_nhdsWithin_iff_eventually.1 (key s hs))
  obtain ⟨δ, δ0, hδ⟩ := Jc.exists_thickening_subset_open isOpen_interior JO
  have Jx : Convex ℝ J :=
    by
    have := (convex_uIcc x y).linear_image (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ)
    exact this
  have Bc : Convex ℝ (thickening δ J ∩ S h) :=
    (Jx.thickening δ).inter ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt h))
  have rc : ContinuousOn (fun w => r (P w)) (S h) :=
    C.holo.continuousOn.comp C.ac.diff.continuousOn fun w hw => (C.ac.maps hw).1
  have im := Bc.isPreconnected.image _ (rc.mono inter_subset_right)
  have isub : (fun w => r (P w)) '' (thickening δ J ∩ S h) ⊆ V₁ ∪ V₂ :=
    by
    rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
    exact
      hc'
        (interior_subset (hδ h1) h2)
          -- it meets both parts
  have ent :
    ∀ (l : Filter ℝ) [l.NeBot] (s : ℝ) (e : ℂ) (V : Set ℂ),
      IsOpen V →
        s ∈ uIcc x y →
          e ∈ A →
            r e ∈ V →
              (∀ᶠ t in l, k t ∈ S h) →
                Tendsto k l (𝓝 (s : ℂ)) →
                  Tendsto (fun t => P (k t)) l (𝓝 e) →
                    ((fun w => r (P w)) '' (thickening δ J ∩ S h) ∩ V).Nonempty :=
    fun l _ s e V hV hs he hv h1 h2 h3 =>
    by
    have h4 : Tendsto (fun t => r (P (k t))) l (𝓝 (r e)) :=
      ((C.holo.continuousOn.continuousAt
              (C.opn.mem_nhds
                (by obtain ⟨O, -, o2, o3, -⟩ := C.near; exact o3 (o2 he)))).tendsto).comp
        h3
    obtain ⟨t, t1, t2, t3⟩ :=
      (h1.and
          ((h2.eventually
                (isOpen_thickening.mem_nhds (self_subset_thickening δ0 J ⟨s, hs, rfl⟩))).and
            (h4.eventually (hV.mem_nhds hv)))).exists
    exact ⟨_, ⟨_, ⟨t2, t1⟩, rfl⟩, t3⟩
  have n1 :=
    ent (𝓝[>] p) x a V₁ o1 left_mem_uIcc K.ha ha
      (by filter_upwards [Ioo_mem_nhdsGT K.lt] with t ht using K.km t ht) K.kx K.kP
  have n2 :=
    ent (𝓝[<] q) y b V₂ o2 right_mem_uIcc K.hb hb
      (by filter_upwards [Ioo_mem_nhdsLT K.lt] with t ht using K.km t ht) K.ky K.kQ
  obtain ⟨w, -, w1, w2⟩ := im V₁ V₂ o1 o2 isub n1 n2
  exact disjoint_left.1 hV w1 w2

/-- **An arc between two parts of the complement goes over a side.** -/
theorem arc_side (hc : c ∈ M) (C : Dsk c D r A P h) {W T : Set ℂ} (hW : W ⊆ r '' A)
    (hT : r '' A ⊆ T) {θ θ' : Bool → ℝ} {z z' : Bool → ℂ} (X : Sds c W T θ θ' z z')
    {V₁ V₂ : Set ℂ} (o1 : IsOpen V₁) (o2 : IsOpen V₂) (hV : Disjoint V₁ V₂)
    (hc' : Cut c W θ z ⊆ V₁ ∪ V₂) {k : ℝ → ℂ} {p q x y : ℝ} {a b : ℂ}
    (K : Ark A P h k p q x y a b) (haW : r a ∉ W) (hbW : r b ∉ W) (ha : r a ∈ V₁)
    (hb : r b ∈ V₂) :
    ∃ i u v,
      Rm c r P h (θ' i) u ∧
        Rm c r P h (θ i) v ∧ u < v ∧ v < u + 1 ∧ min x y ≤ u ∧ v ≤ max x y :=
  by
  obtain ⟨i, v, hv, H⟩ := arc_mark hc C hW X o1 o2 hV hc' K ha hb
  obtain ⟨u, H', h3, h4⟩ :=
    mark_side hc C (X.lt i) (X.lt1 i) (hW (X.hz i)) (hW (X.hz' i)) (X.l i) (X.l' i) (X.ne i)
      H
  have ny : v ≠ y := fun e =>
    hbW (by rw [mark_end C (e ▸ H) (hW (X.hz i)) (X.l i) K.lt K.kc K.km K.ky K.kQ]; exact X.hz i)
  have nx : v ≠ x := fun e =>
    haW
      (by
        have K' := K.rev
        rw [mark_end C (e ▸ H) (hW (X.hz i)) (X.l i) K'.lt K'.kc K'.km K'.ky K'.kQ];
        exact X.hz i)
  have ex :=
    end_side hc C hW hT (X.lt i) (X.lt1 i) (X.hz i) (X.hz' i) X.cl (X.l i) (X.l' i)
      (X.disj i) H' H h3 h4 (f := 𝓝[>] p)
      (by filter_upwards [Ioo_mem_nhdsGT K.lt] with t ht using K.km t ht) K.kx K.ha haW K.kP
  have ey :=
    end_side hc C hW hT (X.lt i) (X.lt1 i) (X.hz i) (X.hz' i) X.cl (X.l i) (X.l' i)
      (X.disj i) H' H h3 h4 (f := 𝓝[<] q)
      (by filter_upwards [Ioo_mem_nhdsLT K.lt] with t ht using K.km t ht) K.ky K.hb hbW K.kQ
  refine ⟨i, u, v, H', H, h3, h4, ?_, hv.2⟩
  have h5 : min x y ≤ v := hv.1
  by_contra! h6
  rcases min_choice x y with e | e <;> rw [e] at h5 h6
  · exact ex ⟨h6, lt_of_le_of_ne h5 nx.symm⟩
  · exact ey ⟨h6, lt_of_le_of_ne h5 ny.symm⟩

/-! ## 4. The arcs of a curve in `D` -/

/--
the part of a curve in `D ∖ A` between two points of `A` is an arc of the strip
-/
theorem exists_ark (C : Dsk c D r A P h) {α : ℝ → ℂ} {p q : ℝ} (hpq : p < q)
    (αc : ContinuousOn α (Icc p q)) (αD : ∀ t ∈ Ioo p q, α t ∈ D \ A)
    (hp : α p ∈ A) (hq : α q ∈ A) :
    ∃ k x y, Ark A P h k p q x y (α p) (α q) ∧ ∀ t ∈ Ioo p q, P (k t) = α t :=
  by
  set I₀ : Set ℂ := re ⁻¹' Ioo p q with hI
  have hm0 : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have αc' := αc.mono Ioo_subset_Icc_self
  obtain ⟨u, hu, e⟩ := C.ac.surj _ (αD _ hm0)
  obtain ⟨G, g1, g2, g3, -⟩ :=
    C.ac.lift I₀ ((convex_Ioo p q).linear_preimage reLm) (fun z => α z.re)
      (αc'.comp continuous_re.continuousOn fun z hz => hz) (fun z hz => αD _ hz)
      (((p + q) / 2 : ℝ) : ℂ) (by rw [hI, mem_preimage, ofReal_re]; exact hm0) u
      hu (by rw [ofReal_re]; exact e)
  have hof : ∀ s ∈ Ioo p q, ((s : ℝ) : ℂ) ∈ I₀ := fun s hs => by
    rw [hI, mem_preimage, ofReal_re]; exact hs
  set k : ℝ → ℂ := fun s => G s with hk
  have kc : ContinuousOn k (Ioo p q) :=
    g1.comp continuous_ofReal.continuousOn hof
  have km : ∀ s ∈ Ioo p q, k s ∈ S h := fun s hs => g2 (hof s hs)
  have kq : ∀ s ∈ Ioo p q, P (k s) = α s := fun s hs => by
    have := g3 _ (hof s hs); rwa [ofReal_re] at this
  have ki :
    ∀ (l : Filter ℝ) (a : ℂ),
      a ∈ A →
        (∀ᶠ t in l, t ∈ Ioo p q) →
          Tendsto α l (𝓝 a) → Tendsto (fun s => (k s).im) l (𝓝 0) :=
    fun l a ha h1 h2 =>
    by
    refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · filter_upwards [h1] with s hs using ht.trans (km s hs).1
    · obtain ⟨O', p1, p2, p3⟩ := C.ac.onto t ht
      filter_upwards [h1, h2 (p1.mem_nhds (p2 ha))] with s hs h1
      obtain ⟨v, v1, v2, v3⟩ := p3 _ h1 (αD s hs).2
      obtain ⟨i, hi⟩ := C.fib _ v1 _ (km s hs) (by rw [v3, kq s hs])
      rw [hi]; simpa using v2
  obtain ⟨B, hB⟩ := C.bdd.exists_norm_le
  have lp : Tendsto α (𝓝[>] p) (𝓝 (α p)) :=
    (αc p ⟨le_rfl, hpq.le⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsGT hpq) Ioo_subset_Icc_self))
  have lq : Tendsto α (𝓝[<] q) (𝓝 (α q)) :=
    (αc q ⟨hpq.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self))
  have ep : ∀ᶠ t in 𝓝[>] p, t ∈ Ioo p q := Ioo_mem_nhdsGT hpq
  have eq : ∀ᶠ t in 𝓝[<] q, t ∈ Ioo p q := Ioo_mem_nhdsLT hpq
  have Pp : Tendsto (fun t => P (k t)) (𝓝[>] p) (𝓝 (α p)) :=
    lp.congr' (ep.mono fun s hs => (kq s hs).symm)
  have Pq : Tendsto (fun t => P (k t)) (𝓝[<] q) (𝓝 (α q)) :=
    lq.congr' (eq.mono fun s hs => (kq s hs).symm)
  have nA : ∀ a ∈ A, ∃ z ∈ S h, P z ≠ a := fun a ha =>
    ⟨_, mid_mem C.ac.h_pos, fun h1 =>
      (C.ac.maps (mid_mem C.ac.h_pos)).2 (h1 ▸ ha)⟩
  obtain ⟨y, hy⟩ :=
    land_real C.ac.h_pos C.ac.diff (fun z hz => hB _ (C.ac.maps hz).1)
      C.ac.period (nA _ hq) hpq kc km (ki _ _ hq eq lq) Pq
  have n1 : ∀ t ∈ Ioo (-q) (-p), -t ∈ Ioo p q := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨x, hx⟩ :=
    land_real (k := fun t => k (-t)) C.ac.h_pos C.ac.diff
      (fun z hz => hB _ (C.ac.maps hz).1) C.ac.period (nA _ hp) (neg_lt_neg hpq)
      (kc.comp continuousOn_neg n1) (fun t ht => km _ (n1 t ht))
      ((ki _ _ hp ep lp).comp tendsto_neg_nhdsLT_neg)
      (Pp.comp tendsto_neg_nhdsLT_neg)
  have hx' : Tendsto k (𝓝[>] p) (𝓝 (x : ℂ)) :=
    by
    have := hx.comp (tendsto_neg_nhdsGT (a := p))
    simpa only [Function.comp_def, neg_neg] using this
  exact ⟨k, x, y, ⟨hpq, kc, km, hx', hy, hp, hq, Pp, Pq⟩, kq⟩

/-- the passage, in one direction -/
lemma pass_aux (hc : c ∈ M) (C : Dsk c D r A P h) {W T : Set ℂ} (hW : W ⊆ r '' A)
    (hT : r '' A ⊆ T) {θ θ' : Bool → ℝ} {z z' : Bool → ℂ} (X : Sds c W T θ θ' z z')
    {V₁ V₂ : Set ℂ} (o1 : IsOpen V₁) (o2 : IsOpen V₂) (hV : Disjoint V₁ V₂)
    (hc' : Cut c W θ z ⊆ V₁ ∪ V₂) {α : ℝ → ℂ} {s t : ℝ} (hst : s < t)
    (αc : ContinuousOn α (Icc s t)) (αD : MapsTo α (Icc s t) D) (hs : α s ∈ A)
    (ht : α t ∈ A) (αW : ∀ τ ∈ Icc s t, r (α τ) ∉ W) (h1 : r (α s) ∈ V₁)
    (h2 : r (α t) ∈ V₂) :
    ∃ p q,
      s ≤ p ∧
        q ≤ t ∧
          ∃ k x y,
            Ark A P h k p q x y (α p) (α q) ∧
              (∀ τ ∈ Ioo p q, P (k τ) = α τ) ∧
                ∃ i u v,
                  Rm c r P h (θ' i) u ∧
                    Rm c r P h (θ i) v ∧ u < v ∧ v < u + 1 ∧ min x y ≤ u ∧ v ≤ max x y :=
  by
  set Y : Set ℂ := D ∩ r ⁻¹' Wᶜ with hY
  have rc := C.holo.continuousOn
  have p1 : IsOpen (D ∩ r ⁻¹' V₁) := rc.isOpen_inter_preimage C.opn o1
  have p2 : IsOpen (D ∩ r ⁻¹' V₂) := rc.isOpen_inter_preimage C.opn o2
  have AD : A ⊆ D := by obtain ⟨O, -, a2, a3, -⟩ := C.near; exact a2.trans a3
  obtain ⟨p, q, a1, a2, a3, a4, ⟨a5, a5'⟩, a6, a6'⟩ :=
    crossing' (X := Y) (A := D ∩ r ⁻¹' V₁) (B := D ∩ r ⁻¹' V₂) (Z := A ∩ r ⁻¹' Wᶜ) hst p1 p2
      (disjoint_left.2 fun w h1 h2 => disjoint_left.1 hV h1.2 h2.2)
      (fun w hw =>
        (hc' (cut_mem hc X (C.fill (mem_image_of_mem r hw.1)) hw.2)).imp
          (fun h => ⟨AD hw.1, h⟩) fun h => ⟨AD hw.1, h⟩)
      (by
        have : ((↑) ⁻¹' (A ∩ r ⁻¹' Wᶜ) : Set Y) = (↑) ⁻¹' A := by ext w; exact ⟨fun h => h.1,
            fun h => ⟨h, w.property.2⟩⟩
        rw [this]; exact C.cpt.isClosed.preimage continuous_subtypeVal)
      αc (fun τ hτ => ⟨αD hτ, αW τ hτ⟩)
      ⟨⟨hs, αW s ⟨le_rfl, hst.le⟩⟩, αD ⟨le_rfl, hst.le⟩, h1⟩
      ⟨⟨ht, αW t ⟨hst.le, le_rfl⟩⟩, αD ⟨hst.le, le_rfl⟩, h2⟩
  have sub : Icc p q ⊆ Icc s t := Icc_subset_Icc a1 a3
  obtain ⟨k, x, y, K, Kq⟩ :=
    exists_ark C a2 (αc.mono sub)
      (fun τ hτ =>
        ⟨αD (sub (Ioo_subset_Icc_self hτ)), fun h =>
          a4 τ hτ ⟨h, αW _ (sub (Ioo_subset_Icc_self hτ))⟩⟩)
      a5.1 a6.1
  exact
    ⟨p, q, a1, a3, k, x, y, K, Kq,
      arc_side hc C hW hT X o1 o2 hV hc' K a5.2 a6.2 a5'.2 a6'.2⟩

/--
**A curve in `D` with both ends in `A` that passes the obstacle `W` without meeting it has an arc
over a side of `W`.** `G₁`, `G₂`: before and behind the obstacle, as in `Wv.no_pass`. The times
`s`, `t` are in any order.
-/
theorem pass (hc : c ∈ M) (C : Dsk c D r A P h) {W T G₁ G₂ : Set ℂ} (hW : W ⊆ r '' A)
    (hT : r '' A ⊆ T) {θ θ' : Bool → ℝ} {z z' : Bool → ℂ} (X : Sds c W T θ θ' z z')
    (sep :
      ∀ D',
        IsPreconnected D' →
          Disjoint D' (W ∪ (ry (Rb c) (z false) (θ false) ∪ ry (Rb c) (z true) (θ true))) →
            (D' ∩ G₁).Nonempty → D' ⊆ G₂)
    {α : ℝ → ℂ} {s t : ℝ} (αc : ContinuousOn α (uIcc s t)) (αD : MapsTo α (uIcc s t) D)
    (hs : α s ∈ A) (ht : α t ∈ A) (αW : ∀ τ ∈ uIcc s t, r (α τ) ∉ W) (h1 : r (α s) ∈ G₁)
    (h2 : r (α t) ∉ G₂) :
    ∃ p q,
      min s t ≤ p ∧
        q ≤ max s t ∧
          ∃ k x y,
            Ark A P h k p q x y (α p) (α q) ∧
              (∀ τ ∈ Ioo p q, P (k τ) = α τ) ∧
                ∃ i u v,
                  Rm c r P h (θ' i) u ∧
                    Rm c r P h (θ i) v ∧ u < v ∧ v < u + 1 ∧ min x y ≤ u ∧ v ≤ max x y :=
  by
  have Y := dynM hc
  have co : IsOpen (Cut c W θ z) :=
    (X.cl.union ((Y.ry_closed (X.l _)).union (Y.ry_closed (X.l _)))).isOpen_compl
  set V₁ : Set ℂ :=
    {w | w ∈ Cut c W θ z ∧ (connectedComponentIn (Cut c W θ z) w ∩ G₁).Nonempty} with hV₁
  set V₂ : Set ℂ :=
    {w | w ∈ Cut c W θ z ∧ ¬(connectedComponentIn (Cut c W θ z) w ∩ G₁).Nonempty} with hV₂
  have op :
    ∀ q : Set ℂ → Prop,
      IsOpen {w | w ∈ Cut c W θ z ∧ q (connectedComponentIn (Cut c W θ z) w)} :=
    fun q => by
    refine isOpen_iff_mem_nhds.2 fun w hw => ?_
    filter_upwards [(co.connectedComponentIn (x := w)).mem_nhds
        (mem_connectedComponentIn hw.1)] with
      w' hw'
    exact ⟨connectedComponentIn_subset _ _ hw', by rw [← connectedComponentIn_eq hw']; exact hw.2⟩
  have o1 : IsOpen V₁ := op fun S => (S ∩ G₁).Nonempty
  have o2 : IsOpen V₂ := op fun S => ¬(S ∩ G₁).Nonempty
  have hV : Disjoint V₁ V₂ := disjoint_left.2 fun w h1 h2 => h2.2 h1.2
  have hc' : Cut c W θ z ⊆ V₁ ∪ V₂ := fun w hw =>
    (em _).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  have e1 : r (α s) ∈ V₁ :=
    by
    have := cut_mem hc X (C.fill (mem_image_of_mem r hs)) (αW s left_mem_uIcc)
    exact ⟨this, _, mem_connectedComponentIn this, h1⟩
  have e2 : r (α t) ∈ V₂ :=
    by
    have := cut_mem hc X (C.fill (mem_image_of_mem r ht)) (αW t right_mem_uIcc)
    exact
      ⟨this, fun h =>
        h2
          (sep _ isPreconnected_connectedComponentIn
            (disjoint_left.2 fun w hw => connectedComponentIn_subset _ _ hw) h
            (mem_connectedComponentIn this))⟩
  rcases lt_trichotomy s t with hst | hst | hst
  · rw [uIcc_of_le hst.le] at αc αD αW
    rw [min_eq_left hst.le, max_eq_right hst.le]
    exact pass_aux hc C hW hT X o1 o2 hV hc' hst αc αD hs ht αW e1 e2
  · exact (disjoint_left.1 hV e1 (hst ▸ e2)).elim
  · rw [uIcc_of_ge hst.le] at αc αD αW
    rw [min_eq_right hst.le, max_eq_left hst.le]
    exact pass_aux hc C hW hT X o2 o1 hV.symm (by rwa [union_comm]) hst αc αD ht hs αW e2 e1

end MLC.Wr5
