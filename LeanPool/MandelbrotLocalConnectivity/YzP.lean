/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzO

/-! # The motion of the plane (`exists_ext`) and transport

Paper proof: `notes-review/Yoccoz-proof.md`, 9.0 and 10.1.
* `exists_ext`: the moving graph `E_s` extends to a motion of the plane over `U` (Słodkowski's
  theorem, after a Riemann map of `U`);
* `Ext.G_iff`: it maps `G_j(c₀)` to `G_j(c)`, `j ≤ s`;
* `Ext.trans`: **"`p(c)` and `q(c)` are in the same component of the complement of the moving set"
  does not depend on `c`**;
* `isClosed_E0`, `isClosed_G`, `Base.open_not`: the graphs are closed, also in the parameter. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Pseudo (Lands)

variable {Θ : Finset ℝ} {W U : Set ℂ} {α : ℂ → ℂ} {c c₀ d : ℂ} {s n j : ℕ} {φ φ' t : ℝ}

lemma Mot.congr {h h' : ℂ → ℂ → ℂ} (h0 : c₀ ∈ U)
    (hW : ∀ z ∈ E Θ s c₀, f c₀ z ∈ E Θ s c₀)
    (hΘ : ∀ θ ∈ Θ, ∀ t : ℝ, 0 < t → dyr Yb c₀ θ t ∈ E Θ s c₀)
    (hα : α c₀ ∈ E Θ s c₀) (M : Mot Θ α U c₀ s h)
    (e : ∀ c ∈ U, ∀ z ∈ E Θ s c₀, h' c z = h c z) : Mot Θ α U c₀ s h'
    where
  start z hz := (e c₀ h0 z hz).trans (M.start z hz)
  hol z hz := (M.hol z hz).congr fun c hc => e c hc z hz
  inj c hc := (M.inj c hc).congr fun z hz => (e c hc z hz).symm
  img c hc := (image_congr fun z hz => e c hc z hz).trans (M.img c hc)
  dyn c hc z
    hz := by rw [e c hc _ (hW z hz), e c hc z hz]; exact M.dyn c hc z hz
  lev c hc z hz := by rw [e c hc z hz]; exact M.lev c hc z hz
  top c hc φ t
    ht := by
    rw [e c hc _ (lev_E (by rwa [top_gr hYb ((M.low c₀ h0).trans_le ht)]))];
    exact M.top c hc φ t ht
  ray c hc θ hθ t
    ht := by rw [e c hc _ (hΘ θ hθ t ht)]; exact M.ray c hc θ hθ t ht
  al c hc := by rw [e c hc _ hα]; exact M.al c hc
  low := M.low

/-- **the motion of the plane over `U`**: `ψ` is a Riemann map of `U`, `ψ c₀ = 0` -/
structure Ext (Θ : Finset ℝ) (α : ℂ → ℂ) (U : Set ℂ) (c₀ : ℂ) (s : ℕ) (ψ : ℂ → ℂ)
    (N : Transport.Motion) : Prop where
  opn : IsOpen U
  conn : IsPreconnected U
  mem : c₀ ∈ U
  diff : DifferentiableOn ℂ ψ U
  inj : InjOn ψ U
  img : ψ '' U = ball 0 1
  zero : ψ c₀ = 0
  mot : Mot Θ α U c₀ s fun c z => N.H (ψ c) z

/-- **Słodkowski's theorem for the moving graph** -/
theorem exists_ext (B : Base Θ W α) (hUW : U ⊆ W) (hU : IsOpen U) (hs : IsSimplyConnected U)
    (hn : U ≠ univ) (h0 : c₀ ∈ U) (hv : ∀ j < s, ∀ c ∈ U, c ∉ E Θ j c) :
    ∃ ψ N, Ext Θ α U c₀ s ψ N :=
  by
  obtain ⟨h, M⟩ := exists_mot B hUW hU hs h0 s hv
  obtain ⟨φ, hφ⟩ := riem Tn.hyps.riem hU hs hn h0
  obtain ⟨ψ, h1, h2, hψφ, h3⟩ := hφ.exists_inv
  have hm : ∀ w ∈ ball (0 : ℂ) 1, φ w ∈ U := fun w hw => hφ.image ▸ mem_image_of_mem φ hw
  have hψm : ∀ c ∈ U, ψ c ∈ ball (0 : ℂ) 1 := fun c hc => h2 hc
  have hz0 : ψ c₀ = 0 := by rw [← hφ.zero]; exact hψφ 0 (mem_ball_self one_pos)
  have I : Slod.IsMot (E Θ s c₀) fun w z => h (φ w) z :=
    ⟨fun z hz => by rw [hφ.zero]; exact M.start z hz, fun z hz =>
      (M.hol z hz).comp hφ.diff hm, fun w hw => M.inj _ (hm w hw)⟩
  obtain ⟨N, hN⟩ := Slod.exists_motion (Near.schottky Uz.planeUnif) I
  have hc₀ := hUW h0
  refine
    ⟨ψ, N, hU, hs.isPathConnected.isConnected.isPreconnected, h0, h1, fun a ha b hb e => by
      rw [← h3 a ha, e, h3 b hb], ?_, hz0, ?_⟩
  · exact
      Subset.antisymm (by rintro _ ⟨c, hc, rfl⟩; exact hψm c hc) fun w hw =>
        ⟨φ w, hm w hw, hψφ w hw⟩
  · exact
      M.congr h0 (fun z hz => B.E_f hc₀ hz)
        (fun θ hθ t ht => B.nm_E hc₀ ⟨ht, Or.inr ⟨θ, hθ, 0, by simp⟩⟩ s) (B.al_E hc₀ s)
        fun c hc z hz => by
        show N.H (ψ c) z = _
        rw [hN _ (hψm c hc) z hz, h3 c hc]

namespace Ext
variable {ψ : ℂ → ℂ} {N : Transport.Motion} (X : Ext Θ α U c₀ s ψ N)
include X

lemma ball (hc : c ∈ U) : ψ c ∈ ball (0 : ℂ) 1 := X.img ▸ mem_image_of_mem ψ hc

lemma id_at (z : ℂ) : N.H (ψ c₀) z = z := by rw [X.zero]; exact N.start z

/-- holomorphic in the parameter -/
lemma hol (z : ℂ) : DifferentiableOn ℂ (fun c => N.H (ψ c) z) U :=
  (N.hol z).comp X.diff fun _ hc => X.ball hc

lemma cont {q p : ℂ → ℂ} {V : Set ℂ} (hq : ContinuousOn q V) (hp : ContinuousOn p V)
    (hqU : MapsTo q V U) : ContinuousOn (fun c => N.H (ψ (q c)) (p c)) V :=
  N.cont.comp (f := fun c => (ψ (q c), p c)) ((X.diff.continuousOn.comp hq hqU).prodMk hp)
    fun _ hc => ⟨X.ball (hqU hc), mem_univ _⟩

lemma cont' {p : ℂ → ℂ} (hp : ContinuousOn p U) :
    ContinuousOn (fun c => N.H (ψ c) (p c)) U :=
  X.cont continuousOn_id hp fun _ h => h

lemma cont_inv {p : ℂ → ℂ} (hp : ContinuousOn p U) :
    ContinuousOn (fun c => (N.H (ψ c)).symm (p c)) U :=
  N.cont_symm.comp (f := fun c => (ψ c, p c)) (X.diff.continuousOn.prodMk hp) fun _ hc =>
    ⟨X.ball hc, mem_univ _⟩

/-- the points off the moving set stay off -/
lemma E_iff (hc : c ∈ U) {z : ℂ} : N.H (ψ c) z ∈ E Θ s c ↔ z ∈ E Θ s c₀ := by
  constructor
  · intro h
    rw [← X.mot.img c hc] at h
    obtain ⟨w, hw, e⟩ := h
    exact (N.H (ψ c)).injective e ▸ hw
  · exact fun h => X.mot.img c hc ▸ mem_image_of_mem _ h

lemma iter (B : Base Θ W α) (hUW : U ⊆ W) (hc : c ∈ U) {z : ℂ} (hz : z ∈ E Θ s c₀) :
    ∀ j, (f c₀)^[j] z ∈ E Θ s c₀ ∧ N.H (ψ c) ((f c₀)^[j] z) = (f c)^[j] (N.H (ψ c) z)
  | 0 => ⟨hz, rfl⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := iter B hUW hc hz j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h2]
    exact ⟨B.E_f (hUW X.mem) h1, X.mot.dyn c hc _ h1⟩

lemma G0_iff (B : Base Θ W α) (hUW : U ⊆ W) (hc : c ∈ U) {z : ℂ} (hz : z ∈ E Θ s c₀) :
    N.H (ψ c) z ∈ G0 Θ c ↔ z ∈ G0 Θ c₀ :=
  by
  have hl := X.mot.lev c hc z hz
  have hc₀ := hUW X.mem
  constructor
  · rintro (h | ⟨θ, hθ, ⟨t, ht, h⟩ | h⟩)
    · exact Or.inl (hl.symm.trans h)
    · refine Or.inr ⟨θ, hθ, Or.inl ⟨t, ht, (N.H (ψ c)).injective ?_⟩⟩
      rw [h]; exact (X.mot.ray c hc θ hθ t ht.1).symm
    · refine Or.inr ⟨θ, hθ, Or.inr ?_⟩
      have h1 : z = α c₀ :=
        (N.H (ψ c)).injective
          (by rw [h.unique (B.land c (hUW hc) θ hθ).2]; exact (X.mot.al c hc).symm)
      rw [h1]; exact (B.land c₀ hc₀ θ hθ).2
  · rintro (h | ⟨θ, hθ, ⟨t, ht, rfl⟩ | h⟩)
    · exact Or.inl (hl.trans h)
    · exact Or.inr ⟨θ, hθ, Or.inl ⟨t, ht, X.mot.ray c hc θ hθ t ht.1⟩⟩
    · refine Or.inr ⟨θ, hθ, Or.inr ?_⟩
      rw [h.unique (B.land c₀ hc₀ θ hθ).2, show N.H (ψ c) (α c₀) = α c from X.mot.al c hc];
      exact (B.land c (hUW hc) θ hθ).2

/-- **the graphs move to the graphs** -/
theorem G_iff (B : Base Θ W α) (hUW : U ⊆ W) (hc : c ∈ U) (hj : j ≤ s) {z : ℂ} :
    N.H (ψ c) z ∈ G Θ j c ↔ z ∈ G Θ j c₀ :=
  by
  by_cases hz : z ∈ E Θ s c₀
  · obtain ⟨h1, h2⟩ := X.iter B hUW hc hz j
    change (f c)^[j] _ ∈ G0 Θ c ↔ (f c₀)^[j] z ∈ G0 Θ c₀
    rw [← h2]; exact X.G0_iff B hUW hc h1
  · exact
      ⟨fun h => (hz ((X.E_iff hc).1 (B.E_mono (hUW hc) hj (G_sub_E h)))).elim, fun h =>
        (hz (B.E_mono (hUW X.mem) hj (G_sub_E h))).elim⟩

omit X in
/-- the image of a component -/
lemma comp_iff {A : ℂ → Set ℂ} (hA : ∀ z, N.H (ψ c) z ∈ A c ↔ z ∈ A c₀) {x y : ℂ}
    (hy : y ∉ A c₀) :
    N.H (ψ c) x ∈ connectedComponentIn (A c)ᶜ (N.H (ψ c) y) ↔
      x ∈ connectedComponentIn (A c₀)ᶜ y :=
  by
  have h1 : N.H (ψ c) '' (A c₀)ᶜ = (A c)ᶜ :=
    by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩ h; exact hz ((hA z).1 h)
    · intro h;
      exact
        ⟨(N.H (ψ c)).symm w, fun h2 =>
          h (by have := (hA _).2 h2; rwa [Homeomorph.apply_symm_apply] at this),
          Homeomorph.apply_symm_apply _ _⟩
  rw [← h1, ← Homeomorph.image_connectedComponentIn (N.H (ψ c)) (show y ∈ (A c₀)ᶜ from hy)]
  exact ⟨fun ⟨z, hz, e⟩ => (N.H (ψ c)).injective e ▸ hz, fun h => mem_image_of_mem _ h⟩

/-- a point that moves off the moving set, seen at `c₀`, stays in one component -/
lemma pull_conn {A : ℂ → Set ℂ} (hA : ∀ c ∈ U, ∀ z, N.H (ψ c) z ∈ A c ↔ z ∈ A c₀)
    {V : Set ℂ} (hV : V ⊆ U) (hVc : IsPreconnected V) {p : ℂ → ℂ} (hp : ContinuousOn p V)
    (hpA : ∀ c ∈ V, p c ∉ A c) {c₁ c₂ : ℂ} (h1 : c₁ ∈ V) (h2 : c₂ ∈ V) :
    connectedComponentIn (A c₀)ᶜ ((N.H (ψ c₁)).symm (p c₁)) =
      connectedComponentIn (A c₀)ᶜ ((N.H (ψ c₂)).symm (p c₂)) :=
  by
  have hc : ContinuousOn (fun c => (N.H (ψ c)).symm (p c)) V :=
    N.cont_symm.comp (f := fun c => (ψ c, p c)) ((X.diff.continuousOn.mono hV).prodMk hp)
      fun c hc => ⟨X.ball (hV hc), mem_univ _⟩
  have h3 := hVc.image _ hc
  have h4 : (fun c => (N.H (ψ c)).symm (p c)) '' V ⊆ (A c₀)ᶜ :=
    by
    rintro _ ⟨c, hc, rfl⟩ h
    have := (hA c (hV hc) _).2 h
    rw [Homeomorph.apply_symm_apply] at this
    exact hpA c hc this
  exact
    connectedComponentIn_eq
      (h3.subset_connectedComponentIn (mem_image_of_mem _ h1) h4 (mem_image_of_mem _ h2))

/-- **transport** -/
theorem trans {A : ℂ → Set ℂ} (hA : ∀ c ∈ U, ∀ z, N.H (ψ c) z ∈ A c ↔ z ∈ A c₀) {V : Set ℂ}
    (hV : V ⊆ U) (hVc : IsPreconnected V) {p q : ℂ → ℂ} (hp : ContinuousOn p V)
    (hq : ContinuousOn q V) (hpA : ∀ c ∈ V, p c ∉ A c) (hqA : ∀ c ∈ V, q c ∉ A c)
    {c₁ c₂ : ℂ} (h1 : c₁ ∈ V) (h2 : c₂ ∈ V)
    (h : p c₁ ∈ connectedComponentIn (A c₁)ᶜ (q c₁)) :
    p c₂ ∈ connectedComponentIn (A c₂)ᶜ (q c₂) :=
  by
  have e1 := X.pull_conn hA hV hVc hp hpA h1 h2
  have e2 := X.pull_conn hA hV hVc hq hqA h1 h2
  have off : ∀ {r : ℂ → ℂ}, (∀ c ∈ V, r c ∉ A c) → ∀ c ∈ V, (N.H (ψ c)).symm (r c) ∉ A c₀ :=
    fun hr c hc h =>
    hr c hc (by have := (hA c (hV hc) _).2 h; rwa [Homeomorph.apply_symm_apply] at this)
  have k1 := comp_iff (hA c₁ (hV h1)) (x := (N.H (ψ c₁)).symm (p c₁)) (off hqA c₁ h1)
  have k2 := comp_iff (hA c₂ (hV h2)) (x := (N.H (ψ c₂)).symm (p c₂)) (off hqA c₂ h2)
  simp only [Homeomorph.apply_symm_apply] at k1 k2
  rw [k2, ← e2, connectedComponentIn_eq (k1.1 h), e1]
  exact mem_connectedComponentIn (off hpA c₂ h2)

/-- transport for the pieces -/
theorem trans_P (B : Base Θ W α) (hUW : U ⊆ W) (hj : j ≤ s) {V : Set ℂ} (hV : V ⊆ U)
    (hVc : IsPreconnected V) {p q : ℂ → ℂ} (hp : ContinuousOn p V) (hq : ContinuousOn q V)
    (hpA : ∀ c ∈ V, p c ∉ G Θ j c) (hqA : ∀ c ∈ V, q c ∉ G Θ j c) {c₁ c₂ : ℂ} (h1 : c₁ ∈ V)
    (h2 : c₂ ∈ V) (h : p c₁ ∈ P Θ j c₁ (q c₁)) : p c₂ ∈ P Θ j c₂ (q c₂) :=
  X.trans (A := G Θ j) (fun _ hc _ => X.G_iff B hUW hc hj) hV hVc hp hq hpA hqA h1 h2 h

end Ext

/-! ### The graphs are closed -/

/-- a ray at `α` with its end is an arc -/
lemma Base.arc_cont (B : Base Θ W α) (hc : c ∈ W) {θ : ℝ} (hθ : θ ∈ Θ) :
    ContinuousOn (Pseudo.withEnd (α c) (dyr Yb c θ)) (Icc 0 1) := fun t ht =>
  by
  obtain ⟨h1, h2⟩ := B.land c hc θ hθ
  rcases ht.1.eq_or_lt with rfl | h
  · rw [ContinuousWithinAt, Pseudo.withEnd_zero]
    refine Tendsto.mono_left ?_ (nhdsWithin_mono 0 (Icc_subset_Ici_self))
    rw [← insert_Ioi, nhdsWithin_insert, tendsto_sup]
    refine
      ⟨tendsto_pure_left.2 fun O hO => by
          rw [Pseudo.withEnd_zero]
          exact mem_of_mem_nhds hO,
        h2.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht using
      (Pseudo.withEnd_ne _ _ (ne_of_gt ht)).symm
  · refine
      (((h1.ray le_rfl).cont.continuousAt (Ioi_mem_nhds h)).congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds h] with t ht using
      (Pseudo.withEnd_ne _ _ (ne_of_gt ht)).symm

lemma Base.closed_G0 (B : Base Θ W α) (hc : c ∈ W) : IsClosed (G0 Θ c) :=
  by
  have e :
    G0 Θ c = {w | Gr c w = 1} ∪ ⋃ θ ∈ Θ, Pseudo.withEnd (α c) (dyr Yb c θ) '' Icc 0 1 :=
    by
    ext w
    simp only [G0, mem_union, mem_ofPred_eq, mem_iUnion]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨θ, hθ, ⟨t, ht, rfl⟩ | h⟩
      · exact ⟨θ, hθ, t, ⟨ht.1.le, ht.2⟩, Pseudo.withEnd_ne _ _ ht.1.ne'⟩
      · refine ⟨θ, hθ, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [Pseudo.withEnd_zero]
        exact (h.unique (B.land c hc θ hθ).2).symm
    · rintro ⟨θ, hθ, t, ht, rfl⟩
      rcases ht.1.eq_or_lt with rfl | h
      · exact ⟨θ, hθ, Or.inr (by rw [Pseudo.withEnd_zero]; exact (B.land c hc θ hθ).2)⟩
      · exact ⟨θ, hθ, Or.inl ⟨t, ⟨h, ht.2⟩, Pseudo.withEnd_ne _ _ h.ne'⟩⟩
  rw [e]
  refine
    (isClosed_eq (Delay.Gr_continuous c) continuous_const).union
      (isClosed_biUnion_finset fun θ hθ =>
        (isCompact_Icc.image_of_continuousOn (B.arc_cont hc hθ)).isClosed)

lemma iter_cont (c : ℂ) (n : ℕ) : Continuous (f c)^[n] := (Pseudo.f_iter_diff c n).continuous
lemma iter_cont' (n : ℕ) {p : ℂ → ℂ} (hp : Continuous p) : Continuous fun c => (f c)^[n] (p c) :=
  (continuous_iff_continuousAt.2 fun x => (iter_an n x).continuousAt).comp (continuous_id.prodMk hp)

/-- **off the graph is an open condition in the parameter** -/
lemma Base.open_not (B : Base Θ W α) {p : ℂ → ℂ} (hp : ContinuousOn p W) :
    IsOpen {c | c ∈ W ∧ p c ∉ G0 Θ c} :=
  by
  refine isOpen_iff_mem_nhds.2 fun c₀ ⟨hc₀, h0⟩ => ?_
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 B.opn c₀ hc₀
  obtain ⟨ψ, N, X⟩ :=
    exists_ext (s := 0) B hrW isOpen_ball
      ((convex_ball c₀ r).isSimplyConnected ⟨c₀, mem_ball_self hr⟩)
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ isBounded_ball)) (mem_ball_self hr)
      (by simp)
  have h1 := (X.cont_inv (hp.mono hrW)).continuousAt (ball_mem_nhds c₀ hr)
  have h2 : (N.H (ψ c₀)).symm (p c₀) = p c₀ := by rw [Homeomorph.symm_apply_eq]; exact (X.id_at
      _).symm
  filter_upwards [ball_mem_nhds c₀ hr,
    h1.preimage_mem_nhds
      ((B.closed_G0 hc₀).isOpen_compl.mem_nhds (by rw [h2]; exact h0))] with
    c hc h3
  refine ⟨hrW hc, fun h => h3 ?_⟩
  have :=
    (X.G_iff B hrW hc le_rfl (z := (N.H (ψ c)).symm (p c))).1
      (by rw [Homeomorph.apply_symm_apply]; exact h)
  exact this

lemma Base.open_off (B : Base Θ W α) (n : ℕ) : IsOpen {c | c ∈ W ∧ c ∉ G Θ n c} :=
  B.open_not (iter_cont' n continuous_id).continuousOn

end MLC.Yoc
