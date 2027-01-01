/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SdD
public import LeanPool.MandelbrotLocalConnectivity.NcR
public import LeanPool.MandelbrotLocalConnectivity.SdB
public import Mathlib.Topology.Order.ExtendFrom

/-!
# The word of a side class, and the disjoint realization

`notes-review/AL-blueprint-A.md`, section 4 (R1), (R2), package B2.

* `Words`: readers `R e` of `Θ ∘ P e` on the strips. Near a side a reader is constant: `g e n`.
  `exists_words`.
* `SC.wd`, `SC.cl`: the word and the class of a side class. `inC_of`: **each curve in the strip
  from one side to the other, that lands off the cusps, has this class in the plane of the
  polynomial.**
* `cl_rel`: the class depends on the side class up to deck transformations only, and is reversed
  with it. `cl_trv`, `trv_of`: trivial classes correspond (the second one if the strip with its
  reader is embedded).
* `real`: **disjoint realization.** Pairwise unrelated nontrivial side classes with rectangles of
  width `W > 2` give disjoint rectangles of width `W / 2 - 1` in the plane, for each class and for
  its reverse.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

namespace MLC.Nc
variable {p q : ℕ} [NeZero p] [NeZero q] {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ}

/-- the class of the reversed curve -/
def Cl.rev (σ : Cl p q) : Cl p q := ⟨σ.k', σ.w⁻¹, σ.k⟩

omit [NeZero p] [NeZero q] in
@[simp] lemma Cl.rev_rev (σ : Cl p q) : σ.rev.rev = σ := by simp [Cl.rev]

omit [NeZero p] [NeZero q] in
theorem InC.rev {γ : ℝ → ℂ} {σ : Cl p q} (h : InC r K a θ γ σ) :
    InC r K a θ (fun t => γ (1 - t)) σ.rev :=
  by
  obtain ⟨C, W, h1, h2, h3⟩ := h
  have hc : ContinuousOn (fun t : ℝ => 1 - t) (Icc 0 1) := by fun_prop
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine
    ⟨⟨C.cont.comp hc hm, by simpa [Cl.rev] using C.stop, by simpa [Cl.rev] using C.start,
        fun t ht => C.cusp _ (hm ht), fun t ht =>
        C.off _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩,
      fun t => σ.w⁻¹ * W (1 - t), (h1.comp hc hm).mul _, by simp [h3], by simp [h2, Cl.rev]⟩
end MLC.Nc

namespace MLC.Sd
open MLC.CanonProof MLC.Funnel MLC.CoverFacts MLC.Nc MLC.StarRot MLC.Prim MLC.Surf MLC.Pw

/-- what is constant near each point of an interval is constant near the interval -/
lemma const_side {α : Type*} {h : ℝ} (hh : 0 < h) (f : ℂ → α) {I : Set ℝ}
    (hI : IsPreconnected I) (hne : I.Nonempty)
    (H : ∀ y ∈ I, ∃ v, ∀ᶠ z in 𝓝[S h] (y : ℂ), f z = v) :
    ∃ v, ∀ y ∈ I, ∀ᶠ z in 𝓝[S h] (y : ℂ), f z = v :=
  by
  have h1 : ∀ y ∈ I, ∃ v, ∃ δ > 0, ∀ z ∈ ball (y : ℂ) δ ∩ S h, f z = v := fun y hy =>
    by
    obtain ⟨v, hv⟩ := H y hy
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 hv
    exact ⟨v, δ, hδ, fun z hz => h2 hz⟩
  obtain ⟨y₀, hy₀⟩ := hne
  have : Nonempty α := ⟨(h1 y₀ hy₀).choose⟩
  choose! v δ hδ h2 using h1
  have h3 : ∀ y ∈ I, ∀ᶠ y' in 𝓝[I] y, v y = v y' := fun y hy =>
    by
    filter_upwards [inter_mem_nhdsWithin I (ball_mem_nhds y (hδ y hy))] with y' hy'
    have := real_neBot hh y'
    have h4 : (y' : ℂ) ∈ ball (y : ℂ) (δ y) := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real]; exact hy'.2
    have h8 : ball (y : ℂ) (δ y) ∩ (ball (y' : ℂ) (δ y') ∩ S h) ∈ 𝓝[S h] (y' : ℂ) :=
      inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds h4))
        (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (y' : ℂ) (hδ y' hy'.1)))
          self_mem_nhdsWithin)
    obtain ⟨z, h5, h6, h7⟩ := (𝓝[S h] (y' : ℂ)).nonempty_of_mem h8
    exact (h2 y hy z ⟨h5, h7⟩).symm.trans (h2 y' hy'.1 z ⟨h6, h7⟩)
  have h4 : ∀ y ∈ I, v y = v y₀ := fun y hy =>
    hI.induction₂ (fun y y' => v y = v y') h3 (fun _ _ _ _ _ _ a b => a.trans b)
      (fun _ _ _ _ a => a.symm) hy hy₀
  refine ⟨v y₀, fun y hy => ?_⟩
  filter_upwards [inter_mem_nhdsWithin (S h) (ball_mem_nhds (y : ℂ) (hδ y hy))] with z hz
  rw [← h4 y hy]; exact h2 y hy z ⟨hz.2, hz.1⟩

/-- a reader inside the interval, constant near the ends, gives the word -/
lemma wd_of {p q : ℕ} {r : ℝ → ℝ → ℂ} {θ : Pt p q → ℝ} {γ : ℝ → ℂ} {W₀ : ℝ → FL p q}
    (h : Rdr r θ γ (Ioo 0 1) W₀) {v w : FL p q} (h0 : ∀ᶠ y in 𝓝[>] (0 : ℝ), W₀ y = v)
    (h1 : ∀ᶠ y in 𝓝[<] (1 : ℝ), W₀ y = w) (n0 : ∀ l, ¬On r θ l (γ 0))
    (n1 : ∀ l, ¬On r θ l (γ 1)) : Wd r θ γ (v⁻¹ * w) := by
  classical
  let W : ℝ → FL p q := fun y => if y = 0 then 1 else if y = 1 then v⁻¹ * w else v⁻¹ * W₀ y
  have W0 : W 0 = 1 := by simp [W]
  have W1 : W 1 = v⁻¹ * w := by simp [W]
  have Wy : ∀ y ∈ Ioo (0 : ℝ) 1, W y = v⁻¹ * W₀ y := fun y hy => by
    simp [W, hy.1.ne', hy.2.ne]
  refine ⟨W, fun y hy => ?_, W0, W1⟩
  rcases hy.1.eq_or_lt with rfl | hy0
  · refine ⟨1, ?_⟩
    obtain ⟨δ, h4, h5⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (inter_mem (Ioo_mem_nhdsGT one_pos) h0)
    filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1) (Iio_mem_nhds h4)] with y hy
    refine ⟨fun l hl => absurd hl (n0 l), fun _ => ?_⟩
    rcases hy.1.1.eq_or_lt with h6 | h6
    · rw [← h6, W0]
    · obtain ⟨h7, h8⟩ := h5 ⟨h6, hy.2⟩
      rw [Wy y h7, h8, inv_mul_cancel]
  rcases hy.2.eq_or_lt with rfl | hy1
  · refine ⟨v⁻¹ * w, ?_⟩
    obtain ⟨δ, h4, h5⟩ :=
      mem_nhdsLT_iff_exists_Ioo_subset.1 (inter_mem (Ioo_mem_nhdsLT one_pos) h1)
    filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1) (Ioi_mem_nhds h4)] with y hy
    refine ⟨fun l hl => absurd hl (n1 l), fun _ => ?_⟩
    rcases hy.1.2.eq_or_lt with h6 | h6
    · rw [h6, W1]
    · obtain ⟨h7, h8⟩ := h5 ⟨hy.2, h6⟩
      rw [Wy y h7, h8]
  · obtain ⟨g, hg⟩ := (h.mul v⁻¹) y ⟨hy0, hy1⟩
    refine ⟨g, ?_⟩
    rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hy0 hy1)]
    rw [nhdsWithin_eq_nhds.2 (Ioo_mem_nhds hy0 hy1)] at hg
    filter_upwards [hg, Ioo_mem_nhds hy0 hy1] with y' h4 h5
    rw [Wy y' h5]; exact h4

/-- a continuous curve in the open interval with limits, extended to the closed interval -/
lemma ext_of {G : ℝ → ℂ} (h : ContinuousOn G (Ioo 0 1)) {u v : ℂ}
    (h0 : Tendsto G (𝓝[>] 0) (𝓝 u)) (h1 : Tendsto G (𝓝[<] 1) (𝓝 v)) :
    ∃ γ : ℝ → ℂ,
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = u ∧ γ 1 = v ∧ ∀ y ∈ Ioo (0 : ℝ) 1, γ y = G y :=
  ⟨extendFrom (Ioo 0 1) G, continuousOn_Icc_extendFrom_Ioo h h0 h1,
    eq_lim_at_left_extendFrom_Ioo one_pos h0, eq_lim_at_right_extendFrom_Ioo one_pos h1,
    fun y hy => extendFrom_eq (subset_closure hy) (h y hy).tendsto⟩

variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ} {U : Set ℂ} {C : ZMod p → Set ℂ} {Θ : ℂ → ℂ}
  {P : ZMod p → ℂ → ℂ} {h : ZMod p → ℝ} {x : ZMod p → ℤ → ℝ} {pt : ZMod p → ℤ → Pt p q}

/-- readers of the strips, and their values near the sides -/
structure Words (r : ℝ → ℝ → ℂ) (θ : Pt p q → ℝ) (Θ : ℂ → ℂ) (P : ZMod p → ℂ → ℂ)
    (h : ZMod p → ℝ) (x : ZMod p → ℤ → ℝ) (R : ZMod p → ℂ → FL p q)
    (g : ZMod p → ℤ → FL p q) : Prop where
  rdr : ∀ e, Rdr r θ (fun z => Θ (P e z)) (S (h e)) (R e)
  lim : ∀ e n, ∀ y ∈ sd x e n, ∀ᶠ z in 𝓝[S (h e)] (y : ℂ), R e z = g e n

lemma cusp_mem (N : Nest c r p q K a θ Z) (j : ZMod p) : ∃ i, fl i = j ∧ a j ∈ K i := by
  obtain ⟨i, hi⟩ : ∃ i : Pt p q, fl i = j := ZMod.castHom_surjective (dvd_mul_left p q) j
  exact ⟨i, hi, hi ▸ N.mem i⟩

theorem exists_words (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ)
    (A : ∀ e, AC (C e) (U \ ⋃ i, C i) (P e) (h e))
    (Si : ∀ e, Side r K a θ Θ (P e) (h e) e (x e) (pt e)) : ∃ R g, Words r θ Θ P h x R g :=
  by
  have h1 : ∀ e, ∃ R, Rdr r θ (fun z => Θ (P e z)) (S (h e)) R := fun e =>
    readerE N.toNestP (convex_S (h e))
      (M.cont.comp (A e).diff.continuousOn fun z hz => ((A e).maps hz).1) fun z hz j hj =>
      by
      obtain ⟨i, -, h2⟩ := cusp_mem N j
      exact M.off ((A e).maps hz) i (hj ▸ h2)
  choose R hR using h1
  have h2 : ∀ e n, ∃ v, ∀ y ∈ sd x e n, ∀ᶠ z in 𝓝[S (h e)] (y : ℂ), R e z = v := fun e n =>
    const_side (A e).h_pos _ isPreconnected_Ioo
      (nonempty_Ioo.2 ((Si e).mono (lt_add_one n))) fun y hy =>
      by
      have hy' : ∀ n', y ≠ x e n' := fun n' e' =>
        by
        have h2 := (Si e).mono.lt_iff_lt.1 (e' ▸ hy.1)
        have h3 := (Si e).mono.lt_iff_lt.1 (e' ▸ hy.2)
        omega
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 ((Si e).clear y hy')
      obtain ⟨v, hv⟩ :=
        readerU ((convex_ball (y : ℂ) δ).inter (convex_S (h e))).isPreconnected
          (rdr_const (r := r) (θ := θ) (G := fun z => Θ (P e z)) 1 fun z hz => h3 hz)
          ((hR e).mono inter_subset_right)
      refine ⟨v, ?_⟩
      filter_upwards [inter_mem_nhdsWithin (S (h e)) (ball_mem_nhds (y : ℂ) hδ)] with z hz
      rw [hv z ⟨hz.2, hz.1⟩, mul_one]
  choose g hg using h2
  exact ⟨R, g, hR, hg⟩

/-- the word of a side class -/
noncomputable def SC.wd (R : ZMod p → ℂ → FL p q) (g : ZMod p → ℤ → FL p q) (b : SC P h x) :
    FL p q :=
  (g b.e b.k)⁻¹ * (R b.f (b.T (h b.e / 2 * I)) * (R b.e (h b.e / 2 * I))⁻¹)⁻¹ * g b.f b.k'

/-- the class of a side class -/
noncomputable def SC.cl (pt : ZMod p → ℤ → Pt p q) (R : ZMod p → ℂ → FL p q)
    (g : ZMod p → ℤ → FL p q) (b : SC P h x) : Cl p q :=
  ⟨pt b.e b.k, b.wd R g, pt b.f b.k'⟩

namespace Words
variable {R : ZMod p → ℂ → FL p q} {g : ZMod p → ℤ → FL p q} (Wo : Words r θ Θ P h x R g)
include Wo

lemma lift {e f : ZMod p} {T T' : ℂ → ℂ} (L : Lift (P e) (P f) (h e) (h f) T T') :
    ∃ τ, ∀ z ∈ S (h e), R f (T z) = τ * R e z :=
  readerU (convex_S _).isPreconnected (Wo.rdr e)
    (((Wo.rdr f).comp L.d.continuousOn L.m).congr (fun z hz => by simp only [L.c z hz])
      fun _ _ => rfl)

omit [NeZero p] [NeZero q] Wo in
lemma wd_eq (hh : ∀ e, 0 < h e) (b : SC P h x) {τ : FL p q}
    (hτ : ∀ z ∈ S (h b.e), R b.f (b.T z) = τ * R b.e z) :
    b.wd R g = (g b.e b.k)⁻¹ * τ⁻¹ * g b.f b.k' :=
  by
  have h1 : (h b.e / 2 * I : ℂ) ∈ S (h b.e) := by have := hh b.e; constructor <;> simp <;> linarith
  rw [SC.wd, hτ _ h1]; group

/-- translations -/
lemma shift (A : ∀ e, AC (C e) (U \ ⋃ i, C i) (P e) (h e))
    (Si : ∀ e, Side r K a θ Θ (P e) (h e) e (x e) (pt e)) (X : Marks q x) (e : ZMod p)
    (n : ℤ) :
    ∃ v, (∀ z ∈ S (h e), R e (z + n) = v * R e z) ∧ ∀ k, g e (k + n * q) = v * g e k :=
  by
  have hm : MapsTo (fun z : ℂ => z + n) (S (h e)) (S (h e)) := fun z hz => add_mem hz n
  obtain ⟨v, hv⟩ :=
    readerU (convex_S _).isPreconnected (Wo.rdr e)
      (((Wo.rdr e).comp (φ := fun z : ℂ => z + n) (by fun_prop) hm).congr
        (fun z hz => by simp only [per_int' (A e) hz n]) fun _ _ => rfl)
  refine ⟨v, hv, fun k => ?_⟩
  obtain ⟨y, hy⟩ : (sd x e k).Nonempty := nonempty_Ioo.2 ((Si e).mono (lt_add_one k))
  have := real_neBot (A e).h_pos y
  have h1 :
    Tendsto (fun z : ℂ => z + n) (𝓝[S (h e)] (y : ℂ)) (𝓝[S (h e)] ((y + n : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.add continuous_const).tendsto' _ _ (by simp)).mono_left
          nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with z hz using hm hz⟩
  obtain ⟨z, h2, h3, h4⟩ :=
    ((Wo.lim e k y hy).and
        ((h1.eventually (Wo.lim e _ _ (X.add hy))).and self_mem_nhdsWithin)).exists
  rw [← h3, hv z h4, h2]

/--
**The class depends on the side class only up to deck transformations; the opposite orientation
reverses it.**
-/
theorem cl_rel (A : ∀ e, AC (C e) (U \ ⋃ i, C i) (P e) (h e))
    (Si : ∀ e, Side r K a θ Θ (P e) (h e) e (x e) (pt e)) (X : Marks q x) {b₁ b₂ : SC P h x}
    {V : ℂ → ℂ} :
    (b₁.Same q b₂ V → b₂.cl pt R g = b₁.cl pt R g) ∧
      (MapsTo V (S (h b₁.e)) (S (h b₂.e)) →
        b₁.Opp q b₂ V → b₂.cl pt R g = (b₁.cl pt R g).rev) :=
  by
  have hh : ∀ e, 0 < h e := fun e => (A e).h_pos
  have hpt : ∀ e (k n : ℤ), pt e (k + n * q) = pt e k := fun e k n =>
    (show Periodic (pt e) (q : ℤ) from (Si e).pt_per).int_mul n k
  obtain ⟨e₁, f₁, T₁, T₁', L₁, k₁, k₁', s₁, t₁, u₁, v₁, a1, a2, a3, a4⟩ := b₁
  obtain ⟨e₂, f₂, T₂, T₂', L₂, k₂, k₂', s₂, t₂, u₂, v₂, b1, b2, b3, b4⟩ := b₂
  obtain ⟨τ₁, h1⟩ := Wo.lift L₁
  obtain ⟨τ₂, h2⟩ := Wo.lift L₂
  have hz : (h e₁ / 2 * I : ℂ) ∈ S (h e₁) := by have := hh e₁; constructor <;> simp <;> linarith
  constructor
  · rintro ⟨h3, h4, n, m, h5, h6, h7⟩
    dsimp only at h3 h4 h5 h6 h7
    subst h3 h4 h6 h7
    obtain ⟨v, v1, v2⟩ := Wo.shift A Si X e₁ n
    obtain ⟨w, w1, w2⟩ := Wo.shift A Si X f₁ m
    simp only [SC.cl, hpt, Cl.mk.injEq, true_and, and_true]
    rw [wd_eq hh _ h2, wd_eq hh _ h1]
    obtain ⟨h6, h7⟩ := h5 _ hz
    have h8 : τ₂ * v = w * τ₁ :=
      by
      have h9 := h2 _ (add_mem hz n)
      rw [← h6, h7, w1 _ (L₁.m hz), h1 _ hz, h6, v1 _ hz, ← mul_assoc, ← mul_assoc] at h9
      exact (mul_right_cancel h9).symm
    dsimp only
    rw [v2, w2, show τ₂ = w * τ₁ * v⁻¹ by rw [← h8]; group]; group
  · rintro hV ⟨h3, h4, n, m, h5, h6, h7⟩
    dsimp only at h3 h4 h5 h6 h7 hV
    subst h3 h4 h6 h7
    obtain ⟨v, v1, v2⟩ := Wo.shift A Si X f₁ n
    obtain ⟨w, w1, w2⟩ := Wo.shift A Si X e₁ m
    simp only [SC.cl, Cl.rev, hpt, Cl.mk.injEq, true_and, and_true]
    rw [wd_eq hh _ h2, wd_eq hh _ h1]
    obtain ⟨h6, h7⟩ := h5 _ hz
    have h8 : τ₂ * (v * τ₁) = w := by
      have h9 := h2 _ (hV hz)
      rw [h7, w1 _ hz, h6, v1 _ (L₁.m hz), h1 _ hz, ← mul_assoc, ← mul_assoc,
        mul_assoc τ₂] at h9
      exact (mul_right_cancel h9).symm
    dsimp only
    rw [v2, w2, ← h8]; group

lemma cl_trv (A : ∀ e, AC (C e) (U \ ⋃ i, C i) (P e) (h e))
    (Si : ∀ e, Side r K a θ Θ (P e) (h e) e (x e) (pt e)) (X : Marks q x) {b : SC P h x}
    (hb : b.Trv q) : (b.cl pt R g).Triv :=
  by
  have hh : ∀ e, 0 < h e := fun e => (A e).h_pos
  have hpt : ∀ e (k n : ℤ), pt e (k + n * q) = pt e k := fun e k n =>
    (show Periodic (pt e) (q : ℤ) from (Si e).pt_per).int_mul n k
  obtain ⟨e₁, f₁, T₁, T₁', L₁, k₁, k₁', s₁, t₁, u₁, v₁, a1, a2, a3, a4⟩ := b
  obtain ⟨h3, n, h4, h5⟩ := hb
  dsimp only at h3 h4 h5
  subst h3 h5
  obtain ⟨v, v1, v2⟩ := Wo.shift A Si X e₁ n
  refine ⟨(hpt _ _ _).symm, ?_⟩
  change SC.wd R g _ = 1
  rw [wd_eq hh _ (τ := v) fun z hz => by dsimp only; rw [h4 z hz, v1 z hz]]
  dsimp only
  rw [v2]; group

/--
if the strip with its reader is embedded (T11), then the class of a nontrivial side class is not
trivial
-/
theorem trv_of (A : ∀ e, AC (C e) (U \ ⋃ i, C i) (P e) (h e))
    (Si : ∀ e, Side r K a θ Θ (P e) (h e) e (x e) (pt e)) (X : Marks q x)
    (hinj : ∀ e, ∀ z ∈ S (h e), ∀ z' ∈ S (h e), P e z = P e z' → R e z = R e z' → z = z')
    {b : SC P h x} (hb : (b.cl pt R g).Triv) : b.Trv q :=
  by
  have hh : ∀ e, 0 < h e := fun e => (A e).h_pos
  obtain ⟨e₁, f₁, T₁, T₁', L₁, k₁, k₁', s₁, t₁, u₁, v₁, a1, a2, a3, a4⟩ := b
  obtain ⟨h3, h4⟩ := hb
  change pt e₁ k₁ = pt f₁ k₁' at h3
  have h5 : e₁ = f₁ := by have := congrArg fl h3; rwa [(Si e₁).fl_pt, (Si f₁).fl_pt] at this
  subst h5
  obtain ⟨n, h6⟩ := (Si e₁).pt_inj _ _ h3
  subst h6
  obtain ⟨v, v1, v2⟩ := Wo.shift A Si X e₁ n
  obtain ⟨τ, h1⟩ := Wo.lift L₁
  change SC.wd R g _ = 1 at h4
  rw [wd_eq hh _ h1] at h4
  dsimp only at h4
  rw [v2] at h4
  have h7 : τ = v :=
    by
    have h8 : τ⁻¹ * v = 1 :=
      by
      have h9 := congrArg (fun w => g e₁ k₁ * w * (g e₁ k₁)⁻¹) h4
      simp only [mul_one, mul_inv_cancel] at h9
      rw [← h9]; group
    exact (inv_mul_eq_one.1 h8)
  refine ⟨rfl, n, fun z hz => ?_, rfl⟩
  exact
    hinj e₁ _ (L₁.m hz) _ (add_mem hz n) (by rw [L₁.c z hz, per_int' (A e₁) hz n])
      (by rw [h1 z hz, v1 z hz, h7])

omit [NeZero q] Wo in
/-- the ends of a curve that crosses a side class are in the flowers -/
lemma ends_mem (M : Mrk K U C Θ) (A : ∀ e, AC (C e) (U \ ⋃ i, C i) (P e) (h e))
    {b : SC P h x} {κ : ℝ → ℂ} (hm : MapsTo κ (Ioo 0 1) (S (h b.e))) {s t : ℝ}
    (h1 : Tendsto κ (𝓝[>] 0) (𝓝 (s : ℂ)))
    (h2 : Tendsto (fun y => b.T (κ y)) (𝓝[<] 1) (𝓝 (t : ℂ))) {u v : ℂ}
    (hu : Tendsto (fun y => P b.e (κ y)) (𝓝[>] 0) (𝓝 u))
    (hv : Tendsto (fun y => P b.e (κ y)) (𝓝[<] 1) (𝓝 v)) :
    (MapClusterPt u (𝓝[S (h b.e)] (s : ℂ)) (P b.e) ∧ u ∈ C b.e) ∧
      MapClusterPt v (𝓝[S (h b.f)] (t : ℂ)) (P b.f) ∧ v ∈ C b.f :=
  by
  have h3 : MapClusterPt u (𝓝[S (h b.e)] (s : ℂ)) (P b.e) :=
    cl_of h1 (by filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy using hm hy) hu
  have h5 : ∀ᶠ y in 𝓝[<] (1 : ℝ), y ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have h4 : MapClusterPt v (𝓝[S (h b.f)] (t : ℂ)) (P b.f) :=
    MapClusterPt.of_comp (tendsto_nhdsWithin_iff.2 ⟨h2, h5.mono fun y hy => b.L.m (hm hy)⟩)
      (hv.congr' (h5.mono fun y hy => (b.L.c _ (hm hy)).symm)).mapClusterPt
  exact ⟨⟨h3, cl_mem M (A _) h3⟩, h4, cl_mem M (A _) h4⟩

/-- **Curves of a side class.** -/
theorem inC_of (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ)
    (A : ∀ e, AC (C e) (U \ ⋃ i, C i) (P e) (h e))
    (Si : ∀ e, Side r K a θ Θ (P e) (h e) e (x e) (pt e)) (b : SC P h x) {κ : ℝ → ℂ}
    (hκ : ContinuousOn κ (Ioo 0 1)) (hm : MapsTo κ (Ioo 0 1) (S (h b.e))) {s t : ℝ}
    (hs : s ∈ sd x b.e b.k) (h1 : Tendsto κ (𝓝[>] 0) (𝓝 (s : ℂ))) (ht : t ∈ sd x b.f b.k')
    (h2 : Tendsto (fun y => b.T (κ y)) (𝓝[<] 1) (𝓝 (t : ℂ))) {u v : ℂ}
    (hu : Tendsto (fun y => P b.e (κ y)) (𝓝[>] 0) (𝓝 u))
    (hv : Tendsto (fun y => P b.e (κ y)) (𝓝[<] 1) (𝓝 v)) (hu' : Θ u ≠ a b.e)
    (hv' : Θ v ≠ a b.f) :
    ∃ γ,
      InC r K a θ γ (b.cl pt R g) ∧
        γ 0 = Θ u ∧ γ 1 = Θ v ∧ ∀ y ∈ Ioo (0 : ℝ) 1, γ y = Θ (P b.e (κ y)) :=
  by
  classical
  have hh : ∀ e, 0 < h e := fun e => (A e).h_pos
  obtain ⟨⟨u1, u2⟩, v1, v2⟩ := ends_mem M A hm h1 h2 hu hv
  have hUo := M.holes.open'
  have cu : ContinuousAt Θ u := M.cont.continuousAt (hUo.mem_nhds (M.holes.sub _ u2))
  have cv : ContinuousAt Θ v := M.cont.continuousAt (hUo.mem_nhds (M.holes.sub _ v2))
  have k1 : Θ u ∈ K (pt b.e b.k) := (Si b.e).land _ s hs _ u1 hu'
  have k2 : Θ v ∈ K (pt b.f b.k') := (Si b.f).land _ t ht _ v1 hv'
  set G : ℝ → ℂ := fun y => Θ (P b.e (κ y)) with hG
  have g1 : ContinuousOn G (Ioo 0 1) :=
    (M.cont.comp (A b.e).diff.continuousOn fun z hz => ((A b.e).maps hz).1).comp hκ hm
  have g2 : Tendsto G (𝓝[>] 0) (𝓝 (Θ u)) := cu.tendsto.comp hu
  have g3 : Tendsto G (𝓝[<] 1) (𝓝 (Θ v)) := cv.tendsto.comp hv
  obtain ⟨γ, gc, e0, e1, ey⟩ := ext_of g1 g2 g3
  have off : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ i, γ y ∉ K i := fun y hy i => by
    rw [ey y hy]
    exact M.off ((A b.e).maps (hm hy)) i
  have cusp :
    ∀ {w : ℂ} {j : ZMod p} {i : Pt p q}, fl i = j → w ∈ K i → w ≠ a j → ∀ j', w ≠ a j' :=
    fun {w j i} hi hw hne j' e => by
    by_cases hj : j' = j
    · exact hne (hj ▸ e)
    · obtain ⟨i', h3, h4⟩ := cusp_mem N j'
      exact
        disjoint_left.1 (N.disj i i' (by rw [hi, h3]; exact fun h => hj h.symm)) hw (e ▸ h4)
  have non : ∀ {w : ℂ} {i : Pt p q}, w ∈ K i → ∀ l, ¬On r θ l w :=
    fun {w i} hw l ⟨t, h3, h4⟩ => N.ex.esc _ _ h3 (N.sub i (h4 ▸ hw))
  obtain ⟨τ, hτ⟩ := Wo.lift b.L
  have w1 : Rdr r θ γ (Ioo 0 1) fun y => R b.e (κ y) :=
    ((Wo.rdr b.e).comp hκ hm).congr ey fun _ _ => rfl
  have w2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), R b.e (κ y) = g b.e b.k :=
    (tendsto_nhdsWithin_iff.2
            ⟨h1, by filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy using hm hy⟩ :
          Tendsto κ (𝓝[>] 0) (𝓝[S (h b.e)] (s : ℂ))).eventually
      (Wo.lim _ _ s hs)
  have w3 : ∀ᶠ y in 𝓝[<] (1 : ℝ), R b.e (κ y) = τ⁻¹ * g b.f b.k' :=
    by
    have h3 :=
      (tendsto_nhdsWithin_iff.2
              ⟨h2, by
                filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using b.L.m (hm hy)⟩ :
            Tendsto (fun y => b.T (κ y)) (𝓝[<] 1) (𝓝[S (h b.f)] (t : ℂ))).eventually
        (Wo.lim _ _ t ht)
    filter_upwards [h3, Ioo_mem_nhdsLT one_pos] with y h4 h5
    rw [← h4, hτ _ (hm h5), inv_mul_cancel_left]
  have w4 := wd_of w1 w2 w3 (by rw [e0]; exact non k1) (by rw [e1]; exact non k2)
  rw [← mul_assoc, ← wd_eq hh b hτ] at w4
  refine
    ⟨γ, ⟨⟨gc, by rw [e0]; exact k1, by rw [e1]; exact k2, fun y hy j => ?_, off⟩, w4⟩, e0,
      e1, ey⟩
  rcases hy.1.eq_or_lt with rfl | hy0
  · rw [e0]; exact cusp ((Si b.e).fl_pt _) k1 hu' j
  rcases hy.2.eq_or_lt with rfl | hy1
  · rw [e1]; exact cusp ((Si b.f).fl_pt _) k2 hv' j
  · intro e
    obtain ⟨i, -, h4⟩ := cusp_mem N j
    exact off y ⟨hy0, hy1⟩ i (e ▸ h4)

end Words

/-! ## Realization -/

lemma open_inj {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) {O : Set ℂ} (hO : O ⊆ D)
    (ho : IsOpen O) : IsOpen (f '' O) :=
  by
  rcases (hf.analyticOnNhd hD).is_constant_or_isOpen hc with ⟨w, hw⟩ | h1
  · rcases O.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    · obtain ⟨z', h2, h3⟩ :=
        (((ho.eventually_mem hz).filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[≠] z, y ∈ ({ z }ᶜ : Set ℂ))).exists
      exact absurd (hi (hO h2) (hO hz) ((hw _ (hO h2)).trans (hw _ (hO hz)).symm)) h3
  · exact h1 O hO ho

lemma convex_Bx (W : ℝ) : Convex ℝ (Bx W) :=
  ((convex_Ioo 0 W).linear_preimage reLm).inter ((convex_Ioo 0 1).linear_preimage imLm)

/-- the two halves of the middle part of a rectangle; the second one is turned by a half turn -/
noncomputable def half (W : ℝ) (s : Bool) (w : ℂ) : ℂ := if s then w + 1 else W - 1 + I - w

lemma half_mem {W : ℝ} {s : Bool} {w : ℂ} (hw : w ∈ Bx (W / 2 - 1)) :
    half W s w ∈ Bx W ∧
      (half W s w).re ∈ Ioo 1 (W - 1) ∧ ((half W s w).re < W / 2 ↔ s = true) :=
  by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  have e1 : (half W true w).re = w.re + 1 ∧ (half W true w).im = w.im := by simp [half]
  have e2 : (half W false w).re = W - 1 - w.re ∧ (half W false w).im = 1 - w.im := by
    simp [half]
  cases s
  · exact
      ⟨⟨⟨by rw [e2.1]; linarith, by rw [e2.1]; linarith⟩, by rw [e2.2]; linarith, by
          rw [e2.2]; linarith⟩,
        ⟨by rw [e2.1]; linarith, by rw [e2.1]; linarith⟩, by rw [e2.1]; simp; linarith⟩
  · exact
      ⟨⟨⟨by rw [e1.1]; linarith, by rw [e1.1]; linarith⟩, by rw [e1.2]; linarith, by
          rw [e1.2]; linarith⟩,
        ⟨by rw [e1.1]; linarith, by rw [e1.1]; linarith⟩, by rw [e1.1]; simp; linarith⟩

lemma half_inj (W : ℝ) (s : Bool) : Injective (half W s) := fun w w' e => by
  cases s <;> simpa [half] using e

variable {R : ZMod p → ℂ → FL p q} {g : ZMod p → ℤ → FL p q} {F : ZMod p → Filter ℂ}

/-- **Disjoint realization.** -/
theorem real (N : Nest c r p q K a θ Z) (M : Mrk K U C Θ) (hUb : Bornology.IsBounded U)
    (A : ∀ e, AC (C e) (U \ ⋃ i, C i) (P e) (h e)) (H : Ends (U \ ⋃ i, C i) F P h)
    (X : Marks q x) (Si : ∀ e, Side r K a θ Θ (P e) (h e) e (x e) (pt e))
    (Wo : Words r θ Θ P h x R g) {ι : Type} (b : ι → SC P h x) (hb : ∀ i, ¬(b i).Trv q)
    (hr : ∀ i j, i ≠ j → ¬(b i).Rel q (b j)) {W : ι → ℝ} {Φ Ψ : ι → ℂ → ℂ}
    (Rc : ∀ i, (b i).Rc (W i) (Φ i) (Ψ i)) (hW : ∀ i, 2 < W i) :
    Nc.Real r K a θ (ι × Bool) (fun i => W i.1 / 2 - 1)
      (fun i w => Θ (P (b i.1).e (Φ i.1 (half (W i.1) i.2 w)))) fun i =>
      if i.2 then (b i.1).cl pt R g else ((b i.1).cl pt R g).rev :=
  by
  have hhd : ∀ W s, Differentiable ℂ (half W s) := fun W s => by
    cases s <;> (unfold half; simp only [Bool.false_eq_true, ite_false, ite_true]; fun_prop)
  have m1 : ∀ i, MapsTo (fun w => P (b i).e (Φ i w)) (Bx (W i)) (U \ ⋃ i, C i) :=
    fun i w hw => (A _).maps ((Rc i).ln.m hw)
  have d1 : ∀ i, DifferentiableOn ℂ (fun w => P (b i).e (Φ i w)) (Bx (W i)) := fun i =>
    (A _).diff.comp (Rc i).ln.d (Rc i).ln.m
  have m2 : ∀ i : ι × Bool, MapsTo (half (W i.1) i.2) (Bx (W i.1 / 2 - 1)) (Bx (W i.1)) :=
    fun i w hw => (half_mem hw).1
  have d2 :
    ∀ i : ι × Bool,
      DifferentiableOn ℂ (fun w => P (b i.1).e (Φ i.1 (half (W i.1) i.2 w)))
        (Bx (W i.1 / 2 - 1)) :=
    fun i => (d1 i.1).comp (hhd _ _).differentiableOn (m2 i)
  have i2 :
    ∀ i : ι × Bool,
      InjOn (fun w => P (b i.1).e (Φ i.1 (half (W i.1) i.2 w))) (Bx (W i.1 / 2 - 1)) :=
    fun i w hw w' hw' e =>
    half_inj _ _
      (H.inj X (hb i.1) (Rc i.1) (half_mem hw).1 (half_mem hw').1 (half_mem hw).2.1
        (half_mem hw').2.1 e)
  refine
    ⟨fun i => by linarith [hW i.1], fun i =>
      M.cont.comp (d2 i).continuousOn fun w hw => (m1 _ (m2 i hw)).1, fun i O hO ho => ?_,
      fun i w hw w' hw' e => ?_, fun i w hw k => M.off (m1 _ (m2 i hw)) k, fun i j hij =>
      ?_, fun i B hB => ?_⟩
  · have h1 := open_inj (isOpen_Bx _) (convex_Bx _).isPreconnected (d2 i) (i2 i) hO ho
    have h2 := M.opn _ (by rintro _ ⟨w, hw, rfl⟩; exact (m1 _ (m2 i (hO hw))).1) h1
    rwa [image_image] at h2
  · exact i2 i hw hw' (M.inj (m1 _ (m2 i hw)).1 (m1 _ (m2 i hw')).1 e)
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    have e1 := M.inj (m1 _ (m2 j hw')).1 (m1 _ (m2 i hw)).1 e
    by_cases h1 : i.1 = j.1
    · obtain ⟨i, s⟩ := i
      obtain ⟨j, s'⟩ := j
      dsimp only at h1 hw hw' e1
      subst h1
      have h2 :=
        H.inj X (hb i) (Rc i) (half_mem hw').1 (half_mem hw).1 (half_mem hw').2.1
          (half_mem hw).2.1 e1
      have h3 := (half_mem (s := s) hw).2.2
      have h4 := (half_mem (s := s') hw').2.2
      rw [h2] at h4
      exact hij (by rw [show s = s' from Bool.eq_iff_iff.2 (h3.symm.trans h4)])
    · exact
        disjoint_left.1 (H.disjoint X (hb i.1) (hb j.1) (hr _ _ h1) (Rc i.1) (Rc j.1))
          ⟨_, ⟨(half_mem hw).1, (half_mem hw).2.1⟩, rfl⟩
          ⟨_, ⟨(half_mem hw').1, (half_mem hw').2.1⟩, e1⟩
            -- the leaves
  · obtain ⟨i, s⟩ := i
    obtain ⟨Λ, -, -, hΛ⟩ := M.exists_inv
    have hs :
      MapsTo (fun w : ℂ => w + 1) (Bx (W i - 2))
        (Bx (W i) ∩ {w | w.re ∈ Ioo 1 (W i - 1)}) :=
      fun w hw => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
      exact
        ⟨⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using h3, by simpa using h4⟩, by
          simp; linarith, by simp; linarith⟩
    have h1 :=
      leaves_land (q := fun w => P (b i).e (Φ i (w + 1))) (W := W i - 2)
        ((d1 i).comp (by fun_prop) fun w hw => (hs hw).1)
        (fun w hw w' hw' e =>
          add_right_cancel
            (H.inj X (hb i) (Rc i) (hs hw).1 (hs hw').1 (hs hw).2 (hs hw').2 e))
        (hUb.subset (by rintro _ ⟨w, hw, rfl⟩; exact (m1 i (hs hw).1).1)) (A :=
        Λ '' (B ∪ range a))
        ((hB.union (countable_range a)).image _)
          -- a good leaf
    have key :
      ∀ᵐ t : ℝ,
        t ∈ Ioo 0 (W i - 2) →
          ∃ γ,
            InC r K a θ γ ((b i).cl pt R g) ∧
              γ 0 ∉ B ∧
                γ 1 ∉ B ∧ ∀ y ∈ Ioo (0 : ℝ) 1, γ y = Θ (P (b i).e (Φ i (t + y * I + 1))) :=
      by
      filter_upwards [h1] with t h2 ht
      obtain ⟨⟨u, hu, hu1⟩, ⟨v, hv, hv1⟩, -⟩ := h2 ht
      have ht' : t + 1 ∈ Ioo 0 (W i) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have e1 : ∀ y : ℝ, ((t + 1 : ℝ) : ℂ) + y * I = t + y * I + 1 := fun y => by
        push_cast
        ring
      obtain ⟨s₀, h3, h4⟩ := (Rc i).start ht'
      obtain ⟨t₀, h5, h6⟩ := (Rc i).fin ht'
      simp only [e1] at h4 h6
      have hκ : MapsTo (fun y : ℝ => Φ i (t + y * I + 1)) (Ioo 0 1) (S (h (b i).e)) :=
        fun y hy => (Rc i).ln.m (by rw [← e1]; exact bx_pt ht' hy)
      have hκc : ContinuousOn (fun y : ℝ => Φ i (t + y * I + 1)) (Ioo 0 1) :=
        (Rc i).ln.d.continuousOn.comp (by fun_prop) fun y hy => by
          rw [← e1]
          exact bx_pt ht' hy
      have h4' := h4.mono_right nhdsWithin_le_nhds
      obtain ⟨⟨-, u2⟩, -, v2⟩ := Words.ends_mem M A (b := b i) hκ h4' h6 hu1 hv1
      have hu' : Θ u ∉ B ∪ range a := fun h7 => hu ⟨_, h7, hΛ u (M.holes.sub _ u2)⟩
      have hv' : Θ v ∉ B ∪ range a := fun h7 => hv ⟨_, h7, hΛ v (M.holes.sub _ v2)⟩
      obtain ⟨γ, g1, g2, g3, g4⟩ :=
        Wo.inC_of N M A Si (b i) hκc hκ ((b i).hI h3) h4' ((b i).hJ h5) h6 hu1 hv1
          (fun h7 => hu' (.inr ⟨_, h7.symm⟩)) fun h7 => hv' (.inr ⟨_, h7.symm⟩)
      exact ⟨γ, g1, by rw [g2]; exact fun h7 => hu' (.inl h7),
        by rw [g3]; exact fun h7 => hv' (.inl h7), g4⟩
    have hWi := hW i
    cases s
    · have h2 :=
        (Measure.measurePreserving_sub_left volume (W i - 2)).quasiMeasurePreserving.ae key
      filter_upwards [h2] with t h3 ht
      obtain ⟨γ, g1, g2, g3, g4⟩ := h3 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine
        ⟨fun y => γ (1 - y), by simpa using g1.rev, by simpa using g3, by simpa using g2,
          fun y hy => ?_⟩
      dsimp only
      rw [g4 _ ⟨by linarith [hy.2], by linarith [hy.1]⟩]
      congr 3
      simp only [half, Bool.false_eq_true, ite_false]; push_cast; ring
    · filter_upwards [key] with t h3 ht
      obtain ⟨γ, g1, g2, g3, g4⟩ := h3 ⟨ht.1, by linarith [ht.2]⟩
      exact ⟨γ, by simpa using g1, g2, g3, fun y hy => by rw [g4 y hy]; simp [half]⟩

end MLC.Sd
