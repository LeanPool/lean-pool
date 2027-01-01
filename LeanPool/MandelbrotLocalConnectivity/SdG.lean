/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SdF
public import LeanPool.MandelbrotLocalConnectivity.SdB

/-!
# The number of side classes

`notes-review/AL-blueprint-A.md`, section 3 (c), package B2.

* `SC.Rel.symm`, `SC.Rel.trans`.
* `card_le`: **pairwise unrelated nontrivial side classes with rectangles of width greater than 2
  number at most `(3 (q + 1) ^ 2 + q ^ 2) p`**, hops and classes around petals included. The
  classes over one
  arc of the canonical diagram start on at most `q + 1` sides, by `order`; those around the petals
  of one flower go at most one turn, by `turn`.
* `exists_max`: a finite family that contains all such classes.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ENNReal

namespace MLC.Sd
open MLC.CanonProof MLC.Funnel MLC.Pw MLC.Surf

/-! ## 1. The relation -/

namespace SC
variable {ι : Type*} {P : ι → ℂ → ℂ} {h : ι → ℝ} {x : ι → ℤ → ℝ} {q : ℕ}

theorem Rel.symm {a₁ a₂ : SC P h x} (r : a₁.Rel q a₂) : a₂.Rel q a₁ := by
  obtain ⟨Θ, Θ', L, s | s⟩ := r
  · exact ⟨Θ', Θ, L.symm, .inl (Same.symm L s)⟩
  · exact ⟨Θ', Θ, L.symm, .inr (Opp.symm L s)⟩

theorem Rel.trans {a₁ a₂ a₃ : SC P h x} (r : a₁.Rel q a₂) (r' : a₂.Rel q a₃) :
    a₁.Rel q a₃ := by
  obtain ⟨Θ₁, Θ₁', L₁, r⟩ := r
  obtain ⟨Θ₂, Θ₂', L₂, r'⟩ := r'
  refine ⟨_, _, L₁.trans L₂, ?_⟩
  rcases r with ⟨a1, a2, n, m, a3, a4, a5⟩ | ⟨a1, a2, n, m, a3, a4, a5⟩ <;>
    rcases r' with ⟨b1, b2, n', m', b3, b4, b5⟩ | ⟨b1, b2, n', m', b3, b4, b5⟩
  · refine
      .inl
        ⟨a1.trans b1, a2.trans b2, n + n', m + m', fun z hz => ?_, by rw [b4, a4]; ring, by
          rw [b5, a5]; ring⟩
    obtain ⟨c1, c2⟩ := a3 z hz; obtain ⟨c3, c4⟩ := b3 _ (L₁.m hz)
    exact ⟨by dsimp only; rw [c3, c1]; push_cast; ring, by dsimp only; rw [c4, c2]; push_cast; ring⟩
  · refine .inr
        ⟨a1.trans b1, a2.trans b2, m + n', n + m', fun z hz => ?_, by rw [b4, a5]; ring, by
          rw [b5, a4]; ring⟩
    obtain ⟨c1, c2⟩ := a3 z hz; obtain ⟨c3, c4⟩ := b3 _ (L₁.m hz)
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [c3, c2]
      push_cast
      ring
    · dsimp only
      rw [c4, c1]
      push_cast
      ring
  · refine
      .inr
        ⟨a1.trans b2, a2.trans b1, n + n', m + m', fun z hz => ?_, by rw [b4, a4]; ring, by
          rw [b5, a5]; ring⟩
    obtain ⟨c1, c2⟩ := a3 z hz; obtain ⟨c3, c4⟩ := b3 _ (L₁.m hz)
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [c3, c1]; push_cast; ring
    · dsimp only
      rw [c4, c2]; push_cast; ring
  · refine
      .inl
        ⟨a1.trans b2, a2.trans b1, m + n', n + m', fun z hz => ?_, by rw [b4, a5]; ring, by
          rw [b5, a4]; ring⟩
    obtain ⟨c1, c2⟩ := a3 z hz; obtain ⟨c3, c4⟩ := b3 _ (L₁.m hz)
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [c3, c2]
      push_cast
      ring
    · dsimp only
      rw [c4, c1]
      push_cast
      ring

/-- the class with the full sides -/
def full {q : ℕ} (X : Marks q x) {e f : ι} {T T' : ℂ → ℂ}
    (L : Lift (P e) (P f) (h e) (h f) T T') (k k' : ℤ) : SC P h x :=
  ⟨e, f, T, T', L, k, k', x e k, x e (k + 1), x f k', x f (k' + 1), X.mono e (lt_add_one k),
    X.mono f (lt_add_one k'), Subset.rfl, Subset.rfl⟩

/-- the middle line of the rectangle -/
noncomputable def md (W : ℝ) (Φ : ℂ → ℂ) (y : ℝ) : ℂ := Φ ((W / 2 : ℝ) + y * I)

lemma md_spec {b : SC P h x} {W : ℝ} {Φ Ψ : ℂ → ℂ} (R : b.Rc W Φ Ψ) :
    ContinuousOn (md W Φ) (Ioo 0 1) ∧
      MapsTo (md W Φ) (Ioo 0 1) (S (h b.e)) ∧
        (∃ s ∈ sd x b.e b.k, Tendsto (md W Φ) (𝓝[>] 0) (𝓝 (s : ℂ))) ∧
          ∃ t ∈ sd x b.f b.k', Tendsto (fun y => b.T (md W Φ y)) (𝓝[<] 1) (𝓝 (t : ℂ)) :=
  by
  have hx : W / 2 ∈ Ioo 0 W := ⟨by linarith [R.pos], by linarith [R.pos]⟩
  obtain ⟨s, h1, h2⟩ := R.start hx
  obtain ⟨t, h3, h4⟩ := R.fin hx
  exact
    ⟨R.ln.d.continuousOn.comp (by fun_prop) fun y hy => bx_pt hx hy, fun y hy =>
      R.ln.m (bx_pt hx hy), ⟨s, b.hI h1, h2.mono_right nhdsWithin_le_nhds⟩, t, b.hJ h3, h4⟩
end SC

variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ} {q : ℕ}
  {x : ι → ℤ → ℝ}

/-- the middle lines are simple and disjoint in the surface -/
lemma md_disj (H : Ends Y F P h) (X : Marks q x) {κ : Type*} {b : κ → SC P h x}
    (hb : ∀ i, ¬(b i).Trv q) (hr : ∀ i j, i ≠ j → ¬(b i).Rel q (b j)) {W : κ → ℝ}
    {Φ Ψ : κ → ℂ → ℂ} (R : ∀ i, (b i).Rc (W i) (Φ i) (Ψ i)) (hW : ∀ i, 2 < W i) {i j : κ}
    {y y' : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hy' : y' ∈ Ioo (0 : ℝ) 1)
    (e : P (b i).e (SC.md (W i) (Φ i) y) = P (b j).e (SC.md (W j) (Φ j) y')) :
    i = j ∧ y = y' :=
  by
  have h1 :
    ∀ i,
      ∀ y ∈ Ioo (0 : ℝ) 1,
        ((W i / 2 : ℝ) + y * I : ℂ) ∈ Bx (W i) ∧
          ((W i / 2 : ℝ) + y * I : ℂ).re ∈ Ioo 1 (W i - 1) :=
    fun i y hy =>
    ⟨bx_pt ⟨by linarith [hW i], by linarith [hW i]⟩ hy, by simp; constructor <;> linarith [hW i]⟩
  by_cases hij : i = j
  · subst hij
    have :=
      H.inj X (hb i) (R i) (h1 i y hy).1 (h1 i y' hy').1 (h1 i y hy).2 (h1 i y' hy').2 e
    exact ⟨rfl, by simpa using congrArg Complex.im this⟩
  · exact
      absurd (H.disjoint X (hb i) (hb j) (hr i j hij) (R i) (R j))
        (not_disjoint_iff.2 ⟨_, ⟨_, h1 i y hy, rfl⟩, _, h1 j y' hy', e.symm⟩)

/-! ## 2. Classes over one arc -/

/-- `b`, read with the lift `T`: a curve from the side `k` to the side `k'` -/
structure Nrm (X : Marks q x) (b : SC P h x) (W : ℝ) (Φ : ℂ → ℂ) {e f : ι} {T T' : ℂ → ℂ}
    (L : Lift (P e) (P f) (h e) (h f) T T') (k k' : ℤ) (l : ℝ → ℂ) (s : ℝ) (t : ℝ)
    (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn l (Ioo 0 1)
  maps : MapsTo l (Ioo 0 1) (S (h e))
  s_mem : s ∈ sd x e k
  t_mem : t ∈ sd x f k'
  start : Tendsto l (𝓝[>] 0) (𝓝 (s : ℂ))
  fin : Tendsto (fun y => T (l y)) (𝓝[<] 1) (𝓝 (t : ℂ))
  σ_m : MapsTo σ (Ioo 0 1) (Ioo 0 1)
  σ_i : Injective σ
  pt : ∀ y ∈ Ioo (0 : ℝ) 1, P e (l y) = P b.e (SC.md W Φ (σ y))
  rel : (SC.full X L k k').Rel q b

lemma flip_lt : Tendsto (fun y : ℝ => 1 - y) (𝓝[>] 0) (𝓝[<] 1) :=
  tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun y : ℝ => 1 - y).tendsto' 0 1 (by norm_num)).mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with y hy; simpa using hy⟩

lemma flip_gt : Tendsto (fun y : ℝ => 1 - y) (𝓝[<] 1) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun y : ℝ => 1 - y).tendsto' 1 0 (by norm_num)).mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with y hy; simpa using hy⟩

lemma flip_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 1 - y ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hy.2], by linarith [hy.1]⟩

lemma sd_shift (X : Marks q x) {e : ι} {k n : ℤ} {s : ℝ} (hs : s ∈ sd x e k) :
    s - n ∈ sd x e (k - n * q) :=
  by
  have := X.add (n := -n) hs
  rw [show k - n * q = k + -n * q by ring]; push_cast at this; exact this

theorem exists_nrm (H : Ends Y F P h) (X : Marks q x) (hp : ∀ e, 0 < h e)
    (a : Arc P h) (b : SC P h x) (N : Nt (h b.e) (h b.f) b.T) {W : ℝ}
    {Φ Ψ : ℂ → ℂ} (R : b.Rc W Φ Ψ)
    (r : a.Rel hp ⟨b.e, b.f, b.T, b.T', b.L, N⟩) :
    ∃ k k' l s t σ, Nrm X b W Φ a.L k k' l s t σ :=
  by
  obtain ⟨e₀, f₀, T₀, T₀', L₀, N₀⟩ := a
  obtain ⟨e, f, T, T', L, k, k', s₀, t₀, u₀, v₀, i1, i2, i3, i4⟩ := b
  obtain ⟨c1, c2, ⟨s, s1, s2⟩, t, t1, t2⟩ := SC.md_spec R
  dsimp only at c1 c2 s1 s2 t1 t2 N
  rcases r with ⟨h1, h2, n, m, h3⟩ | ⟨h1, h2, n, m, h3⟩
  · change e₀ = e at h1; change f₀ = f at h2; subst h1 h2
    change ∀ z ∈ S (h e₀), T (z + n) = T₀ z + m at h3
    have h4 : ∀ z : ℂ, z ∈ S (h e₀) → z - n ∈ S (h e₀) ∧ T₀ (z - n) = T z - m :=
      fun z hz =>
      by
      have h5 : z - n ∈ S (h e₀) := by
        simpa [sub_eq_add_neg] using add_mem hz (-n)
      exact
        ⟨h5, by have := h3 _ h5; rw [sub_add_cancel] at this; rw [this]; ring⟩
    refine
      ⟨k - n * q, k' - m * q, fun y => SC.md W Φ y - n, s - n, t - m, id,
        c1.sub continuousOn_const, fun y hy => (h4 _ (c2 hy)).1, sd_shift X s1,
        sd_shift X t1, by push_cast; exact s2.sub_const _, ?_, mapsTo_id _,
        injective_id, fun y hy => ?_, _, _, lift_shift (H.af e₀) n,
        .inl ⟨rfl, rfl, n, m, fun z hz => ⟨rfl, h3 z hz⟩, ?_, ?_⟩⟩
    · push_cast
      exact
        (t2.sub_const _).congr'
          (by
            filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using
              ((h4 _ (c2 hy)).2).symm)
    · have := (H.af e₀).per (h4 _ (c2 hy)).1 n
      rw [sub_add_cancel] at this; exact this.symm
    · change k = k - n * q + n * q; ring
    · change k' = k' - m * q + m * q; ring
  · change e₀ = f at h1; change f₀ = e at h2; subst h1 h2
    change ∀ z ∈ S (h e₀), T' (z + n) = T₀ z + m at h3
    have h4 :
      ∀ z : ℂ, z ∈ S (h e₀) → z - n ∈ S (h e₀) ∧ T₀ (z - n) = T' z - m :=
      fun z hz =>
      by
      have h5 : z - n ∈ S (h e₀) := by
        simpa [sub_eq_add_neg] using add_mem hz (-n)
      exact
        ⟨h5, by have := h3 _ h5; rw [sub_add_cancel] at this; rw [this]; ring⟩
    have h6 : ∀ y ∈ Ioo (0 : ℝ) 1, T (SC.md W Φ (1 - y)) ∈ S (h e₀) :=
      fun y hy => L.m (c2 (flip_mem hy))
    refine
      ⟨k' - n * q, k - m * q, fun y => T (SC.md W Φ (1 - y)) - n, t - n, s - m,
        fun y => 1 - y,
        (L.d.continuousOn.comp (c1.comp (by fun_prop) fun y hy => flip_mem hy)
              fun y hy => c2 (flip_mem hy)).sub
          continuousOn_const,
        fun y hy => (h4 _ (h6 y hy)).1, sd_shift X t1, sd_shift X s1, by
        push_cast; exact (t2.comp flip_lt).sub_const _, ?_, fun y hy =>
        flip_mem hy, fun y y' e => by simpa using e, fun y hy => ?_, _, _,
        L₀.trans (lift_shift (H.af f₀) m),
        .inr ⟨rfl, rfl, m, n, fun z hz => ⟨rfl, ?_⟩, ?_, ?_⟩⟩
    · push_cast
      refine ((s2.comp flip_gt).sub_const _).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
      rw [(h4 _ (h6 y hy)).2, L.l _ (c2 (flip_mem hy)), comp_apply]
    · have := (H.af e₀).per (h4 _ (h6 y hy)).1 n
      rw [sub_add_cancel] at this;
      exact this.symm.trans (L.c _ (c2 (flip_mem hy)))
    · change T (T₀ z + m) = z + n
      rw [← h3 z hz, L.r _ (add_mem hz n)]
    · change k = k - m * q + m * q; ring
    · change k' = k' - n * q + n * q; ring

/-- two sides that are hit by curves of one arc differ by at most `q` -/
theorem nrm_le (Sy : Sys Y F P h) (H : Ends Y F P h) (X : Marks q x) (a : Arc P h)
    {b : Bool → SC P h x} (hb : ∀ i, ¬(b i).Trv q) (hr : ∀ i j, i ≠ j → ¬(b i).Rel q (b j))
    {W : Bool → ℝ} {Φ Ψ : Bool → ℂ → ℂ} (R : ∀ i, (b i).Rc (W i) (Φ i) (Ψ i))
    (hW : ∀ i, 2 < W i) {k k' : Bool → ℤ} {l : Bool → ℝ → ℂ} {s t : Bool → ℝ}
    {σ : Bool → ℝ → ℝ}
    (M : ∀ i, Nrm X (b i) (W i) (Φ i) a.L (k i) (k' i) (l i) (s i) (t i) (σ i)) :
    k true ≤ k false + q ∧ k' true ≤ k' false + q :=
  by
  have key :
    ∀ i j,
      ∀ y ∈ Ioo (0 : ℝ) 1,
        ∀ y' ∈ Ioo (0 : ℝ) 1, P a.e (l i y) = P a.e (l j y') → i = j ∧ y = y' :=
    fun i j y hy y' hy' e =>
    by
    rw [(M i).pt y hy, (M j).pt y' hy'] at e
    obtain ⟨h1, h2⟩ := md_disj H X hb hr R hW ((M i).σ_m hy) ((M j).σ_m hy') e
    subst h1;
    exact
      ⟨rfl, (M i).σ_i h2⟩
        -- order of the sides
  have ord :
    ∀ {e : ι} {k₁ k₂ : ℤ} {s₁ s₂ : ℝ},
      s₁ ∈ sd x e k₁ → s₂ ∈ sd x e k₂ → s₂ ≤ s₁ + 1 → k₂ ≤ k₁ + q :=
    fun {e k₁ k₂ s₁ s₂} h1 h2 h3 => by
    by_contra! h4
    have h5 : x e (k₁ + 1 + q) ≤ x e k₂ := (X.mono e).monotone (by omega)
    rw [X.per] at h5
    linarith [h1.2, h2.1]
  constructor
  · refine
      ord (M false).s_mem (M true).s_mem
        (order Sy a (fun i => (M i).cont) (fun i => (M i).maps) (fun i => (M i).start)
          (fun i => ?_) key)
    simpa [Function.comp_def] using (continuous_im.tendsto _).comp (M i).fin
  · refine
      ord (M false).t_mem (M true).t_mem
        (order Sy (a.rev Sy.pos) (l := fun i y => a.T (l i (1 - y))) (fun i => ?_)
          (fun i y hy => a.L.m ((M i).maps (flip_mem hy))) (fun i => (M i).fin.comp flip_lt)
          (fun i => ?_) fun i j y hy y' hy' e => ?_)
    · exact
        a.L.d.continuousOn.comp ((M i).cont.comp (by fun_prop) fun y hy => flip_mem hy)
          fun y hy => (M i).maps (flip_mem hy)
    · have h1 : Tendsto (fun y => (l i (1 - y)).im) (𝓝[<] 1) (𝓝 0) := by
        simpa [Function.comp_def] using
          (continuous_im.tendsto _).comp ((M i).start.comp flip_gt)
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
      change _ = (a.T' (a.T (l i (1 - y)))).im
      rw [a.L.l _ ((M i).maps (flip_mem hy))]
    · have e' : P a.f (a.T (l i (1 - y))) = P a.f (a.T (l j (1 - y'))) := e
      rw [a.L.c _ ((M i).maps (flip_mem hy)), a.L.c _ ((M j).maps (flip_mem hy'))] at e'
      obtain ⟨h1, h2⟩ := key i j _ (flip_mem hy) _ (flip_mem hy') e'
      exact ⟨h1, by linarith⟩

theorem nrm_pair (Sy : Sys Y F P h) (H : Ends Y F P h) (X : Marks q x) (a : Arc P h)
    {b₁ b₂ : SC P h x} (h1 : ¬b₁.Trv q) (h2 : ¬b₂.Trv q) (hr : ¬b₁.Rel q b₂) {W₁ W₂ : ℝ}
    {Φ₁ Ψ₁ Φ₂ Ψ₂ : ℂ → ℂ} (R₁ : b₁.Rc W₁ Φ₁ Ψ₁) (R₂ : b₂.Rc W₂ Φ₂ Ψ₂) (hW₁ : 2 < W₁)
    (hW₂ : 2 < W₂) {k₁ k₁' k₂ k₂' : ℤ} {l₁ l₂ : ℝ → ℂ} {s₁ t₁ s₂ t₂ : ℝ} {σ₁ σ₂ : ℝ → ℝ}
    (M₁ : Nrm X b₁ W₁ Φ₁ a.L k₁ k₁' l₁ s₁ t₁ σ₁)
    (M₂ : Nrm X b₂ W₂ Φ₂ a.L k₂ k₂' l₂ s₂ t₂ σ₂) : k₂ ≤ k₁ + q ∧ k₂' ≤ k₁' + q :=
  nrm_le Sy H X a (b := fun u => cond u b₂ b₁) (Bool.rec h1 h2)
    (by
      rintro (_ | _) (_ | _) h
      exacts [absurd rfl h, hr, fun r => hr r.symm, absurd rfl h])
    (W := fun u => cond u W₂ W₁) (Φ := fun u => cond u Φ₂ Φ₁) (Ψ := fun u => cond u Ψ₂ Ψ₁)
    (Bool.rec R₁ R₂) (Bool.rec hW₁ hW₂) (k := fun u => cond u k₂ k₁) (k' := fun u =>
    cond u k₂' k₁') (l := fun u => cond u l₂ l₁) (s := fun u => cond u s₂ s₁) (t := fun u =>
    cond u t₂ t₁) (σ := fun u => cond u σ₂ σ₁) (Bool.rec M₁ M₂)

lemma box {α : Type*} (s : Finset α) (f : α → ℤ) {q : ℕ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, f j ≤ f i + q) : ∃ c : ℤ, ∀ i ∈ s, f i ∈ Finset.Icc c (c + q) :=
  by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp⟩
  · obtain ⟨i, hi, h1⟩ := s.exists_min_image f hs
    exact ⟨f i, fun j hj => Finset.mem_Icc.2 ⟨h1 j hj, hf i hi j hj⟩⟩

/-- the classes over one arc number at most `(q + 1) ^ 2` -/
theorem fiber (Sy : Sys Y F P h) (H : Ends Y F P h) (X : Marks q x) (a : Arc P h)
    {κ : Type*} (I : Finset κ) {b : κ → SC P h x} (hb : ∀ i, ¬(b i).Trv q)
    (hr : ∀ i j, i ≠ j → ¬(b i).Rel q (b j)) {W : κ → ℝ} {Φ Ψ : κ → ℂ → ℂ}
    (R : ∀ i, (b i).Rc (W i) (Φ i) (Ψ i)) (hW : ∀ i, 2 < W i)
    (hI : ∀ i ∈ I, ∃ N, a.Rel Sy.pos ⟨(b i).e, (b i).f, (b i).T, (b i).T', (b i).L, N⟩) :
    I.card ≤ (q + 1) ^ 2 :=
  by
  have h1 : ∀ i, ∃ k k' l s t σ, i ∈ I → Nrm X (b i) (W i) (Φ i) a.L k k' l s t σ :=
    fun i => by
    by_cases hi : i ∈ I
    · obtain ⟨N, r⟩ := hI i hi
      obtain ⟨k, k', l, s, t, σ, h2⟩ := exists_nrm H X Sy.pos a (b i) N (R i) r
      exact ⟨k, k', l, s, t, σ, fun _ => h2⟩
    · exact ⟨0, 0, fun _ => 0, 0, 0, id, fun h => absurd h hi⟩
  choose k k' l s t σ h1 using h1
  have h2 : ∀ i ∈ I, ∀ j ∈ I, k j ≤ k i + q ∧ k' j ≤ k' i + q := fun i hi j hj =>
    by
    by_cases hij : i = j
    · subst hij; exact ⟨by omega, by omega⟩
    · exact
        nrm_pair Sy H X a (hb i) (hb j) (hr i j hij) (R i) (R j) (hW i) (hW j) (h1 i hi)
          (h1 j hj)
  obtain ⟨c, hc⟩ := box I k (q := q) fun i hi j hj => (h2 i hi j hj).1
  obtain ⟨c', hc'⟩ := box I k' (q := q) fun i hi j hj => (h2 i hi j hj).2
  refine
    (Finset.card_le_card_of_injOn (t := Finset.Icc c (c + q) ×ˢ Finset.Icc c' (c' + q))
          (fun i => (k i, k' i))
          (fun i hi => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hc i hi, hc' i hi⟩))
          fun i hi j hj e => ?_).trans
      (le_of_eq ?_)
  · simp only [Prod.mk.injEq] at e
    by_contra hij
    have r1 := (h1 i hi).rel
    have r2 := (h1 j hj).rel
    rw [← e.1, ← e.2] at r2
    exact hr i j hij (r1.symm.trans r2)
  · rw [Finset.card_product, Int.card_Icc, Int.card_Icc, sq]; congr 1 <;> omega

/-! ## 3. Classes around the petals of one flower -/

/-- a class whose lift is a translation goes at most one turn -/
theorem one_turn (H : Ends Y F P h) (X : Marks q x) {b : SC P h x} (hb : ¬ b.Trv q) {W : ℝ}
    {Φ Ψ : ℂ → ℂ} (R : b.Rc W Φ Ψ) (hW : 2 < W) (hef : b.e = b.f) {n : ℤ} (hT : ∀ z ∈ S (h b.e),
    b.T z = z + n) :
    b.k' - n * q ≠ b.k ∧ b.k' - n * q ≤ b.k + q ∧ b.k ≤ b.k' - n * q + q := by
  obtain ⟨c1, c2, ⟨s, s1, s2⟩, t, t1, t2⟩ := SC.md_spec R
  set k₀ := b.k' - n * q with hk₀
  have t3 : t - n ∈ sd x b.e k₀ := by rw [hef]; exact sd_shift X t1
  have t4 : Tendsto (SC.md W Φ) (𝓝[<] 1) (𝓝 ((t - n : ℝ) : ℂ)) := by
    push_cast
    refine (t2.sub_const (n : ℂ)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
    rw [hT _ (c2 hy)]
    ring
  let l := SC.md W Φ
  -- the closed curve
  let E : Set ℂ := insert (s : ℂ) (l '' Ioo 0 1) ∪ insert ((t - n : ℝ) : ℂ) ((fun y => l (1 - y))
      '' Ioo 0 1)
  have hj : JoinedIn E (s : ℂ) ((t - n : ℝ) : ℂ) := by
    have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have j1 := joined_start c1 s2 hm
    have j2 := joined_start (l := fun y => l (1 - y)) (c1.comp (by fun_prop) fun y hy => flip_mem
        hy) (t4.comp flip_lt) hm
    have e : l (1 - 1 / 2) = l (1 / 2) := by norm_num
    rw [e] at j2
    exact (j1.mono subset_union_left).trans (j2.mono subset_union_right).symm
  have hE : ∀ z ∈ E, z = (s : ℂ) ∨ z = ((t - n : ℝ) : ℂ) ∨ ∃ y ∈ Ioo (0 : ℝ) 1, z = l y := by
    rintro z ((h1 | ⟨y, hy, h1⟩) | (h1 | ⟨y, hy, h1⟩))
    exacts [.inl h1, .inr (.inr ⟨y, hy, h1.symm⟩), .inr (.inl h1), .inr (.inr ⟨1 - y, flip_mem hy,
        h1.symm⟩)]
  have him : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < (l y).im := fun y hy => (c2 hy).1
  have hE0 : ∀ z ∈ E, 0 ≤ z.im := fun z hz => by
    rcases hE z hz with rfl | rfl | ⟨y, hy, rfl⟩
    · simp
    · simp
    · exact (him y hy).le
  have no : ∀ z ∈ E, ∀ w ∈ E, z = w + 1 → s = t - n + 1 ∨ t - n = s + 1 := fun z hz w hw e => by
    have e' : z.im = w.im := by rw [e]; simp
    rcases hE z hz with rfl | rfl | ⟨y, hy, rfl⟩ <;> rcases hE w hw with rfl | rfl | ⟨y', hy', rfl⟩
    · have : s = s + 1 := by exact_mod_cast e
      linarith
    · exact .inl (by exact_mod_cast e)
    · have := him y' hy'; rw [← e'] at this; simp at this
    · exact .inr (by exact_mod_cast e)
    · have : t - n = t - n + 1 := by exact_mod_cast e
      linarith
    · have := him y' hy'; rw [← e'] at this; simp at this
    · have := him y hy; rw [e'] at this; simp at this
    · have := him y hy; rw [e'] at this; simp at this
    · obtain ⟨-, h1⟩ := md_disj H X (κ := Unit) (b := fun _ => b) (fun _ => hb) (fun i j hij =>
        absurd (Subsingleton.elim i j) hij) (fun _ => R) (fun _ => hW) (i := ()) (j := ())
        hy hy' (by
        change P b.e (l y) = P b.e (l y')
        rw [e, (H.af b.e).period _ (c2 hy')])
      rw [h1] at e; simp at e
  refine ⟨fun h1 => hb ⟨hef, n, hT, by rw [← h1, hk₀]; ring⟩, ?_, ?_⟩
  · by_contra! h4
    have h5 : x b.e (b.k + 1 + q) ≤ x b.e k₀ := (X.mono _).monotone (by omega)
    rw [X.per] at h5
    have h6 : s + 1 < t - n := by linarith [s1.2, t3.1]
    obtain ⟨z, hz, w, hw, e⟩ := turn hE0 (by simp) (by simp) (by simpa using h6) hj
    rcases no z hz w hw e with h7 | h7 <;> linarith
  · by_contra! h4
    have h5 : x b.e (k₀ + 1 + q) ≤ x b.e b.k := (X.mono _).monotone (by omega)
    rw [X.per] at h5
    have h6 : t - n + 1 < s := by linarith [t3.2, s1.1]
    obtain ⟨z, hz, w, hw, e⟩ := turn hE0 (by simp) (by simp) (by simpa using h6) hj.symm
    rcases no z hz w hw e with h7 | h7 <;> linarith

/-- classes whose lifts are translations are related if their sides are -/
theorem rel_trans (H : Ends Y F P h) {b₁ b₂ : SC P h x} (h1 : b₁.e = b₁.f)
    (h2 : b₂.e = b₂.f) (h12 : b₁.e = b₂.e) {n₁ n₂ j : ℤ}
    (hT₁ : ∀ z ∈ S (h b₁.e), b₁.T z = z + n₁) (hT₂ : ∀ z ∈ S (h b₂.e), b₂.T z = z + n₂)
    (hk :
      (b₂.k = b₁.k + j * q ∧ b₂.k' - n₂ * q = b₁.k' - n₁ * q + j * q) ∨
        (b₂.k = b₁.k' - n₁ * q + j * q ∧ b₂.k' - n₂ * q = b₁.k + j * q)) :
    b₁.Rel q b₂ :=
  by
  obtain ⟨e₁, f₁, T₁, T₁', L₁, k₁, k₁', s₁, t₁, u₁, v₁, a1, a2, a3, a4⟩ := b₁
  obtain ⟨e₂, f₂, T₂, T₂', L₂, k₂, k₂', s₂, t₂, u₂, v₂, c1, c2, c3, c4⟩ := b₂
  dsimp only at h1 h2 h12 hT₁ hT₂ hk
  subst h1 h2 h12
  refine ⟨_, _, lift_shift (H.af e₁) j, ?_⟩
  rcases hk with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · refine .inl ⟨rfl, rfl, j, j + n₂ - n₁, fun z hz => ⟨rfl, ?_⟩, h3, ?_⟩
    · dsimp only
      rw [hT₂ _ (CanonProof.add_mem hz j), hT₁ z hz]; push_cast; ring
    · dsimp only
      linear_combination h4
  · refine .inr ⟨rfl, rfl, j - n₁, j + n₂, fun z hz => ⟨?_, ?_⟩, ?_, ?_⟩
    · dsimp only; rw [hT₁ z hz]; push_cast; ring
    · dsimp only; rw [hT₂ _ (CanonProof.add_mem hz j)]; push_cast; ring
    · dsimp only
      linear_combination h3
    · dsimp only
      linear_combination h4

/-! ## 4. The count -/

/-- the arc of a class that is not a translation has at least the width of the class -/
lemma le_wid (Sy : Sys Y F P h) (hQ : QuadMap) {b : SC P h x} (N : Nt (h b.e) (h b.f) b.T)
    {W : ℝ} {Φ Ψ : ℂ → ℂ} (R : b.Rc W Φ Ψ) :
    W ≤ (⟨b.e, b.f, b.T, b.T', b.L, N⟩ : Arc P h).wid :=
  by
  have h1 := R.width
  have h2 :
    pw (Fam (S (h b.e)) (sideA (h b.e) (Ioo b.s b.t)) (sideB (h b.e) b.T (Ioo b.u b.v))) ≤
      pw (Fam (S (h b.e)) {low (h b.e)} {far (h b.e) b.T}) :=
    pw_mono fun c hc =>
      by
      obtain ⟨k1, ⟨s, -, k2⟩, t, -, k3⟩ := mem_sides.1 hc
      refine
        ⟨k1,
          ⟨_, rfl,
            tendsto_low.2
              ⟨by simpa [Function.comp_def] using (continuous_im.tendsto _).comp k2, ?_⟩⟩,
          _, rfl,
          tendsto_far.2
            ⟨by simpa [Function.comp_def] using (continuous_im.tendsto _).comp k3, ?_⟩⟩
      · filter_upwards [Ioo_mem_nhdsGT c.lt] with t ht using k1 t ht
      · filter_upwards [Ioo_mem_nhdsLT c.lt] with t ht using k1 t ht
  rw [h1, quad_width Sy hQ ⟨b.e, b.f, b.T, b.T', b.L, N⟩] at h2
  by_contra! h3
  rcases le_or_gt (⟨b.e, b.f, b.T, b.T', b.L, N⟩ : Arc P h).wid 0 with h4 | h4
  · rw [ENNReal.ofReal_of_nonpos h4] at h2
    exact absurd h2 (not_le.2 (ENNReal.ofReal_pos.2 R.pos))
  · exact absurd ((ENNReal.ofReal_le_ofReal_iff h4.le).1 h2) (not_le.2 h3)

/-- **The number of side classes** over a finite set `E` of ends, if at most `M` arcs of width
greater than 2 are over `E`. -/
theorem card_le' (Sy : Sys Y F P h) (hQ : QuadMap) (X : Marks q x) (E : Finset ι) {M : ℕ}
    (hM : ∀ (m : ℕ) (A : Fin m → Arc P h), (∀ i j, i ≠ j → ¬ (A i).Rel Sy.pos (A j)) → (∀ i,
        2 < (A i).wid ∧ (A i).e ∈ E ∧ (A i).f ∈ E) → m ≤ M)
    {m : ℕ} {b : Fin m → SC P h x} (hE : ∀ i, (b i).e ∈ E ∧ (b i).f ∈ E) (hb : ∀ i, ¬ (b i).Trv q)
        (hr : ∀ i j, i ≠ j → ¬ (b i).Rel q (b j)) {W : Fin m → ℝ} {Φ Ψ : Fin m → ℂ → ℂ} (R : ∀ i,
        (b i).Rc (W i) (Φ i) (Ψ i))
    (hW : ∀ i, 2 < W i) : m ≤ M * (q + 1) ^ 2 + E.card * q ^ 2 := by
  classical
  have H : Ends Y F P h := ⟨Sy.af, Sy.disj⟩
  have hq0 : (0 : ℤ) < q := by have := X.two_le; omega
  let Nn : Fin m → Prop := fun i => Nt (h (b i).e) (h (b i).f) (b i).T
  -- classes that are not translations
  have part1 : (Finset.univ.filter Nn).card ≤ M * (q + 1) ^ 2 := by
    let B := {i // Nn i}
    let ar : B → Arc P h := fun i => ⟨(b i).e, (b i).f, (b i).T, (b i).T', (b i).L, i.property⟩
    let rr : Setoid B := ⟨fun i j => (ar i).Rel Sy.pos (ar j), fun i => .inl (Arc.Eqv.refl _),
        fun r => r.symm, fun r r' => r.trans r'⟩
    let g : B → B := fun i => (⟦i⟧ : Quotient rr).out
    have g1 : ∀ i, (ar (g i)).Rel Sy.pos (ar i) := fun i => Quotient.mk_out (s := rr) i
    have g2 : ∀ i j, (ar (g i)).Rel Sy.pos (ar (g j)) → g i = g j := fun i j hij => by
      have : (⟦g i⟧ : Quotient rr) = ⟦g j⟧ := Quotient.sound hij
      simp only [g, Quotient.out_eq] at this
      simp only [g, this]
    have c1 : ((Finset.univ : Finset B).image g).card ≤ M := by
      set I := (Finset.univ : Finset B).image g with hI
      refine hM I.card (fun k => ar (I.equivFin.symm k)) (fun i j hij r => ?_) fun i => ⟨(hW
          _).trans_le (le_wid Sy hQ (I.equivFin.symm i).val.property (R _)), (hE _).1, (hE _).2⟩
      obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 (I.equivFin.symm i).property
      obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 (I.equivFin.symm j).property
      rw [← hi', ← hj'] at r
      have h1 := g2 _ _ r
      rw [hi', hj'] at h1
      exact hij (I.equivFin.symm.injective (Subtype.ext h1))
    have c2 : ∀ a ∈ (Finset.univ : Finset B).image g, ((Finset.univ : Finset B).filter fun i => g
        i = a).card ≤ (q + 1) ^ 2 := fun a _ =>
      fiber Sy H X (ar a) _ (b := fun i : B => b i) (fun i => hb i) (fun i j hij => hr i j fun e
          => hij (Subtype.ext e)) (fun i => R i) (fun i => hW i) fun i hi => ⟨i.property, by
        have h1 := g1 i
        rw [(Finset.mem_filter.1 hi).2] at h1; exact h1⟩
    have c3 := Finset.card_le_mul_card_image (f := g) (Finset.univ : Finset B) _ c2
    rw [Finset.card_univ, Fintype.card_subtype] at c3
    calc _ ≤ _ := c3
      _ ≤ (q + 1) ^ 2 * M := Nat.mul_le_mul_left _ c1
      _ = _ := mul_comm _ _
  -- translations
  have part2 : (Finset.univ.filter fun i => ¬ Nn i).card ≤ E.card * q ^ 2 := by
    have h1 : ∀ i, ∃ n : ℤ, ¬ Nn i → (b i).e = (b i).f ∧ ∀ z ∈ S (h (b i).e), (b i).T z = z + n :=
        fun i => by
      by_cases hi : Nn i
      · exact ⟨0, fun h => absurd hi h⟩
      · simp only [Nn, Nt] at hi; push Not at hi
        obtain ⟨z, h2, h3⟩ := hi
        obtain ⟨h4, n, h5⟩ := Sy.triv (b i).L h2 h3
        exact ⟨n, fun _ => ⟨h4, h5⟩⟩
    choose n h1 using h1
    let k₀ : Fin m → ℤ := fun i => (b i).k' - n i * q
    have h2 : ∀ i, ¬ Nn i → k₀ i ≠ (b i).k ∧ k₀ i ≤ (b i).k + q ∧ (b i).k ≤ k₀ i + q :=
        fun i hi => one_turn H X (hb i) (R i) (hW i) (h1 i hi).1 (h1 i hi).2
    refine (Finset.card_le_card_of_injOn (t := E ×ˢ (Finset.Ico (0 : ℤ) q ×ˢ Finset.Icc (1 : ℤ)
        q)) (fun i => ((b i).e, min (b i).k (k₀ i) % q, |k₀ i - (b i).k|)) (fun i hi => ?_)
        fun i hi j hj e => ?_).trans (le_of_eq ?_)
    · obtain ⟨h3, h4, h5⟩ := h2 i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨(hE i).1, Finset.mem_product.2
          ⟨Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hq0.ne', Int.emod_lt_of_pos _ hq0⟩,
          Finset.mem_Icc.2 ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩⟩⟩)
      exact Int.one_le_abs (sub_ne_zero.2 h3)
    · have hi := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hj := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      obtain ⟨h3, -, -⟩ := h2 i hi
      obtain ⟨h4, -, -⟩ := h2 j hj
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      have e2' : (q : ℤ) ∣ min (b j).k (k₀ j) - min (b i).k (k₀ i) := Int.ModEq.dvd e2
      obtain ⟨u, hu⟩ := e2'
      by_contra hij
      refine hr i j hij (rel_trans H (h1 i hi).1 (h1 j hj).1 e1 (h1 i hi).2 (h1 j hj).2 (j := u) ?_)
      change ((b j).k = (b i).k + u * q ∧ k₀ j = k₀ i + u * q) ∨ ((b j).k = k₀ i + u * q ∧ k₀ j =
          (b i).k + u * q)
      rw [mul_comm u]
      generalize (q : ℤ) * u = v at hu ⊢
      rcases lt_or_gt_of_ne h3 with a1 | a1 <;> rcases lt_or_gt_of_ne h4 with a2 | a2
      · rw [min_eq_right a1.le, min_eq_right a2.le] at hu
        rw [abs_of_neg (by omega), abs_of_neg (by omega)] at e3
        left; omega
      · rw [min_eq_right a1.le, min_eq_left a2.le] at hu
        rw [abs_of_neg (by omega), abs_of_pos (by omega)] at e3
        right; omega
      · rw [min_eq_left a1.le, min_eq_right a2.le] at hu
        rw [abs_of_pos (by omega), abs_of_neg (by omega)] at e3
        right; omega
      · rw [min_eq_left a1.le, min_eq_left a2.le] at hu
        rw [abs_of_pos (by omega), abs_of_pos (by omega)] at e3
        left; omega
    · rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Icc, sq]; congr 2; omega
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) Nn
  rw [Finset.card_univ, Fintype.card_fin] at h3
  omega

end MLC.Sd
