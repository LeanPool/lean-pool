/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SdG

/-!
# Light classes, II: full side classes, classes of width `⊤`, classes that go more than one turn

`notes-review/AL-blueprint-A.md`, package B3.

* `SC.fam`, `SC.w`, `SC.Mem`: the curves of a side class in the strip, their width, and the curves
  of the class in the surface. `SC.Full`: both intervals are whole sides.
* `mem_le`: `pw {c | b.Mem c} ≤ b.w`. `group`: classes that are the same up to deck maps count once.
* `top_hop`: **a side class with full sides and width `⊤` is trivial, or `T` is a translation and
  the two sides are neighbours (a hop).**
* `far_le`: the curves around one flower that go more than one turn have width at most `h`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Sd.SC
open MLC.CanonProof MLC.Funnel MLC.Pw MLC.Surf
variable {ι : Type*} {P : ι → ℂ → ℂ} {h : ι → ℝ} {x : ι → ℤ → ℝ}

/-- the curves of the class, in the strip -/
def fam (b : SC P h x) : Set Cv :=
  Fam (S (h b.e)) (sideA (h b.e) (Ioo b.s b.t)) (sideB (h b.e) b.T (Ioo b.u b.v))
/-- the width of the class -/
noncomputable def w (b : SC P h x) : ℝ≥0∞ := pw b.fam
/-- the curves of the class, in the surface -/
def Mem (b : SC P h x) (c : Cv) : Prop := ∃ g ∈ b.fam, Img (P b.e) g c
/-- the two intervals are whole sides -/
def Full (b : SC P h x) : Prop :=
  b.s = x b.e b.k ∧ b.t = x b.e (b.k + 1) ∧ b.u = x b.f b.k' ∧ b.v = x b.f (b.k' + 1)

lemma full_full {q : ℕ} (X : Marks q x) {e f : ι} {T T' : ℂ → ℂ}
    (L : Lift (P e) (P f) (h e) (h f) T T') (k k' : ℤ) : (SC.full X L k k').Full :=
  ⟨rfl, rfl, rfl, rfl⟩
end MLC.Sd.SC

namespace MLC.Lc
open MLC.CanonProof MLC.Funnel MLC.Pw MLC.Surf MLC.Sd

variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}
  {x : ι → ℤ → ℝ} {q : ℕ}

lemma no_crit (H : Ends Y F P h) (e : ι) : {z ∈ S (h e) | deriv (P e) z = 0}.Countable := by
  rw [show {z ∈ S (h e) | deriv (P e) z = 0} = ∅ from
      eq_empty_of_forall_notMem fun z hz => (H.af e).deriv_ne z hz.1 hz.2];
  exact countable_empty

theorem mem_le (H : Ends Y F P h) (b : SC P h x) : pw {c | b.Mem c} ≤ b.w :=
  w3 (isOpen_S _) (H.af b.e).diff (no_crit H _) (fun _ hg => hg.1) fun c ⟨g, h1, h2⟩ =>
    ⟨g, h1, c, h2, Part.refl c⟩

/-- a translated curve -/
def sh (g : Cv) (a : ℂ) : Cv :=
  ⟨g.a, g.b, fun t => g.γ t + a, g.γ', g.X, g.lt, g.cont.add continuousOn_const, g.cnt,
    fun t ht => (g.der t ht).add_const a⟩

/-- the curves of a class, moved to the strip of an equal class -/
lemma fam_same (X : Marks q x) {b₁ b₂ : SC P h x} (f₁ : b₁.Full) (f₂ : b₂.Full) {V : ℂ → ℂ}
    (s : b₁.Same q b₂ V) : ∃ n : ℤ, ∀ g ∈ b₁.fam, sh g n ∈ b₂.fam :=
  by
  obtain ⟨e₁, f₁', T₁, T₁', L₁, k₁, k₁', s₁, t₁, u₁, v₁, a1, a2, a3, a4⟩ := b₁
  obtain ⟨e₂, f₂', T₂, T₂', L₂, k₂, k₂', s₂, t₂, u₂, v₂, b1, b2, b3, b4⟩ := b₂
  obtain ⟨h1, h2, n, m, h3, h4, h5⟩ := s
  obtain ⟨c1, c2, c3, c4⟩ := f₁
  obtain ⟨d1, d2, d3, d4⟩ := f₂
  dsimp only at h1 h2 h3 h4 h5 c1 c2 c3 c4 d1 d2 d3 d4
  subst h1 h2 h4 h5 c1 c2 c3 c4 d1 d2 d3 d4
  refine ⟨n, fun g hg => ?_⟩
  obtain ⟨g1, ⟨s, s1, s2⟩, t, t1, t2⟩ := mem_sides.1 hg
  dsimp only at g1 s1 s2 t1 t2
  refine
    mem_sides.2
      ⟨fun r hr => add_mem (g1 r hr) n, ⟨s + n, X.add s1, ?_⟩, t + m, X.add t1, ?_⟩
  · push_cast; exact s2.add_const _
  · push_cast
    refine (t2.add_const (m : ℂ)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT g.lt] with r hr
    obtain ⟨k1, k2⟩ := h3 _ (g1 r hr)
    change _ = T₂ (g.γ r + n)
    rw [← k1, k2]

lemma mem_same (H : Ends Y F P h) (X : Marks q x) {b₁ b₂ : SC P h x} (f₁ : b₁.Full)
    (f₂ : b₂.Full) {V : ℂ → ℂ} (s : b₁.Same q b₂ V) {c : Cv} (hc : b₁.Mem c) : b₂.Mem c :=
  by
  obtain ⟨n, hn⟩ := fam_same X f₁ f₂ s
  obtain ⟨g, g1, g2, g3, g4⟩ := hc
  refine ⟨sh g n, hn g g1, g2, g3, fun t ht => ?_⟩
  rw [g4 t ht, ← s.1]
  exact ((H.af b₁.e).per (g1.1 t ht) n).symm

/-- classes that are the same count once -/
theorem group (H : Ends Y F P h) (X : Marks q x) {B : Set (SC P h x)} {θ : ℝ≥0∞}
    (h1 : ∀ b ∈ B, b.Full ∧ b.w ≤ θ) (h2 : ∀ b ∈ B, ∀ b' ∈ B, ∃ V, b.Same q b' V) :
    pw {c | ∃ b ∈ B, b.Mem c} ≤ θ :=
  by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, h0⟩
  · simp [pw_empty]
  · have h3 : {c | ∃ b ∈ B, b.Mem c} ⊆ {c | b₀.Mem c} :=
      by
      rintro c ⟨b, hb, hc⟩
      obtain ⟨V, s⟩ := h2 b hb b₀ h0
      exact mem_same H X (h1 b hb).1 (h1 b₀ h0).1 s hc
    exact (pw_mono h3).trans ((mem_le H b₀).trans (h1 b₀ h0).2)

/-! ## Width `⊤` -/

/-- **two intervals of the line with a gap between them have finite width** -/
theorem gap_ne_top (hQ : QuadMap) {h s t u v : ℝ} (hh : 0 < h) (hst : s < t) (huv : u < v)
    (hd : t < u ∨ v < s) : pw (Fam (S h) (sideA h (Ioo s t)) (sideB h id (Ioo u v))) ≠ ⊤ :=
  by
  have L : Lift id id h h id id :=
    ⟨differentiableOn_id, mapsTo_id _, differentiableOn_id, mapsTo_id _, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  have hπ := Real.pi_pos
  obtain ⟨μ, μ', Lμ, m1, m2, k, hk, M⟩ := exists_open' hh hst
  obtain ⟨ν, ν', Lν, n1, n2, k', hk', N⟩ := exists_open' hh huv
  have M' := mob_comp (M.inv Lμ) N Lμ.m'
  have mono : ∀ {a b : ℝ}, a < b → Real.exp (π * a / h) < Real.exp (π * b / h) := fun hab =>
    Real.exp_lt_exp.2 (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hπ) hh)
  have e2 := mono hst
  have e3 := mono huv
  have e1 :
    Real.exp (π * t / h) < Real.exp (π * u / h) ∨
      Real.exp (π * v / h) < Real.exp (π * s / h) :=
    hd.imp mono mono
  have C : ∃ a b c d, Cf 1 1 (fun z => ν (id (μ' z))) a b c d :=
    by
    clear M N mono
    generalize Real.exp (π * s / h) = p at *
    generalize Real.exp (π * t / h) = r at *
    generalize Real.exp (π * u / h) = p₁ at *
    generalize Real.exp (π * v / h) = q₁ at *
    have hkk := mul_pos hk' hk
    have hdet := M'.det
    have a1 : k' * (k * r) + -k' * p₁ * -(-k) = -(k' * k * (p₁ - r)) := by ring
    have a2 : k' * -(-k * p) + -k' * p₁ * k = -(k' * k * (p₁ - p)) := by ring
    have a3 : -k' * (k * r) + k' * q₁ * -(-k) = k' * k * (q₁ - r) := by ring
    have a4 : -k' * -(-k * p) + k' * q₁ * k = k' * k * (q₁ - p) := by ring
    rw [a1, a2, a3, a4] at hdet M'
    rcases e1 with e1 | e1
    · have b1 := mul_pos hkk (sub_pos.2 e1)
      have b2 := mul_pos hkk (sub_pos.2 (e2.trans e1))
      have b3 := mul_pos hkk (sub_pos.2 (e1.trans e3))
      have b4 := mul_pos hkk (sub_pos.2 (e2.trans (e1.trans e3)))
      have c1 := mul_pos b1 b3
      have c2 := mul_pos b2 b4
      have c3 := mul_pos b1 b4
      have c4 := mul_pos b2 b3
      exact ⟨_, _, _, _, M', one_pos, one_pos, by linarith, by linarith, by linarith⟩
    · have b1 := mul_pos hkk (sub_pos.2 (e3.trans (e1.trans e2)))
      have b2 := mul_pos hkk (sub_pos.2 (e3.trans e1))
      have b3 := mul_pos hkk (sub_pos.2 (e1.trans e2))
      have b4 := mul_pos hkk (sub_pos.2 e1)
      have c1 := mul_pos b1 b3
      have c2 := mul_pos b2 b4
      have c3 := mul_pos b1 b4
      have c4 := mul_pos b2 b3
      exact ⟨_, _, _, _, M', one_pos, one_pos, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨a, b, c, d, C⟩ := C
  obtain ⟨W, Φ, Ψ, R⟩ := srec_of hQ L ⟨Lμ, m1, m2⟩ ⟨Lν, n1, n2⟩ C
  rw [R.width]; exact ENNReal.ofReal_ne_top

/-- a class of an arc that is not a translation has finite width -/
theorem nt_ne_top (Sy : Sys Y F P h) (hQ : QuadMap) {b : SC P h x}
    (N : Nt (h b.e) (h b.f) b.T) : b.w ≠ ⊤ :=
  by
  refine
    ((pw_mono fun c hc => ?_).trans_lt
        ((quad_width Sy hQ ⟨b.e, b.f, b.T, b.T', b.L, N⟩).trans_lt
          ENNReal.ofReal_lt_top)).ne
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

/-- the end of a curve whose lift is a translation -/
lemma tr_end {b : SC P h x} {n : ℤ} (hT : ∀ z ∈ S (h b.e), b.T z = z + n) {g : Cv}
    (hg : g ∈ b.fam) :
    ∃ s ∈ Ioo b.s b.t,
      ∃ t ∈ Ioo b.u b.v,
        Tendsto g.γ (𝓝[>] g.a) (𝓝 (s : ℂ)) ∧ Tendsto g.γ (𝓝[<] g.b) (𝓝 ((t - n : ℝ) : ℂ)) :=
  by
  obtain ⟨g1, ⟨s, s1, s2⟩, t, t1, t2⟩ := mem_sides.1 hg
  refine ⟨s, s1, t, t1, s2, ?_⟩
  push_cast
  exact
    (t2.sub_const (n : ℂ)).congr'
      (by filter_upwards [Ioo_mem_nhdsLT g.lt] with r hr; rw [hT _ (g1 r hr)]; ring)

/-- **Full sides and width `⊤`: trivial or a hop.** -/
theorem top_hop (Sy : Sys Y F P h) (hQ : QuadMap) (X : Marks q x) {b : SC P h x}
    (f : b.Full) (hw : b.w = ⊤) :
    b.e = b.f ∧
      ∃ n : ℤ,
        (∀ z ∈ S (h b.e), b.T z = z + n) ∧
          (b.k' = b.k + n * q ∨ b.k' = b.k + n * q + 1 ∨ b.k' = b.k + n * q - 1) :=
  by
  by_cases N : Nt (h b.e) (h b.f) b.T
  · exact absurd hw (nt_ne_top Sy hQ N)
  · simp only [Nt] at N; push Not at N
    obtain ⟨z, h2, h3⟩ := N
    obtain ⟨h4, n, h5⟩ := Sy.triv b.L h2 h3
    refine ⟨h4, n, h5, ?_⟩
    by_contra! h6
    obtain ⟨h6, h7, h8⟩ := h6
    obtain ⟨f1, f2, f3, f4⟩ := f
    have hu : b.u - n = x b.e (b.k' - n * q) := by
      rw [f3, h4, show b.k' - n * q = b.k' + -n * q by ring, X.per']; push_cast; ring
    have hv : b.v - n = x b.e (b.k' - n * q + 1) := by
      rw [f4, h4, show b.k' - n * q + 1 = b.k' + 1 + -n * q by ring, X.per']; push_cast;
      ring
    refine
      gap_ne_top hQ (Sy.pos b.e) b.hst (u := b.u - n) (v := b.v - n) (by linarith [b.huv])
        ?_ (top_le_iff.1 (hw.symm.le.trans (pw_mono fun g hg => ?_)))
    · rw [hu, hv, f1, f2]
      rcases lt_or_gt_of_ne h6 with h9 | h9
      · exact .inr (X.mono _ (by omega))
      · exact .inl (X.mono _ (by omega))
    · obtain ⟨s, s1, t, t1, s2, t2⟩ := tr_end h5 hg
      exact
        mem_sides.2 ⟨hg.1, ⟨s, s1, s2⟩, t - n, ⟨by linarith [t1.1], by linarith [t1.2]⟩, t2⟩

/-! ## More than one turn -/

/--
the curves around the flower `e` that end more than one turn away from their start have width at
most `h e`
-/
theorem far_le (H : Ends Y F P h) (X : Marks q x) (e : ι) :
    pw
        {c |
          ∃ b : SC P h x,
            b.e = e ∧
              b.f = e ∧
                (∃ n : ℤ,
                    (∀ z ∈ S (h b.e), b.T z = z + n) ∧
                      (b.k + q < b.k' - n * q ∨ b.k' - n * q + q < b.k)) ∧
                  b.Mem c} ≤
      ENNReal.ofReal (h e) :=
  by
  refine
    (w3_per (H.af e).diff (no_crit H e) (H.af e).period (σ := fun _ => 1) measurable_const
          (fun _ _ => rfl) ?_).trans
      (by simp [vol_Fd])
  rintro c ⟨b, rfl, h1, ⟨n, h2, h3⟩, g, g1, g2⟩
  refine ⟨g, g1.1, ?_, c, g2, Part.refl c⟩
  obtain ⟨s, s1, t, t1, s2, t2⟩ := tr_end h2 g1
  have s3 := b.hI s1
  have t3 : t - n ∈ sd x b.e (b.k' - n * q) := by
    have := b.hJ t1
    rw [h1] at this
    exact sd_shift X this
  have key :
    ∀ κ : ℂ,
      ‖κ‖ = 1 → 1 ≤ (κ * ((t - n : ℝ) : ℂ)).im - (κ * (s : ℂ)).im → 1 ≤ g.len fun _ => 1 :=
    fun κ hκ h4 =>
    by
    have h5 :=
      g.im_le_len (F := fun z => κ * z) isOpen_univ (by fun_prop) (fun _ _ => mem_univ _)
        ((continuous_im.tendsto _).comp (s2.const_mul κ))
        ((continuous_im.tendsto _).comp (t2.const_mul κ))
    have h6 : (fun z : ℂ => ENNReal.ofReal ‖deriv (fun z => κ * z) z‖) = fun _ => 1 := by
      funext z; simp [hκ]
    rw [h6] at h5
    exact (by simpa using ENNReal.ofReal_le_ofReal h4 : (1 : ℝ≥0∞) ≤ _).trans h5
  rcases h3 with h3 | h3
  · have h4 : x b.e (b.k + 1 + q) ≤ x b.e (b.k' - n * q) := (X.mono _).monotone (by omega)
    rw [X.per] at h4
    refine key I (by simp) ?_
    simp only [I_mul_im, ofReal_re]; linarith [s3.2, t3.1]
  · have h4 : x b.e (b.k' - n * q + 1 + q) ≤ x b.e b.k := (X.mono _).monotone (by omega)
    rw [X.per] at h4
    refine key (-I) (by simp) ?_
    simp only [neg_mul, neg_im, I_mul_im, ofReal_re]; linarith [s3.1, t3.2]

end MLC.Lc
