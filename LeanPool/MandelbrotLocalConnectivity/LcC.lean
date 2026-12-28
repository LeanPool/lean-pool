/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LcB
public import LeanPool.MandelbrotLocalConnectivity.LcA

/-!
# Light classes, III: the side classes over one arc

`notes-review/AL-blueprint-A.md`, package B3. `arc_le`: let `a` be an arc, and `θ` a bound. The
curves in side classes over `a` of width at most `θ` have width at most `4 + (q + 1) ^ 2 θ`
altogether.
Proof. The curves that start or end at distance at most 1 from the vertical sides of the rectangle
of `a` have width at most 4 (`rect_bad`). The other ones join two sides that are also joined by
leaves of the
middle part of the rectangle, which is embedded in the surface. So there are at most `q + 1`
choices for each side (`order`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Lc
open MLC.CanonProof MLC.Funnel MLC.Pw MLC.Surf MLC.Sd

lemma pw_fin {κ : Type*} (s : Finset κ) (Γ : κ → Set Cv) {θ : ℝ≥0∞}
    (h : ∀ i ∈ s, pw (Γ i) ≤ θ) : pw (⋃ i ∈ s, Γ i) ≤ s.card * θ := by
  classical
    induction s using Finset.induction_on with
  | empty => simp [pw_empty]
  | insert i s hi
    ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi]
    refine
      (pw_union_le _ _).trans
        ((add_le_add (h i (Finset.mem_insert_self _ _))
              (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).trans
          (le_of_eq ?_))
    push_cast; ring

/-- a set of integers of diameter at most `q` -/
lemma box' {K : Set ℤ} {q : ℕ} (h : ∀ i ∈ K, ∀ j ∈ K, j ≤ i + q) :
    ∃ c : ℤ, ∀ i ∈ K, i ∈ Finset.Icc c (c + q) :=
  by
  rcases K.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨c, hc, h1⟩ :=
      Int.exists_least_of_bdd (P := (· ∈ K))
        ⟨i - q, fun j hj => by have := h j hj i hi; linarith⟩ ⟨i, hi⟩
    exact ⟨c, fun j hj => Finset.mem_Icc.2 ⟨h1 j hj, h c hc j hj⟩⟩

variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}
  {x : ι → ℤ → ℝ} {q : ℕ}

/-- the sides at the bottom that are met by the middle part of the rectangle -/
def lowK (x : ι → ℤ → ℝ) {a : Arc P h} (R : Rec a) : Set ℤ :=
  {k |
    ∃ r ∈ Ioo 1 (R.W - 1),
      ∃ s ∈ sd x a.e k, Tendsto (fun y : ℝ => R.Φ (r + y * I)) (𝓝[>] 0) (𝓝 (s : ℂ))}
/-- the sides at the top -/
def topK (x : ι → ℤ → ℝ) {a : Arc P h} (R : Rec a) : Set ℤ :=
  {k |
    ∃ r ∈ Ioo 1 (R.W - 1),
      ∃ s ∈ sd x a.f k, Tendsto (fun y : ℝ => a.T (R.Φ (r + y * I))) (𝓝[<] 1) (𝓝 (s : ℂ))}

section
variable (Sy : Sys Y F P h) (X : Marks q x) {a : Arc P h} (R : Rec a)
include Sy X

omit Sy in
/-- order of the sides -/
lemma ord_sd {e : ι} {k₁ k₂ : ℤ} {s₁ s₂ : ℝ} (h1 : s₁ ∈ sd x e k₁) (h2 : s₂ ∈ sd x e k₂)
    (h3 : s₂ ≤ s₁ + 1) : k₂ ≤ k₁ + q :=
  by
  by_contra! h4
  have h5 : x e (k₁ + 1 + q) ≤ x e k₂ := (X.mono e).monotone (by omega)
  rw [X.per] at h5
  linarith [h1.2, h2.1]

omit X in
/-- the leaves of the middle part are simple and disjoint -/
lemma core_inj {r r' : ℝ} (hr : r ∈ Ioo 1 (R.W - 1)) (hr' : r' ∈ Ioo 1 (R.W - 1)) {y y' : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hy' : y' ∈ Ioo (0 : ℝ) 1)
    (e : P a.e (R.Φ (r + y * I)) = P a.e (R.Φ (r' + y' * I))) : r = r' ∧ y = y' :=
  by
  have m :
    ∀ {r y : ℝ}, r ∈ Ioo 1 (R.W - 1) → y ∈ Ioo (0 : ℝ) 1 → (r + y * I : ℂ) ∈ Bx R.W :=
    fun hr hy => bx_pt ⟨by linarith [hr.1], by linarith [hr.2]⟩ hy
  have := meet_self Sy R (m hr hy) (m hr' hy') (by simpa using hr) (by simpa using hr') e
  exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩

omit Sy X in
lemma core_ln {r : ℝ} (hr : r ∈ Ioo 1 (R.W - 1)) :
    ContinuousOn (fun y : ℝ => R.Φ (r + y * I)) (Ioo 0 1) ∧
      MapsTo (fun y : ℝ => R.Φ (r + y * I)) (Ioo 0 1) (S (h a.e)) :=
  by
  have hx : r ∈ Ioo 0 R.W := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact
    ⟨R.q.d.continuousOn.comp (by fun_prop) fun y hy => bx_pt hx hy, fun y hy =>
      R.q.m (bx_pt hx hy)⟩

omit X in
/-- the leaves end on the lower line of the other strip -/
lemma core_fin {r : ℝ} (hr : r ∈ Ioo 1 (R.W - 1)) :
    ∃ t : ℝ, Tendsto (fun y : ℝ => a.T (R.Φ (r + y * I))) (𝓝[<] 1) (𝓝 (t : ℂ)) :=
  by
  obtain ⟨u, hu, h1⟩ := R.q.fin' (x := r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨t, h2⟩ := a.up Sy (R.J_eq ▸ hu)
  exact ⟨t, (h2.mono_right nhdsWithin_le_nhds).comp h1⟩

lemma lowK_le : ∀ i ∈ lowK x R, ∀ j ∈ lowK x R, j ≤ i + q :=
  by
  rintro i ⟨r, hr, s, hs, h1⟩ j ⟨r', hr', s', hs', h1'⟩
  by_cases hrr : r = r'
  · subst hrr
    have : s = s' := by exact_mod_cast tendsto_nhds_unique h1 h1'
    subst this
    rw [X.eq_of hs hs']; omega
  · refine
      ord_sd X hs hs'
        (order Sy a (l := fun u y => R.Φ ((if u then r' else r : ℝ) + y * I)) (s := fun u =>
          if u then s' else s) (fun u => ?_) (fun u => ?_) (fun u => ?_) (fun u => ?_)
          fun u v y hy y' hy' e => ?_)
    · exact (core_ln R (by cases u <;> simp [*])).1
    · exact (core_ln R (by cases u <;> simp [*])).2
    · cases u <;> simpa
    · obtain ⟨t, ht⟩ :=
        core_fin Sy R (show (if u then r' else r) ∈ Ioo 1 (R.W - 1) by cases u <;> simp [*])
      simpa [Function.comp_def] using (continuous_im.tendsto _).comp ht
    · obtain ⟨h2, h3⟩ :=
        core_inj Sy R (show (if u then r' else r) ∈ Ioo 1 (R.W - 1) by cases u <;> simp [*])
          (show (if v then r' else r) ∈ Ioo 1 (R.W - 1) by cases v <;> simp [*]) hy hy' e
      refine ⟨?_, h3⟩
      cases u <;> cases v <;> simp_all

lemma topK_le : ∀ i ∈ topK x R, ∀ j ∈ topK x R, j ≤ i + q :=
  by
  rintro i ⟨r, hr, s, hs, h1⟩ j ⟨r', hr', s', hs', h1'⟩
  by_cases hrr : r = r'
  · subst hrr
    have : s = s' := by exact_mod_cast tendsto_nhds_unique h1 h1'
    subst this
    rw [X.eq_of hs hs']; omega
  · have mem : ∀ u : Bool, (if u then r' else r) ∈ Ioo 1 (R.W - 1) := fun u => by
      cases u <;> simp [*]
    refine
      ord_sd X hs hs'
        (order Sy (a.rev Sy.pos) (l := fun u y =>
          a.T (R.Φ ((if u then r' else r : ℝ) + ((1 - y : ℝ) : ℂ) * I))) (s := fun u =>
          if u then s' else s) (fun u => ?_) (fun u y hy => ?_) (fun u => ?_) (fun u => ?_)
          fun u v y hy y' hy' e => ?_)
    · exact
        a.L.d.continuousOn.comp
          ((core_ln R (mem u)).1.comp (f := fun y : ℝ => 1 - y) (by fun_prop) fun y hy =>
            flip_mem hy)
          fun y hy => (core_ln R (mem u)).2 (flip_mem hy)
    · exact a.L.m ((core_ln R (mem u)).2 (flip_mem hy))
    · cases u
      · simp only [Bool.false_eq_true, ite_false]; exact h1.comp flip_lt
      · simp only [ite_true]; exact h1'.comp flip_lt
    · obtain ⟨t, ht⟩ :=
        R.q.start' (x := if u then r' else r)
          ⟨by linarith [(mem u).1], by linarith [(mem u).2]⟩
      have h2 :
        Tendsto (fun y : ℝ => (R.Φ ((if u then r' else r : ℝ) + ((1 - y : ℝ) : ℂ) * I)).im)
          (𝓝[<] 1) (𝓝 0) :=
        by
        simpa [Function.comp_def] using
          (continuous_im.tendsto _).comp ((ht.mono_right nhdsWithin_le_nhds).comp flip_gt)
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
      change _ = (a.T' (a.T _)).im
      rw [a.L.l _ ((core_ln R (mem u)).2 (flip_mem hy))]
    · have e' :
        P a.f (a.T (R.Φ ((if u then r' else r : ℝ) + ((1 - y : ℝ) : ℂ) * I))) =
          P a.f (a.T (R.Φ ((if v then r' else r : ℝ) + ((1 - y' : ℝ) : ℂ) * I))) :=
        e
      rw [a.L.c _ ((core_ln R (mem u)).2 (flip_mem hy)),
        a.L.c _ ((core_ln R (mem v)).2 (flip_mem hy'))] at e'
      obtain ⟨h2, h3⟩ := core_inj Sy R (mem u) (mem v) (flip_mem hy) (flip_mem hy') e'
      refine ⟨?_, by linarith⟩
      cases u <;> cases v <;> simp_all
end

/-- the classes over `a` with the sides `k`, `k'` of the lines of `a` -/
def ovr (X : Marks q x) (a : Arc P h) (θ : ℝ≥0∞) (k k' : ℤ) : Set (SC P h x) :=
  {b | (b.Full ∧ b.w ≤ θ) ∧ ∃ n : ℤ, b.Same q (SC.full X a.L k k') (fun z => z + n)}

lemma ovr_le (H : Ends Y F P h) (X : Marks q x) (a : Arc P h) (θ : ℝ≥0∞) (k k' : ℤ) :
    pw {c | ∃ b ∈ ovr X a θ k k', b.Mem c} ≤ θ :=
  by
  refine group H X (fun b hb => hb.1) ?_
  rintro b ⟨-, n, h1, h2, n₁, m, h3, h4, h5⟩ b' ⟨-, n', h1', h2', n₁', m', h3', h4', h5'⟩
  have e1 := h1.trans h1'.symm
  have e2 := h2.trans h2'.symm
  refine
    ⟨fun z => z + ((n₁ - n₁' : ℤ) : ℂ), e1, e2, n₁ - n₁', m - m', fun z hz => ⟨rfl, ?_⟩, by
      linear_combination h4 - h4', by linear_combination h5 - h5'⟩
  have hz' : z + ((n₁ - n₁' : ℤ) : ℂ) ∈ S (h b'.e) := by rw [← e1]; exact add_mem hz _
  obtain ⟨p1, p2⟩ := h3 z hz
  obtain ⟨p1', p2'⟩ := h3' _ hz'
  dsimp only at p1 p2 p1' p2'
  rw [p1] at p2; rw [p1'] at p2'
  rw [show z + ((n₁ - n₁' : ℤ) : ℂ) + n₁' = z + n₁ by push_cast; ring, p2] at p2'
  push_cast at p2' ⊢; linear_combination -p2'

/-- **The side classes over one arc.** -/
theorem arc_le (Sy : Sys Y F P h) (hQ : QuadMap) (X : Marks q x) (a : Arc P h) (θ : ℝ≥0∞) :
    pw {c | ∃ b : SC P h x, b.Full ∧ b.w ≤ θ ∧ (∃ N, (⟨b.e, b.f, b.T, b.T', b.L, N⟩
        : Arc P h).Eqv a) ∧ b.Mem c} ≤ 4 + ((q + 1) ^ 2 : ℕ) * θ := by
  have H : Ends Y F P h := ⟨Sy.af, Sy.disj⟩
  obtain ⟨R⟩ := exists_rec Sy hQ a
  obtain ⟨c₁, hc₁⟩ := box' (lowK_le Sy X R)
  obtain ⟨c₂, hc₂⟩ := box' (topK_le Sy X R)
  have hiΨ : InjOn R.Ψ (S (h a.e)) := fun z hz w hw e => by rw [← R.q.r z hz, e, R.q.r w hw]
  have hiΦ : InjOn R.Φ (Bx R.W) := fun z hz w hw e => by rw [← R.q.l z hz, e, R.q.l w hw]
  -- the curves near the vertical sides, in the strip
  let G : Cv → Cv → Prop := fun g c => In g (S (h a.e)) ∧ Img R.Ψ g c ∧ In c (Bx R.W)
      ∧ Tendsto (fun t => (c.γ t).im) (𝓝[>] c.a) (𝓝 0) ∧ Tendsto (fun t => (c.γ t).im) (𝓝[<] c.b)
      (𝓝 1)
  let Γ₁ : Set Cv := {g | ∃ c, G g c ∧ ∃ r ∈ Icc 0 1 ∪ Icc (R.W - 1) R.W, Tendsto (fun t => (c.γ
      t).re) (𝓝[>] c.a) (𝓝 r) ∨ Tendsto (fun t => (c.γ t).re) (𝓝[<] c.b) (𝓝 r)}
  let Γ₂ : Set Cv := {g | ∃ c, G g c ∧ c.len (fun _ => 1) = ⊤}
  have w4' : ∀ Γ : Set Cv, (∀ g ∈ Γ, In g (S (h a.e))) → pw Γ ≤ pw {c | ∃ g ∈ Γ, Img R.Ψ g c} :=
      fun Γ hΓ => by
    refine (w4 (d := 1) (isOpen_S _) R.q.d' (fun w => ?_) hΓ).trans (by simp)
    rw [Nat.cast_one, encard_le_one_iff]
    rintro z z' ⟨hz, h1⟩ ⟨hz', h2⟩; exact hiΨ hz hz' (h1.trans h2.symm)
  -- two images of one curve
  have img2 : ∀ {g c c' : Cv}, Img R.Ψ g c → Img R.Ψ g c' → c.a = c'.a ∧ c.b = c'.b ∧ EqOn c.γ
      c'.γ (Ioo c.a c.b) := fun {g c c'} h1 h2 =>
    ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, fun t ht => by
      have ht' : t ∈ Ioo g.a g.b := by rwa [h1.1, h1.2.1]
      rw [h1.2.2 t ht', h2.2.2 t ht']⟩
  have b1 : pw Γ₁ ≤ 4 := (w4' Γ₁ fun g ⟨c, hc, _⟩ => hc.1).trans (rect_bad fun c' ⟨g, ⟨c, ⟨h1, h2,
      h3, h4, h5⟩, r, hr, h6⟩, h7⟩ => by
    obtain ⟨e1, e2, e3⟩ := img2 h2 h7
    have k1 : ∀ᶠ t in 𝓝[>] c.a, c.γ t = c'.γ t :=
      by filter_upwards [Ioo_mem_nhdsGT c.lt] with t ht using e3 ht
    have k2 : ∀ᶠ t in 𝓝[<] c.b, c.γ t = c'.γ t :=
      by filter_upwards [Ioo_mem_nhdsLT c.lt] with t ht using e3 ht
    refine ⟨?_, ?_, ?_, r, hr, ?_⟩
    · intro t ht
      have ht' : t ∈ Ioo c.a c.b := by rwa [e1, e2]
      rw [← e3 ht']
      exact h3 t ht'
    · rw [← e1]; exact h4.congr' (k1.mono fun t ht => by simp only [ht])
    · rw [← e2]; exact h5.congr' (k2.mono fun t ht => by simp only [ht])
    · rw [← e1, ← e2]; exact h6.imp (fun h => h.congr' (k1.mono fun t ht => by simp only [ht]))
        fun h => h.congr' (k2.mono fun t ht => by simp only [ht]))
  have b2 : pw Γ₂ ≤ 0 := (w4' Γ₂ fun g ⟨c, hc, _⟩ => hc.1).trans (le_of_eq (pw_eq_zero (ρ :=
      (Bx R.W).indicator fun _ => 1) (measurable_const.indicator isOpen_Bx.measurableSet) (by
      have h1 : ∀ z, (Bx R.W).indicator (fun _ => (1 : ℝ≥0∞)) z ^ 2 = (Bx R.W).indicator (fun _ =>
          1) z := fun z => by by_cases h : z ∈ Bx R.W <;> simp [h]
      simp only [h1]
      rw [lintegral_indicator isOpen_Bx.measurableSet, setLIntegral_const, one_mul, show Bx R.W =
          Ioo 0 R.W ×ℂ Ioo 0 1 from rfl, vol_rect measurableSet_Ioo measurableSet_Ioo,
          Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun c' ⟨g, ⟨c, ⟨h1,
          h2, h3, _, _⟩, h6⟩, h7⟩ => by
    obtain ⟨e1, e2, e3⟩ := img2 h2 h7
    have h8 : In c' (Bx R.W) := fun t ht => by rw [← e3 (by rw [e1, e2]; exact ht)]; exact h3 t (by
      rw [e1, e2]; exact ht)
    have h9 : c'.len (fun _ => 1) = ⊤ := by
      rw [← top_le_iff, ← h6]
      exact Part.len_le (c' := c) (c := c') ⟨by rw [e1, e2], e3⟩ _
    rw [← top_le_iff, ← h9]
    refine Cv.len_mono _ fun t ht => ?_
    rw [indicator_of_mem (h8 t ht)]))
  -- the image in the surface
  have w3' : ∀ Γ : Set Cv, (∀ g ∈ Γ, In g (S (h a.e))) → pw {c | ∃ g ∈ Γ, Img (P a.e) g c}
      ≤ pw Γ := fun Γ hΓ =>
    w3 (isOpen_S _) (H.af a.e).diff (no_crit H _) hΓ fun c ⟨g, h1, h2⟩ => ⟨g, h1, c, h2,
        Part.refl c⟩
  have cover : {c | ∃ b : SC P h x, b.Full ∧ b.w ≤ θ ∧ (∃ N, (⟨b.e, b.f, b.T, b.T', b.L, N⟩
      : Arc P h).Eqv a) ∧ b.Mem c} ⊆
      ({c | ∃ g ∈ Γ₁, Img (P a.e) g c} ∪ {c | ∃ g ∈ Γ₂, Img (P a.e) g c}) ∪ ⋃ i ∈ Finset.Icc c₁
          (c₁ + q) ×ˢ Finset.Icc c₂ (c₂ + q), {c | ∃ b ∈ ovr X a θ i.1 i.2, b.Mem c} := by
    rintro c ⟨b, h1, h2, ⟨N, h3, h4, n, m, h5⟩, h6⟩
    dsimp only at h3 h4 h5
    have sm : b.Same q (SC.full X a.L (b.k + n * q) (b.k' + m * q)) (fun z => z + n) := ⟨h3, h4,
        n, m, fun z hz => ⟨rfl, h5 z hz⟩, rfl, rfl⟩
    obtain ⟨g, g1, g2⟩ := mem_same H X h1 (SC.full_full X a.L _ _) sm h6
    obtain ⟨g3, ⟨s, s1, s2⟩, t, t1, t2⟩ := mem_sides.1 g1
    change In g (S (h a.e)) at g3
    change s ∈ sd x a.e _ at s1
    change t ∈ sd x a.f _ at t1
    change Tendsto (fun t => a.T (g.γ t)) _ _ at t2
    change Img (P a.e) g c at g2
    have ev1 : ∀ᶠ r in 𝓝[>] g.a, r ∈ Ioo g.a g.b := Ioo_mem_nhdsGT g.lt
    have ev2 : ∀ᶠ r in 𝓝[<] g.b, r ∈ Ioo g.a g.b := Ioo_mem_nhdsLT g.lt
    -- the image in the rectangle
    let d := g.map (isOpen_S _) R.q.d' g3
    have d0 : Img R.Ψ g d := g.map_img (isOpen_S _) R.q.d' g3
    have d1 : In d (Bx R.W) := fun r hr => R.q.m' (g3 r hr)
    have d2 : Tendsto (fun t => (d.γ t).im) (𝓝[>] d.a) (𝓝 0) := (R.q.bot s).comp
        (tendsto_nhdsWithin_iff.2 ⟨s2, ev1.mono fun r hr => g3 r hr⟩)
    have d3 : Tendsto (fun t => (d.γ t).im) (𝓝[<] d.b) (𝓝 1) := by
      obtain ⟨_, _, _, _, Cc⟩ := Sy.cf a.L a.N
      obtain ⟨v, hv, h7⟩ := Cc.lim_low a.L t
      have h8 : Tendsto g.γ (𝓝[<] g.b) (𝓝[S (h a.e)] ((v : ℂ) + h a.e * I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ev2.mono fun r hr => g3 r hr⟩
        refine (h7.comp (tendsto_nhdsWithin_iff.2 ⟨t2, ev2.mono fun r hr => a.L.m (g3 r
            hr)⟩)).congr' ?_
        filter_upwards [ev2] with r hr using a.L.l _ (g3 r hr)
      exact (R.q.top v (R.J_eq ▸ hv)).comp h8
    by_cases hl : d.len (fun _ => 1) = ⊤
    · exact .inl (.inr ⟨g, ⟨d, ⟨g3, d0, d1, d2, d3⟩, hl⟩, g2⟩)
    obtain ⟨⟨r, r1, r2⟩, r', r1', r2'⟩ := rect_land d1 hl d2 d3
    by_cases hr : r ∈ Icc 0 1 ∪ Icc (R.W - 1) R.W
    · exact .inl (.inl ⟨g, ⟨d, ⟨g3, d0, d1, d2, d3⟩, r, hr,
      .inl (by simpa [Function.comp_def] using (continuous_re.tendsto _).comp r2)⟩, g2⟩)
    by_cases hr' : r' ∈ Icc 0 1 ∪ Icc (R.W - 1) R.W
    · exact .inl (.inl ⟨g, ⟨d, ⟨g3, d0, d1, d2, d3⟩, r', hr',
        .inr (by simpa [Function.comp_def] using (continuous_re.tendsto _).comp r2')⟩, g2⟩)
    have core : ∀ {r : ℝ}, r ∈ Icc 0 R.W → r ∉ Icc 0 1 ∪ Icc (R.W - 1) R.W → r ∈ Ioo 1 (R.W - 1)
        := fun {r} k1 k2 => by
      constructor
      · by_contra! k3; exact k2 (.inl ⟨k1.1, k3⟩)
      · by_contra! k3; exact k2 (.inr ⟨k3, k1.2⟩)
    have hr := core r1 hr
    have hr' := core r1' hr'
    have rW : ∀ {r : ℝ}, r ∈ Ioo 1 (R.W - 1) → r ∈ Ioo 0 R.W := fun k => ⟨by linarith [k.1],
        by linarith [k.2]⟩
    have hτ : 0 < min (g.b - g.a) 1 := lt_min (by linarith [g.lt]) one_pos
    have sub1 : ∀ t ∈ Ioo 0 (min (g.b - g.a) 1), g.a + t ∈ Ioo g.a g.b ∧ g.b - t ∈ Ioo g.a g.b ∧ t
        ∈ Ioo (0 : ℝ) 1 := fun t ht => by
      have := lt_min_iff.1 ht.2
      exact ⟨⟨by linarith [ht.1], by linarith⟩, ⟨by linarith, by linarith [ht.1]⟩, ht.1, this.2⟩
    have lim1 : Tendsto (fun t => g.a + t) (𝓝[>] 0) (𝓝[>] g.a) := tendsto_nhdsWithin_iff.2 ⟨((by
        fun_prop : Continuous fun t => g.a + t).tendsto' 0 g.a (by simp)).mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht⟩
    have lim2 : Tendsto (fun t => g.b - t) (𝓝[>] 0) (𝓝[<] g.b) := tendsto_nhdsWithin_iff.2 ⟨((by
        fun_prop : Continuous fun t => g.b - t).tendsto' 0 g.b (by simp)).mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht⟩
    have evτ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min (g.b - g.a) 1) := Ioo_mem_nhdsGT hτ
    have ΦΨ : ∀ t ∈ Ioo g.a g.b, R.Φ (d.γ t) = g.γ t := fun t ht => R.q.r _ (g3 t ht)
    -- the side at the bottom
    have low : b.k + n * q ∈ lowK x R := by
      obtain ⟨u, hu⟩ := R.q.start' (rW hr)
      have : s = u := corner R.q.d R.q.m hiΦ (β₁ := fun t => d.γ (g.a + t)) (β₂ :=
          fun t => (r : ℂ) + t * I) hτ (d.cont.comp (by fun_prop) fun t ht => (sub1 t ht).1)
          (by fun_prop) (fun t ht => d1 _ (sub1 t ht).1)
        (fun t ht => bx_pt (rW hr) (sub1 t ht).2.2) hr (r2.comp lim1)
            (by simpa using ((by fun_prop : Continuous fun t : ℝ => (r : ℂ)
            + t * I).tendsto 0).mono_left nhdsWithin_le_nhds)
        ((s2.comp lim1).congr' (evτ.mono fun t ht => (ΦΨ _ (sub1 t ht).1).symm)) (hu.mono_right
            nhdsWithin_le_nhds)
      exact ⟨r, hr, s, s1, by rw [this]; exact hu.mono_right nhdsWithin_le_nhds⟩
    have top : b.k' + m * q ∈ topK x R := by
      obtain ⟨u, hu⟩ := core_fin Sy R hr'
      have rot : ∀ w ∈ Bx R.W, (R.W : ℂ) + I - w ∈ Bx R.W := fun w hw => by
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
      have : t = u := corner (Φ := fun w => a.T (R.Φ (R.W + I - w))) (h := h a.f)
          (a.L.d.comp (R.q.d.comp (by fun_prop) rot) fun w hw => R.q.m (rot w hw))
          (fun w hw => a.L.m (R.q.m (rot w hw)))
        (fun w hw w' hw' e => by
          have e1 := congrArg a.T' e
          simp only [a.L.l _ (R.q.m (rot w hw)), a.L.l _ (R.q.m (rot w' hw'))] at e1
          exact sub_right_injective (hiΦ (rot w hw) (rot w' hw') e1))
        (β₁ := fun t => (R.W : ℂ) + I - d.γ (g.b - t)) (β₂ := fun t => (R.W : ℂ) + I - (r' + ((1 -
            t : ℝ) : ℂ) * I)) hτ (continuousOn_const.sub (d.cont.comp (by fun_prop)
            fun t ht => (sub1 t ht).2.1)) (by fun_prop)
        (fun t ht => rot _ (d1 _ (sub1 t ht).2.1)) (fun t ht => rot _ (bx_pt (rW hr')
            (flip_mem (sub1 t ht).2.2))) (r := R.W - r') ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
        (by have := (r2'.comp lim2).const_sub ((R.W : ℂ) + I); rw [show (R.W : ℂ) + I - (r' + I) =
            ((R.W - r' : ℝ) : ℂ) by push_cast; ring] at this; exact this)
        ((((by fun_prop : Continuous fun t : ℝ => (R.W : ℂ) + I - (r' + ((1 - t : ℝ) : ℂ)
            * I)).tendsto' 0 _ (by push_cast; ring))).mono_left nhdsWithin_le_nhds)
        ((t2.comp lim2).congr' (evτ.mono fun t ht => by simp only [comp_apply]; rw
            [sub_sub_cancel, ΦΨ _ (sub1 t ht).2.1]))
        ((hu.comp flip_lt).congr fun t => by simp only [comp_apply]; rw [sub_sub_cancel])
      exact ⟨r', hr', t, t1, by rw [this]; exact hu⟩
    exact .inr (mem_iUnion₂.2 ⟨(b.k + n * q, b.k' + m * q), Finset.mem_product.2 ⟨hc₁ _ low,
        hc₂ _ top⟩, b, ⟨⟨h1, h2⟩, n, sm⟩, h6⟩)
  have i1 : ∀ g ∈ Γ₁, In g (S (h a.e)) := fun g ⟨c, hc, _⟩ => hc.1
  have i2 : ∀ g ∈ Γ₂, In g (S (h a.e)) := fun g ⟨c, hc, _⟩ => hc.1
  refine (pw_mono cover).trans ((pw_union_le _ _).trans (add_le_add ((pw_union_le _ _).trans
      ((add_le_add ((w3' _ i1).trans b1) ((w3' _ i2).trans b2)).trans (by simp))) ?_))
  refine (pw_fin _ _ fun i _ => ovr_le H X a θ i.1 i.2).trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
  congr 3 <;> omega

end MLC.Lc
