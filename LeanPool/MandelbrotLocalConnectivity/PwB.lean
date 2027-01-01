/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PwA
public import LeanPool.MandelbrotLocalConnectivity.AlignWeightA
public import LeanPool.MandelbrotLocalConnectivity.CanonH

/-!
# The width of a family of curves in the plane, part B: strips, annular covers, classes of arcs

`notes-review/Bounds-blueprint.md`, package A2. Families of curves in `U ∖ 𝒦` are read in the
strip `S h` that covers it.

* `w3_per`: (W3) for a map `P` on `S h` with period 1: only the area of a fundamental domain counts.
* `quad_width`: the curves of `S h` that join two ideal intervals have width exactly `Arc.wid`.
* `class_le`, `le_class`: `W - 2 ≤ pw (class) ≤ W`, `W = Arc.wid`. (**Not `pw (class) = W`**, as
  the blueprint had it. For a curve that is not trivial the metric `max` over the
  fibre in place of the square root of the sum of squares is admissible too, and it has less area;
  so `pw (class) < W` always.)
* `nontriv_le`: proper curves around or across the annular cover, that is, from `K₀` to the other
  end, have width at most `1 / h`.
* `pw_land`: the curves with a lift that does not converge have width 0.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Pw
open MLC.Funnel MLC.Surf MLC.CanonProof MLC.AlignWeight

/-! ## 1. Lifts of curves -/

/-- A continuous lift of a curve through a local biholomorphism is a curve. -/
noncomputable def Cv.lift (c : Cv) {D : Set ℂ} (hD : IsOpen D) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P D) (hP' : ∀ z ∈ D, deriv P z ≠ 0) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Ioo c.a c.b))
    (hgD : ∀ t ∈ Ioo c.a c.b, g t ∈ D ∧ P (g t) = c.γ t) : Cv
    where
  a := c.a
  b := c.b
  γ := g
  γ' t := (deriv P (g t))⁻¹ * c.γ' t
  X := c.X
  lt := c.lt
  cont := hg
  cnt := c.cnt
  der t
    ht := by
    obtain ⟨h1, h2⟩ := hgD t ht.1
    have h3 := (hP.analyticAt (hD.mem_nhds h1)).hasStrictDerivAt
    have h4 := h3.to_localInverse (hP' _ h1)
    have h5 : g =ᶠ[𝓝 t] (h3.localInverse P _ _ (hP' _ h1)) ∘ c.γ :=
      by
      have h6 := h3.hasStrictFDerivAt_equiv (hP' _ h1)
      have h7 :=
        (hg.continuousAt (isOpen_Ioo.mem_nhds ht.1)).tendsto.eventually
          h6.eventually_left_inverse
      filter_upwards [h7, isOpen_Ioo.mem_nhds ht.1] with s h8 h9
      rw [comp_apply, ← (hgD s h9).2]; exact h8.symm
    rw [h2] at h4
    exact (h4.hasDerivAt.comp t (c.der t ht)).congr_of_eventuallyEq h5

/-- The length of a curve for the metric `|dF|` is at least the change of `Im F`. -/
theorem Cv.im_le_len (g : Cv) {D : Set ℂ} (hD : IsOpen D) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F
    D) (hg : In g D) {α β : ℝ}
    (hα : Tendsto (fun t => (F (g.γ t)).im) (𝓝[>] g.a) (𝓝 α)) (hβ : Tendsto (fun t => (F (g.γ
        t)).im) (𝓝[<] g.b) (𝓝 β)) :
    ENNReal.ofReal (β - α) ≤ g.len fun z => ENNReal.ofReal ‖deriv F z‖ := by
  have hm : (g.a + g.b) / 2 ∈ Ioo g.a g.b := ⟨by linarith [g.lt], by linarith [g.lt]⟩
  have hF1 : Continuous fun x => ENNReal.ofReal x := ENNReal.continuous_ofReal
  -- between two times
  have key : ∀ c ∈ Ioo g.a g.b, ∀ d ∈ Ioo g.a g.b, c ≤ d → ENNReal.ofReal ((F (g.γ d)).im - (F
      (g.γ c)).im) ≤ g.len fun z => ENNReal.ofReal ‖deriv F z‖ := fun c hc d hd hcd => by
    have hs : Icc c d ⊆ Ioo g.a g.b := fun t ht => ⟨hc.1.trans_le ht.1, ht.2.trans_lt hd.2⟩
    refine (sub_le_lintegral (x := fun t => (F (g.γ t)).im) (x' := fun t => (deriv F (g.γ t)
        * g.γ' t).im) hcd g.cnt
      (continuous_im.comp_continuousOn (hF.continuousOn.comp (g.cont.mono hs) fun t ht => hg t (hs
          ht))) (fun y hy => ?_)
      (g := fun t => ENNReal.ofReal ‖deriv F (g.γ t)‖ * ENNReal.ofReal ‖g.γ' t‖) fun y hy =>
          ?_).trans (lintegral_mono_set (Ioo_subset_Icc_self.trans hs))
    · have hy' := hs (Ioo_subset_Icc_self hy.1)
      have h1 := (hF.differentiableAt (hD.mem_nhds (hg y hy'))).hasDerivAt.comp y (g.der y ⟨hy',
          hy.2⟩)
      exact (imCLM.hasFDerivAt.comp_hasDerivAt y h1)
    · rw [← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul]
      exact ENNReal.ofReal_le_ofReal (abs_im_le_norm _)
  have h1 : ∀ c ∈ Ioo g.a g.b, ENNReal.ofReal (β - (F (g.γ c)).im) ≤ g.len fun z => ENNReal.ofReal
      ‖deriv F z‖ := fun c hc => by
    refine le_of_tendsto ((hF1.tendsto _).comp (hβ.sub_const _)) ?_
    filter_upwards [Ioo_mem_nhdsLT hc.2] with d hd using key c hc d ⟨hc.1.trans hd.1, hd.2⟩ hd.1.le
  refine le_of_tendsto ((hF1.tendsto _).comp (hα.const_sub _)) ?_
  filter_upwards [Ioo_mem_nhdsGT g.lt] with c hc using h1 c hc

/-! ## 2. Periodic maps -/

/-- A fundamental domain of the strip for `z ↦ z + 1`. -/
def Fd (h : ℝ) : Set ℂ := Ico 0 1 ×ℂ Ioo 0 h

lemma Fd_sub {h : ℝ} : Fd h ⊆ S h := fun _ hz => hz.2

lemma measurableSet_Fd {h : ℝ} : MeasurableSet (Fd h) :=
  (measurableSet_Ico.preimage measurable_re).inter
    (measurableSet_Ioo.preimage measurable_im)

lemma floor_mem {h : ℝ} {z : ℂ} (hz : z ∈ S h) : z - ⌊z.re⌋ ∈ Fd h := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp
  · have := Int.fract_lt_one z.re
    simpa using this
  · simpa using hz.1
  · simpa using hz.2

lemma per_int {α : Type*} {h : ℝ} {f : ℂ → α} (hf : ∀ z ∈ S h, f (z + 1) = f z) (n : ℤ) :
    ∀ z ∈ S h, f (z + n) = f z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => intro z hz; rw [← ih z hz, ← hf _ (add_mem hz n)]; push_cast; ring_nf
  | pred n ih => intro z hz; rw [← ih z hz, ← hf _ (add_mem hz (-n - 1))]; push_cast; ring_nf

lemma deriv_per {h : ℝ} {P : ℂ → ℂ} (hp : ∀ z ∈ S h, P (z + 1) = P z) :
    ∀ z ∈ S h, deriv P (z + 1) = deriv P z := fun z hz =>
  by
  rw [← deriv_comp_add_const]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(isOpen_S h).mem_nhds hz] with w hw using hp w hw

/--
**(W3) for a map with period 1.** Each curve of `Γ` contains the image of a curve in the strip
that has length `≥ 1` for the periodic metric `σ`. Then the width of `Γ` is at most
the area of a fundamental domain. -/
theorem w3_per {h : ℝ} {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P (S h))
    (hc : {z ∈ S h | deriv P z = 0}.Countable) (hp : ∀ z ∈ S h, P (z + 1) = P z)
    {σ : ℂ → ℝ≥0∞} (hσ : Measurable σ) (hσp : ∀ z ∈ S h, σ (z + 1) = σ z) {Γ : Set Cv}
    (hΓ : ∀ c ∈ Γ, ∃ g, In g (S h) ∧ 1 ≤ g.len σ ∧ ∃ c', Img P g c' ∧ Part c' c) :
    pw Γ ≤ ∫⁻ z in Fd h, σ z ^ 2 :=
  by
  obtain ⟨ρ, h1, h2, h3⟩ := push_metric (isOpen_S h) hP measurableSet_Fd Fd_sub hσ
  refine (pw_le ⟨h1, fun c hc' => ?_⟩).trans h2
  obtain ⟨g, hg, hl, c', hi, hpt⟩ := hΓ c hc'
  refine
    hl.trans ((hi.le_len (isOpen_S h) hP hc (fun z hz h0 => ?_) hg).trans (hpt.len_le ρ))
  have e1 := per_int hσp (-⌊z.re⌋) z hz
  have e2 := per_int hp (-⌊z.re⌋) z hz
  have e3 := per_int (deriv_per hp) (-⌊z.re⌋) z hz
  have e4 : z + ((-⌊z.re⌋ : ℤ) : ℂ) = z - ⌊z.re⌋ := by push_cast; ring
  rw [e4] at e1 e2 e3
  have := h3 _ (floor_mem hz) (by rwa [e3])
  rwa [pull, e1, e2, e3] at this

/-! ## 3. Curves of an annular cover -/

/-- `g` is a lift of `c` to the strip that starts at the line `Im = 0`. -/
def Lft (P : ℂ → ℂ) (h : ℝ) (c : Cv) (g : ℝ → ℂ) : Prop :=
  ContinuousOn g (Ioo c.a c.b) ∧
    (∀ t ∈ Ioo c.a c.b, g t ∈ S h ∧ P (g t) = c.γ t) ∧
      Tendsto (fun t => (g t).im) (𝓝[>] c.a) (𝓝 0)

/-- It is nontrivial if a lift goes to the other line. -/
def Nontriv (P : ℂ → ℂ) (h : ℝ) (c : Cv) : Prop :=
  ∃ g, Lft P h c g ∧ Tendsto (fun t => (g t).im) (𝓝[<] c.b) (𝓝 h)

lemma vol_Fd {h : ℝ} : volume (Fd h) = ENNReal.ofReal h := by
  rw [Fd, vol_rect measurableSet_Ico measurableSet_Ioo]; simp

/-- The nontrivial curves have width at most `1 / h`, in terms of the covering map only. -/
theorem nontriv_le' {h : ℝ} (hh : 0 < h) {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P (S h))
    (hP' : ∀ z ∈ S h, deriv P z ≠ 0) (hp : ∀ z ∈ S h, P (z + 1) = P z) :
    pw {c | Nontriv P h c} ≤ ENNReal.ofReal (1 / h) :=
  by
  have hc : {z ∈ S h | deriv P z = 0}.Countable := by
    rw [show {z ∈ S h | deriv P z = 0} = ∅ from
        eq_empty_of_forall_notMem fun z hz => hP' z hz.1 hz.2];
    exact countable_empty
  refine
    (w3_per hP hc hp (σ := fun _ => ENNReal.ofReal (1 / h)) measurable_const
          (fun _ _ => rfl) ?_).trans
      ?_
  · rintro c ⟨g, ⟨h1, h2, h3⟩, h4⟩
    refine
      ⟨c.lift (isOpen_S h) hP hP' h1 h2, fun t ht => (h2 t ht).1, ?_, c,
        ⟨rfl, rfl, fun t ht => (h2 t ht).2.symm⟩, Part.refl c⟩
    have h5 :=
      (c.lift (isOpen_S h) hP hP' h1 h2).im_le_len (F := fun z => (1 / h : ℝ) * z)
        (isOpen_S h) (by fun_prop) (fun t ht => (h2 t ht).1) (α := 1 / h * 0) (β :=
        1 / h * h) (by simpa [re_ofReal_mul, Cv.lift] using h3.const_mul (1 / h))
        (by simpa [Cv.lift] using h4.const_mul (1 / h))
    have h6 : (1 / h * h - 1 / h * 0) = 1 := by field_simp; ring
    rw [h6, ENNReal.ofReal_one] at h5
    refine h5.trans (le_of_eq ?_)
    congr 1; funext z
    rw [deriv_const_mul_field, deriv_id'', mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)]
  · rw [setLIntegral_const, vol_Fd, ← ENNReal.ofReal_pow (by positivity), ←
      ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq; congr 1; field_simp

/-- A holomorphic covering has no critical points. -/
lemma cover_deriv {D V : Set ℂ} (hD : IsOpen D) {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P D)
    (h : ∃ hm : MapsTo P D V, IsCoveringMap hm.restrict) : ∀ z ∈ D, deriv P z ≠ 0 :=
  fun z hz => by
  obtain ⟨hm, cov⟩ := h
  obtain ⟨e, he, heq⟩ := cov.isLocalHomeomorph ⟨z, hz⟩
  refine
    MLC.Koebe.deriv_ne_zero_of_injOn
      (hD.isOpenEmbedding_subtypeVal.isOpenMap _ e.open_source) (hP.mono ?_) ?_
      (⟨_, he, rfl⟩ : z ∈ (↑) '' e.source)
  · rintro _ ⟨y, -, rfl⟩; exact y.property
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact congrArg _ (e.injOn hx hy (by rw [← heq]; exact Subtype.ext hxy))

/-- **The nontrivial curves have width at most `1 / h`.** -/
theorem nontriv_le {U 𝒦 K₀ : Set ℂ} {h : ℝ} {P : ℂ → ℂ}
    (A : Height.AnnularCover U 𝒦 K₀ h P) :
    pw {c | Nontriv P h c} ≤ ENNReal.ofReal (1 / h) :=
  nontriv_le' A.pos A.holo (cover_deriv (isOpen_S h) A.holo A.cover) A.period

/-! ## 4. Quadrilaterals

A quadrilateral is an open set `D` with two "sides" `A`, `B`: sets of filters, the ways to
approach the points of the side. So the same statements serve for the ideal intervals of an
arc, for intervals of one boundary line, and for curves that do not land. -/

/-- The curves of `D` from the side `A` to the side `B`. -/
def Fam (D : Set ℂ) (A B : Set (Filter ℂ)) : Set Cv :=
  {c | In c D ∧ (∃ l ∈ A, Tendsto c.γ (𝓝[>] c.a) l) ∧ ∃ l ∈ B, Tendsto c.γ (𝓝[<] c.b) l}

/--
A holomorphic map of the rectangle `(0, W) × (0, 1)` whose vertical lines join `A` to `B`; it need
not be injective.
-/
structure Lines (D : Set ℂ) (A B : Set (Filter ℂ)) (W : ℝ) (Φ : ℂ → ℂ) : Prop where
  d : DifferentiableOn ℂ Φ (Bx W)
  m : MapsTo Φ (Bx W) D
  start : ∀ x ∈ Ioo 0 W, ∃ l ∈ A, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[>] 0) l
  fin : ∀ x ∈ Ioo 0 W, ∃ l ∈ B, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[<] 1) l

/--
A holomorphic map to the rectangle whose height is 0 at `A` and 1 at `B`; it need not be injective.
-/
structure Height (D : Set ℂ) (A B : Set (Filter ℂ)) (W : ℝ) (Ψ : ℂ → ℂ) : Prop where
  d : DifferentiableOn ℂ Ψ D
  m : MapsTo Ψ D (Bx W)
  bot : ∀ l ∈ A, Tendsto (fun z => (Ψ z).im) l (𝓝 0)
  top : ∀ l ∈ B, Tendsto (fun z => (Ψ z).im) l (𝓝 1)

theorem Height.pw_le {D : Set ℂ} {A B : Set (Filter ℂ)} {W : ℝ} {Ψ : ℂ → ℂ}
    (q : Height D A B W Ψ) (hD : IsOpen D) (hi : InjOn Ψ D) :
    pw (Fam D A B) ≤ ENNReal.ofReal W :=
  by
  have hm : Measurable fun z => ENNReal.ofReal ‖deriv Ψ z‖ :=
    (measurable_deriv Ψ).norm.ennreal_ofReal
  have h1 : Adm (D.indicator fun z => ENNReal.ofReal ‖deriv Ψ z‖) (Fam D A B) :=
    by
    refine ⟨hm.indicator hD.measurableSet, fun g ⟨h1, ⟨l, hl, h2⟩, l', hl', h3⟩ => ?_⟩
    have h6 := g.im_le_len hD q.d h1 ((q.bot l hl).comp h2) ((q.top l' hl').comp h3)
    rw [sub_zero, ENNReal.ofReal_one] at h6
    exact h6.trans (g.len_mono fun t ht => by rw [indicator_of_mem (h1 t ht)])
  refine (Pw.pw_le h1).trans ?_
  have h2 :
    ∀ z,
      D.indicator (fun z => ENNReal.ofReal ‖deriv Ψ z‖) z ^ 2 =
        D.indicator (fun z => ENNReal.ofReal ‖deriv Ψ z‖ ^ 2) z :=
    fun z => by by_cases hz : z ∈ D <;> simp [hz]
  simp only [h2]
  rw [lintegral_indicator hD.measurableSet,
    area_image hD q.d hi hD.measurableSet Subset.rfl]
  refine (measure_mono (t := Bx W) (by rintro _ ⟨z, hz, rfl⟩; exact q.m hz)).trans ?_
  rw [Bx, vol_Bx']; simp

theorem Lines.le_pw {D : Set ℂ} {A B : Set (Filter ℂ)} {W : ℝ} {Φ : ℂ → ℂ}
    (q : Lines D A B W Φ) (hi : InjOn Φ (Bx W)) : ENNReal.ofReal W ≤ pw (Fam D A B) :=
  by
  have h1 := leaf_lower q.d hi (X := Ioo 0 W) Subset.rfl
  rw [Real.volume_Ioo, sub_zero] at h1
  refine h1.trans (pw_mono ?_)
  rintro c ⟨x, hx, h2, h3, h4⟩
  obtain ⟨l, hl, h5⟩ := q.start x hx
  obtain ⟨l', hl', h6⟩ := q.fin x hx
  refine ⟨fun t ht => ?_, ⟨l, hl, ?_⟩, l', hl', ?_⟩
  · rw [h2, h3] at ht; rw [h4 t ht]; exact q.m (bx_pt hx ht)
  · rw [h2]; refine h5.congr' ?_;
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy using (h4 y hy).symm
  · rw [h3]; refine h6.congr' ?_;
    filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using (h4 y hy).symm

/-! ## 5. The class of an arc -/

/-- The low line of the strip: `Im → 0`, with no landing. -/
def low (h : ℝ) : Filter ℂ := comap im (𝓝 0) ⊓ 𝓟 (S h)
/-- The ideal interval at the far end of the lift `T`: `Im T → 0`. -/
def far (h : ℝ) (T : ℂ → ℂ) : Filter ℂ := comap (fun z => (T z).im) (𝓝 0) ⊓ 𝓟 (S h)

lemma tendsto_low {α : Type*} {l : Filter α} {h : ℝ} {g : α → ℂ} :
    Tendsto g l (low h) ↔ Tendsto (fun t => (g t).im) l (𝓝 0) ∧ ∀ᶠ t in l, g t ∈ S h := by
  rw [low, tendsto_inf, tendsto_comap_iff, tendsto_principal]; rfl
lemma tendsto_far {α : Type*} {l : Filter α} {h : ℝ} {T : ℂ → ℂ} {g : α → ℂ} :
    Tendsto g l (far h T) ↔
      Tendsto (fun t => (T (g t)).im) l (𝓝 0) ∧ ∀ᶠ t in l, g t ∈ S h :=
  by rw [far, tendsto_inf, tendsto_comap_iff, tendsto_principal]; rfl

/--
The vertical lines of the rectangle of `S h`, `Θ`; of the lift `Θ` only its Moebius form is used.
-/
lemma qu_lines {h h' lo hi W a b c d : ℝ} {Φ Ψ Θ : ℂ → ℂ} (q : QU h lo hi W Φ Ψ)
    (C : Cf h h' Θ a b c d) (hΘ : MapsTo Θ (S h) (S h')) (hJ : Jv h h' Θ = Ioo lo hi) :
    Lines (S h) {low h} {far h Θ} W Φ where
  d := q.d
  m := q.m
  start x
    hx := by
    obtain ⟨u, hu⟩ := q.start x hx
    exact
      ⟨_, rfl,
        tendsto_low.2
          ⟨by simpa [Function.comp_def] using (continuous_im.tendsto _).comp hu,
            (pt_ev hx).1.mono fun y hy => q.m hy⟩⟩
  fin x
    hx := by
    obtain ⟨u, hu, h1⟩ := q.fin' hx
    obtain ⟨v, hv⟩ := C.lim_up hΘ (hJ ▸ hu)
    exact
      ⟨_, rfl,
        tendsto_far.2
          ⟨by simpa [Function.comp_def] using (continuous_im.tendsto _).comp (hv.comp h1),
            (pt_ev hx).2.mono fun y hy => q.m hy⟩⟩

/--
`Im Ψ` goes from 0 to 1 along a curve that joins the intervals, also if it does not land. -/
lemma qu_height {h h' lo hi W a b c d : ℝ} {P P' Φ Ψ Θ Θ' : ℂ → ℂ} (q : QU h lo hi W Φ Ψ)
    (hh : 0 < h) (C : Cf h h' Θ a b c d) (L : Lift P P' h h' Θ Θ')
    (hJ : Jv h h' Θ = Ioo lo hi) : Height (S h) {low h} {far h Θ} W Ψ
    where
  d := q.d'
  m := q.m'
  bot l
    hl := by
    obtain rfl : l = low h := hl
    obtain ⟨h1, h2⟩ := tendsto_low.1 (tendsto_id (α := ℂ) (x := low h))
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h1.div_const h) ?_ ?_
    · filter_upwards [h2] with t ht using (qu_im_mem q ht).1.le
    · filter_upwards [h2] with t ht using qu_im_le q hh ht
  top l
    hl := by
    obtain rfl : l = far h Θ := hl
    obtain ⟨h1, h2⟩ := tendsto_far.1 (tendsto_id (α := ℂ) (x := far h Θ))
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t => 1 - (Θ t).im / h') (h :=
        fun _ => 1) (by simpa using (h1.div_const h').const_sub 1) tendsto_const_nhds ?_ ?_
    · filter_upwards [h2] with t ht
      have := qu_high_strip q C L hJ (L.m ht)
      rw [L.l _ ht] at this; simp only [id] at this; linarith
    · filter_upwards [h2] with t ht using (qu_im_mem q ht).2.le

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}

/-- **The width of the class in the strip is `Arc.wid`.** -/
theorem quad_width (H : Sys Y F P h) (hQ : QuadMap) (a : Arc P h) :
    pw (Fam (S (h a.e)) {low (h a.e)} {far (h a.e) a.T}) = ENNReal.ofReal a.wid :=
  by
  obtain ⟨R⟩ := exists_rec H hQ a
  obtain ⟨_, _, _, _, C⟩ := H.cf a.L a.N
  rw [R.wid]
  exact
    le_antisymm
      ((qu_height R.q (H.pos _) C a.L R.J_eq).pw_le (isOpen_S _) fun x hx y hy hxy => by
        rw [← R.q.r x hx, hxy, R.q.r y hy])
      ((qu_lines R.q C a.L.m R.J_eq).le_pw fun x hx y hy hxy => by
        rw [← R.q.l x hx, hxy, R.q.l y hy])

end

/-! ## 6. Curves that do not land -/

/-- A curve of finite length converges at both ends. -/
theorem Cv.lands (c : Cv) (h : c.len (fun _ => 1) ≠ ⊤) :
    (∃ z, Tendsto c.γ (𝓝[>] c.a) (𝓝 z)) ∧ ∃ z, Tendsto c.γ (𝓝[<] c.b) (𝓝 z) :=
  by
  set f : ℝ → ℂ := (Ioo c.a c.b).indicator (deriv c.γ) with hf
  have e1 : ∀ t ∈ Ioo c.a c.b \ c.X, f t = c.γ' t := fun t ht => by
    rw [hf, indicator_of_mem ht.1, (c.der t ht).deriv]
  have h1 : Integrable f :=
    by
    rw [hf, integrable_indicator_iff measurableSet_Ioo]
    refine ⟨(measurable_deriv c.γ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine
      lt_of_le_of_lt (le_of_eq (lintegral_congr_ae (ae_of_countable c.cnt fun t ht => ?_)))
        (lt_top_iff_ne_top.2 h)
    simp only [one_mul, (c.der t ht).deriv]
  set m := (c.a + c.b) / 2 with hm
  have hmm : m ∈ Ioo c.a c.b := ⟨by linarith [c.lt], by linarith [c.lt]⟩
  have h2 : Continuous fun t => ∫ x in m..t, f x :=
    intervalIntegral.continuous_primitive (fun _ _ => h1.intervalIntegrable) m
  have h3 : ∀ t ∈ Ioo c.a c.b, c.γ m + ∫ x in m..t, f x = c.γ t := fun t ht =>
    by
    have hs : uIcc m t ⊆ Ioo c.a c.b := fun x hx =>
      ⟨(lt_min hmm.1 ht.1).trans_le hx.1, hx.2.trans_lt (max_lt hmm.2 ht.2)⟩
    rw [integral_eq_of_hasDerivAt_off_countable c.γ f c.cnt (c.cont.mono hs)
        (fun x hx => ?_) h1.intervalIntegrable]
    · ring
    · have hx' : x ∈ Ioo c.a c.b := hs (Ioo_subset_Icc_self hx.1)
      rw [e1 x ⟨hx', hx.2⟩]; exact c.der x ⟨hx', hx.2⟩
  have h4 : Continuous fun t => c.γ m + ∫ x in m..t, f x := continuous_const.add h2
  exact
    ⟨⟨_,
        ((h4.tendsto c.a).mono_left nhdsWithin_le_nhds).congr'
          (by filter_upwards [Ioo_mem_nhdsGT c.lt] with t ht using h3 t ht)⟩,
      ⟨_,
        ((h4.tendsto c.b).mono_left nhdsWithin_le_nhds).congr'
          (by filter_upwards [Ioo_mem_nhdsLT c.lt] with t ht using h3 t ht)⟩⟩

/--
A curve in the strip that has finite length for `|d log (z + i)|` converges at both ends. This
metric has finite area.
-/
lemma lands_of_log {h : ℝ} {g : Cv} (hg : In g (S h))
    (hl : g.len (fun z => ENNReal.ofReal ‖(z + I)⁻¹‖) ≠ ⊤) :
    (∃ z, Tendsto g.γ (𝓝[>] g.a) (𝓝 z)) ∧ ∃ z, Tendsto g.γ (𝓝[<] g.b) (𝓝 z) :=
  by
  have hs : ∀ z ∈ S h, z + I ∈ slitPlane := fun z hz =>
    .inr (by simpa using (by linarith [hz.1] : z.im + 1 ≠ 0))
  have hd : ∀ z ∈ S h, HasDerivAt (fun z => log (z + I)) (z + I)⁻¹ z := fun z hz => by
    simpa using ((hasDerivAt_id z).add_const I).clog (hs z hz)
  have hF : DifferentiableOn ℂ (fun z => log (z + I)) (S h) := fun z hz =>
    (hd z hz).differentiableAt.differentiableWithinAt
  have hi := g.map_img (isOpen_S h) hF hg
  have h1 : (g.map (isOpen_S h) hF hg).len (fun _ => 1) ≠ ⊤ :=
    by
    rw [hi.len_eq (isOpen_S h) hF hg]
    refine ne_top_of_le_ne_top hl (g.len_mono fun t ht => ?_)
    rw [pull, one_mul, (hd _ (hg t ht)).deriv]
  obtain ⟨⟨z, hz⟩, w, hw⟩ := (g.map (isOpen_S h) hF hg).lands h1
  have h2 : ∀ t ∈ Ioo g.a g.b, exp (log (g.γ t + I)) - I = g.γ t := fun t ht => by
    rw [exp_log (slitPlane_ne_zero (hs _ (hg t ht)))]; ring
  have h3 : Continuous fun z => exp z - I := by fun_prop
  exact
    ⟨⟨_,
        ((h3.tendsto z).comp hz).congr'
          (by filter_upwards [Ioo_mem_nhdsGT g.lt] with t ht using h2 t ht)⟩,
      ⟨_,
        ((h3.tendsto w).comp hw).congr'
          (by filter_upwards [Ioo_mem_nhdsLT g.lt] with t ht using h2 t ht)⟩⟩

lemma log_area {h : ℝ} : ∫⁻ z in S h, ENNReal.ofReal ‖(z + I)⁻¹‖ ^ 2 ≠ ⊤ :=
  by
  have hm : Measurable fun z : ℂ => ENNReal.ofReal ‖(z + I)⁻¹‖ ^ 2 := by fun_prop
  rw [← lintegral_indicator (isOpen_S h).measurableSet,
    lint_prod (hm.indicator (isOpen_S h).measurableSet)]
  have h1 :
    ∀ x y : ℝ,
      (S h).indicator (fun z => ENNReal.ofReal ‖(z + I)⁻¹‖ ^ 2) (x + y * I) ≤
        (Ioo 0 h).indicator (fun _ => ENNReal.ofReal (1 + x ^ 2)⁻¹) y :=
    fun x y => by
    by_cases hy : y ∈ Ioo 0 h
    · have hz : (x + y * I : ℂ) ∈ S h := ⟨by simpa using hy.1, by simpa using hy.2⟩
      rw [indicator_of_mem hz, indicator_of_mem hy, ← ENNReal.ofReal_pow (norm_nonneg _),
        norm_inv, inv_pow]
      refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp; nlinarith [hy.1]
    · rw [indicator_of_notMem (fun hz => hy ⟨by simpa using hz.1, by simpa using hz.2⟩)];
      exact zero_le
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x => lintegral_mono (h1 x))
  simp only [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
  exact (integrable_inv_one_add_sq.lintegral_lt_top).ne

/--
**The curves with a lift that does not converge in `ℂ` have width 0.** `P` is any holomorphic map
on the strip, without critical points.
-/
theorem pw_land {h : ℝ} {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P (S h))
    (hP' : ∀ z ∈ S h, deriv P z ≠ 0) :
    pw
        {c |
          ∃ g,
            (ContinuousOn g (Ioo c.a c.b) ∧
                ∀ t ∈ Ioo c.a c.b, g t ∈ S h ∧ P (g t) = c.γ t) ∧
              ¬((∃ z, Tendsto g (𝓝[>] c.a) (𝓝 z)) ∧ ∃ z, Tendsto g (𝓝[<] c.b) (𝓝 z))} =
      0 :=
  by
  have hc : {z ∈ S h | deriv P z = 0}.Countable := by
    rw [show {z ∈ S h | deriv P z = 0} = ∅ from
        eq_empty_of_forall_notMem fun z hz => hP' z hz.1 hz.2];
    exact countable_empty
  obtain ⟨ρ, h1, h2, h3⟩ :=
    push_metric (isOpen_S h) hP (isOpen_S h).measurableSet Subset.rfl (σ := fun z =>
      ENNReal.ofReal ‖(z + I)⁻¹‖) (by fun_prop)
  refine pw_eq_zero h1 (ne_top_of_le_ne_top log_area h2) ?_
  rintro c ⟨g, ⟨k1, k2⟩, k3⟩
  have k4 : In (c.lift (isOpen_S h) hP hP' k1 k2) (S h) := fun t ht => (k2 t ht).1
  have k5 :
    (c.lift (isOpen_S h) hP hP' k1 k2).len (fun z => ENNReal.ofReal ‖(z + I)⁻¹‖) ≤
      c.len ρ :=
    Img.le_len (isOpen_S h) hP hc h3 k4 ⟨rfl, rfl, fun t ht => (k2 t ht).2.symm⟩
  by_contra h5
  exact k3 (lands_of_log k4 (ne_top_of_le_ne_top h5 k5))

end MLC.Pw
