/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PwC

/-!
# The width of a family of curves in the plane, part D: classes given by sides

`notes-review/AL-blueprint-A.md`, package B1, `SideMono`, and the rectangles of package B2. A side
class of a strip `S h`: an open interval `I` of the lower line, a conformal map
`T : S h → S h'` (a change of annular cover), and an open interval `J` of the lower line of `S
h'`. The curves of the class start at `I`, and their images under `T` end at `J`.

* `dich`: either the class has a conformal rectangle, or it contains rectangles of all widths (the
  intervals touch or overlap on the ideal boundary).
* `sides_width`: so the width is that of the rectangle, or `⊤`.
* `side_mono`: **monotonicity of the width of side classes under holomorphic maps**, (G1.3),
  without injectivity.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Pw
open MLC.Funnel MLC.Surf MLC.CanonProof

/-! ## 1. Moebius maps of strips -/

/-- The Moebius map `(a, b; c, d)` in the coordinates `exp (π z / h)`. -/
noncomputable def mobF (h h' a b c d : ℝ) (z : ℂ) : ℂ :=
  h' / π * log ((a * exp (π * z / h) + b) / (c * exp (π * z / h) + d))

section
variable {h h' a b c d : ℝ}

lemma mob_den (hdet : a * d - b * c = 1) {w : ℂ} (hw : 0 < w.im) : (c : ℂ) * w + d ≠ 0 :=
  fun h0 => by
  have h1 : c * w.im = 0 := by
    simpa only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im]
      using congrArg Complex.im h0
  have hc : c = 0 := (mul_eq_zero.1 h1).resolve_right hw.ne'
  have hd : d = 0 := by simpa only [hc, ofReal_zero, zero_mul, zero_add, ofReal_eq_zero] using h0
  simp [hc, hd] at hdet

lemma mob_im (hdet : a * d - b * c = 1) {w : ℂ} (hw : 0 < w.im) :
    0 < (((a : ℂ) * w + b) / (c * w + d)).im :=
  by
  have h1 := normSq_pos.2 (mob_den hdet hw)
  have h2 : (((a : ℂ) * w + b) / (c * w + d)).im = w.im / normSq (c * w + d) := by
    rw [div_im, ← sub_div]; congr 1; simp; linear_combination w.im * hdet
  rw [h2]; exact div_pos hw h1

lemma arg_mem {w : ℂ} (hw : 0 < w.im) : arg w ∈ Ioo 0 π :=
  ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hw.le)
      (fun h => hw.ne' (arg_eq_zero_iff.1 h.symm).2),
    arg_lt_pi_iff.2 (.inr hw.ne')⟩

lemma mobF_mem (hh : 0 < h) (hh' : 0 < h') (hdet : a * d - b * c = 1) {z : ℂ}
    (hz : z ∈ S h) : mobF h h' a b c d z ∈ S h' :=
  by
  have h1 := arg_mem (mob_im hdet (CoverFacts.exp_im hh hz).1)
  have h2 :
    (mobF h h' a b c d z).im =
      h' / π * arg ((a * exp (π * z / h) + b) / (c * exp (π * z / h) + d)) :=
    by
    rw [mobF, show (h' / π : ℂ) = ((h' / π : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul,
      log_im]
  have hp := Real.pi_pos
  refine ⟨?_, ?_⟩ <;> rw [h2]
  · exact mul_pos (by positivity) h1.1
  · calc
      _ < h' / π * π := mul_lt_mul_of_pos_left h1.2 (by positivity)
      _ = h' := by field_simp

lemma mobF_exp (hh : 0 < h) (hh' : 0 < h') (hdet : a * d - b * c = 1) {z : ℂ}
    (hz : z ∈ S h) :
    exp (π * mobF h h' a b c d z / h') =
      (a * exp (π * z / h) + b) / (c * exp (π * z / h) + d) :=
  by
  have h1 := mob_im hdet (CoverFacts.exp_im hh hz).1
  have h2 : (h' : ℂ) ≠ 0 := by exact_mod_cast hh'.ne'
  have h3 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 :
    (π * mobF h h' a b c d z / h' : ℂ) =
      log ((a * exp (π * z / h) + b) / (c * exp (π * z / h) + d)) :=
    by rw [mobF]; field_simp
  rw [h4, exp_log fun h0 => by rw [h0] at h1; simp at h1]

lemma mobF_inv (hh : 0 < h) (hh' : 0 < h') (hdet : a * d - b * c = 1) {z : ℂ}
    (hz : z ∈ S h) : mobF h' h d (-b) (-c) a (mobF h h' a b c d z) = z :=
  by
  have h1 := mob_den hdet (CoverFacts.exp_im hh hz).1
  have h2 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h3 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdet' : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  rw [mobF, mobF_exp hh hh' hdet hz]
  have h4 :
    ((d : ℂ) * ((a * exp (π * z / h) + b) / (c * exp (π * z / h) + d)) + ((-b : ℝ) : ℂ)) /
        (((-c : ℝ) : ℂ) * ((a * exp (π * z / h) + b) / (c * exp (π * z / h) + d)) + a) =
      exp (π * z / h) :=
    by
    generalize exp (π * z / h) = w at *
    have e1 : (d : ℂ) * ((a * w + b) / (c * w + d)) + ((-b : ℝ) : ℂ) = w / (c * w + d) := by
      rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]; push_cast;
      linear_combination w * hdet'
    have e2 : ((-c : ℝ) : ℂ) * ((a * w + b) / (c * w + d)) + a = 1 / (c * w + d) := by
      rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]; push_cast;
      linear_combination hdet'
    rw [e1, e2, div_div_div_cancel_right₀ h1, div_one]
  have h5 := (CoverFacts.exp_im hh hz).2
  rw [h4, log_exp (by linarith [h5.1, Real.pi_pos]) h5.2.le]; field_simp

lemma mobF_diff (hh : 0 < h) (hdet : a * d - b * c = 1) :
    DifferentiableOn ℂ (mobF h h' a b c d) (S h) := fun z hz =>
  by
  have h1 := mob_den hdet (CoverFacts.exp_im hh hz).1
  have h2 := mob_im hdet (CoverFacts.exp_im hh hz).1
  have h3 :
    DifferentiableAt ℂ (fun z => (a * exp (π * z / h) + b) / (c * exp (π * z / h) + d)) z :=
    by fun_prop (disch := assumption)
  exact ((h3.clog (.inr h2.ne')).const_mul _).differentiableWithinAt

/-- A Moebius map as a conformal isomorphism of strips. -/
lemma mobF_lift (hh : 0 < h) (hh' : 0 < h') (hdet : a * d - b * c = 1) :
    Lift (mobF h h' a b c d) id h h' (mobF h h' a b c d) (mobF h' h d (-b) (-c) a) ∧
      Mob h h' (mobF h h' a b c d) a b c d :=
  by
  have hdet' : d * a - -b * -c = 1 := by linear_combination hdet
  refine
    ⟨⟨mobF_diff hh hdet, fun z hz => mobF_mem hh hh' hdet hz, mobF_diff hh' hdet',
        fun z hz => mobF_mem hh' hh hdet' hz, fun z hz => mobF_inv hh hh' hdet hz,
        fun w hw => ?_, fun _ _ => rfl⟩,
      hdet, fun z hz => ?_⟩
  · have := mobF_inv hh' hh hdet' hw
    simpa using this
  · rw [mobF_exp hh hh' hdet hz,
      div_mul_cancel₀ _ (mob_den hdet (CoverFacts.exp_im hh hz).1)]

/-- Where the real Moebius map is positive, the map of strips has a real limit. -/
lemma Mob.lim_real {T : ℂ → ℂ} (M : Mob h h' T a b c d) (hh' : 0 < h')
    (hm : MapsTo T (S h) (S h')) {z₀ : ℂ} {r : ℝ} (hr : exp (π * z₀ / h) = r)
    (h1 : 0 < (a * r + b) * (c * r + d)) :
    Tendsto T (𝓝[S h] z₀) (𝓝 ((h' / π * Real.log ((a * r + b) / (c * r + d)) : ℝ) : ℂ)) :=
  by
  have h4 := M.lim hh' hm hr (right_ne_zero_of_mul h1.ne') (left_ne_zero_of_mul h1.ne')
  have h5 : 0 < (a * r + b) / (c * r + d) :=
    by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with h | h
    · exact div_pos h.1 h.2
    · exact div_pos_of_neg_of_neg h.1 h.2
  rw [← ofReal_log h5.le] at h4
  exact_mod_cast h4

end

/--
**An interval of the lower line, opened up**: a conformal map of `S h` to `S 1` that takes `(s,
t)` to the whole lower line.
-/
theorem exists_open' {h s t : ℝ} (hh : 0 < h) (hst : s < t) :
    ∃ μ μ' : ℂ → ℂ,
      Lift μ id h 1 μ μ' ∧
        (∀ x ∈ Ioo s t, ∃ u : ℝ, Tendsto μ (𝓝[S h] (x : ℂ)) (𝓝 (u : ℂ))) ∧
          (∀ u : ℝ, ∃ x ∈ Ioo s t, Tendsto μ' (𝓝[S 1] (u : ℂ)) (𝓝 (x : ℂ))) ∧
            ∃ k > 0,
              Mob h 1 μ k (-k * Real.exp (π * s / h)) (-k) (k * Real.exp (π * t / h)) :=
  by
  set p := Real.exp (π * s / h) with hp
  set q := Real.exp (π * t / h) with hq
  have hπ := Real.pi_pos
  have mono : ∀ {x y : ℝ}, x < y → Real.exp (π * x / h) < Real.exp (π * y / h) :=
    fun {x y} hxy =>
    Real.exp_lt_exp.2 (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hπ) hh)
  have hpq : p < q := mono hst
  have hp0 : 0 < p := Real.exp_pos _
  obtain ⟨k, hk, hk2⟩ : ∃ k : ℝ, 0 < k ∧ k * k * (q - p) = 1 :=
    by
    have h1 := Real.mul_self_sqrt (sub_pos.2 hpq).le
    have h2 := Real.sqrt_pos.2 (sub_pos.2 hpq)
    refine ⟨(√(q - p))⁻¹, inv_pos.2 h2, ?_⟩
    rw [← mul_inv, h1]; exact inv_mul_cancel₀ (sub_pos.2 hpq).ne'
  obtain ⟨L, M⟩ :=
    mobF_lift (h := h) (h' := 1) (a := k) (b := -k * p) (c := -k) (d := k * q) hh one_pos
      (by linear_combination hk2)
  refine
    ⟨_, _, L, fun x hx => ⟨_, Mob.lim_real M one_pos L.m (exp_low x) ?_⟩, fun u => ?_, k,
      hk, M⟩
  · have h1 := mono hx.1
    have h2 := mono hx.2
    have :
      (k * Real.exp (π * x / h) + -k * p) * (-k * Real.exp (π * x / h) + k * q) =
        k * k * ((Real.exp (π * x / h) - p) * (q - Real.exp (π * x / h))) :=
      by ring
    rw [this]; exact mul_pos (by positivity) (mul_pos (sub_pos.2 h1) (sub_pos.2 h2))
  · have M' := M.inv L
    set E := Real.exp (π * u / 1) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hq0 : 0 < q := Real.exp_pos _
    have e : (k * q * E + -(-k * p)) / (-(-k) * E + k) = (q * E + p) / (E + 1) := by
      field_simp
    refine ⟨h / π * Real.log ((q * E + p) / (E + 1)), ⟨?_, ?_⟩, ?_⟩
    · rw [div_mul_eq_mul_div, lt_div_iff₀ hπ, ← div_lt_iff₀' hh,
        Real.lt_log_iff_exp_lt (by positivity), show s * π / h = π * s / h by ring, ← hp,
        lt_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hπ, ← lt_div_iff₀' hh,
        Real.log_lt_iff_lt_exp (by positivity), show t * π / h = π * t / h by ring, ← hq,
        div_lt_iff₀ (by positivity)]
      nlinarith
    · have :=
        Mob.lim_real M' hh L.m' (exp_low u)
          (by
            rw [← hE,
              show
                (k * q * E + -(-k * p)) * (-(-k) * E + k) = k * k * ((q * E + p) * (E + 1))
                by ring];
            positivity)
      rwa [← hE, e] at this

theorem exists_open {h s t : ℝ} (hh : 0 < h) (hst : s < t) :
    ∃ μ μ' : ℂ → ℂ,
      Lift μ id h 1 μ μ' ∧
        (∀ x ∈ Ioo s t, ∃ u : ℝ, Tendsto μ (𝓝[S h] (x : ℂ)) (𝓝 (u : ℂ))) ∧
          ∀ u : ℝ, ∃ x ∈ Ioo s t, Tendsto μ' (𝓝[S 1] (u : ℂ)) (𝓝 (x : ℂ)) :=
  by obtain ⟨μ, μ', h1, h2, h3, -⟩ := exists_open' hh hst; exact ⟨μ, μ', h1, h2, h3⟩

/-! ## 2. Sides -/

/-- The points of `I ⊆ ℝ`, approached in the strip. -/
def sideA (h : ℝ) (I : Set ℝ) : Set (Filter ℂ) := {l | ∃ s ∈ I, l = 𝓝[S h] (s : ℂ)}
/-- The points of the strip whose images under `T` approach a point of `J ⊆ ℝ`. -/
def sideB (h : ℝ) (T : ℂ → ℂ) (J : Set ℝ) : Set (Filter ℂ) :=
  {l | ∃ s ∈ J, l = comap T (𝓝 (s : ℂ)) ⊓ 𝓟 (S h)}

lemma tendsto_sideB {α : Type*} {l : Filter α} {h : ℝ} {T : ℂ → ℂ} {s : ℂ} {g : α → ℂ} :
    Tendsto g l (comap T (𝓝 s) ⊓ 𝓟 (S h)) ↔
      Tendsto (fun t => T (g t)) l (𝓝 s) ∧ ∀ᶠ t in l, g t ∈ S h :=
  by rw [tendsto_inf, tendsto_comap_iff, tendsto_principal]; rfl

/-- The curves of a side class, as in the blueprint. -/
lemma mem_sides {h : ℝ} {T : ℂ → ℂ} {I J : Set ℝ} {c : Cv} :
    c ∈ Fam (S h) (sideA h I) (sideB h T J) ↔
      In c (S h) ∧
        (∃ s ∈ I, Tendsto c.γ (𝓝[>] c.a) (𝓝 (s : ℂ))) ∧
          ∃ s ∈ J, Tendsto (fun t => T (c.γ t)) (𝓝[<] c.b) (𝓝 (s : ℂ)) :=
  by
  constructor
  · rintro ⟨h1, ⟨_, ⟨s, hs, rfl⟩, h2⟩, _, ⟨s', hs', rfl⟩, h3⟩
    exact ⟨h1, ⟨s, hs, h2.mono_right nhdsWithin_le_nhds⟩, s', hs', (tendsto_sideB.1 h3).1⟩
  · rintro ⟨h1, ⟨s, hs, h2⟩, s', hs', h3⟩
    exact
      ⟨h1,
        ⟨_, ⟨s, hs, rfl⟩,
          tendsto_nhdsWithin_iff.2
            ⟨h2, by filter_upwards [Ioo_mem_nhdsGT c.lt] with t ht using h1 t ht⟩⟩,
        _, ⟨s', hs', rfl⟩,
        tendsto_sideB.2
          ⟨h3, by filter_upwards [Ioo_mem_nhdsLT c.lt] with t ht using h1 t ht⟩⟩

/-- The quadrilateral has a conformal rectangle. -/
def Rectl (D : Set ℂ) (A B : Set (Filter ℂ)) (W : ℝ) : Prop :=
  0 < W ∧ ∃ Φ Ψ, Lines D A B W Φ ∧ InjOn Φ (Bx W) ∧ Height D A B W Ψ ∧ InjOn Ψ D

/-- There are rectangles of all widths. -/
def Thin (D : Set ℂ) (A B : Set (Filter ℂ)) : Prop := ∀ W > 0, ∃ Φ, Lines D A B W Φ ∧ InjOn Φ (Bx W)

theorem Rectl.width {D : Set ℂ} {A B : Set (Filter ℂ)} {W : ℝ} (h : Rectl D A B W)
    (hD : IsOpen D) : pw (Fam D A B) = ENNReal.ofReal W :=
  by
  obtain ⟨-, Φ, Ψ, h1, h2, h3, h4⟩ := h
  exact le_antisymm (h3.pw_le hD h4) (h1.le_pw h2)

theorem Thin.width {D : Set ℂ} {A B : Set (Filter ℂ)} (h : Thin D A B) :
    pw (Fam D A B) = ⊤ :=
  by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨Φ, h1, h2⟩ := h (r + 1) (by positivity)
  refine le_trans ?_ (h1.le_pw h2)
  rw [ENNReal.ofReal_add (NNReal.coe_nonneg r) zero_le_one, ENNReal.ofReal_coe_nnreal];
  exact le_self_add

/-- Transfer by a conformal map `μ`, with inverse `μ'`, that respects the sides.
-/
lemma transfer {D E : Set ℂ} {A B A' B' : Set (Filter ℂ)} {μ μ' : ℂ → ℂ}
    (hd : DifferentiableOn ℂ μ D) (hm : MapsTo μ D E)
    (hd' : DifferentiableOn ℂ μ' E) (hm' : MapsTo μ' E D)
    (hl : ∀ z ∈ D, μ' (μ z) = z) (hr : ∀ w ∈ E, μ (μ' w) = w)
    (h1 : ∀ l ∈ A', ∃ l' ∈ A, Tendsto μ' l l')
    (h2 : ∀ l ∈ B', ∃ l' ∈ B, Tendsto μ' l l')
    (h3 : ∀ l ∈ A, ∃ l' ∈ A', Tendsto μ l l')
    (h4 : ∀ l ∈ B, ∃ l' ∈ B', Tendsto μ l l') :
    (∀ W, Rectl E A' B' W → Rectl D A B W) ∧ (Thin E A' B' → Thin D A B) :=
  by
  have hi : InjOn μ D := fun x hx y hy h => by rw [← hl x hx, h, hl y hy]
  have hi' : InjOn μ' E := fun x hx y hy h => by rw [← hr x hx, h, hr y hy]
  have key :
    ∀ {W : ℝ} {Φ : ℂ → ℂ},
      Lines E A' B' W Φ →
        InjOn Φ (Bx W) →
          Lines D A B W (fun w => μ' (Φ w)) ∧
            InjOn (fun w => μ' (Φ w)) (Bx W) :=
    fun q hq =>
    ⟨⟨hd'.comp q.d q.m, hm'.comp q.m, fun x hx => by
        obtain ⟨l, k1, k2⟩ := q.start x hx; obtain ⟨l', k3, k4⟩ := h1 l k1;
        exact ⟨l', k3, k4.comp k2⟩, fun x hx => by
        obtain ⟨l, k1, k2⟩ := q.fin x hx; obtain ⟨l', k3, k4⟩ := h2 l k1;
        exact ⟨l', k3, k4.comp k2⟩⟩,
      hi'.comp hq q.m⟩
  refine
    ⟨fun W ⟨hW, Φ, Ψ, k1, k2, k3, k4⟩ =>
      ⟨hW, _, fun z => Ψ (μ z), (key k1 k2).1, (key k1 k2).2,
        ⟨k3.d.comp hd hm, k3.m.comp hm, fun l hl => ?_, fun l hl => ?_⟩,
        k4.comp hi hm⟩,
      fun H W hW => ?_⟩
  · obtain ⟨l', k5, k6⟩ := h3 l hl; exact (k3.bot l' k5).comp k6
  · obtain ⟨l', k5, k6⟩ := h4 l hl; exact (k3.top l' k5).comp k6
  · obtain ⟨Φ, k1, k2⟩ := H W hW; exact ⟨_, key k1 k2⟩

/-! ## 3. The dichotomy, for the whole lines -/

section
variable {Θ Θ' : ℂ → ℂ} {a b c d : ℝ}

/-- A vertical line that ends where the Moebius map is positive. -/
lemma fin_of_pos (L : Lift Θ id 1 1 Θ Θ') (M : Mob 1 1 Θ a b c d) {z₀ : ℂ} {r : ℝ}
    (hr : exp (π * z₀ / (1 : ℝ)) = r) (h1 : 0 < (a * r + b) * (c * r + d)) {l : Filter ℝ}
    {g : ℝ → ℂ} (hg : Tendsto g l (𝓝 z₀)) (hgS : ∀ᶠ t in l, g t ∈ S 1) :
    ∃ l' ∈ sideB 1 Θ univ, Tendsto g l l' :=
  ⟨_, ⟨_, mem_univ _, rfl⟩,
    tendsto_sideB.2
      ⟨(Mob.lim_real M one_pos L.m hr h1).comp (tendsto_nhdsWithin_iff.2 ⟨hg, hgS⟩), hgS⟩⟩

/-- The intervals touch at an end of the strip. -/
lemma thin_end (L : Lift Θ id 1 1 Θ Θ') (M : Mob 1 1 Θ a b c d)
    (H :
      ∀ W > 0,
        ∃ X : ℝ,
          ∀ x ∈ Ioo X (X + W),
            0 < (a * -Real.exp (π * x / 1) + b) * (c * -Real.exp (π * x / 1) + d)) :
    Thin (S 1) (sideA 1 univ) (sideB 1 Θ univ) := fun W hW =>
  by
  obtain ⟨X, hX⟩ := H W hW
  have hm : MapsTo (fun z : ℂ => z + X) (Bx W) (S 1) := fun z hz =>
    ⟨by simpa using hz.2.1, by simpa using hz.2.2⟩
  have hc :
    ∀ x y₀ : ℝ,
      ∀ s : Set ℝ,
        Tendsto (fun y : ℝ => (x + y * I + X : ℂ)) (𝓝[s] y₀) (𝓝 (x + y₀ * I + X)) :=
    fun x y₀ s =>
    ((by fun_prop : Continuous fun y : ℝ => (x + y * I + X : ℂ)).tendsto _).mono_left
      nhdsWithin_le_nhds
  refine
    ⟨fun z => z + X,
      ⟨by fun_prop, hm, fun x hx =>
        ⟨_, ⟨x + X, mem_univ _, rfl⟩,
          tendsto_nhdsWithin_iff.2 ⟨?_, (pt_ev hx).1.mono fun y hy => hm hy⟩⟩,
        fun x hx => ?_⟩,
      fun x _ y _ h => add_right_cancel h⟩
  · have := hc x 0 (Ioi 0); simpa using this
  · refine
      fin_of_pos L M (exp_up one_pos (x + X))
        (hX _ ⟨by linarith [hx.1], by linarith [hx.2]⟩) ?_
        ((pt_ev hx).2.mono fun y hy => hm hy)
    have := hc x 1 (Iio 1)
    refine this.trans (le_of_eq ?_)
    congr 1; push_cast; ring

/-- The intervals overlap. -/
lemma thin_mid (L : Lift Θ id 1 1 Θ Θ') (M : Mob 1 1 Θ a b c d) {r : ℝ} (hr : 0 < r)
    (H : 0 < (a * r + b) * (c * r + d)) : Thin (S 1) (sideA 1 univ) (sideB 1 Θ univ) :=
  fun W hW => by
  have hπ := Real.pi_pos
  set x₀ := Real.log r / π with hx₀
  have e0 : Real.exp (π * x₀ / 1) = r := by
    rw [div_one, hx₀, mul_div_cancel₀ _ hπ.ne', Real.exp_log hr]
  have hc :
    Continuous fun x => (a * Real.exp (π * x / 1) + b) * (c * Real.exp (π * x / 1) + d) :=
    by fun_prop
  obtain ⟨δ', hδ', hδ⟩ :=
    Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually_const_lt
        (show 0 < (a * Real.exp (π * x₀ / 1) + b) * (c * Real.exp (π * x₀ / 1) + d) by
          rwa [e0]))
  set δ := min (δ' / 2) (1 / 2) with hδd
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  set Φ : ℂ → ℂ := fun z => x₀ - δ * exp (-(π * z)) with hΦ
  have hΦc : Continuous Φ := by fun_prop
  have him : ∀ z, (Φ z).im = δ * (Real.exp (-(π * z.re)) * Real.sin (π * z.im)) := fun z =>
    by simp [hΦ, exp_im, exp_re]
  have hm : MapsTo Φ (Bx W) (S 1) := fun z hz =>
    by
    have h1 : 0 < Real.sin (π * z.im) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hz.2.1) (by nlinarith [hz.2.2])
    have h2 : Real.exp (-(π * z.re)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hz.1.1])
    have h3 := Real.sin_le_one (π * z.im)
    have h4 := Real.exp_pos (-(π * z.re))
    have h5 : δ ≤ 1 / 2 := min_le_right _ _
    refine ⟨?_, ?_⟩ <;> rw [him]
    · positivity
    · have : Real.exp (-(π * z.re)) * Real.sin (π * z.im) ≤ 1 := by nlinarith
      nlinarith [mul_pos h4 h1]
  have hlim :
    ∀ x y₀ : ℝ,
      ∀ s : Set ℝ, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[s] y₀) (𝓝 (Φ (x + y₀ * I))) :=
    fun x y₀ s =>
    ((hΦc.comp (by fun_prop : Continuous fun y : ℝ => (x + y * I : ℂ))).tendsto _).mono_left
      nhdsWithin_le_nhds
  refine
    ⟨Φ,
      ⟨by fun_prop, hm, fun x hx =>
        ⟨_, ⟨x₀ - δ * Real.exp (-(π * x)), mem_univ _, rfl⟩,
          tendsto_nhdsWithin_iff.2 ⟨?_, (pt_ev hx).1.mono fun y hy => hm hy⟩⟩,
        fun x hx => ?_⟩,
      fun z hz w hw h => ?_⟩
  · refine (hlim x 0 (Ioi 0)).trans (le_of_eq ?_)
    congr 1; simp [hΦ]
  · refine
      fin_of_pos L M (z₀ := ((x₀ + δ * Real.exp (-(π * x)) : ℝ) : ℂ)) (exp_low _) (hδ ?_) ?_
        ((pt_ev hx).2.mono fun y hy => hm hy)
    · have h2 : Real.exp (-(π * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hx.1])
      have h4 := Real.exp_pos (-(π * x))
      have h5 : δ ≤ δ' / 2 := min_le_left _ _
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      nlinarith
    · refine (hlim x 1 (Iio 1)).trans (le_of_eq ?_)
      congr 1
      have : exp (-(π * (x + (1 : ℝ) * I))) = -exp (-(π * x)) := by
        rw [show (-(π * (x + (1 : ℝ) * I)) : ℂ) = -(π * x) - π * I by push_cast; ring,
          exp_sub, exp_pi_mul_I];
        ring
      simp only [hΦ, this]; push_cast; ring
  · have h1 : exp (-(π * z)) = exp (-(π * w)) :=
      by
      have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
      exact mul_left_cancel₀ hδ' (sub_right_injective h)
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
    have h2 : -(π * z.im) = -(π * w.im) + (n : ℝ) * (2 * π) := by
      simpa using congrArg Complex.im hn
    have h3 : -(π * z.re) = -(π * w.re) := by
      simpa using congrArg Complex.re hn
    have h4 : w.im - z.im = 2 * n :=
      by
      have : π * (w.im - z.im - 2 * n) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hπ.ne'
      · linarith
    have h5 : n = 0 :=
      by
      have a1 : (2 * n : ℝ) < 1 := by linarith [hz.2.1, hw.2.2]
      have a2 : (-1 : ℝ) < 2 * n := by linarith [hz.2.2, hw.2.1]
      have a3 : 2 * n < 1 := by exact_mod_cast a1
      have a4 : -1 < 2 * n := by exact_mod_cast a2
      omega
    refine Complex.ext ?_ ?_
    · exact mul_left_cancel₀ hπ.ne' (neg_injective h3)
    · rw [h5] at h4
      simp only [Int.cast_zero, mul_zero] at h4
      exact (sub_eq_zero.1 h4).symm

lemma quad_neg {A B C : ℝ} (h : ∀ u > 0, A * u ^ 2 + B * u + C ≤ 0) : A ≤ 0 :=
  by
  by_contra! hA
  have h1 : 0 ≤ (|B| + |C|) / A := by positivity
  have h2 := h (1 + (|B| + |C|) / A) (by linarith)
  have h3 : A * (1 + (|B| + |C|) / A) = A + |B| + |C| := by field_simp; ring
  generalize 1 + (|B| + |C|) / A = u at *
  have h4 : 1 ≤ u := by by_contra! h; nlinarith [abs_nonneg B, abs_nonneg C]
  have h5 : A * u ^ 2 + B * u + C = u * (A * u + B) + C := by ring
  rw [h5, h3] at h2
  nlinarith [neg_abs_le B, neg_abs_le C, abs_nonneg C,
    mul_nonneg (sub_nonneg.2 h4) (add_nonneg hA.le (abs_nonneg C))]

/-- **The dichotomy**, in terms of the Moebius map. -/
theorem dich₁ (L : Lift Θ id 1 1 Θ Θ') :
    (∃ a b c d, Cf 1 1 Θ a b c d) ∨ Thin (S 1) (sideA 1 univ) (sideB 1 Θ univ) :=
  by
  obtain ⟨a, b, c, d, M⟩ := exists_mob one_pos one_pos L
  have hdet := M.det
  have hπ := Real.pi_pos
  by_cases H : ∃ r > 0, 0 < (a * r + b) * (c * r + d)
  · obtain ⟨r, h1, h2⟩ := H; exact .inr (thin_mid L M h1 h2)
  push Not at H
  have e : ∀ r, (a * r + b) * (c * r + d) = a * c * r ^ 2 + (a * d + b * c) * r + b * d :=
    fun r => by ring
  have hac : a * c ≤ 0 :=
    quad_neg (B := a * d + b * c) (C := b * d) fun u hu => by rw [← e]; exact H u hu
  have hbd : b * d ≤ 0 :=
    quad_neg (B := a * d + b * c) (C := a * c) fun u hu =>
      by
      have h1 := H u⁻¹ (inv_pos.2 hu)
      rw [e] at h1
      have h2 :
        b * d * u ^ 2 + (a * d + b * c) * u + a * c =
          u ^ 2 * (a * c * u⁻¹ ^ 2 + (a * d + b * c) * u⁻¹ + b * d) :=
        by field_simp; ring
      rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
  have hsq : (a * d + b * c) ^ 2 = 1 + 4 * (a * c) * (b * d) := by
    linear_combination (a * d - b * c + 1) * hdet
  rcases hac.eq_or_lt with hac | hac
  · -- the intervals touch at the end `+∞`
    right
    have hβ : a * d + b * c = -1 := by
      rw [hac] at hsq
      have : (a * d + b * c + 1) * (a * d + b * c - 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · have h1 := H (1 + |b * d|) (by positivity)
        rw [e, hac, show a * d + b * c = 1 by linarith] at h1
        linarith [neg_abs_le (b * d)]
    refine thin_end L M fun W _ => ⟨|b * d|, fun x hx => ?_⟩
    have h1 : π * x / 1 + 1 ≤ Real.exp (π * x / 1) := Real.add_one_le_exp _
    have h2 : |b * d| < π * x / 1 :=
      by
      have := Real.pi_gt_three
      have h3 := abs_nonneg (b * d)
      rw [div_one]; nlinarith [hx.1]
    rw [e, hac, hβ]
    linarith [neg_abs_le (b * d)]
  rcases hbd.eq_or_lt with hbd | hbd
  · -- the intervals touch at the end `-∞`
    right
    have hβ : a * d + b * c = -1 := by
      rw [hbd] at hsq
      have : (a * d + b * c + 1) * (a * d + b * c - 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · have h1 := H (1 / (2 * -(a * c))) (by apply div_pos one_pos; linarith)
        rw [e, hbd, show a * d + b * c = 1 by linarith] at h1
        have h2 :
          a * c * (1 / (2 * -(a * c))) ^ 2 + 1 * (1 / (2 * -(a * c))) + 0 =
            1 / (4 * -(a * c)) :=
          by have := hac.ne; field_simp; ring
        rw [h2] at h1
        exact absurd h1 (not_le.2 (div_pos one_pos (by linarith)))
    refine thin_end L M fun W _ => ⟨Real.log (1 / -(a * c)) / π - W, fun x hx => ?_⟩
    have h0 : 0 < 1 / -(a * c) := div_pos one_pos (by linarith)
    have h1 : Real.exp (π * x / 1) < 1 / -(a * c) := by
      rw [← Real.lt_log_iff_exp_lt h0, div_one, ← lt_div_iff₀' hπ]; linarith [hx.2]
    rw [lt_div_iff₀ (by linarith)] at h1
    have h2 := Real.exp_pos (π * x / 1)
    rw [e, hbd, hβ]
    nlinarith
  · -- the rectangle
    left
    have hβ : a * d + b * c < -1 :=
      by
      have h1 : 0 < 4 * (a * c) * (b * d) := by nlinarith [mul_pos_of_neg_of_neg hac hbd]
      by_contra! h2
      have h3 : 0 < a * d + b * c := by nlinarith
      set u := √(b * d / (a * c)) with hu
      have h4 : 0 < b * d / (a * c) := div_pos_of_neg_of_neg hbd hac
      have h5 : 0 < u := Real.sqrt_pos.2 h4
      have h6 : a * c * u ^ 2 = b * d := by rw [Real.sq_sqrt h4.le]; exact mul_div_cancel₀ _ hac.ne
      have h7 := H u h5
      rw [e, h6] at h7
      have h8 : (a * d + b * c) ^ 2 * u ^ 2 * (a * c) = (a * d + b * c) ^ 2 * (b * d) := by
        linear_combination (a * d + b * c) ^ 2 * h6
      have h9 : ((a * d + b * c) * u) ^ 2 ≤ (2 * (b * d)) ^ 2 :=
        by
        have : 0 < (a * d + b * c) * u := mul_pos h3 h5
        nlinarith
      have h10 : (2 * (b * d)) ^ 2 * (a * c) = 4 * (a * c) * (b * d) * (b * d) := by ring
      nlinarith [mul_le_mul_of_nonpos_right h9 hac.le]
    exact ⟨a, b, c, d, M, one_pos, one_pos, hac, hβ, hbd⟩

/-- the rectangle, for whole lines -/
theorem rect₀ (hQ : QuadMap) (L : Lift Θ id 1 1 Θ Θ') (C : Cf 1 1 Θ a b c d) :
    ∃ lo hi W Φ Ψ,
      Jv 1 1 Θ = Ioo lo hi ∧
        QU 1 lo hi W Φ Ψ ∧
          Lines (S 1) (sideA 1 univ) (sideB 1 Θ univ) W Φ ∧
            Height (S 1) (sideA 1 univ) (sideB 1 Θ univ) W Ψ :=
  by
  obtain ⟨lo, hi, h1, h2⟩ := AlignWeight.cf_Jv_Ioo C L.m
  obtain ⟨W, Φ, Ψ, q⟩ := hQ 1 lo hi one_pos h1
  have qh := qu_height q one_pos C L h2
  refine
    ⟨lo, hi, W, Φ, Ψ, h2, q, ⟨q.d, q.m, fun x hx => ?_, fun x hx => ?_⟩,
      ⟨q.d', q.m', ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := q.start' hx
    exact ⟨_, ⟨u, mem_univ _, rfl⟩, hu⟩
  · obtain ⟨u, hu, h3⟩ := q.fin' hx
    obtain ⟨v, hv⟩ := C.lim_up L.m (h2 ▸ hu)
    exact
      ⟨_, ⟨v, mem_univ _, rfl⟩,
        tendsto_sideB.2 ⟨hv.comp h3, (pt_ev hx).2.mono fun y hy => q.m hy⟩⟩
  · rintro _ ⟨u, -, rfl⟩
    exact q.bot u
  · rintro _ ⟨u, -, rfl⟩
    refine (qh.top _ rfl).mono_left ?_
    refine tendsto_id'.1 (tendsto_far.2 ?_)
    obtain ⟨k1, k2⟩ :=
      tendsto_sideB.1 (tendsto_id (α := ℂ) (x := comap Θ (𝓝 (u : ℂ)) ⊓ 𝓟 (S 1)))
    exact ⟨by simpa [Function.comp_def] using (continuous_im.tendsto _).comp k1, k2⟩

/-- **The dichotomy**, when both sides are whole lines in the coordinates of the two strips.
-/
theorem dich₀ (hQ : QuadMap) (L : Lift Θ id 1 1 Θ Θ') :
    (∃ W, Rectl (S 1) (sideA 1 univ) (sideB 1 Θ univ) W) ∨
      Thin (S 1) (sideA 1 univ) (sideB 1 Θ univ) :=
  by
  rcases dich₁ L with ⟨a, b, c, d, C⟩ | h
  · obtain ⟨lo, hi, W, Φ, Ψ, -, q, h1, h2⟩ := rect₀ hQ L C
    exact
      .inl
        ⟨W, q.pos, Φ, Ψ, h1, fun x hx y hy hxy => by rw [← q.l x hx, hxy, q.l y hy], h2,
          fun x hx y hy hxy => by rw [← q.r x hx, hxy, q.r y hy]⟩
  · exact .inr h

end

/-! ## 4. Side classes -/

section
variable {h h' : ℝ} {P P' T T' : ℂ → ℂ} {s t u v : ℝ}

/-- The coordinates of `exists_open` respect the sides. -/
lemma open_sides {μ μ' ν ν' : ℂ → ℂ} {I J : Set ℝ} (L : Lift P P' h h' T T')
    (Lμ : Lift μ id h 1 μ μ') (Lν : Lift ν id h' 1 ν ν')
    (m1 : ∀ x ∈ I, ∃ u : ℝ, Tendsto μ (𝓝[S h] (x : ℂ)) (𝓝 (u : ℂ)))
    (m2 : ∀ u : ℝ, ∃ x ∈ I, Tendsto μ' (𝓝[S 1] (u : ℂ)) (𝓝 (x : ℂ)))
    (n1 : ∀ x ∈ J, ∃ u : ℝ, Tendsto ν (𝓝[S h'] (x : ℂ)) (𝓝 (u : ℂ)))
    (n2 : ∀ u : ℝ, ∃ x ∈ J, Tendsto ν' (𝓝[S 1] (u : ℂ)) (𝓝 (x : ℂ))) :
    Lift (fun z => ν (T (μ' z))) id 1 1 (fun z => ν (T (μ' z))) (fun w => μ (T' (ν' w))) ∧
      (∀ l ∈ sideA 1 univ, ∃ l' ∈ sideA h I, Tendsto μ' l l') ∧
        (∀ l ∈ sideB 1 (fun z => ν (T (μ' z))) univ, ∃ l' ∈ sideB h T J, Tendsto μ' l l') ∧
          (∀ l ∈ sideA h I, ∃ l' ∈ sideA 1 univ, Tendsto μ l l') ∧
            (∀ l ∈ sideB h T J,
              ∃ l' ∈ sideB 1 (fun z => ν (T (μ' z))) univ, Tendsto μ l l') :=
  by
  have LΘ :
    Lift (fun z => ν (T (μ' z))) id 1 1 (fun z => ν (T (μ' z))) (fun w => μ (T' (ν' w))) :=
    ⟨Lν.d.comp (L.d.comp Lμ.d' Lμ.m') (L.m.comp Lμ.m'), fun z hz => Lν.m (L.m (Lμ.m' hz)),
      Lμ.d.comp (L.d'.comp Lν.d' Lν.m') (L.m'.comp Lν.m'), fun w hw =>
      Lμ.m (L.m' (Lν.m' hw)), fun z hz => by
      rw [Lν.l _ (L.m (Lμ.m' hz)), L.l _ (Lμ.m' hz), Lμ.r _ hz], fun w hw => by
      rw [Lμ.l _ (L.m' (Lν.m' hw)), L.r _ (Lν.m' hw), Lν.r _ hw], fun _ _ => rfl⟩
  refine ⟨LΘ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    obtain ⟨y, hy, h1⟩ := m2 x
    exact
      ⟨_, ⟨y, hy, rfl⟩,
        tendsto_nhdsWithin_iff.2 ⟨h1, eventually_mem_nhdsWithin.mono fun z hz => Lμ.m' hz⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    obtain ⟨y, hy, h1⟩ := n2 x
    obtain ⟨k1, k2⟩ :=
      tendsto_sideB.1
        (tendsto_id (α := ℂ) (x := comap (fun z => ν (T (μ' z))) (𝓝 (x : ℂ)) ⊓ 𝓟 (S 1)))
    refine ⟨_, ⟨y, hy, rfl⟩, tendsto_sideB.2 ⟨?_, k2.mono fun z hz => Lμ.m' hz⟩⟩
    refine (h1.comp (tendsto_nhdsWithin_iff.2 ⟨k1, k2.mono fun z hz => LΘ.m hz⟩)).congr' ?_
    filter_upwards [k2] with z hz using Lν.l _ (L.m (Lμ.m' hz))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, h1⟩ := m1 x hx
    exact
      ⟨_, ⟨y, mem_univ _, rfl⟩,
        tendsto_nhdsWithin_iff.2 ⟨h1, eventually_mem_nhdsWithin.mono fun z hz => Lμ.m hz⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, h1⟩ := n1 x hx
    obtain ⟨k1, k2⟩ :=
      tendsto_sideB.1 (tendsto_id (α := ℂ) (x := comap T (𝓝 (x : ℂ)) ⊓ 𝓟 (S h)))
    refine ⟨_, ⟨y, mem_univ _, rfl⟩, tendsto_sideB.2 ⟨?_, k2.mono fun z hz => Lμ.m hz⟩⟩
    refine (h1.comp (tendsto_nhdsWithin_iff.2 ⟨k1, k2.mono fun z hz => L.m hz⟩)).congr' ?_
    filter_upwards [k2] with z hz
    simp only [comp_apply, id, Lμ.l z hz]

/-- **The dichotomy for side classes.** -/
theorem dich (hQ : QuadMap) (hh : 0 < h) (hh' : 0 < h') (L : Lift P P' h h' T T')
    (hst : s < t) (huv : u < v) :
    (∃ W, Rectl (S h) (sideA h (Ioo s t)) (sideB h T (Ioo u v)) W) ∨
      Thin (S h) (sideA h (Ioo s t)) (sideB h T (Ioo u v)) :=
  by
  obtain ⟨μ, μ', Lμ, m1, m2⟩ := exists_open hh hst
  obtain ⟨ν, ν', Lν, n1, n2⟩ := exists_open hh' huv
  obtain ⟨LΘ, k1, k2, k3, k4⟩ := open_sides L Lμ Lν m1 m2 n1 n2
  have key := transfer (D := S h) (E := S 1) Lμ.d Lμ.m Lμ.d' Lμ.m' Lμ.l Lμ.r k1 k2 k3 k4
  rcases dich₀ hQ LΘ with ⟨W, hW⟩ | hT
  · exact .inl ⟨W, key.1 W hW⟩
  · exact .inr (key.2 hT)

/-- The width of a side class is positive, and it is the width of the rectangle or `⊤`. -/
theorem sides_width (hQ : QuadMap) (hh : 0 < h) (hh' : 0 < h') (L : Lift P P' h h' T T')
    (hst : s < t) (huv : u < v) :
    (∃ W,
        Rectl (S h) (sideA h (Ioo s t)) (sideB h T (Ioo u v)) W ∧
          pw (Fam (S h) (sideA h (Ioo s t)) (sideB h T (Ioo u v))) = ENNReal.ofReal W) ∨
      Thin (S h) (sideA h (Ioo s t)) (sideB h T (Ioo u v)) ∧
        pw (Fam (S h) (sideA h (Ioo s t)) (sideB h T (Ioo u v))) = ⊤ :=
  by
  rcases dich hQ hh hh' L hst huv with ⟨W, hW⟩ | hT
  · exact .inl ⟨W, hW, hW.width (isOpen_S h)⟩
  · exact .inr ⟨hT, hT.width⟩

/--
**(G1.3), monotonicity for side classes.** `χ`, `χ'` are the lifts of one holomorphic map to the
strips of the two ends; they take the sides into the sides. `χ` need not be injective.
-/
theorem side_mono (hQ : QuadMap) {h₁ h₁' : ℝ} {P₁ P₁' T₁ T₁' χ χ' : ℂ → ℂ} {s₁ t₁ u₁ v₁ : ℝ}
    (hh : 0 < h) (hh' : 0 < h') (hh₁ : 0 < h₁) (hh₁' : 0 < h₁') (L : Lift P P' h h' T T')
    (L₁ : Lift P₁ P₁' h₁ h₁' T₁ T₁') (hst : s < t) (huv : u < v) (hst₁ : s₁ < t₁)
    (huv₁ : u₁ < v₁) (hχ : DifferentiableOn ℂ χ (S h)) (hm : MapsTo χ (S h) (S h₁))
    (hc : ∀ z ∈ S h, χ' (T z) = T₁ (χ z))
    (hI : ∀ x ∈ Ioo s t, ∃ y ∈ Ioo s₁ t₁, Tendsto χ (𝓝[S h] (x : ℂ)) (𝓝 (y : ℂ)))
    (hJ : ∀ x ∈ Ioo u v, ∃ y ∈ Ioo u₁ v₁, Tendsto χ' (𝓝[S h'] (x : ℂ)) (𝓝 (y : ℂ))) :
    pw (Fam (S h) (sideA h (Ioo s t)) (sideB h T (Ioo u v))) ≤
      pw (Fam (S h₁) (sideA h₁ (Ioo s₁ t₁)) (sideB h₁ T₁ (Ioo u₁ v₁))) :=
  by
  have hA : ∀ l ∈ sideA h (Ioo s t), ∃ l' ∈ sideA h₁ (Ioo s₁ t₁), Tendsto χ l l' :=
    by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h1⟩ := hI x hx
    exact
      ⟨_, ⟨y, hy, rfl⟩,
        tendsto_nhdsWithin_iff.2 ⟨h1, eventually_mem_nhdsWithin.mono fun z hz => hm hz⟩⟩
  have hB : ∀ l ∈ sideB h T (Ioo u v), ∃ l' ∈ sideB h₁ T₁ (Ioo u₁ v₁), Tendsto χ l l' :=
    by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h1⟩ := hJ x hx
    obtain ⟨k1, k2⟩ :=
      tendsto_sideB.1 (tendsto_id (α := ℂ) (x := comap T (𝓝 (x : ℂ)) ⊓ 𝓟 (S h)))
    refine ⟨_, ⟨y, hy, rfl⟩, tendsto_sideB.2 ⟨?_, k2.mono fun z hz => hm hz⟩⟩
    refine (h1.comp (tendsto_nhdsWithin_iff.2 ⟨k1, k2.mono fun z hz => L.m hz⟩)).congr' ?_
    filter_upwards [k2] with z hz using hc z hz
  rcases sides_width hQ hh₁ hh₁' L₁ hst₁ huv₁ with ⟨W₁, ⟨p₁, _, Ψ₁, -, -, q₁, -⟩, e₁⟩ |
    ⟨-, e₁⟩
  swap; · rw [e₁]; exact le_top
  rcases sides_width hQ hh hh' L hst huv with ⟨W, ⟨-, Φ, _, q, -⟩, e⟩ | ⟨hT, -⟩
  · rw [e, e₁]; exact ENNReal.ofReal_le_ofReal (q.mono q₁ p₁.le hχ hm hA hB)
  · obtain ⟨Φ, q, -⟩ := hT (W₁ + 1) (by linarith)
    have := q.mono q₁ p₁.le hχ hm hA hB
    linarith

end

end MLC.Pw
