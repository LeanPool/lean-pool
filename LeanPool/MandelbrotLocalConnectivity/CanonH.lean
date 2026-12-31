/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonD
public import LeanPool.MandelbrotLocalConnectivity.CanonF

/-!
# Canonical weighted arc diagrams, part H: the width of a pair of intervals, and the ends of `U \ 𝒦`

* `wid h a b`, `Arc.wid`: the width `W(I, J)`; it does not depend on the uniformization, on the
  lift, or on the orientation.
* `Arc.good_of_wid`: a pair of width `> 2` is good.
* `Arc.Joins a γ`: the path `γ` joins the ends `I` and `J`.
* `AF.of_cover`, `AF.of_outer`: the annular covers of `U \ 𝒦` at a component of `𝒦` and at the
  ideal boundary of `U`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.CanonProof
open MLC.Funnel MLC.Surf

/-! ## Uniqueness of the width -/

/--
a conformal map of rectangles that takes vertical lines to lines that cross the target cannot make
it narrower
-/
lemma BI.le_width {A B : ℝ} {G G' : ℂ → ℂ} (H : BI A B G G') (hA : 0 < A) (hB : 0 < B)
    (h0 : ∀ s ∈ Ioo 0 A, ∀ t > 0, ∃ y ∈ Ioo (0 : ℝ) 1, (G (s + y * I)).im < t)
    (h1 : ∀ s ∈ Ioo 0 A, ∀ t < 1, ∃ y ∈ Ioo (0 : ℝ) 1, t < (G (s + y * I)).im) : A ≤ B :=
  by
  have hi : InjOn G (Bx A) := fun x hx y hy h => by rw [← H.l x hx, h, H.l y hy]
  have h2 := cross_area one_pos H.d hi h0 h1 le_rfl hA le_rfl
  have h3 : volume (G '' (Ioo 0 A ×ℂ Ioo 0 1)) ≤ ENNReal.ofReal B :=
    by
    refine (measure_mono (t := Bx B) (by rintro _ ⟨z, hz, rfl⟩; exact H.m hz)).trans ?_
    rw [Bx, vol_Bx']; simp
  have h4 := h2.trans h3
  rw [ENNReal.ofReal_le_ofReal_iff hB.le] at h4; linarith

lemma ev_lo {f : ℝ → ℝ} {c : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    (∀ t > c, ∃ y ∈ Ioo (0 : ℝ) 1, f y < t) ∧ ∀ t < c, ∃ y ∈ Ioo (0 : ℝ) 1, t < f y :=
  ⟨fun t ht => by
    obtain ⟨y, h1, h2⟩ :=
      ((h.eventually_lt_const ht).and
          (show ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos)).exists;
    exact ⟨y, h2, h1⟩, fun t ht => by
    obtain ⟨y, h1, h2⟩ :=
      ((h.eventually_const_lt ht).and
          (show ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos)).exists;
    exact ⟨y, h2, h1⟩⟩

lemma ev_hi {f : ℝ → ℝ} {c : ℝ} (h : Tendsto f (𝓝[<] 1) (𝓝 c)) :
    (∀ t > c, ∃ y ∈ Ioo (0 : ℝ) 1, f y < t) ∧ ∀ t < c, ∃ y ∈ Ioo (0 : ℝ) 1, t < f y :=
  ⟨fun t ht => by
    obtain ⟨y, h1, h2⟩ :=
      ((h.eventually_lt_const ht).and
          (show ∀ᶠ y : ℝ in 𝓝[<] 1, y ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos)).exists;
    exact ⟨y, h2, h1⟩, fun t ht => by
    obtain ⟨y, h1, h2⟩ :=
      ((h.eventually_const_lt ht).and
          (show ∀ᶠ y : ℝ in 𝓝[<] 1, y ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos)).exists;
    exact ⟨y, h2, h1⟩⟩

/-- the start and the end of a vertical line, as limits inside the strip -/
lemma QU.start' {h a b W : ℝ} {Φ Ψ : ℂ → ℂ} (q : QU h a b W Φ Ψ) {x : ℝ}
    (hx : x ∈ Ioo 0 W) :
    ∃ u : ℝ, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[>] 0) (𝓝[S h] (u : ℂ)) :=
  by
  obtain ⟨u, hu⟩ := q.start x hx
  exact ⟨u, tendsto_nhdsWithin_iff.2 ⟨hu, (pt_ev hx).1.mono fun y hy => q.m hy⟩⟩

lemma QU.fin' {h a b W : ℝ} {Φ Ψ : ℂ → ℂ} (q : QU h a b W Φ Ψ) {x : ℝ} (hx : x ∈ Ioo 0 W) :
    ∃ u ∈ Ioo a b, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[<] 1) (𝓝[S h] ((u : ℂ) + h * I)) := by
  obtain ⟨u, hu, h1⟩ := q.fin x hx
  exact ⟨u, hu, tendsto_nhdsWithin_iff.2 ⟨h1, (pt_ev hx).2.mono fun y hy => q.m hy⟩⟩

lemma QU.comp_BI {h a b W h' a' b' W' : ℝ} {Φ Ψ Φ' Ψ' T T' : ℂ → ℂ} {P P' : ℂ → ℂ}
    (q : QU h a b W Φ Ψ) (q' : QU h' a' b' W' Φ' Ψ') (L : Lift P P' h h' T T') :
    BI W W' (fun z => Ψ' (T (Φ z))) fun z => Ψ (T' (Φ' z)) :=
  ⟨q'.d'.comp (L.d.comp q.d q.m) (L.m.comp q.m), fun z hz => q'.m' (L.m (q.m hz)),
    q.d'.comp (L.d'.comp q'.d q'.m) (L.m'.comp q'.m), fun z hz => q.m' (L.m' (q'.m hz)),
    fun z hz => by rw [q'.r _ (L.m (q.m hz)), L.l _ (q.m hz), q.l z hz], fun z hz => by
    rw [q.r _ (L.m' (q'.m hz)), L.r _ (q'.m hz), q'.l z hz]⟩

lemma QU.wid_le {h a b W W' : ℝ} {Φ Ψ Φ' Ψ' : ℂ → ℂ} (q : QU h a b W Φ Ψ)
    (q' : QU h a b W' Φ' Ψ') : W ≤ W' :=
  by
  have L : Lift id id h h id id :=
    ⟨differentiableOn_id, fun _ h => h, differentiableOn_id, fun _ h => h, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  refine (q.comp_BI q' L).le_width q.pos q'.pos (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨u, hu⟩ := q.start' hs
    exact (ev_lo ((q'.bot u).comp hu)).1
  · obtain ⟨u, hu, h1⟩ := q.fin' hs
    exact (ev_hi ((q'.top u hu).comp h1)).2

open scoped Classical in
/--
**The width of the quadrilateral** `S h` with the horizontal sides `ℝ` and `(a, b) + i h`: the
width of the conformal rectangle of height 1.
-/
noncomputable def wid (h a b : ℝ) : ℝ :=
  if H : ∃ W, ∃ Φ Ψ, QU h a b W Φ Ψ then H.choose else 0

theorem QU.wid_eq {h a b W : ℝ} {Φ Ψ : ℂ → ℂ} (q : QU h a b W Φ Ψ) : wid h a b = W := by
  have H : ∃ W, ∃ Φ Ψ, QU h a b W Φ Ψ := ⟨W, Φ, Ψ, q⟩
  rw [wid, dite_eq_left H]
  obtain ⟨Φ', Ψ', q'⟩ := H.choose_spec
  exact le_antisymm (q'.wid_le q) (q.wid_le q')

/-- **The width `W(I, J)` of the pair of ideal intervals given by an arc** -/
noncomputable def Arc.wid {ι : Type*} {P : ι → ℂ → ℂ} {h : ι → ℝ} (a : Arc P h) : ℝ :=
  CanonProof.wid (h a.e) (sInf a.J) (sSup a.J)

/--
**The path `γ` joins the ends `I` and `J`** of the universal cover: a lift of `γ` starts at the
ideal interval `I = ℝ`, and its image under `T` ends at the ideal interval of the far end.
-/
def Arc.Joins {ι : Type*} {P : ι → ℂ → ℂ} {h : ι → ℝ} (a : Arc P h) (γ : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ,
    ContinuousOn g (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ S (h a.e) ∧ P a.e (g t) = γ t) ∧
        Tendsto (fun t => (g t).im) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun t => (a.T (g t)).im) (𝓝[<] 1) (𝓝 0)

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}

lemma Rec.wid {a : Arc P h} (R : Rec a) : a.wid = R.W := by
  rw [Arc.wid, R.J_eq, csInf_Ioo R.lt, csSup_Ioo R.lt]; exact R.q.wid_eq

/-- the limits of `T` at the points of `J` and of `T'` at the real points, inside the strips
-/
lemma Arc.up (H : Sys Y F P h) (a : Arc P h) {x : ℝ} (hx : x ∈ a.J) :
    ∃ u : ℝ, Tendsto a.T (𝓝[S (h a.e)] ((x : ℂ) + h a.e * I)) (𝓝[S (h a.f)] (u : ℂ)) :=
  by
  obtain ⟨_, _, _, _, C⟩ := H.cf a.L a.N
  obtain ⟨u, hu⟩ := C.lim_up a.L.m hx
  exact
    ⟨u, tendsto_nhdsWithin_iff.2 ⟨hu, eventually_mem_nhdsWithin.mono fun z hz => a.L.m hz⟩⟩

lemma Arc.low (H : Sys Y F P h) (a : Arc P h) (u : ℝ) :
    ∃ v ∈ (a.rev H.pos).J,
      Tendsto a.T (𝓝[S (h a.e)] (u : ℂ)) (𝓝[S (h a.f)] ((v : ℂ) + h a.f * I)) :=
  by
  obtain ⟨_, _, _, _, C⟩ := H.cf a.L.symm (a.N.symm a.L (H.pos _))
  obtain ⟨v, hv, h1⟩ := C.lim_low a.L.symm u
  exact
    ⟨v, hv,
      tendsto_nhdsWithin_iff.2 ⟨h1, eventually_mem_nhdsWithin.mono fun z hz => a.L.m hz⟩⟩

/-- the canonical rectangle joins `I` and `J` along its vertical lines -/
lemma Rec.joins (H : Sys Y F P h) {a : Arc P h} (R : Rec a) {x : ℝ} (hx : x ∈ Ioo 0 R.W) :
    a.Joins fun y => P a.e (R.Φ (x + y * I)) :=
  by
  refine
    ⟨fun y => R.Φ (x + y * I),
      R.q.d.continuousOn.comp (by fun_prop) fun y hy => bx_pt hx hy, fun y hy =>
      ⟨R.q.m (bx_pt hx hy), rfl⟩, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := R.q.start x hx
    simpa [Function.comp_def] using (continuous_im.tendsto _).comp hu
  · obtain ⟨u, hu, h1⟩ := R.q.fin' hx
    obtain ⟨v, h2⟩ := a.up H (R.J_eq ▸ hu)
    simpa [Function.comp_def] using
      (continuous_im.tendsto _).comp ((h2.mono_right nhdsWithin_le_nhds).comp h1)

lemma Rec.wid_le_rev (H : Sys Y F P h) {a : Arc P h} (R : Rec a) (R' : Rec (a.rev H.pos)) :
    R.W ≤ R'.W :=
  by
  refine (R.q.comp_BI R'.q a.L).le_width R.q.pos R'.q.pos (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨u, hu, h1⟩ := R.q.fin' hs
    obtain ⟨v, h2⟩ := a.up H (R.J_eq ▸ hu)
    exact (ev_hi ((R'.q.bot v).comp (h2.comp h1))).1
  · obtain ⟨u, h1⟩ := R.q.start' hs
    obtain ⟨v, hv, h2⟩ := a.low H u
    exact (ev_lo ((R'.q.top v (R'.J_eq ▸ hv)).comp (h2.comp h1))).2

lemma Rec.wid_le_eqv (H : Sys Y F P h) {a b : Arc P h} (E : a.Eqv b) (R : Rec a)
    (R' : Rec b) : R.W ≤ R'.W := by
  obtain ⟨n, hn⟩ := E.J
  obtain ⟨h1, -⟩ := E
  have L : Lift (P a.e) (P b.e) (h a.e) (h b.e) (fun z => z + n) (fun z => z - n) := by
    rw [← h1]; exact lift_shift (H.af a.e) n
  have hS : ∀ z ∈ S (h a.e), z + n ∈ S (h b.e) := fun z hz => L.m hz
  refine (R.q.comp_BI R'.q L).le_width R.q.pos R'.q.pos (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨u, h2⟩ := R.q.start' hs
    have h3 :
      Tendsto (fun z : ℂ => z + n) (𝓝[S (h a.e)] (u : ℂ))
        (𝓝[S (h b.e)] ((u + n : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2
        ⟨by push_cast; exact ((by fun_prop : Continuous fun z : ℂ => z + n).tendsto _).mono_left
              nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono hS⟩
    exact (ev_lo ((R'.q.bot _).comp (h3.comp h2))).1
  · obtain ⟨u, hu, h2⟩ := R.q.fin' hs
    have h3 :
      Tendsto (fun z : ℂ => z + n) (𝓝[S (h a.e)] ((u : ℂ) + h a.e * I))
        (𝓝[S (h b.e)] (((u + n : ℝ) : ℂ) + h b.e * I)) :=
      tendsto_nhdsWithin_iff.2
        ⟨by
          rw [show (((u + n : ℝ) : ℂ) + h b.e * I) = (u : ℂ) + h a.e * I + n by
            rw [h1]
            push_cast
            ring]
          exact
            ((by fun_prop : Continuous fun z : ℂ => z + n).tendsto _).mono_left
              nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono hS⟩
    have h4 : u + n ∈ Ioo R'.lo R'.hi := by rw [← R'.J_eq, hn, R.J_eq]; exact hu
    exact (ev_hi ((R'.q.top _ h4).comp (h3.comp h2))).2

/-- **The width depends only on the unoriented arc.** -/
theorem Arc.Rel.wid (H : Sys Y F P h) (hQ : QuadMap) {a b : Arc P h} (E : a.Rel H.pos b) :
    a.wid = b.wid :=
  by
  have e1 : ∀ {a b : Arc P h}, a.Eqv b → a.wid = b.wid := fun {a b} E =>
    by
    obtain ⟨R⟩ := exists_rec H hQ a
    obtain ⟨R'⟩ := exists_rec H hQ b
    rw [R.wid, R'.wid]; exact le_antisymm (R.wid_le_eqv H E R') (R'.wid_le_eqv H E.symm R)
  have e2 : (b.rev H.pos).wid = b.wid :=
    by
    obtain ⟨R⟩ := exists_rec H hQ b
    obtain ⟨R'⟩ := exists_rec H hQ (b.rev H.pos)
    rw [R.wid, R'.wid]; exact le_antisymm (R'.wid_le_rev H R) (R.wid_le_rev H R')
  rcases E with E | E
  · exact e1 E
  · rw [e1 E, e2]

/-- `|J| / h ≤ W` -/
lemma Rec.ell_le {a : Arc P h} (R : Rec a) (hh : 0 < h a.e) : a.ell ≤ R.W :=
  by
  have h1 := R.q.width hh R.lt
  have h2 := R.lt
  rw [Arc.ell, R.J_eq, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    div_le_iff₀ hh];
  linarith

end

/-! ## Wide pairs are good -/

lemma exp_half_pi : Real.exp (π / 2) < 5 := by
  have h1 : Real.exp (π / 2) ^ 2 < 25 := by
    rw [← Real.exp_natCast_mul]
    have h2 : (2 : ℕ) * (π / 2) ≤ 3 + 3 / 20 := by have := Real.pi_lt_d2; push_cast; linarith
    have h3 : Real.exp (3 / 20) ≤ 1 / (1 - 3 / 20) := by
      have := Real.one_sub_le_exp_neg (3 / 20)
      rw [Real.exp_neg] at this
      rw [le_div_iff₀ (by norm_num)]
      have h4 := Real.exp_pos (3 / 20)
      calc Real.exp (3 / 20) * (1 - 3 / 20) ≤ Real.exp (3 / 20) * (Real.exp (3 / 20))⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ h4.ne'
    have h5 : Real.exp 3 < 20.1 := by
      have := Real.exp_one_lt_d9
      have h6 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h6]; have := Real.exp_pos 1
      calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
        _ < 20.1 := by norm_num
    calc _ ≤ Real.exp (3 + 3 / 20) := Real.exp_le_exp.2 h2
      _ = Real.exp 3 * Real.exp (3 / 20) := Real.exp_add _ _
      _ < 25 := by have := Real.exp_pos (3 / 20); have := Real.exp_pos 3; nlinarith
  nlinarith [Real.exp_pos (π / 2)]

/-- **Upper bound for the width**: the vertical lines cross a half annulus that separates `J` from
`ℝ`. With `v = exp (π |J| / (2h))`, `W ≤ π / log ((v + 1) / (v - 1))`. -/
theorem QU.width_le {h a b W : ℝ} {Φ Ψ : ℂ → ℂ} (q : QU h a b W Φ Ψ) (hh : 0 < h) (hab : a < b)
    (hv : Real.exp (π * (b - a) / h) ≤ 2) : W < 2 := by
  have hp := Real.pi_pos
  -- `J` is `(-p V, -p / V)` in the coordinate `ζ = exp (π z / h)`
  set p := Real.exp (π * ((a + b) / 2) / h) with hpd
  set V := Real.exp (π * ((b - a) / 2) / h) with hV
  have hp0 : 0 < p := Real.exp_pos _
  have hV1 : 1 < V := Real.one_lt_exp_iff.2 (by have : 0 < b - a := by linarith
                                                positivity)
  have hV2 : V < 3 / 2 := by
    have : V ^ 2 ≤ 2 := by rw [hV, ← Real.exp_natCast_mul]; convert hv using 2; push_cast; ring
    nlinarith
  -- the coordinate of the half annulus
  let g : ℂ → ℂ := fun ζ => (ζ + p) / (p - ζ)
  have hgim : ∀ ζ : ℂ, 0 < ζ.im → 0 < (g ζ).im := fun ζ hζ => by
    have h1 : (p : ℂ) - ζ ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
    have h2 : (g ζ).im = 2 * p * ζ.im / normSq (p - ζ) := by
      simp only [g, div_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im]; ring
    rw [h2]; have := normSq_pos.2 h1; positivity
  let f : ℂ → ℂ := fun z => log (g (exp (π * z / h)))
  have hex : ∀ z ∈ S h, 0 < (exp (π * z / h)).im := fun z hz => (MLC.CoverFacts.exp_im hh hz).1
  have hfd : DifferentiableOn ℂ f (S h) := fun z hz => by
    have h1 : (p : ℂ) - exp (π * z / h) ≠ 0 :=
      fun h => by have := congrArg Complex.im h; have := hex z hz; simp at *; linarith
    have h2 : g (exp (π * z / h)) ∈ slitPlane := Or.inr (hgim _ (hex z hz)).ne'
    have h3 : DifferentiableAt ℂ (fun z => g (exp (π * z / h))) z := by simp only [g]; fun_prop
        (disch := assumption)
    exact (h3.clog h2).differentiableWithinAt
  have hfi : InjOn f (S h) := fun z hz w hw e => by
    have h1 := hgim _ (hex z hz)
    have h2 := hgim _ (hex w hw)
    have h3 := congrArg exp e
    simp only [f] at h3
    rw [exp_log (by rintro h; rw [h] at h1; simp at h1),
      exp_log (by rintro h; rw [h] at h2; simp at h2)] at h3
    refine exp_inj hh hz hw ?_
    have k1 : (p : ℂ) - exp (π * z / h) ≠ 0 :=
      fun h => by have := congrArg Complex.im h; have := hex z hz; simp at *; linarith
    have k2 : (p : ℂ) - exp (π * w / h) ≠ 0 :=
      fun h => by have := congrArg Complex.im h; have := hex w hw; simp at *; linarith
    simp only [g] at h3
    rw [div_eq_div_iff k1 k2] at h3
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hp') ?_
    linear_combination h3
  have hfim : ∀ z ∈ S h, (f z).im ∈ Ioo 0 π := fun z hz => by
    have h1 := hgim _ (hex z hz)
    simp only [f, log_im]
    refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 h1.le) fun h => ?_, lt_of_le_of_ne (arg_le_pi _)
        fun h => ?_⟩
    · have := (arg_eq_zero_iff.1 h.symm).2; linarith
    · have := (arg_eq_pi_iff.1 h).2; linarith
  have hfre : ∀ z, (f z).re = Real.log ‖g (exp (π * z / h))‖ := fun z => log_re _
  -- the composition with the rectangle
  set r := (V - 1) / (V + 1) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hr5 : r < 1 / 5 := by rw [hr, div_lt_iff₀ (by linarith)]; linarith
  set M := -Real.log r with hM
  have hMpi : π / 2 < M := by
    rw [hM, ← Real.log_inv, Real.lt_log_iff_exp_lt (by positivity)]
    refine exp_half_pi.trans ?_
    rw [lt_inv_comm₀ (by norm_num) hr0]; linarith
  have hGd : DifferentiableOn ℂ (fun w => f (Φ w)) (Bx W) := hfd.comp q.d q.m
  have hGi : InjOn (fun w => f (Φ w)) (Bx W) := fun x hx y hy e => by rw [← q.l x hx, hfi (q.m hx)
      (q.m hy) e, q.l y hy]
  set E : Set ℂ := Bx W ∩ {w | (f (Φ w)).re ∈ Ioo (-M) 0} with hE
  have hEo : IsOpen E := (continuous_re.comp_continuousOn hGd.continuousOn).isOpen_inter_preimage
      (isOpen_Bx W) isOpen_Ioo
  have h1 := vert_len (isOpen_Bx W) hGd hEo.measurableSet inter_subset_left reCLM (fun z => by
      simpa using abs_re_le_norm z) (A := Ioo 0 W) measurableSet_Ioo (ℓ := ENNReal.ofReal M)
      fun s hs => by
    have : Ioo (-M) 0 ⊆ (fun y : ℝ => reCLM (f (Φ (s + y * I)))) '' {y : ℝ | (s + y * I : ℂ) ∈ E}
        := fun t ht => by
      -- near `ℝ`
      obtain ⟨u, hu⟩ := q.start s hs
      obtain ⟨v, hv, hu'⟩ := q.fin s hs
      have hcx : Continuous fun z : ℂ => exp (π * z / h) := by fun_prop
      have ht1 : Real.exp t < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 ht.2
      have ht2 : r < Real.exp t := by rw [← Real.log_lt_iff_lt_exp hr0]; linarith [ht.1]
      have gn : ∀ y ∈ Ioo (0 : ℝ) 1, g (exp (π * Φ (s + y * I) / h)) ≠ 0 ∧ (p : ℂ)
          - exp (π * Φ (s + y * I) / h) ≠ 0 := fun y hy => by
        have k := hex _ (q.m (bx_pt hs hy))
        exact ⟨fun h => by have := hgim _ k; rw [h] at this; simp at this,
            fun h => by have := congrArg Complex.im h; simp at this; linarith⟩
      have low : ∀ᶠ y : ℝ in 𝓝[>] 0, t < (f (Φ (s + y * I))).re := by
        have l1 := (hcx.tendsto _).comp hu
        rw [exp_low u] at l1
        set x := Real.exp (π * u / h)
        have hx : 0 < x := Real.exp_pos _
        have l2 : Tendsto (fun y : ℝ => ‖exp (π * Φ (s + y * I) / h) + p‖ - Real.exp t * ‖(p : ℂ)
            - exp (π * Φ (s + y * I) / h)‖) (𝓝[>] 0) (𝓝 (‖(x : ℂ) + p‖ - Real.exp t * ‖(p : ℂ)
            - x‖)) :=
          (l1.add_const _).norm.sub ((l1.const_sub _).norm.const_mul _)
        have l3 : 0 < ‖(x : ℂ) + p‖ - Real.exp t * ‖(p : ℂ) - x‖ := by
          rw [← ofReal_add, ← ofReal_sub, norm_real, norm_real, Real.norm_of_nonneg (by
              positivity), Real.norm_eq_abs]
          have : |p - x| ≤ x + p := abs_le.2 ⟨by linarith, by linarith⟩
          have k : 0 < x + p := by positivity
          nlinarith [abs_nonneg (p - x), Real.exp_pos t]
        filter_upwards [l2.eventually_const_lt l3, Ioo_mem_nhdsGT one_pos] with y k1 k2
        obtain ⟨k3, k4⟩ := gn y k2
        rw [hfre, Real.lt_log_iff_exp_lt (norm_pos_iff.2 k3)]
        simp only [g]; rw [norm_div, lt_div_iff₀ (norm_pos_iff.2 k4)]; linarith
      have high : ∀ᶠ y : ℝ in 𝓝[<] 1, (f (Φ (s + y * I))).re < t := by
        have l1 := (hcx.tendsto _).comp hu'
        rw [exp_up hh v] at l1
        set x := Real.exp (π * v / h) with hxd
        have hx : 0 < x := Real.exp_pos _
        have l2 : Tendsto (fun y : ℝ => ‖exp (π * Φ (s + y * I) / h) + p‖ - Real.exp t * ‖(p : ℂ)
            - exp (π * Φ (s + y * I) / h)‖) (𝓝[<] 1)
            (𝓝 (‖((-x : ℝ) : ℂ) + p‖ - Real.exp t * ‖(p : ℂ) - ((-x : ℝ) : ℂ)‖)) :=
                (l1.add_const _).norm.sub ((l1.const_sub _).norm.const_mul _)
        have l3 : ‖((-x : ℝ) : ℂ) + p‖ - Real.exp t * ‖(p : ℂ) - ((-x : ℝ) : ℂ)‖ < 0 := by
          rw [← ofReal_add, ← ofReal_sub, norm_real, norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_pos (show 0 < p - -x by linarith)]
          -- `p / V < x < p V`
          have m1 : x < p * V := by
            rw [hpd, hV, hxd, ← Real.exp_add]; refine Real.exp_lt_exp.2 ?_
            rw [← add_div]; have := hv.2; gcongr; nlinarith
          have m2 : p < x * V := by
            rw [hpd, hV, hxd, ← Real.exp_add]; refine Real.exp_lt_exp.2 ?_
            rw [← add_div]; have := hv.1; gcongr; nlinarith
          have m3 : |-x + p| < r * (p + x) := by
            rw [hr, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
            rcases abs_cases (-x + p) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith
          nlinarith
        filter_upwards [l2.eventually_lt_const l3, Ioo_mem_nhdsLT one_pos] with y k1 k2
        obtain ⟨k3, k4⟩ := gn y k2
        rw [hfre, Real.log_lt_iff_lt_exp (norm_pos_iff.2 k3)]
        simp only [g]; rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 k4)]; linarith
      obtain ⟨y₁, k1, k2⟩ := (low.and (show ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioo (0 : ℝ) 1 from
          Ioo_mem_nhdsGT one_pos)).exists
      obtain ⟨y₂, k3, k4⟩ := (high.and (show ∀ᶠ y : ℝ in 𝓝[<] 1, y ∈ Ioo (0 : ℝ) 1 from
          Ioo_mem_nhdsLT one_pos)).exists
      have hc : ContinuousOn (fun y : ℝ => (f (Φ (s + y * I))).re) (Ioo 0 1) :=
          continuous_re.comp_continuousOn (hGd.continuousOn.comp (by fun_prop) fun y hy => bx_pt
          hs hy)
      obtain ⟨y, hy, h3⟩ := isPreconnected_Ioo.intermediate_value k4 k2 hc ⟨k3.le, k1.le⟩
      exact ⟨y, ⟨bx_pt hs hy, by rw [mem_ofPred_eq, show (f (Φ (s + y * I))).re = t from h3]; exact
        ht⟩, h3⟩
    simpa using measure_mono (μ := volume) this
  have h2 := LA (isOpen_Bx W) hGd hGi hEo.measurableSet inter_subset_left
  have h3 : volume E ≤ ENNReal.ofReal W := (measure_mono inter_subset_left).trans
      (by rw [Bx, vol_Bx']; simp)
  have h4 : volume ((fun w => f (Φ w)) '' E) ≤ ENNReal.ofReal (M * π) := by
    have : (fun w => f (Φ w)) '' E ⊆ Ioo (-M) 0 ×ℂ Ioo 0 π := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨hz.2, hfim _ (q.m hz.1)⟩
    refine (measure_mono this).trans ?_
    rw [vol_Bx', ← ENNReal.ofReal_mul (by linarith)]; simp
  have hM0 : 0 < M := by linarith
  have hW := q.pos
  rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hM0.le] at h1
  have h5 : ENNReal.ofReal ((M * W) ^ 2) ≤ ENNReal.ofReal (W * (M * π)) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul hW.le]
    exact (pow_le_pow_left h1 2).trans (h2.trans (mul_le_mul' h3 h4))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  have h6 : M * W ≤ π := by
    have : (M * W) * (M * W) ≤ (M * W) * π := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  nlinarith

/-- **A pair of intervals of width at least 2 is good.** -/
theorem Rec.good {ι : Type*} {P : ι → ℂ → ℂ} {h : ι → ℝ} {a : Arc P h} (R : Rec a)
    (hh : 0 < h a.e) (hW : 2 ≤ R.W) : a.Good :=
  by
  by_contra h1
  rw [Arc.Good, not_lt] at h1
  have h2 := R.lt
  refine absurd (R.q.width_le hh R.lt ?_) (not_lt.2 hW)
  rw [Arc.ell, R.J_eq, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at h1
  convert h1 using 2; ring

end MLC.CanonProof
