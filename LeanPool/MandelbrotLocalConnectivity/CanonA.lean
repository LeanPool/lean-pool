/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverB

/-!
# Canonical weighted arc diagrams, part A: lifts between annular covers

Formalization of `notes-canonical-diagram.md`, Section 0. The ends of a planar domain `Y` are
given by annular covers `P e : S (h e) → Y`; a pair `(I, J)` of ideal intervals is a
nontrivial lift `T : S (h e) → S (h f)`. No fundamental group is used: (0.2), that `J` is bounded,
comes from the disjointness of half-planes and the existence of a third end (`Sys.cf`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.CanonProof
open MLC.CoverFacts MLC.Funnel

/-! ## 1. Annular covers and their lifts -/

/--
`P`, on the strip `0 < Im z < h`, is the annular cover of `Y` at an end; the end is given by the
filter `F` of its neighborhoods.
-/
structure AF (Y : Set ℂ) (F : Filter ℂ) (P : ℂ → ℂ) (h : ℝ) : Prop where
  h_pos : 0 < h
  diff : DifferentiableOn ℂ P (S h)
  maps : MapsTo P (S h) Y
  deriv_ne : ∀ z ∈ S h, deriv P z ≠ 0
  period : ∀ z ∈ S h, P (z + 1) = P z
  surj : ∀ y ∈ Y, ∃ z ∈ S h, P z = y
  lift :
    ∀ C : Set ℂ,
      IsOpen C →
        Convex ℝ C →
          ∀ g : ℂ → ℂ,
            DifferentiableOn ℂ g C →
              MapsTo g C Y →
                ∀ y₀ ∈ C,
                  ∀ a ∈ S h,
                    P a = g y₀ →
                      ∃ G : ℂ → ℂ,
                        DifferentiableOn ℂ G C ∧
                          MapsTo G C (S h) ∧ (∀ y ∈ C, P (G y) = g y) ∧ G y₀ = a
  low : ∀ O ∈ F, ∃ ε > 0, ∀ z ∈ S h, z.im < ε → P z ∈ O
  inj : ∃ ε > 0, ∀ z ∈ S h, ∀ w ∈ S h, z.im < ε → w.im < ε → P z = P w → ∃ n : ℤ, w = z + n

/-- `T` is a conformal isomorphism of strips with inverse `T'`, over the covers `P`, `P'`. -/
structure Lift (P P' : ℂ → ℂ) (h h' : ℝ) (T T' : ℂ → ℂ) : Prop where
  d : DifferentiableOn ℂ T (S h)
  m : MapsTo T (S h) (S h')
  d' : DifferentiableOn ℂ T' (S h')
  m' : MapsTo T' (S h') (S h)
  l : ∀ z ∈ S h, T' (T z) = z
  r : ∀ w ∈ S h', T (T' w) = w
  c : ∀ z ∈ S h, P' (T z) = P z

lemma add_mem {h : ℝ} {z : ℂ} (hz : z ∈ S h) (n : ℤ) : z + n ∈ S h := by
  exact ⟨by simpa only [add_im, intCast_im, add_zero] using hz.1,
    by simpa only [add_im, intCast_im, add_zero] using hz.2⟩

namespace Lift
variable {P P' P'' : ℂ → ℂ} {h h' h'' : ℝ} {T T' U U' : ℂ → ℂ}

lemma symm (L : Lift P P' h h' T T') : Lift P' P h' h T' T :=
  ⟨L.d', L.m', L.d, L.m, L.r, L.l, fun w hw => by rw [← L.c _ (L.m' hw), L.r w hw]⟩

lemma trans (L : Lift P P' h h' T T') (M : Lift P' P'' h' h'' U U') :
    Lift P P'' h h'' (fun z => U (T z)) (fun w => T' (U' w)) :=
  ⟨M.d.comp L.d L.m, M.m.comp L.m, L.d'.comp M.d' M.m', L.m'.comp M.m', fun z hz => by
    rw [M.l _ (L.m hz), L.l z hz], fun w hw => by rw [L.r _ (M.m' hw), M.r w hw],
    fun z hz => by rw [M.c _ (L.m hz), L.c z hz]⟩

end Lift

namespace AF
variable {Y : Set ℂ} {F F' : Filter ℂ} {P P' : ℂ → ℂ} {h h' : ℝ}

lemma strict (A : AF Y F P h) {z : ℂ} (hz : z ∈ S h) : HasStrictDerivAt P (deriv P z) z :=
  (A.diff.analyticAt ((isOpen_S h).mem_nhds hz)).hasStrictDerivAt

lemma inj_near (A : AF Y F P h) {z : ℂ} (hz : z ∈ S h) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ InjOn P V :=
  by
  have h1 := (A.strict hz).hasStrictFDerivAt_equiv (A.deriv_ne z hz)
  exact
    ⟨_, (h1.toOpenPartialHomeomorph P).open_source, h1.mem_toOpenPartialHomeomorph_source,
      (h1.toOpenPartialHomeomorph P).injOn⟩

lemma uniq (A : AF Y F P h) {T : Type*} [TopologicalSpace T] {C : Set T}
    (hC : IsPreconnected C) {f g : T → ℂ} (hf : ContinuousOn f C) (hg : ContinuousOn g C)
    (hfm : MapsTo f C (S h)) (he : ∀ t ∈ C, P (f t) = P (g t)) {t₀ : T} (ht₀ : t₀ ∈ C)
    (h0 : f t₀ = g t₀) : ∀ t ∈ C, f t = g t :=
  MLC.ArmLoop.lift_eq hC hf hg (fun _ ht => A.inj_near (hfm ht)) he ht₀ h0

lemma per (A : AF Y F P h) {z : ℂ} (hz : z ∈ S h) (n : ℤ) : P (z + n) = P z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← ih, ← A.period _ (add_mem hz k)]; push_cast; ring_nf
  | pred k ih => rw [← ih, ← A.period _ (add_mem hz (-(k : ℤ) - 1))]; push_cast; ring_nf

/-- the comparison of two covers of the same domain -/
lemma exists_lift (A : AF Y F P h) (B : AF Y F' P' h') {z w : ℂ} (hz : z ∈ S h)
    (hw : w ∈ S h') (he : P z = P' w) : ∃ T T', Lift P P' h h' T T' ∧ T z = w :=
  by
  obtain ⟨T, t1, t2, t3, t4⟩ :=
    B.lift _ (isOpen_S h) (convex_S h) P A.diff A.maps z hz w hw he.symm
  obtain ⟨T', s1, s2, s3, s4⟩ :=
    A.lift _ (isOpen_S h') (convex_S h') P' B.diff B.maps w hw z hz he
  refine ⟨T, T', ⟨t1, t2, s1, s2, ?_, ?_, t3⟩, t4⟩
  · exact
      A.uniq (convex_S h).isPreconnected (s1.continuousOn.comp t1.continuousOn t2)
        continuousOn_id (s2.comp t2) (fun x hx => by rw [s3 _ (t2 hx), t3 x hx]) hz
        (by rw [t4, s4])
  · exact
      B.uniq (convex_S h').isPreconnected (t1.continuousOn.comp s1.continuousOn s2)
        continuousOn_id (t2.comp s2) (fun x hx => by rw [t3 _ (s2 hx), s3 x hx]) hw
        (by rw [s4, t4])

/-- A lift that agrees with a translation at one point is this translation. -/
lemma lift_add (A : AF Y F P h) {T T' : ℂ → ℂ} (L : Lift P P h h T T') {z : ℂ}
    (hz : z ∈ S h) {n : ℤ} (he : T z = z + n) : ∀ x ∈ S h, T x = x + n :=
  A.uniq (convex_S h).isPreconnected L.d.continuousOn (by fun_prop) L.m
    (fun x hx => by rw [L.c x hx, A.per hx]) hz he

end AF

/-! ## 2. All ends of a domain -/

/-- `Y` with the annular covers at all its ends. The third end excludes ring domains. -/
structure Sys {ι : Type*} (Y : Set ℂ) (F : ι → Filter ℂ) (P : ι → ℂ → ℂ) (h : ι → ℝ) : Prop where
  af : ∀ e, AF Y (F e) (P e) (h e)
  disj : ∀ e f, e ≠ f → Disjoint (F e) (F f)
  third : ∀ e f : ι, ∃ g, g ≠ e ∧ g ≠ f

/-- the ideal interval of the lift is not the lower line: lower halves are mapped to upper halves -/
def Nt (h h' : ℝ) (T : ℂ → ℂ) : Prop := ∀ z ∈ S (h / 2), T z ∉ S (h' / 2)

lemma half_sub {h : ℝ} (hh : 0 < h) : S (h / 2) ⊆ S h := S_mono (by linarith)

lemma Nt.symm {P P' : ℂ → ℂ} {h h' : ℝ} {T T' : ℂ → ℂ} (L : Lift P P' h h' T T')
    (hh' : 0 < h') (N : Nt h h' T) : Nt h' h T' := fun w hw hw' =>
  N _ hw' (by rw [L.r w (half_sub hh' hw)]; exact hw)

namespace Sys
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ} (H : Sys Y F P h)
include H

lemma pos (e : ι) : 0 < h e := (H.af e).h_pos

/--
(0.1), (0.4): a lift that maps a point of the lower half into the lower half is a translation.
-/
theorem triv {e f : ι} {T T' : ℂ → ℂ} (L : Lift (P e) (P f) (h e) (h f) T T') {z : ℂ}
    (hz : z ∈ S (h e / 2)) (hT : T z ∈ S (h f / 2)) :
    e = f ∧ ∃ n : ℤ, ∀ x ∈ S (h e), T x = x + n :=
  by
  have low := fun ε (hε : (0 : ℝ) < ε) =>
    low_points (H.pos e) (H.pos f) L.d L.m L.d' L.m' L.l L.r hz hT hε
  have hef : e = f := by
    by_contra hne
    obtain ⟨O, hO, O', hO', hd⟩ := Filter.disjoint_iff.1 (H.disj e f hne)
    obtain ⟨ε, hε, h1⟩ := (H.af e).low O hO
    obtain ⟨ε', hε', h2⟩ := (H.af f).low O' hO'
    obtain ⟨z', h3, h4, h5⟩ := low (min ε ε') (lt_min hε hε')
    refine disjoint_left.1 hd (h1 z' h3 (h4.trans_le (min_le_left _ _))) ?_
    rw [← L.c z' h3]; exact h2 _ (L.m h3) (h5.trans_le (min_le_right _ _))
  subst hef
  obtain ⟨ε, hε, h1⟩ := (H.af e).inj
  obtain ⟨z', h2, h3, h4⟩ := low ε hε
  obtain ⟨n, hn⟩ := h1 z' h2 (T z') (L.m h2) h3 h4 (L.c z' h2).symm
  exact ⟨rfl, n, (H.af e).lift_add L h2 hn⟩

lemma dich {e f : ι} {T T' : ℂ → ℂ} (L : Lift (P e) (P f) (h e) (h f) T T') :
    Nt (h e) (h f) T ∨ (e = f ∧ ∃ n : ℤ, ∀ x ∈ S (h e), T x = x + n) :=
  by
  by_cases h1 : Nt (h e) (h f) T
  · exact .inl h1
  · unfold Nt at h1; push Not at h1
    obtain ⟨z, h2, h3⟩ := h1
    exact .inr (H.triv L h2 h3)

end Sys

/-! ## 3. The Moebius form -/

/-- angle and logarithmic radius of `exp (π z / h)` -/
noncomputable def th (h : ℝ) (z : ℂ) : ℝ := π * z.im / h
/-- The real coordinate of the strip normalized by its height and scaled by π. -/
noncomputable def tt (h : ℝ) (z : ℂ) : ℝ := π * z.re / h

lemma expo (h : ℝ) (z : ℂ) :
    exp (π * z / h) =
      ((Real.exp (tt h z) * Real.cos (th h z) : ℝ) : ℂ) +
        ((Real.exp (tt h z) * Real.sin (th h z) : ℝ) : ℂ) * I :=
  by
  have e : (π * z / h : ℂ) = (tt h z : ℝ) + (th h z : ℝ) * I := by
    rw [tt, th]; apply Complex.ext <;> simp [div_ofReal_re, div_ofReal_im]
  rw [e, Complex.exp_add, exp_mul_I]; push_cast; ring

lemma th_mem {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : th h z ∈ Ioo 0 π :=
  ⟨div_pos (mul_pos Real.pi_pos hz.1) hh, by
    rw [th, div_lt_iff₀ hh]
    exact mul_lt_mul_of_pos_left hz.2 Real.pi_pos⟩

lemma th_half {h : ℝ} (hh : 0 < h) {z : ℂ} : z ∈ S (h / 2) ↔ 0 < th h z ∧ th h z < π / 2 :=
  by
  have hp := Real.pi_pos
  rw [th]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by positivity, by rw [div_lt_iff₀ hh]; nlinarith⟩
  · rintro ⟨h1, h2⟩
    rw [div_lt_iff₀ hh] at h2
    rw [lt_div_iff₀ hh, zero_mul] at h1
    exact
      ⟨pos_of_mul_pos_right h1 hp.le |> fun h => by simpa using h,
        show z.im < h / 2 by nlinarith⟩

/-- the point with given coordinates -/
noncomputable def pt (h t θ : ℝ) : ℂ := ((h * t / π : ℝ) : ℂ) + ((h * θ / π : ℝ) : ℂ) * I

lemma tt_pt {h : ℝ} (hh : 0 < h) (t θ : ℝ) : tt h (pt h t θ) = t := by
  have := Real.pi_pos; simp [tt, pt, -ofReal_div, -ofReal_mul]; field_simp
lemma th_pt {h : ℝ} (hh : 0 < h) (t θ : ℝ) : th h (pt h t θ) = θ := by
  have := Real.pi_pos; simp [th, pt, -ofReal_div, -ofReal_mul]; field_simp
lemma pt_mem {h : ℝ} (hh : 0 < h) (t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : pt h t θ ∈ S h := by
  have hp := Real.pi_pos
  have e : (pt h t θ).im = h * θ / π := by simp [pt, -ofReal_div, -ofReal_mul]
  refine ⟨?_, ?_⟩ <;> rw [e]
  · have := hθ.1; positivity
  · rw [div_lt_iff₀ hp]; exact mul_lt_mul_of_pos_left hθ.2 hh

/-- `T` is, in the coordinate `exp (π z / h)`, the real Moebius map `(a, b; c, d)`. -/
structure Mob (h h' : ℝ) (T : ℂ → ℂ) (a b c d : ℝ) : Prop where
  det : a * d - b * c = 1
  eq : ∀ z ∈ S h, exp (π * T z / h') * (c * exp (π * z / h) + d) = a * exp (π * z / h) + b

lemma exists_mob {P P' : ℂ → ℂ} {h h' : ℝ} {T T' : ℂ → ℂ} (hh : 0 < h) (hh' : 0 < h')
    (L : Lift P P' h h' T T') : ∃ a b c d, Mob h h' T a b c d := by
  have hm1 : MapsTo (cs h) (S h) (ball 0 1) := fun z hz => cs_mem hh hz
  have hm1' : MapsTo (cs h') (S h') (ball 0 1) := fun z hz => cs_mem hh' hz
  have hm2 : MapsTo (ds h) (ball 0 1) (S h) := fun z hz => ds_mem hh hz
  have hm2' : MapsTo (ds h') (ball 0 1) (S h') := fun z hz => ds_mem hh' hz
  have hA : MLC.Ident.Aut (fun u => cs h' (T (ds h u))) (fun u => cs h (T' (ds h' u))) :=
    ⟨(cs_diff hh').comp (L.d.comp (ds_diff h) hm2) (L.m.comp hm2), fun u hu => hm1' (L.m (hm2
        hu)), (cs_diff hh).comp (L.d'.comp (ds_diff h') hm2') (L.m'.comp hm2'),
      fun u hu => hm1 (L.m' (hm2' hu)), fun u hu => by rw [ds_cs hh' (L.m (hm2 hu)),
          L.l _ (hm2 hu), cs_ds hh hu],
      fun u hu => by rw [ds_cs hh (L.m' (hm2' hu)), L.r _ (hm2' hu), cs_ds hh' hu]⟩
  obtain ⟨ω, hω, hF⟩ := hA.formula
  set A := cs h' (T (ds h 0)) with ha
  have ha1 : ‖A‖ < 1 := mem_ball_zero_iff.1 (hm1' (L.m (hm2 (mem_ball_self one_pos))))
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq ω two_pos
  have hμ1 : ‖μ‖ = 1 := by
    have h1 : ‖μ‖ ^ 2 = 1 := by rw [← norm_pow, hμ, hω]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hμn : μ.re ^ 2 + μ.im ^ 2 = 1 := by
    have := Complex.sq_norm μ; rw [hμ1, normSq_apply] at this; linarith
  have hAn : A.re ^ 2 + A.im ^ 2 < 1 := by
    have h1 := Complex.sq_norm A; rw [normSq_apply] at h1; nlinarith [norm_nonneg A]
  -- the coefficients
  set p := μ.re; set q := μ.im
  set r := (conj A * μ).re with hr
  set s := (conj A * μ).im with hs
  have hrs : r ^ 2 + s ^ 2 = A.re ^ 2 + A.im ^ 2 := by
    have : r ^ 2 + s ^ 2 = (A.re ^ 2 + A.im ^ 2) * (μ.re ^ 2 + μ.im ^ 2) := by simp [hr, hs]; ring
    rw [this, hμn, mul_one]
  have hdet : 0 < (p - s) * (p + s) - (q + r) * (-q + r) := by nlinarith
  set δ := (p - s) * (p + s) - (q + r) * (-q + r) with hδ
  have hk : √δ * √δ = δ := Real.mul_self_sqrt hdet.le
  have hk0 : √δ ≠ 0 := (Real.sqrt_pos.2 hdet).ne'
  refine ⟨(p - s) / √δ, (q + r) / √δ, (-q + r) / √δ, (p + s) / √δ, ?_, fun z hz => ?_⟩
  · field_simp; rw [pow_two, hk]
  have h1 := hF _ (hm1 hz)
  simp only [ds_cs hh hz] at h1
  have e1 := wd_cs hh hz
  have e2 := wd_cs hh' (L.m hz)
  have hu := sub_I_ne (mem_ball_zero_iff.1 (hm1 hz))
  have hv := sub_I_ne (mem_ball_zero_iff.1 (hm1' (L.m hz)))
  rw [← e1, ← e2]
  generalize cs h z = u at *
  generalize cs h' (T z) = v at *
  have hμμ : μ * conj μ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hμ1]; simp
  have c1 : ((p - s : ℝ) : ℂ) * 2 = μ + conj μ + I * (conj A * μ) - I * (A * conj μ) := by
    apply Complex.ext <;> simp [p, hs]
    ring
  have c2 : ((q + r : ℝ) : ℂ) * 2 = I * conj μ - I * μ + conj A * μ + A * conj μ := by
    apply Complex.ext <;> simp [q, hr] <;> ring
  have c3 : ((-q + r : ℝ) : ℂ) * 2 = I * μ - I * conj μ + conj A * μ + A * conj μ := by
    apply Complex.ext <;> simp [q, hr] <;> ring
  have c4 : ((p + s : ℝ) : ℂ) * 2 = μ + conj μ - I * (conj A * μ) + I * (A * conj μ) := by
    apply Complex.ext <;> simp [p, hs]
    ring
  rw [← hμ] at h1
  -- `v (1 + conj A μ² u) = μ² u + A`, multiplied by `conj μ`
  have h2 : v * (conj μ + conj A * μ * u) = μ * u + A * conj μ := by
    linear_combination (conj μ) * h1 - (v * conj A * μ * u - μ * u) * hμμ
  have hk0' : ((√δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk0
  have key : wd v * (((-q + r : ℝ) : ℂ) * wd u + ((p + s : ℝ) : ℂ)) = ((p - s : ℝ) : ℂ)
      * wd u + ((q + r : ℝ) : ℂ) := by
    have two : (2 : ℂ) ≠ 0 := two_ne_zero
    refine mul_right_cancel₀ two ?_
    have : wd v * ((((-q + r : ℝ) : ℂ) * 2) * wd u + ((p + s : ℝ) : ℂ) * 2) = (((p - s : ℝ) : ℂ)
        * 2) * wd u + ((q + r : ℝ) : ℂ) * 2 := by
      rw [c1, c2, c3, c4]
      have P1 : wd v * (v - I) = 1 - I * v := by rw [wd, div_mul_cancel₀ _ hv]
      have P2 : wd u * (u - I) = 1 - I * u := by rw [wd, div_mul_cancel₀ _ hu]
      refine mul_right_cancel₀ (mul_ne_zero hv hu) ?_
      generalize conj μ = m at *
      generalize conj A = B at *
      linear_combination ((I * μ - I * m + B * μ + A * m) * (wd u * (u - I)) + (μ + m - I * (B *
          μ) + I * (A * m)) * (u - I)) * P1
        + ((1 - I * v) * (I * μ - I * m + B * μ + A * m) - (v - I) * (μ + m + I * (B * μ)
            - I * (A * m))) * P2 - 4 * h2
        + (2 * (v * (m + B * μ * u)) - 2 * (μ * u + A * m) + (1 - I * v) * (B * μ - A * m + u * (m
            - μ)) - (v - I) * (μ - m + u * (A * m - B * μ))) * I_sq
    linear_combination this
  push_cast at key ⊢
  field_simp
  linear_combination key


/-! ## 4. The coefficients of a nontrivial lift -/

lemma Mob.rel {h h' : ℝ} {T : ℂ → ℂ} {a b c d : ℝ} (M : Mob h h' T a b c d) {z : ℂ} (hz : z ∈ S h) :
    Real.cos (th h' (T z)) * Real.sin (th h z) =
      Real.sin (th h' (T z)) * (a * c * Real.exp (tt h z) + (a * d + b * c) * Real.cos (th h z)
          + b * d * Real.exp (-tt h z)) := by
  have h1 := M.eq z hz
  rw [expo, expo] at h1
  have hdet := M.det
  rw [Real.exp_neg]
  have e1 := Real.exp_pos (tt h z)
  have e2 := Real.exp_pos (tt h' (T z))
  have hsc := Real.sin_sq_add_cos_sq (th h z)
  generalize Real.exp (tt h z) = E at *
  generalize Real.exp (tt h' (T z)) = E' at *
  generalize Real.sin (th h z) = s at *
  generalize Real.cos (th h z) = k at *
  generalize Real.sin (th h' (T z)) = s' at *
  generalize Real.cos (th h' (T z)) = k' at *
  have r1 := congrArg Complex.re h1
  have r2 := congrArg Complex.im h1
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero] at r1 r2
  -- `E' k' N = ...`, `E' s' N = E s`
  have p1 : E' * k' * ((c * (E * k) + d) ^ 2 + (c * (E * s)) ^ 2) = (a * (E * k) + b)
      * (c * (E * k) + d) + a * (E * s) * (c * (E * s)) := by
    linear_combination (c * (E * k) + d) * r1 + (c * (E * s)) * r2
  have p2 : E' * s' * ((c * (E * k) + d) ^ 2 + (c * (E * s)) ^ 2) = E * s := by
    linear_combination (c * (E * k) + d) * r2 - (c * (E * s)) * r1 + (E * s) * hdet
  have p3 : k' * (E * s) = s' * (a * c * E ^ 2 + (a * d + b * c) * (E * k) + b * d) := by
    have : k' * (E' * s' * ((c * (E * k) + d) ^ 2 + (c * (E * s)) ^ 2)) = s' * (E' * k' * ((c * (E
        * k) + d) ^ 2 + (c * (E * s)) ^ 2)) := by ring
    rw [p1, p2] at this
    rw [this]; linear_combination (s' * a * c * E ^ 2) * hsc
  field_simp
  linear_combination p3

/-- the data of a nontrivial lift: `J = (lo, hi)` -/
structure Cf (h h' : ℝ) (T : ℂ → ℂ) (a b c d : ℝ) : Prop extends Mob h h' T a b c d where
  hh : 0 < h
  hh' : 0 < h'
  α_pos : a * c < 0
  β_lt : a * d + b * c < -1
  γ_pos : b * d < 0

lemma le_zero_of_forall {A B C : ℝ}
    (h : ∀ u > 0, ∀ k ∈ Ioo (0 : ℝ) 1, A * u + B * k + C * u⁻¹ ≤ 0)
    (hd : B ^ 2 = 1 + 4 * A * C) : A ≤ 0 ∧ C ≤ 0 ∧ B ≤ -1 :=
  by
  have h0 : ∀ u > 0, A * u + C * u⁻¹ ≤ 0 := fun u hu =>
    by
    have h1 :
      Tendsto (fun k => A * u + B * k + C * u⁻¹) (𝓝[>] 0) (𝓝 (A * u + B * 0 + C * u⁻¹)) :=
      (by fun_prop : Continuous fun k => A * u + B * k + C * u⁻¹).tendsto 0 |>.mono_left
        nhdsWithin_le_nhds
    have h2 :=
      le_of_tendsto h1
        (by filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with k hk using h u hu k hk)
    linarith
  have h1 : ∀ u > 0, A * u + B + C * u⁻¹ ≤ 0 := fun u hu =>
    by
    have h1 :
      Tendsto (fun k => A * u + B * k + C * u⁻¹) (𝓝[<] 1) (𝓝 (A * u + B * 1 + C * u⁻¹)) :=
      (by fun_prop : Continuous fun k => A * u + B * k + C * u⁻¹).tendsto 1 |>.mono_left
        nhdsWithin_le_nhds
    have h2 :=
      le_of_tendsto h1
        (by filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with k hk using h u hu k hk)
    linarith
  have h0' : ∀ u > 0, A * u ^ 2 + C ≤ 0 := fun u hu =>
    by
    have := mul_nonpos_of_nonneg_of_nonpos hu.le (h0 u hu)
    have e : u * (A * u + C * u⁻¹) = A * u ^ 2 + C := by field_simp
    linarith
  have h1' : ∀ u > 0, A * u ^ 2 + B * u + C ≤ 0 := fun u hu =>
    by
    have := mul_nonpos_of_nonneg_of_nonpos hu.le (h1 u hu)
    have e : u * (A * u + B + C * u⁻¹) = A * u ^ 2 + B * u + C := by field_simp
    linarith
  have hA : A ≤ 0 := by
    by_contra! hA
    have h2 := h0' (1 + |C| / A) (by positivity)
    have h3 := neg_abs_le C
    have h4 : A * (1 + |C| / A) ^ 2 = A + 2 * |C| + |C| ^ 2 / A := by field_simp; ring
    have h5 : 0 ≤ |C| ^ 2 / A := by positivity
    linarith [abs_nonneg C]
  have hC : C ≤ 0 := by
    by_contra! hC
    have h2 : ContinuousAt (fun u => A * u ^ 2 + C) 0 := by fun_prop
    have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h4 :=
      le_of_tendsto h3 (by filter_upwards [self_mem_nhdsWithin] with u hu using h0' u hu)
    simp at h4; linarith
  have hB : B ≤ 0 := by
    by_contra! hB
    rcases hA.lt_or_eq with hA | rfl
    · have h2 := h1' (B / (-2 * A)) (div_pos hB (by linarith))
      have h3 :
        A * (B / (-2 * A)) ^ 2 + B * (B / (-2 * A)) + C = -(B ^ 2 - 4 * A * C) / (4 * A) :=
        by have := hA.ne; field_simp; ring
      rw [h3, hd] at h2
      have : 0 < -(1 + 4 * A * C - 4 * A * C) / (4 * A) :=
        div_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · have h2 := h1' ((1 - C) / B) (by apply div_pos <;> linarith)
      have h3 : B * ((1 - C) / B) = 1 - C := by field_simp
      linarith
  exact ⟨hA, hC, by nlinarith [mul_nonneg_of_nonpos_of_nonpos hA hC]⟩

/-- the points of the strip with given `u = exp t`, `k = cos θ` -/
lemma exists_pt {h : ℝ} (hh : 0 < h) {u k : ℝ} (hu : 0 < u) (hk : k ∈ Ioo (-1 : ℝ) 1) :
    ∃ z ∈ S h,
      Real.exp (tt h z) = u ∧
        Real.cos (th h z) = k ∧ z = pt h (Real.log u) (Real.arccos k) :=
  by
  have h1 : Real.arccos k ∈ Ioo 0 π :=
    ⟨Real.arccos_pos.2 hk.2,
      by
      refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
      have := Real.arccos_eq_pi.1 h; linarith [hk.1]⟩
  exact
    ⟨_, pt_mem hh (Real.log u) h1, by rw [tt_pt hh, Real.exp_log hu], by
      rw [th_pt hh, Real.cos_arccos hk.1.le hk.2.le], rfl⟩

lemma sin_th_pos {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : 0 < Real.sin (th h z) :=
  Real.sin_pos_of_mem_Ioo (th_mem hh hz)

lemma half_iff_cos {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) :
    z ∈ S (h / 2) ↔ 0 < Real.cos (th h z) :=
  by
  have h1 := th_mem hh hz
  rw [th_half hh]
  constructor
  · rintro ⟨h2, h3⟩; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h3⟩
  · intro h2
    refine ⟨h1.1, ?_⟩
    by_contra! h3
    exact
      absurd h2 (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le h3 (by linarith [h1.2])))

lemma Mob.neg {h h' : ℝ} {T : ℂ → ℂ} {a b c d : ℝ} (M : Mob h h' T a b c d) (hh : 0 < h)
    (hh' : 0 < h') (hm : MapsTo T (S h) (S h')) (N : Nt h h' T) :
    a * c ≤ 0 ∧ b * d ≤ 0 ∧ a * d + b * c ≤ -1 :=
  by
  refine
    le_zero_of_forall (fun u hu k hk => ?_)
      (by linear_combination (a * d - b * c + 1) * M.det)
  obtain ⟨z, hz, h1, h2, -⟩ := exists_pt hh hu ⟨by linarith [hk.1], hk.2⟩
  have h3 := M.rel hz
  rw [Real.exp_neg, h1, h2] at h3
  have h4 := sin_th_pos hh hz
  have h5 := sin_th_pos hh' (hm hz)
  have h6 : Real.cos (th h' (T z)) ≤ 0 :=
    by
    by_contra! h6
    exact
      N z ((half_iff_cos hh hz).2 (by rw [h2]; exact hk.1))
        ((half_iff_cos hh' (hm hz)).2 h6)
  have h7 := mul_nonpos_of_nonpos_of_nonneg h6 h4.le
  rw [h3] at h7
  exact nonpos_of_mul_nonpos_right h7 h5

lemma shift_mem {h : ℝ} {z : ℂ} (hz : z ∈ S h) : z + 1 ∈ S h := by simpa using add_mem hz 1

lemma tt_add (h : ℝ) (z : ℂ) (n : ℤ) : tt h (z + n) = tt h z + n * (π / h) := by simp [tt]; ring
lemma th_add (h : ℝ) (z : ℂ) (n : ℤ) : th h (z + n) = th h z := by simp [th]

lemma lift_shift {P : ℂ → ℂ} {Y : Set ℂ} {F : Filter ℂ} {h : ℝ} (A : AF Y F P h) (n : ℤ) :
    Lift P P h h (fun z => z + n) (fun z => z - n) :=
  by
  have e : ∀ z : ℂ, z - n = z + (-n : ℤ) := fun z => by push_cast; ring
  exact
    ⟨by fun_prop, fun z hz => add_mem hz n, by fun_prop, fun z hz => by
      rw [e]
      exact add_mem hz _, fun z _ => by ring, fun z _ => by ring, fun z hz => A.per hz n⟩

namespace Sys
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ} (H : Sys Y F P h)
include H

/-- (0.2): the ideal interval `J` of a nontrivial lift is bounded. No topology: if it is not, it
is the whole upper line, and then the third end has no place. -/
theorem cf {e f : ι} {T T' : ℂ → ℂ} (L : Lift (P e) (P f) (h e) (h f) T T') (N : Nt (h e) (h f) T)
    : ∃ a b c d, Cf (h e) (h f) T a b c d := by
  have he := H.pos e
  have hf := H.pos f
  obtain ⟨a, b, c, d, M⟩ := exists_mob he hf L
  obtain ⟨h1, h2, h3⟩ := M.neg he hf L.m N
  have hsq : (a * d + b * c) ^ 2 = 1 + 4 * (a * c) * (b * d) := by linear_combination (a * d - b *
      c + 1) * M.det
  by_cases h0 : (a * c) * (b * d) = 0
  swap
  · have h4 : a * c ≠ 0 := left_ne_zero_of_mul h0
    have h5 : b * d ≠ 0 := right_ne_zero_of_mul h0
    have h6 := h1.lt_of_ne h4
    have h7 := h2.lt_of_ne h5
    exact ⟨a, b, c, d, M, he, hf, h6, by nlinarith [mul_pos_of_neg_of_neg h6 h7], h7⟩
  exfalso
  have hB : a * d + b * c = -1 := by
    have : (a * d + b * c + 1) * (a * d + b * c - 1) = 0 := by linear_combination hsq + 4 * h0
    rcases mul_eq_zero.1 this with h | h <;> linarith
  -- a common point of `J` and `J - 1`
  have hk : 0 < π / h e := div_pos Real.pi_pos he
  obtain ⟨z, hz, hz1, hz2⟩ : ∃ z ∈ S (h e), T z ∈ S (h f / 2) ∧ T (z + 1) ∈ S (h f / 2) := by
    have key : ∀ z ∈ S (h e), a * c * Real.exp (tt (h e) z) + b * d * Real.exp (-tt (h e) z)
        > Real.cos (th (h e) z) → T z ∈ S (h f / 2) := fun z hz h4 => by
      rw [half_iff_cos hf (L.m hz)]
      have h5 := M.rel hz
      have h6 := sin_th_pos he hz
      have h7 := sin_th_pos hf (L.m hz)
      rw [hB] at h5
      have h8 : 0 < Real.sin (th (h f) (T z)) * (a * c * Real.exp (tt (h e) z) + -1 * Real.cos (th
          (h e) z) + b * d * Real.exp (-tt (h e) z)) := mul_pos h7 (by linarith)
      rw [← h5] at h8
      exact pos_of_mul_pos_left h8 h6.le
    have ek : ∀ z : ℂ, tt (h e) (z + 1) = tt (h e) z + π / h e :=
        fun z => by simpa using tt_add (h e) z 1
    have eθ : ∀ z : ℂ, th (h e) (z + 1) = th (h e) z := fun z => by simpa using th_add (h e) z 1
    rcases mul_eq_zero.1 h0 with h0 | h0
    · obtain ⟨z, hz, h4, h5, -⟩ := exists_pt he (u := 1 + 2 * |b * d|) (k := -(3 / 4))
        (by positivity) ⟨by norm_num, by norm_num⟩
      have h6 : |b * d| * Real.exp (-tt (h e) z) ≤ 1 / 2 := by
        rw [Real.exp_neg, h4, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith [abs_nonneg
            (b * d)]
      have h7 := neg_abs_le (b * d)
      refine ⟨z, hz, key z hz ?_, key _ (shift_mem hz) ?_⟩
      · rw [h0, h5]; nlinarith [Real.exp_pos (-tt (h e) z)]
      · rw [h0, eθ, h5, ek]
        have h8 : Real.exp (-(tt (h e) z + π / h e)) ≤ Real.exp (-tt (h e) z) := Real.exp_le_exp.2
            (by linarith)
        nlinarith [Real.exp_pos (-(tt (h e) z + π / h e)), abs_nonneg (b * d)]
    · obtain ⟨z, hz, h4, h5, -⟩ := exists_pt he (u := (1 + 2 * |a * c|)⁻¹ * Real.exp (-(π / h e)))
        (k := -(3 / 4)) (by positivity) ⟨by norm_num, by norm_num⟩
      have h6 : |a * c| * Real.exp (tt (h e) z + π / h e) ≤ 1 / 2 := by
        rw [Real.exp_add, h4, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
            ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith [abs_nonneg (a * c)]
      have h7 := neg_abs_le (a * c)
      refine ⟨z, hz, key z hz ?_, key _ (shift_mem hz) ?_⟩
      · rw [h0, h5]
        have h8 : Real.exp (tt (h e) z) ≤ Real.exp (tt (h e) z + π / h e) := Real.exp_le_exp.2 (by
            linarith)
        nlinarith [Real.exp_pos (tt (h e) z), abs_nonneg (a * c)]
      · rw [h0, eθ, h5, ek]; nlinarith [Real.exp_pos (tt (h e) z + π / h e)]
  -- so `T (z + 1) = T z + n`
  have L2 := (L.symm.trans (by simpa using lift_shift (H.af e) 1)).trans L
  obtain ⟨-, n, hn⟩ := H.triv L2 hz1 (by simpa [L.l z hz] using hz2)
  have hn' : ∀ x ∈ S (h e), th (h f) (T (x + 1)) = th (h f) (T x) := fun x hx => by
    have := hn (T x) (L.m hx)
    simp only [L.l x hx] at this
    rw [this, th_add]
  have hQ : ∀ x ∈ S (h e), a * c * Real.exp (tt (h e) x) + b * d * Real.exp (-tt (h e) x) =
      a * c * (Real.exp (tt (h e) x) * Real.exp (π / h e)) + b * d * (Real.exp (-tt (h e) x)
          * Real.exp (-(π / h e))) := fun x hx => by
    have h4 := M.rel hx
    have h5 := M.rel (shift_mem hx)
    have e1 : tt (h e) (x + 1) = tt (h e) x + π / h e := by simpa using tt_add (h e) x 1
    have e2 : th (h e) (x + 1) = th (h e) x := by simpa using th_add (h e) x 1
    rw [hn' x hx, e2, e1, h4, neg_add, Real.exp_add, Real.exp_add] at h5
    have := mul_left_cancel₀ (sin_th_pos hf (L.m hx)).ne' h5
    linarith
  have hac : a * c = 0 ∧ b * d = 0 := by
    have h4 : 1 < Real.exp (π / h e) := Real.one_lt_exp_iff.2 hk
    have h5 : Real.exp (-(π / h e)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by
        linarith)
    have h6 := hQ z hz
    have p1 := Real.exp_pos (tt (h e) z)
    have p2 := Real.exp_pos (-tt (h e) z)
    rcases mul_eq_zero.1 h0 with h0 | h0
    · refine ⟨h0, ?_⟩
      rw [h0] at h6
      have : b * d * (Real.exp (-tt (h e) z) * (1 - Real.exp (-(π / h e)))) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (mul_pos p2 (by linarith)).ne'
    · refine ⟨?_, h0⟩
      rw [h0] at h6
      have : a * c * (Real.exp (tt (h e) z) * (1 - Real.exp (π / h e))) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (mul_neg_of_pos_of_neg p1 (by linarith)).ne
  -- the third end
  obtain ⟨g, hge, hgf⟩ := H.third e f
  have hg := H.pos g
  obtain ⟨w₀, hw₀, -⟩ := exists_pt hg (u := 1) (k := 0) one_pos ⟨by norm_num, by norm_num⟩
  obtain ⟨z₀, hz₀, hzw⟩ := (H.af e).surj _ ((H.af g).maps hw₀)
  obtain ⟨V, V', LV, -⟩ := (H.af g).exists_lift (H.af e) hw₀ hz₀ hzw.symm
  have N1 := (H.dich LV).resolve_right fun h => hge h.1
  have N2 := (H.dich (LV.trans L)).resolve_right fun h => hgf h.1
  obtain ⟨a', b', c', d', M'⟩ := exists_mob hg he LV
  obtain ⟨k1, k2, k3⟩ := M'.neg hg he LV.m N1
  have hz : ∀ w ∈ S (h g / 2), Real.cos (th (h e) (V w)) = 0 := fun w hw => by
    have hw' := half_sub hg hw
    refine le_antisymm ?_ ?_
    · by_contra! hc; exact N1 w hw ((half_iff_cos he (LV.m hw')).2 hc)
    · by_contra! hc
      refine N2 w hw ((half_iff_cos hf (L.m (LV.m hw'))).2 ?_)
      have h4 := M.rel (LV.m hw')
      rw [hac.1, hac.2, hB] at h4
      have h5 := sin_th_pos he (LV.m hw')
      have h6 := sin_th_pos hf (L.m (LV.m hw'))
      have h7 : 0 < Real.cos (th (h f) (T (V w))) * Real.sin (th (h e) (V w)) :=
          by rw [h4]; nlinarith
      exact pos_of_mul_pos_left h7 h5.le
  have hz' : ∀ k ∈ Ioo (0 : ℝ) 1, a' * c' + (a' * d' + b' * c') * k + b' * d' = 0 := fun k hk => by
    obtain ⟨w, hw, h4, h5, -⟩ := exists_pt hg one_pos (k := k) ⟨by linarith [hk.1], hk.2⟩
    have h6 := M'.rel hw
    rw [hz w ((half_iff_cos hg hw).2 (by rw [h5]; exact hk.1)), Real.exp_neg, h4, h5, zero_mul]
        at h6
    have := (mul_eq_zero.1 h6.symm).resolve_left (sin_th_pos he (LV.m hw)).ne'
    linarith
  have h4 := hz' (1 / 2) ⟨by norm_num, by norm_num⟩
  have h5 := hz' (1 / 4) ⟨by norm_num, by norm_num⟩
  linarith

end Sys

/-! ## 5. Ideal intervals -/

/--
The ideal interval `J` of the lift `T`, as a set of real parts: the projection of its half-plane
`H_J`.
-/
def Jv (h h' : ℝ) (T : ℂ → ℂ) : Set ℝ :=
  {x | ∃ z ∈ S h, T z ∈ S (h' / 2) ∧ z.re = x}

namespace Cf
variable {h h' : ℝ} {T : ℂ → ℂ} {a b c d : ℝ} (C : Cf h h' T a b c d)
include C

lemma disc : (a * d + b * c) ^ 2 = 1 + 4 * (a * c) * (b * d) := by
  linear_combination (a * d - b * c + 1) * C.det

lemma low_iff (hm : MapsTo T (S h) (S h')) {z : ℂ} (hz : z ∈ S h) :
    T z ∈ S (h' / 2) ↔
      0 <
        a * c * Real.exp (tt h z) + (a * d + b * c) * Real.cos (th h z) +
          b * d * Real.exp (-tt h z) :=
  by
  have h1 := C.rel hz
  have h2 := sin_th_pos C.hh hz
  have h3 := sin_th_pos C.hh' (hm hz)
  rw [half_iff_cos C.hh' (hm hz)]
  constructor
  · intro h4
    have := mul_pos h4 h2
    rw [h1] at this
    exact pos_of_mul_pos_right this h3.le
  · intro h4
    have := mul_pos h3 h4
    rw [← h1] at this
    exact pos_of_mul_pos_left this h2.le

lemma mem_Jv (hm : MapsTo T (S h) (S h')) {x : ℝ} :
    x ∈ Jv h h' T ↔
      0 <
        a * c * Real.exp (π * x / h) - (a * d + b * c) + b * d * Real.exp (-(π * x / h)) :=
  by
  have hβ := C.β_lt
  constructor
  · rintro ⟨z, hz, h1, rfl⟩
    rw [C.low_iff hm hz, tt] at h1
    have h2 := Real.neg_one_le_cos (th h z)
    nlinarith
  · intro h1
    set g :=
      a * c * Real.exp (π * x / h) - (a * d + b * c) + b * d * Real.exp (-(π * x / h)) with
      hg
    have hB : 0 < -(a * d + b * c) := by linarith
    have hgB : g < -(a * d + b * c) :=
      by
      have h2 := mul_neg_of_neg_of_pos C.α_pos (Real.exp_pos (π * x / h))
      have h3 := mul_neg_of_neg_of_pos C.γ_pos (Real.exp_pos (-(π * x / h)))
      linarith
    obtain ⟨k, h2, h3⟩ :
      ∃ k ∈ Ioo (-1 : ℝ) 1, 0 < g + (a * d + b * c) + (a * d + b * c) * k :=
      by
      have h4 : 0 < g / (4 * -(a * d + b * c)) := by positivity
      have h5 : g / (4 * -(a * d + b * c)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have h6 : (a * d + b * c) * (g / (4 * -(a * d + b * c))) = -g / 4 :=
        by
        have := hB.ne'
        generalize a * d + b * c = B at *
        have : B ≠ 0 := by rintro rfl; simp at this
        field_simp
      exact ⟨-1 + g / (4 * -(a * d + b * c)), ⟨by linarith, by linarith⟩, by linarith⟩
    obtain ⟨z, hz, h4, h5, h6⟩ := exists_pt C.hh (Real.exp_pos (π * x / h)) h2
    have e1 : tt h z = π * x / h := Real.exp_injective h4
    refine ⟨z, hz, ?_, ?_⟩
    · rw [C.low_iff hm hz, h5, e1]; linarith
    · have := C.hh; have := Real.pi_pos
      rw [tt] at e1; field_simp at e1; exact e1

/-- the quadratic form `α u² - β u + γ` in factored form -/
lemma fac {u : ℝ} (hu : 0 < u) :
    a * c * u - (a * d + b * c) + b * d * u⁻¹ =
      -(a * c) * (u - (-(a * d + b * c) - 1) / (-2 * (a * c))) *
          ((-(a * d + b * c) + 1) / (-2 * (a * c)) - u) /
        u :=
  by
  have h1 := C.α_pos.ne
  have h2 := C.disc
  generalize a * c = A at *
  generalize a * d + b * c = B at *
  generalize b * d = D at *
  field_simp
  linear_combination -h2

/-- the ends of `J` -/
lemma Jv_eq (hm : MapsTo T (S h) (S h')) :
    Jv h h' T =
      Ioo (h / π * Real.log ((-(a * d + b * c) - 1) / (-2 * (a * c))))
        (h / π * Real.log ((-(a * d + b * c) + 1) / (-2 * (a * c)))) :=
  by
  have hα := C.α_pos
  have hβ := C.β_lt
  have hh := C.hh
  have hp := Real.pi_pos
  have p1 : 0 < (-(a * d + b * c) - 1) / (-2 * (a * c)) :=
    div_pos (by linarith) (by linarith)
  have p2 : 0 < (-(a * d + b * c) + 1) / (-2 * (a * c)) :=
    div_pos (by linarith) (by linarith)
  have p12 :
    (-(a * d + b * c) - 1) / (-2 * (a * c)) < (-(a * d + b * c) + 1) / (-2 * (a * c)) :=
    div_lt_div_of_pos_right (by linarith) (by linarith)
  ext x
  have hu := Real.exp_pos (π * x / h)
  have e :
    ∀ v > 0,
      (h / π * Real.log v < x ↔ v < Real.exp (π * x / h)) ∧
        (x < h / π * Real.log v ↔ Real.exp (π * x / h) < v) :=
    fun v hv =>
    by
    rw [← Real.log_lt_iff_lt_exp hv, ← Real.lt_log_iff_exp_lt hv, lt_div_iff₀ hh,
      div_lt_iff₀ hh]
    constructor
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; constructor <;> intro h <;> linarith
    · rw [div_mul_eq_mul_div, lt_div_iff₀ hp]; constructor <;> intro h <;> linarith
  rw [C.mem_Jv hm, Real.exp_neg, C.fac hu, mem_Ioo, (e _ p1).1, (e _ p2).2]
  generalize (-(a * d + b * c) - 1) / (-2 * (a * c)) = u1 at *
  generalize (-(a * d + b * c) + 1) / (-2 * (a * c)) = u2 at *
  generalize Real.exp (π * x / h) = u at *
  constructor
  · intro h1
    have h2 : 0 < -(a * c) * (u - u1) * (u2 - u) := by have := mul_pos h1 hu; rwa [div_mul_cancel₀
        _ hu.ne'] at this
    have h3 : 0 < (u - u1) * (u2 - u) :=
      pos_of_mul_pos_right (by rw [← mul_assoc]; exact h2) (by linarith)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with h | h <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hu

/-- the point with the same real part and a larger angle stays in the half-plane -/
lemma mono (hm : MapsTo T (S h) (S h')) {z w : ℂ} (hz : z ∈ S h) (hw : w ∈ S h)
    (hr : z.re = w.re) (hi : z.im ≤ w.im) (h1 : T z ∈ S (h' / 2)) : T w ∈ S (h' / 2) :=
  by
  rw [C.low_iff hm hz] at h1
  rw [C.low_iff hm hw]
  have e : tt h w = tt h z := by rw [tt, tt, hr]
  have h2 := th_mem C.hh hz
  have h3 := th_mem C.hh hw
  have h4 : th h z ≤ th h w := by rw [th, th]; have := C.hh; have := Real.pi_pos; gcongr
  have h5 := Real.cos_le_cos_of_nonneg_of_le_pi h2.1.le h3.2.le h4
  rw [e]; nlinarith [C.β_lt]

/-- **The cell criterion.** -/
lemma cell (hm : MapsTo T (S h) (S h')) {z : ℂ} (hz : z ∈ S h)
    (hc :
      (1 - (a * d + b * c)) * -Real.cos (th h z) <
        -(a * c) * Real.exp (tt h z) + -(b * d) * Real.exp (-tt h z)) :
    th h z < th h' (T z) := by
  have h1 := C.rel hz
  have h2 := th_mem C.hh hz
  have h3 := th_mem C.hh' (hm hz)
  have h4 := sin_th_pos C.hh' (hm hz)
  have h5 : Real.sin (th h z - th h' (T z)) < 0 :=
    by
    rw [Real.sin_sub]
    have :
      Real.sin (th h z) * Real.cos (th h' (T z)) =
        Real.sin (th h' (T z)) *
          (a * c * Real.exp (tt h z) + (a * d + b * c) * Real.cos (th h z) +
            b * d * Real.exp (-tt h z)) :=
      by rw [← h1]; ring
    rw [this]; nlinarith
  by_contra! h6
  exact
    absurd h5
      (not_lt.2
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h2.2, h3.1])))

end Cf

/-! ## 6. Boundary values -/

lemma Mob.inv {P P' : ℂ → ℂ} {h h' : ℝ} {T T' : ℂ → ℂ} {a b c d : ℝ}
    (M : Mob h h' T a b c d) (L : Lift P P' h h' T T') : Mob h' h T' d (-b) (-c) a :=
  by
  refine ⟨by linear_combination M.det, fun w hw => ?_⟩
  have := M.eq _ (L.m' hw)
  rw [L.r w hw] at this
  push_cast; linear_combination -this

lemma Mob.lim {h h' : ℝ} {T : ℂ → ℂ} {a b c d : ℝ} (M : Mob h h' T a b c d) (hh' : 0 < h')
    (hm : MapsTo T (S h) (S h')) {z₀ : ℂ} {r : ℝ} (hr : exp (π * z₀ / h) = r)
    (h1 : c * r + d ≠ 0) (h2 : a * r + b ≠ 0) :
    Tendsto T (𝓝[S h] z₀) (𝓝 (h' / π * log (((a * r + b) / (c * r + d) : ℝ) : ℂ))) :=
  by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh1 : (h' : ℂ) ≠ 0 := by exact_mod_cast hh'.ne'
  set m := (a * r + b) / (c * r + d) with hm0
  have hm1 : m ≠ 0 := div_ne_zero h2 h1
  have e : ∀ z ∈ S h, h' / π * log (exp (π * T z / h')) = T z := fun z hz =>
    by
    have h3 := (exp_im hh' (hm hz)).2
    rw [log_exp (by linarith [h3.1, Real.pi_pos]) h3.2.le]; field_simp
  have hW : Tendsto (fun z => exp (π * T z / h')) (𝓝[S h] z₀) (𝓝[{w | 0 ≤ w.im}] (m : ℂ)) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => (exp_im hh' (hm hz)).1.le⟩
    have h3 : (c : ℂ) * exp (π * z₀ / h) + d ≠ 0 := by rw [hr]; exact_mod_cast h1
    have h4 :
      ContinuousAt (fun z => (a * exp (π * z / h) + b) / (c * exp (π * z / h) + d)) z₀ := by
      fun_prop (disch := assumption)
    have h5 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := S h))
    rw [hr] at h5
    have h6 : ((a : ℂ) * r + b) / (c * r + d) = (m : ℂ) := by rw [hm0]; push_cast; rfl
    rw [h6] at h5
    have h7 : ∀ᶠ z in 𝓝[S h] z₀, (c : ℂ) * exp (π * z / h) + d ≠ 0 :=
      ((by fun_prop :
                ContinuousAt (fun z => (c : ℂ) * exp (π * z / h) + d) z₀).eventually_ne
            h3).filter_mono
        nhdsWithin_le_nhds
    refine h5.congr' ?_
    filter_upwards [h7, eventually_mem_nhdsWithin] with z k1 k2
    rw [div_eq_iff k1]; exact (M.eq z k2).symm
  have hL : ContinuousWithinAt log {w : ℂ | 0 ≤ w.im} (m : ℂ) :=
    by
    rcases hm1.lt_or_gt with h | h
    · exact continuousWithinAt_log_of_re_neg_of_im_zero (by simpa using h) (by simp)
    · exact (continuousAt_clog (Or.inl (by simpa using h))).continuousWithinAt
  refine ((hL.tendsto.comp hW).const_mul (h' / π : ℂ)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with z hz using e z hz

lemma exp_low {h : ℝ} (x : ℝ) : exp (π * (x : ℂ) / h) = (Real.exp (π * x / h) : ℝ) := by
  push_cast; rfl
lemma exp_up {h : ℝ} (hh : 0 < h) (x : ℝ) :
    exp (π * ((x : ℂ) + h * I) / h) = (-Real.exp (π * x / h) : ℝ) :=
  by
  have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [show (π * ((x : ℂ) + h * I) / h : ℂ) = π * x / h + π * I by field_simp,
    Complex.exp_add, exp_pi_mul_I];
  push_cast; ring

/-- (E1) at a point of `J` the lift extends, with a real value -/
lemma Cf.lim_up {h h' : ℝ} {T : ℂ → ℂ} {a b c d : ℝ} (C : Cf h h' T a b c d)
    (hm : MapsTo T (S h) (S h')) {x : ℝ} (hx : x ∈ Jv h h' T) :
    ∃ u : ℝ, Tendsto T (𝓝[S h] ((x : ℂ) + h * I)) (𝓝 (u : ℂ)) :=
  by
  rw [C.mem_Jv hm, Real.exp_neg] at hx
  set E := Real.exp (π * x / h) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : 0 < (a * -E + b) * (c * -E + d) :=
    by
    have := mul_pos hE0 hx
    have e :
      E * (a * c * E - (a * d + b * c) + b * d * E⁻¹) = (a * -E + b) * (c * -E + d) := by
      field_simp; ring
    rwa [e] at this
  have h2 := left_ne_zero_of_mul h1.ne'
  have h3 := right_ne_zero_of_mul h1.ne'
  have h4 := C.toMob.lim C.hh' hm (exp_up C.hh x) h3 h2
  have h5 : 0 < (a * -E + b) / (c * -E + d) :=
    by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with h | h
    · exact div_pos h.1 h.2
    · exact div_pos_of_neg_of_neg h.1 h.2
  refine ⟨h' / π * Real.log ((a * -E + b) / (c * -E + d)), ?_⟩
  rw [← ofReal_log h5.le] at h4
  exact_mod_cast h4

/-- (E2) the inverse maps a real point to a point of `J` -/
lemma Cf.lim_low {P P' : ℂ → ℂ} {h h' : ℝ} {T T' : ℂ → ℂ} {a b c d : ℝ} (C : Cf h h' T a b c d)
    (L : Lift P P' h h' T T') (u : ℝ) :
    ∃ v ∈ Jv h h' T, Tendsto T' (𝓝[S h'] (u : ℂ)) (𝓝 ((v : ℂ) + h * I)) := by
  have M := C.toMob.inv L
  set E := Real.exp (π * u / h') with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hdet := C.det
  -- the image point `-r`
  have hα := C.α_pos
  have hβ := C.β_lt
  have hγ := C.γ_pos
  have hcd : 0 < c * d * E ^ 2 + -(a * d + b * c) * E + a * b := by
    have had : a * d < 0 := by linarith
    have hbc : b * c < 0 := by linarith
    have h1 : 0 < a * b := by
      have := mul_pos_of_neg_of_neg hα hbc
      exact pos_of_mul_pos_left (by linarith : 0 < a * b * c ^ 2) (sq_nonneg c)
    have h2 : 0 < c * d := by
      have := mul_pos_of_neg_of_neg hα had
      exact pos_of_mul_pos_left (by linarith : 0 < c * d * a ^ 2) (sq_nonneg a)
    have h3 : 0 < -(a * d + b * c) * E := mul_pos (by linarith) hE0
    positivity
  have h1 : (d * E + -b) * (-c * E + a) < 0 := by nlinarith
  have h2 := left_ne_zero_of_mul h1.ne
  have h3 := right_ne_zero_of_mul h1.ne
  have h4 := M.lim C.hh L.m' (exp_low u) h3 h2
  set m := (d * E + -b) / (-c * E + a) with hm0
  have hm1 : m < 0 := by
    rcases mul_neg_iff.1 h1 with h | h
    · exact div_neg_of_pos_of_neg h.1 h.2
    · exact div_neg_of_neg_of_pos h.1 h.2
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨h / π * Real.log (-m), ?_, ?_⟩
  · rw [C.mem_Jv L.m]
    have e1 : π * (h / π * Real.log (-m)) / h = Real.log (-m) := by have := C.hh; field_simp
    rw [e1, Real.exp_neg, Real.exp_log (by linarith)]
    have hq : m * (-c * E + a) = d * E + -b := by rw [hm0, div_mul_cancel₀ _ h3]
    have e2 : (a * m + b) * (-c * E + a) = E := by linear_combination a * hq + E * hdet
    have e3 : (c * m + d) * (-c * E + a) = 1 := by linear_combination c * hq + hdet
    have e4 : 0 < (a * m + b) * (c * m + d) := by
      have h6 : (a * m + b) * (c * m + d) * (-c * E + a) ^ 2 = E := by linear_combination (c * m +
          d) * (-c * E + a) * e2 + E * e3
      exact pos_of_mul_pos_left (by rw [h6]; exact hE0) (sq_nonneg _)
    have e5 : (a * m + b) * (c * m + d) = (-m) * (a * c * -m - (a * d + b * c) + b * d * (-m)⁻¹)
        := by
      have := hm1.ne; field_simp; ring
    rw [e5] at e4
    exact pos_of_mul_pos_right e4 (by linarith)
  · convert h4 using 2
    have e6 : log (m : ℂ) = Real.log (-m) + π * I := by
      have h5 : (m : ℂ) = exp (Real.log (-m) + π * I) := by
        rw [Complex.exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log (by linarith)]; push_cast;
            ring
      rw [h5, log_exp (by simp; linarith) (by simp)]
    rw [e6]; push_cast; field_simp

end MLC.CanonProof
