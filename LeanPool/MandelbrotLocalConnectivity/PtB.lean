/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtA
public import LeanPool.MandelbrotLocalConnectivity.CoreAB

/-! # One bush: winding numbers, rings, distances

Package B2 of `notes-review/PartB-blueprint.md`. `cv A y` is the closed curve `t ↦ A (t + i y)`
for a map `A` of a strip with period `1`.

* `wind_comp`: a holomorphic map of the disk that takes the value `ι x₀` only at `x₀`, and simply,
  keeps the winding number about `x₀`;
* `AC_wind`, `outer_log`: the curves of the annular covers wind `-1` times about a hole, `1` time
  at the outer end;
* `turn_in`, `turn_out`: a curve once around a hole (around the bush) lifts to a curve of the
  strip from `ζ` to `ζ + 1`;
* `ring_lift`: then a ring lifts to an equivariant map of strips, and points that it omits are not
  low. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof

noncomputable section
namespace MLC.Pt

/-! ## 1. Winding numbers of the curves of a strip -/

/-- the curve of height `y` -/
def cv (A : ℂ → ℂ) (y : ℝ) (t : ℝ) : ℂ := A (t + y * I)

lemma line_mem {m y : ℝ} (hy : y ∈ Ioo 0 m) (t : ℝ) : (t + y * I : ℂ) ∈ S m := by
  change 0 < (_ : ℂ).im ∧ (_ : ℂ).im < m; simpa using hy

lemma cv_cont {A : ℂ → ℂ} {m y : ℝ} (hA : ContinuousOn A (S m)) (hy : y ∈ Ioo 0 m) :
    Continuous (cv A y) :=
  hA.comp_continuous (by fun_prop) (line_mem hy)

lemma cv_loop {A : ℂ → ℂ} {m y : ℝ} (hA : ∀ z ∈ S m, A (z + 1) = A z) (hy : y ∈ Ioo 0 m) :
    cv A y 0 = cv A y 1 := by rw [cv, cv, ← hA _ (line_mem hy 0)]; congr 1; push_cast; ring

lemma z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
lemma z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one

lemma two_pi_I_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

lemma wind_shift (J : ℝ → ℂ) (q : ℂ) : wind (fun t => J t - q) 0 = wind J q := by
  classical
  let f : (ℝ → ℂ) → ℂ := fun g =>
    if h : ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = g t then
      (h.choose 1 - h.choose 0) / (2 * π * I)
    else 0
  exact congrArg f (funext fun t => sub_zero (J t - q))

lemma wind_of {J : ℝ → ℂ} {q n : ℂ} {L : ℝ → ℂ} (h1 : ContinuousOn L (Icc 0 1)) (h2 : ∀ t ∈ Icc (0
    : ℝ) 1, exp (L t) = J t - q) (h3 : L 1 - L 0 = 2 * π * I * n) : wind J q = n := by
  have := wind_eq h1 h2; rw [h3] at this; exact (mul_left_cancel₀ two_pi_I_ne this).symm

lemma wind_mul {J J' : ℝ → ℂ} (h : ContinuousOn J (Icc 0 1))
    (h' : ContinuousOn J' (Icc 0 1)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ 0)
    (h0' : ∀ t ∈ Icc (0 : ℝ) 1, J' t ≠ 0) :
    wind (fun t => J t * J' t) 0 = wind J 0 + wind J' 0 :=
  by
  obtain ⟨L, h1, h2⟩ := exists_log_path h h0
  obtain ⟨L', h1', h2'⟩ := exists_log_path h' h0'
  refine
    wind_of (L := fun t => L t + L' t) (h1.add h1')
      (fun t ht => by rw [exp_add, h2 t ht, h2' t ht]; ring) ?_
  linear_combination wind_eq h1 h2 + wind_eq h1' h2'

/-- a function without zeros on the disk does not wind -/
lemma wind_disk {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D (ball 0 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, D z ≠ 0) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < 1) (hl : c 0 = c 1) :
    wind (fun t => D (c t)) 0 = 0 :=
  by
  obtain ⟨l, -, h1, h2⟩ := Koebe.exists_log hD h0
  have hD0 := h0 0 (mem_ball_self one_pos)
  refine
    wind_of (L := fun t => l (c t) + log (D 0)) ?_ (fun t ht => ?_)
      (by simp only [hl]; ring)
  · exact
      ((show ContinuousOn l (ball 0 1) from fun z hz =>
                (h1 z hz).continuousAt.continuousWithinAt).comp
            hc fun t ht => mem_ball1.2 (hm t ht)).add
        continuousOn_const
  · rw [exp_add, h2 _ (mem_ball1.2 (hm t ht)), exp_log hD0, div_mul_cancel₀ _ hD0, sub_zero]

/--
a holomorphic map that takes the value `ι x₀` only at `x₀`, and simply, keeps the winding number
-/
lemma wind_comp {ι : ℂ → ℂ} (hι : DifferentiableOn ℂ ι (ball 0 1)) {x₀ : ℂ} (hx : ‖x₀‖ < 1)
    (h1 : ∀ x, ‖x‖ < 1 → ι x = ι x₀ → x = x₀) (h2 : deriv ι x₀ ≠ 0) {c : ℝ → ℂ}
    (hc : ContinuousOn c (Icc 0 1)) (hm : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < 1 ∧ c t ≠ x₀)
    (hl : c 0 = c 1) : wind (fun t => ι (c t)) (ι x₀) = wind c x₀ :=
  by
  have hD : DifferentiableOn ℂ (dslope ι x₀) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball1.2 hx))).2 hι
  have h0 : ∀ z ∈ ball (0 : ℂ) 1, dslope ι x₀ z ≠ 0 := fun z hz =>
    by
    rcases eq_or_ne z x₀ with rfl | hne
    · rwa [dslope_same]
    · rw [dslope_of_ne _ hne, slope_def_field]
      exact
        div_ne_zero (sub_ne_zero.2 fun h => hne (h1 z (mem_ball1.1 hz) h))
          (sub_ne_zero.2 hne)
  have e : (fun t => ι (c t) - ι x₀) = fun t => (c t - x₀) * dslope ι x₀ (c t) :=
    funext fun t => by
      have := sub_smul_dslope ι x₀ (c t)
      rw [smul_eq_mul] at this
      exact this.symm
  rw [← wind_shift, e,
    wind_mul (J := fun t => c t - x₀) (J' := fun t => dslope ι x₀ (c t))
      (hc.sub continuousOn_const)
      (hD.continuousOn.comp hc fun t ht => mem_ball1.2 (hm t ht).1)
      (fun t ht => sub_ne_zero.2 (hm t ht).2) fun t ht => h0 _ (mem_ball1.2 (hm t ht).1),
    wind_disk hD h0 hc (fun t ht => (hm t ht).1) hl, add_zero, wind_shift]

/-! ## 2. The annular covers -/

/-- at a hole the curves wind `-1` times -/
lemma AC_wind {K Y : Set ℂ} {P φ Θ : ℂ → ℂ} {h : ℝ} (A : AC K Y P h) (X : Annul.Ext K φ Θ)
    (hd : Disjoint K Y) (hKY : IsOpen (K ∪ Y)) {q : ℂ} (hq : q ∈ K) {y : ℝ}
    (hy : y ∈ Ioo 0 h) : wind (cv P y) q = -1 :=
  by
  obtain ⟨F, h1, h2, h3⟩ := FunnelFacts.AC_turn A X hd hKY hq
  refine
    wind_of (L := fun t : ℝ => -(2 * π * I) * F (t + y * I))
      (continuousOn_const.mul (cv_cont h1 hy).continuousOn)
      (fun t _ => h2 _ (line_mem hy t)) ?_
  have e : ((1 : ℝ) : ℂ) + y * I = ((0 : ℝ) : ℂ) + y * I + 1 := by push_cast; ring
  simp only [e]; rw [h3 _ (line_mem hy 0)]; ring

/-! ## 3. Lifts through an annular cover -/

section lifts
variable {Y : Set ℂ} {F : Filter ℂ} {P : ℂ → ℂ} {h : ℝ}

lemma af_lift (A : AF Y F P h) (hY : IsOpen Y) {K : Set ℂ} (hK : Convex ℝ K) {g : ℂ → ℂ}
    (hg : ContinuousOn g K) (hgm : MapsTo g K Y) {y₀ a : ℂ} (hy : y₀ ∈ K) (ha : a ∈ S h)
    (hPa : P a = g y₀) :
    ∃ G : ℂ → ℂ,
      ContinuousOn G K ∧ MapsTo G K (S h) ∧ (∀ y ∈ K, P (G y) = g y) ∧ G y₀ = a :=
  by
  have hh := A.h_pos
  obtain ⟨G, h1, h2, h3, h4⟩ :=
    A.univ.lift_convex hY hK hg hgm hy (mem_ball1.1 (cs_mem hh ha))
      (by rw [ds_cs hh ha, hPa])
  exact
    ⟨fun y => ds h (G y),
      (ds_diff h).continuousOn.comp h1 fun y hy => mem_ball1.2 (h2 y hy), fun y hy =>
      ds_mem hh (mem_ball1.2 (h2 y hy)), h3, by simp only [h4, ds_cs hh ha]⟩

lemma af_near (A : AF Y F P h) {z : ℂ} (hz : z ∈ S h) : ∃ V, IsOpen V ∧ z ∈ V ∧ InjOn P V :=
  by
  have hh := A.h_pos
  obtain ⟨V, h1, h2, h3⟩ := A.univ.inj_near (mem_ball1.1 (cs_mem hh hz))
  refine
    ⟨S h ∩ cs h ⁻¹' V, (cs_diff hh).continuousOn.isOpen_inter_preimage (isOpen_S h) h1,
      ⟨hz, h2⟩, fun x hx y hy e => ?_⟩
  have := h3 hx.2 hy.2 (by simp only [ds_cs hh hx.1, ds_cs hh hy.1, e])
  rw [← ds_cs hh hx.1, this, ds_cs hh hy.1]

lemma af_eq (A : AF Y F P h) {T : Type*} [TopologicalSpace T] {C : Set T}
    (hC : IsPreconnected C) {f g : T → ℂ} (hf : ContinuousOn f C) (hg : ContinuousOn g C)
    (hfm : MapsTo f C (S h)) (he : ∀ x ∈ C, P (f x) = P (g x)) {x₀ : T} (hx : x₀ ∈ C)
    (h0 : f x₀ = g x₀) : EqOn f g C :=
  lift_eq hC hf hg (fun _ hx => af_near A (hfm hx)) he hx h0

/-- the exponential coordinate of the strip -/
def e2 (z : ℂ) : ℂ := exp (2 * π * I * z)

lemma e2_cont : Continuous e2 := by unfold e2; fun_prop
lemma norm_e2 (z : ℂ) : ‖e2 z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [e2, Complex.norm_exp]; congr 1; simp
lemma e2_add_one (z : ℂ) : e2 (z + 1) = e2 z := by
  rw [e2, e2, mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
lemma e2_int {z w : ℂ} (h : e2 z = e2 w) : ∃ n : ℤ, z = w + n := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne (by rw [hn]; ring)⟩
lemma add_int_S {z : ℂ} (hz : z ∈ S h) (n : ℤ) : z + n ∈ S h := by
  have e : (z + n).im = z.im := by simp
  exact ⟨by rw [e]; exact hz.1, by rw [e]; exact hz.2⟩
lemma ap_int (A : AF Y F P h) (n : ℤ) {z : ℂ} (hz : z ∈ S h) : P (z + n) = P z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := A.period (z + n) (add_int_S hz _)
    rw [← ih, show z + ((n + 1 : ℤ) : ℂ) = z + (n : ℤ) + 1 by push_cast; ring]; exact this
  | pred n ih =>
    have := A.period (z + (-n - 1 : ℤ)) (add_int_S hz _)
    rw [← ih, ← this]; push_cast; ring_nf

/--
a closed lift is carried along a free homotopy, with its winding number about an omitted point
-/
lemma carry (A : AF Y F P h) (hY : IsOpen Y) {R : Set ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f R)
    (hm : MapsTo f R Y) {c₁ c L₁ : ℝ → ℂ} (H : Annul.FreeHtpy R c₁ c)
    (l1 : ContinuousOn L₁ (Icc 0 1)) (l2 : MapsTo L₁ (Icc 0 1) (S h))
    (l3 : ∀ t ∈ Icc (0 : ℝ) 1, P (L₁ t) = f (c₁ t)) (l4 : L₁ 1 = L₁ 0 + 1) :
    ∃ L : ℝ → ℂ,
      ContinuousOn L (Icc 0 1) ∧
        MapsTo L (Icc 0 1) (S h) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, P (L t) = f (c t)) ∧
            L 1 = L 0 + 1 ∧
              ∀ ζ ∈ S h,
                (∀ x ∈ R, f x ≠ P ζ) →
                  wind (fun t => e2 (L t)) (e2 ζ) = wind (fun t => e2 (L₁ t)) (e2 ζ) :=
  by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := H
  set Q : Set ℂ := Icc 0 1 ×ℂ Icc 0 1 with hQ
  have mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (s + t * I : ℂ) ∈ Q :=
    fun s hs t ht => ⟨by simpa using hs, by simpa using ht⟩
  have mL : ∀ t ∈ Icc (0 : ℝ) 1, (t * I : ℂ) ∈ Q := fun t ht => by simpa using mem 0 z0 t ht
  have mR : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t * I : ℂ) ∈ Q := fun t ht => by
    simpa using mem 1 z1 t ht
  have mB : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) ∈ Q := fun s hs => by simpa using mem s hs 0 z0
  have mT : ∀ s ∈ Icc (0 : ℝ) 1, (s + I : ℂ) ∈ Q := fun s hs => by simpa using mem s hs 1 z1
  have hconv : Convex ℝ Q :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage imLm)
  have m0 : (0 : ℂ) ∈ Q := by simpa using mB 0 z0
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    af_lift A hY hconv (hf.comp h1 h2) (hm.comp h2) m0 (l2 z0)
      (by rw [l3 0 z0, ← h3 0 z0]; simp)
  have hGL : EqOn (fun t : ℝ => G (t * I)) L₁ (Icc 0 1) :=
    af_eq A isPreconnected_Icc (g1.comp (by fun_prop) mL) l1 (fun t ht => g2 (mL t ht))
      (fun t ht => by rw [g3 _ (mL t ht), l3 t ht, ← h3 t ht]; rfl) z0 (by simp [g4])
  have hGT : EqOn (fun s : ℝ => G (s + I)) (fun s : ℝ => G s + 1) (Icc 0 1) :=
    af_eq A isPreconnected_Icc (g1.comp (by fun_prop) mT)
      ((g1.comp (by fun_prop) mB).add continuousOn_const) (fun s hs => g2 (mT s hs))
      (fun s hs => by
        rw [A.period _ (g2 (mB s hs)), g3 _ (mT s hs), g3 _ (mB s hs), Function.comp,
          Function.comp, h5 s hs])
      z0
      (by
        have a := hGL z1; have b := hGL z0
        simp only [ofReal_one, one_mul, ofReal_zero, zero_mul] at a b
        simp only [ofReal_zero, zero_add, a, b, l4])
  refine
    ⟨fun t => G (1 + t * I), g1.comp (by fun_prop) mR, fun t ht => g2 (mR t ht), fun t ht =>
      by rw [g3 _ (mR t ht), Function.comp, h4 t ht], ?_, fun ζ hζ hom => ?_⟩
  · have := hGT z1; simpa using this
  · have hne : ∀ z ∈ Q, e2 (G z) - e2 ζ ≠ 0 := fun z hz h0 =>
      by
      obtain ⟨n, hn⟩ := e2_int (sub_eq_zero.1 h0)
      exact
        hom _ (h2 hz) (by rw [← Function.comp_apply (f := f), ← g3 z hz, hn, ap_int A n hζ])
    obtain ⟨M, n1, n2, -⟩ :=
      ex_lift hconv (g := fun z => e2 (G z) - e2 ζ)
        ((e2_cont.comp_continuousOn g1).sub continuousOn_const) hne m0 (ex_lo (hne _ m0))
    have n3 : ∀ z ∈ Q, exp (-(2 * π * I) * M z) = e2 (G z) - e2 ζ := n2
    have k1 :=
      wind_eq (J := fun t => e2 (G (1 + t * I))) (q := e2 ζ) (L := fun t : ℝ =>
        -(2 * π * I) * M (1 + t * I)) (continuousOn_const.mul (n1.comp (by fun_prop) mR))
        fun t ht => n3 _ (mR t ht)
    have k2 :=
      wind_eq (J := fun t => e2 (L₁ t)) (q := e2 ζ) (L := fun t : ℝ =>
        -(2 * π * I) * M (t * I)) (continuousOn_const.mul (n1.comp (by fun_prop) mL))
        fun t ht => by rw [n3 _ (mL t ht), ← hGL ht]
    have k3 :=
      log_unique isPreconnected_Icc (L₁ := fun s : ℝ => -(2 * π * I) * M (s + I)) (L₂ :=
        fun s : ℝ => -(2 * π * I) * M s) (continuousOn_const.mul (n1.comp (by fun_prop) mT))
        (continuousOn_const.mul (n1.comp (by fun_prop) mB))
        (fun s hs => by
          rw [n3 _ (mT s hs), n3 _ (mB s hs), show G (s + I) = G s + 1 from hGT hs,
            e2_add_one])
        z0 z1
    refine mul_left_cancel₀ two_pi_I_ne ?_
    rw [← k1, ← k2]
    simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, zero_add] at k3 ⊢
    linear_combination k3

/-- a closed curve that stays near the end and winds once has a closed lift near the end -/
lemma low_loop (A : AF Y F P h) (hY : IsOpen Y) (hi : ∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), P z =
    P w → ∃ n : ℤ, w = z + n) {q ω : ℂ} (hω : ω ≠ 0) {M : ℂ → ℂ} (m1 : ContinuousOn M (S h))
    (m2 : ∀ z ∈ S h, exp (M z) = P z - q) (m3 : ∀ z ∈ S h, M (z + 1) = M z + 2 * π * I * ω)
        {e : ℝ → ℂ} (he : ContinuousOn e (Icc 0 1)) (hcl : e 0 = e 1) {ε : ℝ} (hε : ε < h / 2)
    (hlow : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ S h, z.im < ε ∧ P z = e t) (hw : wind e q = ω) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ MapsTo L (Icc 0 1) (S h) ∧ (∀ t ∈ Icc (0 : ℝ) 1,
        P (L t) = e t) ∧ L 1 = L 0 + 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, (L t).im < ε := by
  obtain ⟨a, ha, ha1, ha2⟩ := hlow 0 z0
  have hh := A.h_pos
  have hC : Convex ℝ (re ⁻¹' Icc (0 : ℝ) 1) := (convex_Icc (0 : ℝ) 1).linear_preimage reLm
  have hm : MapsTo (fun z : ℂ => e z.re) (re ⁻¹' Icc (0 : ℝ) 1) Y := fun z hz => by
    obtain ⟨w, hw, -, h2⟩ := hlow _ hz; simp only [← h2]; exact A.maps hw
  obtain ⟨G, g1, g2, g3, g4⟩ := af_lift A hY hC (he.comp continuous_re.continuousOn fun _ hz =>
      hz) hm (y₀ := 0) (by simp) ha (by simpa using ha2)
  have mm : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ re ⁻¹' Icc (0 : ℝ) 1 := fun t ht => by simpa using ht
  set L : ℝ → ℂ := fun t => G t with hL
  have l1 : ContinuousOn L (Icc 0 1) := g1.comp (by fun_prop) mm
  have l2 : MapsTo L (Icc 0 1) (S h) := fun t ht => g2 (mm t ht)
  have l3 : ∀ t ∈ Icc (0 : ℝ) 1, P (L t) = e t := fun t ht => by simpa using g3 _ (mm t ht)
  have low : ∀ t ∈ Icc (0 : ℝ) 1, (L t).im < h / 2 → (L t).im < ε := fun t ht hl => by
    obtain ⟨w, hw, h1, h2⟩ := hlow t ht
    obtain ⟨n, hn⟩ := hi (L t) ⟨(l2 ht).1, hl⟩ w ⟨hw.1, h1.trans hε⟩ (by rw [l3 t ht, h2])
    have : w.im = (L t).im := by rw [hn]; simp
    linarith
  have l5 : ∀ t ∈ Icc (0 : ℝ) 1, (L t).im < ε := by
    have hc : ContinuousOn (fun t => (L t).im) (Icc 0 1) := continuous_im.comp_continuousOn l1
    intro t ht
    by_contra! hno
    have h1 : (L 0).im < ε := by simp only [hL, ofReal_zero, g4]; exact ha1
    -- the value `ε` is not taken
    obtain ⟨s', hs1, hs2⟩ := isPreconnected_Icc.intermediate_value z0 ht hc (show ε ∈ Icc _ _ from
        ⟨h1.le, hno⟩)
    simp only at hs2
    exact absurd (low s' hs1 (by rw [hs2]; exact hε)) (by rw [hs2]; exact lt_irrefl _)
  obtain ⟨n, hn⟩ := hi (L 0) ⟨(l2 z0).1, (l5 0 z0).trans hε⟩ (L 1) ⟨(l2 z1).1, (l5 1 z1).trans hε⟩
      (by rw [l3 0 z0, l3 1 z1, hcl])
  have hMn : ∀ n : ℤ, ∀ z ∈ S h, M (z + n) = M z + n * (2 * π * I * ω) := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro z hz
      have := m3 _ (add_int_S hz n); rw [ih z hz] at this
      rw [show z + ((n + 1 : ℤ) : ℂ) = z + (n : ℤ) + 1 by push_cast; ring, this]; push_cast; ring
    | pred n ih =>
      intro z hz
      have := m3 _ (add_int_S hz (-n - 1)); rw [show z + ((-n - 1 : ℤ) : ℂ) + 1 = z + (-n : ℤ)
          by push_cast; ring, ih z hz] at this
      push_cast at this ⊢; linear_combination -this
  have hwi := wind_eq (J := e) (q := q) (L := fun t => M (L t)) (m1.comp l1 l2) fun t ht => by rw
      [m2 _ (l2 ht), l3 t ht]
  rw [hw] at hwi; simp only [hn, hMn n _ (l2 z0)] at hwi
  have hn1 : (n : ℂ) = 1 := by
    have h2 : (2 * π * I * ω : ℂ) ≠ 0 := mul_ne_zero two_pi_I_ne hω
    refine mul_right_cancel₀ h2 ?_; linear_combination hwi
  exact ⟨L, l1, l2, l3, by rw [hn, hn1], l5⟩

/-- the winding number of a low closed lift about a higher point -/
lemma wind_low {L : ℝ → ℂ} (l1 : ContinuousOn L (Icc 0 1)) (l4 : L 1 = L 0 + 1) {ζ : ℂ}
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, (L t).im < ζ.im) : wind (fun t => e2 (L t)) (e2 ζ) = 1 :=
  by
  have h0 : wind (fun t => e2 (L t)) 0 = 1 :=
    wind_of (L := fun t => 2 * π * I * L t) (continuousOn_const.mul l1)
      (fun t _ => by rw [sub_zero, e2]) (by simp only [l4]; ring)
  rw [← h0]
  refine
    wind_const (e2_cont.comp_continuousOn l1) (by simp only [Function.comp, l4, e2_add_one])
      (convex_closedBall (0 : ℂ) ‖e2 ζ‖).isPreconnected (fun q hq t ht h1 => ?_) (by simp)
      (by simp)
  rw [mem_closedBall_zero_iff, ← h1, Function.comp, norm_e2, norm_e2, Real.exp_le_exp] at hq
  nlinarith [hl t ht, Real.pi_pos]

/--
**The lift of a ring.** From the statement for one closed curve to a holomorphic map of strips.
-/
lemma ring_lift (A : AF Y F P h) {m : ℝ} (hm : 0 < m) {B : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B (S m)) (hBm : MapsTo B (S m) Y)
    (hBp : ∀ z ∈ S m, B (z + 1) = B z) {L : ℝ → ℂ} (l1 : ContinuousOn L (Icc 0 1))
    (l2 : MapsTo L (Icc 0 1) (S h)) (l3 : ∀ t ∈ Icc (0 : ℝ) 1, P (L t) = cv B (m / 2) t)
    (l4 : L 1 = L 0 + 1) :
    ∃ Λ : ℂ → ℂ,
      DifferentiableOn ℂ Λ (S m) ∧
        MapsTo Λ (S m) (S h) ∧
          (∀ z ∈ S m, P (Λ z) = B z) ∧
            (∀ z ∈ S m, Λ (z + 1) = Λ z + 1) ∧
              ∀ ζ : ℂ,
                wind (fun t => e2 (L t)) (e2 ζ) = 1 →
                  ∃ z ∈ S m, z.im = m / 2 ∧ (Λ z).im ≤ ζ.im :=
  by
  have hy : m / 2 ∈ Ioo 0 m := ⟨by linarith, by linarith⟩
  have m0 := line_mem hy 0
  have hc : IsPreconnected (S m) := (convex_S m).isPreconnected
  obtain ⟨Λ, a1, a2, a3, a4⟩ :=
    A.lift (S m) (isOpen_S m) (convex_S m) B hB hBm _ m0 (L 0) (l2 z0) (l3 0 z0)
  have e1 : EqOn (fun t : ℝ => Λ (t + (m / 2 : ℝ) * I)) L (Icc 0 1) :=
    af_eq A isPreconnected_Icc (cv_cont a1.continuousOn hy).continuousOn l1
      (fun t _ => a2 (line_mem hy t))
      (fun t ht => by rw [a3 _ (line_mem hy t), l3 t ht, cv]) z0 a4
  have ad : ∀ z ∈ S m, z + 1 ∈ S m := fun z hz => by simpa using add_int_S hz 1
  refine ⟨Λ, a1, a2, a3, ?_, fun ζ hζ => ?_⟩
  · refine
      af_eq A hc (a1.continuousOn.comp (by fun_prop) ad)
        (a1.continuousOn.add continuousOn_const) (fun z hz => a2 (ad z hz)) (fun z hz => ?_)
        m0 ?_
    · rw [A.period _ (a2 hz), a3 z hz]; exact (a3 _ (ad z hz)).trans (hBp z hz)
    · have := e1 z1; have h2 := e1 z0
      beta_reduce  at this h2
      rw [h2, ← l4, ← this]; change Λ _ = Λ _; congr 1; push_cast; ring
  · by_contra! hno
    have : wind (fun t => e2 (L t)) (e2 ζ) = 0 :=
      by
      refine
        Annul.wind_far (e2_cont.comp_continuousOn l1)
          (by simp only [Function.comp, l4, e2_add_one]) fun t ht => ?_
      have h1 := hno _ (line_mem hy t) (by simp)
      rw [show Λ (t + (m / 2 : ℝ) * I) = L t from e1 ht] at h1
      simp only [Function.comp]; rw [norm_e2, norm_e2, Real.exp_lt_exp];
      nlinarith [Real.pi_pos]
    rw [this] at hζ; exact zero_ne_one hζ

end lifts

/-! ## 4. Free homotopies in a disk with a hole -/

lemma wind_smul {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) {q k : ℂ} (hk : k ≠ 0)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ q) : wind (fun t => k * J t) (k * q) = wind J q :=
  by
  obtain ⟨L, h1, h2⟩ := exists_log_path hJ hq
  refine
    wind_of (L := fun t => L t + log k) (h1.add continuousOn_const)
      (fun t ht => by rw [exp_add, h2 t ht, exp_log hk]; ring) ?_
  rw [← wind_eq h1 h2]; ring

/-- a full continuum with more than one point -/
structure Cont (K : Set ℂ) : Prop where
  cpt : IsCompact K
  conn : IsConnected K
  full : IsPreconnected Kᶜ
  ntr : K.Nontrivial

lemma exists_rad {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ ball 0 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ K, ‖z‖ < r :=
  by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have := mem_ball1.1 (h hx)
    exact
      ⟨(1 + ‖x‖) / 2, by linarith [norm_nonneg x], by linarith, fun z hz => by
        have := hm hz; simp only [mem_ofPred_eq] at this; linarith⟩

/--
closed curves in the open disk without `K` with the same winding number are freely homotopic there
-/
lemma htpy (hR : Annul.ExtRiemann) {K : Set ℂ} (C : Cont K) (hK : K ⊆ ball 0 1)
    {a b : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (ha1 : a 0 = a 1) (hb1 : b 0 = b 1) (ham : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ < 1 ∧ a t ∉ K)
    (hbm : ∀ t ∈ Icc (0 : ℝ) 1, ‖b t‖ < 1 ∧ b t ∉ K) {x : ℂ} (hx : x ∈ K)
    (hw : wind a x = wind b x) : Annul.FreeHtpy (ball 0 1 \ K) a b :=
  by
  obtain ⟨r, r0, r1, hr⟩ :=
    exists_rad
      ((C.cpt.union (isCompact_Icc.image_of_continuousOn ha)).union
        (isCompact_Icc.image_of_continuousOn hb))
      (by
        rintro z ((hz | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
        exacts [hK hz, mem_ball1.2 (ham t ht).1, mem_ball1.2 (hbm t ht).1])
  have r0' : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have k0 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero r0'
  have hn : ∀ z : ℂ, ‖z‖ < r → ‖(r : ℂ)⁻¹ * z‖ < 1 := fun z hz => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg r0.le,
      inv_mul_lt_iff₀ r0, mul_one];
    exact hz
  set e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ)⁻¹ k0 with he
  have e1 : ∀ z, e z = (r : ℂ)⁻¹ * z := fun z => rfl
  have hin : ∀ z, (r : ℂ)⁻¹ * z ∈ e '' K → z ∈ K :=
    by rintro z ⟨w, hw, h⟩; rw [← e.injective (h : e w = e z)]; exact hw
  obtain ⟨φ, Θ, X⟩ :=
    hR (e '' K) (C.cpt.image e.continuous) (C.conn.image _ e.continuous.continuousOn)
      (by rw [← e.image_compl]; exact C.full.image _ e.continuous.continuousOn)
      (C.ntr.image e.injective)
  have ca : ContinuousOn (fun t => (r : ℂ)⁻¹ * a t) (Icc 0 1) := continuousOn_const.mul ha
  have cb : ContinuousOn (fun t => (r : ℂ)⁻¹ * b t) (Icc 0 1) := continuousOn_const.mul hb
  obtain ⟨l, hl⟩ := X.exists_logLoop ca fun t ht h => (ham t ht).2 (hin _ h)
  obtain ⟨m, hm⟩ := X.exists_logLoop cb fun t ht h => (hbm t ht).2 (hin _ h)
  have nx :
    ∀ {c : ℝ → ℂ},
      (∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < 1 ∧ c t ∉ K) → ∀ t ∈ Icc (0 : ℝ) 1, c t ≠ x :=
    fun h t ht h1 => (h t ht).2 (h1 ▸ hx)
  obtain ⟨H, h1, h2, h3, h4, h5⟩ :=
    Annul.htpy_of_log X
      (by rintro _ ⟨z, hz, rfl⟩; exact mem_ball1.2 (hn z (hr z (.inl (.inl hz))))) hl hm
      (by simp only [ha1]) (fun t ht => (hn _ (hr _ (.inl (.inr ⟨t, ht, rfl⟩)))).le)
      (fun t ht => (hn _ (hr _ (.inr ⟨t, ht, rfl⟩))).le)
      (by
        rw [hl.wind X (by simp only [ha1]) (mem_image_of_mem e hx),
          hm.wind X (by simp only [hb1]) (mem_image_of_mem e hx), e1,
          wind_smul ha k0 (nx ham), wind_smul hb k0 (nx hbm), hw])
  refine
    ⟨fun z => r * H z, continuousOn_const.mul h1, fun z hz => ?_, fun t ht => by
      simp only [h3 t ht, mul_inv_cancel_left₀ r0'], fun t ht => by
      simp only [h4 t ht, mul_inv_cancel_left₀ r0'], fun s hs => by simp only [h5 s hs]⟩
  obtain ⟨h6, h7⟩ := h2 hz
  rw [mem_closedBall_zero_iff] at h6
  refine ⟨?_, fun h => h7 ⟨_, h, by rw [e1, inv_mul_cancel_left₀ r0']⟩⟩
  rw [mem_ball1, norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]; nlinarith

/-! ## 5. The two statements for closed curves -/

/--
**A closed curve around a hole.** `f` takes the disk without `K` into `Y` and `K` to the hole
`K'`, simply at `x₀`; a curve that winds `-1` times around `K` has an image with a closed lift.
-/
theorem turn_in (hR : Annul.ExtRiemann) {K K' Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ}
    (A : AC K' Y P h) (F : AF Y (𝓝ˢ K') P h) (C' : Cont K') (hd : Disjoint K' Y)
    (hKY : IsOpen (K' ∪ Y)) (hY : IsOpen Y) (C : Cont K) (hK : K ⊆ ball 0 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfm : MapsTo f (ball 0 1 \ K) Y)
    (hfK : MapsTo f K K') {x₀ : ℂ} (hx : x₀ ∈ K) (hx1 : ∀ x, ‖x‖ < 1 → f x = f x₀ → x = x₀)
    (hx2 : deriv f x₀ ≠ 0) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (hc1 : c 0 = c 1)
    (hcm : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < 1 ∧ c t ∉ K) (hw : wind c x₀ = -1) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ∃ L : ℝ → ℂ,
      ContinuousOn L (Icc 0 1) ∧
        MapsTo L (Icc 0 1) (S h) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, P (L t) = f (c t)) ∧
            L 1 = L 0 + 1 ∧
              ∀ ζ ∈ S h,
                ε₀ ≤ ζ.im →
                  (∀ x ∈ ball (0 : ℂ) 1 \ K, f x ≠ P ζ) →
                    wind (fun t => e2 (L t)) (e2 ζ) = 1 :=
  by
  have hh := A.h_pos
  obtain ⟨ε, hε, hεh, hεε⟩ : ∃ ε > 0, ε < h / 2 ∧ ε ≤ ε₀ :=
    ⟨min ε₀ (h / 4), by positivity, (min_le_right _ _).trans_lt (by linarith),
      min_le_left _ _⟩
  obtain ⟨O, o1, o2, o3⟩ := A.onto ε hε
  obtain ⟨φ, Θ, X⟩ := hR K C.cpt C.conn C.full C.ntr
  obtain ⟨φ', Θ', X'⟩ := hR K' C'.cpt C'.conn C'.full C'.ntr
  obtain ⟨ρ, hρ, hfar⟩ :=
    X.far (hf.continuousOn.isOpen_inter_preimage isOpen_ball o1) fun x hx =>
      ⟨hK hx, o2 (hfK hx)⟩
  set l : ℝ → ℂ := fun t => (ρ / 2 : ℝ) - 2 * π * I * t with hl
  have lr : ∀ t, (l t).re = ρ / 2 := fun t => by simp [hl]
  have ln : ∀ t, 1 < ‖exp (l t)‖ ∧ ‖exp (l t)‖ < Real.exp ρ := fun t => by
    rw [Complex.norm_exp, lr, Real.one_lt_exp_iff, Real.exp_lt_exp];
    constructor <;> linarith
  set c₁ : ℝ → ℂ := fun t => φ (exp (l t)) with hc₁
  have cc : ContinuousOn c₁ (Icc 0 1) :=
    X.φ_diff.continuousOn.comp (by fun_prop) fun t _ => (ln t).1
  have ccl : c₁ 0 = c₁ 1 := by
    simp only [hc₁, hl]; congr 1; rw [exp_sub, exp_sub]; simp [exp_two_pi_mul_I]
  have cm : ∀ t, c₁ t ∈ ball (0 : ℂ) 1 ∩ f ⁻¹' O := fun t => hfar _ (ln t).1 (ln t).2
  have cK : ∀ t, c₁ t ∉ K := fun t => X.φ_notMem _ (ln t).1
  have hLL : Annul.LogLoop φ c₁ l :=
    ⟨by fun_prop, fun t _ => by rw [lr]; linarith, fun t _ => rfl⟩
  have w1 : wind c₁ x₀ = -1 := by
    have h1 := hLL.wind X ccl hx
    refine mul_left_cancel₀ two_pi_I_ne ?_
    rw [← h1]; simp only [hl]; push_cast; ring
  have w2 : wind (fun t => f (c₁ t)) (f x₀) = -1 := by
    rw [wind_comp hf (mem_ball1.1 (hK hx)) hx1 hx2 cc
        (fun t _ => ⟨mem_ball1.1 (cm t).1, fun e => cK t (e ▸ hx)⟩) ccl,
      w1]
  obtain ⟨M, m1, m2, m3⟩ := FunnelFacts.AC_turn A X' hd hKY (hfK hx)
  obtain ⟨L₁, l1, l2, l3, l4, l5⟩ :=
    low_loop F hY (fun z hz w hw e => A.inj_half hz hw e) (q := f x₀) (ω := -1)
      (by norm_num) (M := fun z => -(2 * π * I) * M z) (continuousOn_const.mul m1) m2
      (fun z hz => by rw [m3 z hz]; ring) (hf.continuousOn.comp cc fun t _ => (cm t).1)
      (by simp only [Function.comp, ccl]) hεh
      (fun t _ =>
        by
        obtain ⟨z, z1, z2, z3⟩ :=
          o3 (f (c₁ t)) (cm t).2 fun h1 => disjoint_left.1 hd h1 (hfm ⟨(cm t).1, cK t⟩)
        exact ⟨z, z1, z2, z3⟩)
      w2
  obtain ⟨L, a1, a2, a3, a4, a5⟩ :=
    carry F hY (hf.continuousOn.mono sdiff_subset) hfm
      (htpy hR C hK cc hc ccl hc1 (fun t _ => ⟨mem_ball1.1 (cm t).1, cK t⟩) hcm hx
        (by rw [w1, hw]))
      l1 l2 l3 l4
  exact
    ⟨L, a1, a2, a3, a4, fun ζ hζ hζε hom => by
      rw [a5 ζ hζ hom]
      exact wind_low l1 l4 fun t ht => (l5 t ht).trans_le (hεε.trans hζε)⟩

/-! ## 6. The outer end -/

lemma out_low {Y : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (B : AF Y (outF (ball 0 1)) P h) {C : Set ℂ}
    (h1 : C ⊆ ball 0 1) (h2 : IsCompact C) : ∃ ε > 0, ∀ z ∈ S h, z.im < ε → P z ∉ C :=
  B.low Cᶜ ⟨C, h1, h2, Subset.rfl⟩

/--
the lower part of the outer annular cover is a neighborhood of the unit circle
-/
lemma outer_ball {𝒦 : Set ℂ} {h : ℝ} {P : ℂ → ℂ}
    (B : AF (ball 0 1 \ 𝒦) (outF (ball 0 1)) P h) (hk : IsCompact 𝒦)
    (hks : 𝒦 ⊆ ball 0 1) {t : ℝ} (ht0 : 0 < t) (ht : t < h) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ v : ℂ, r < ‖v‖ → ‖v‖ < 1 → ∃ z ∈ S t, P z = v :=
  by
  have hY : IsOpen (ball 0 1 \ 𝒦) := isOpen_ball.sdiff hk.isClosed
  have hΓ : IsCompact (P '' {z | t ≤ z.im ∧ z.im ≤ t}) :=
    compact_band B.diff.continuousOn B.period ht0 ht
  have hΓU : P '' {z | t ≤ z.im ∧ z.im ≤ t} ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩;
    exact (B.maps ⟨ht0.trans_le hz.1, hz.2.trans_lt ht⟩).1
  obtain ⟨r, r1, r2, r3⟩ :=
    CoreA.compact_rad (hk.union hΓ) (union_subset hks hΓU)
  have hr0 : 0 < r := by linarith
  refine ⟨r, hr0, r2, ?_⟩
  have hA :=
    QcCompo.shell_conn 0 (isPreconnected_Ioo (a := r) (b := 1)) fun x hx =>
      (hr0.trans hx.1).le
  have o1 : IsOpen (P '' S t) := CoreA.image_open B (isOpen_S t) (S_mono ht.le)
  have o2 : IsOpen ((ball 0 1 \ 𝒦) \ P '' {z | 0 < z.im ∧ z.im ≤ t}) :=
    CoreA.low_open B hY
      (fun w hw =>
        by
        obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 isOpen_ball w hw.1
        refine
          Filter.disjoint_iff.2
            ⟨(closedBall w (δ / 2))ᶜ,
              ⟨closedBall w (δ / 2),
                (closedBall_subset_ball (by linarith)).trans hδ,
                isCompact_closedBall _ _, Subset.rfl⟩,
              closedBall w (δ / 2), closedBall_mem_nhds _ (by linarith),
              disjoint_compl_left⟩)
      ht
  have key : {w : ℂ | ‖w - 0‖ ∈ Ioo r 1} ⊆ P '' S t :=
    by
    refine hA.subset_left_of_subset_union o1 o2 ?_ ?_ ?_
    · refine disjoint_left.2 ?_
      rintro x ⟨z, hz, hzx⟩ ⟨-, h2⟩
      exact h2 ⟨z, ⟨hz.1, hz.2.le⟩, hzx⟩
    · intro v hv
      have hv' : r < ‖v‖ ∧ ‖v‖ < 1 := by
        have : ‖v - 0‖ ∈ Ioo r 1 := hv
        rwa [sub_zero] at this
      have hnot : v ∉ 𝒦 ∪ P '' {z | t ≤ z.im ∧ z.im ≤ t} := fun h => by
        have := r3 _ h
        linarith
      by_cases h1 : v ∈ P '' {z | 0 < z.im ∧ z.im ≤ t}
      · obtain ⟨z, hz, he⟩ := h1
        rcases hz.2.lt_or_eq with h2 | h2
        · exact Or.inl ⟨z, ⟨hz.1, h2⟩, he⟩
        · exact absurd (Or.inr ⟨z, ⟨h2.ge, h2.le⟩, he⟩) hnot
      · exact Or.inr ⟨⟨mem_ball1.2 hv'.2, fun h => hnot (Or.inl h)⟩, h1⟩
    · obtain ⟨ε, hε, h1⟩ := out_low B (closedBall_subset_ball r2) (isCompact_closedBall _ _)
      set y := min (ε / 2) (t / 2) with hy
      have y0 : 0 < y := by positivity
      have yt : y < t := (min_le_right _ _).trans_lt (by linarith)
      have yε : y < ε := (min_le_left _ _).trans_lt (by linarith)
      have hzt : (y * I : ℂ) ∈ S t := by simpa using line_mem ⟨y0, yt⟩ 0
      have hz := S_mono ht.le hzt
      have h2 := h1 _ hz (by simpa using yε)
      refine ⟨P (y * I), ?_, _, hzt, rfl⟩
      change ‖P (y * I) - 0‖ ∈ Ioo r 1
      rw [sub_zero]
      exact ⟨by rwa [mem_closedBall_zero_iff, not_le] at h2, mem_ball1.1 (B.maps hz).1⟩
  intro v h1 h2
  exact key (show ‖v - 0‖ ∈ Ioo r 1 by rw [sub_zero]; exact ⟨h1, h2⟩)

/-- the outer end in the coordinate `1 / z` -/
lemma outer_AC {𝒦 : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (B : AF (ball 0 1 \ 𝒦) (outF (ball 0 1)) P h)
    (hi : ∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), P z = P w → ∃ n : ℤ, w = z + n)
    (hk : IsCompact 𝒦) (hks : 𝒦 ⊆ ball 0 1) (h0 : (0 : ℂ) ∈ 𝒦) :
    ∃ Y',
      AC (closedBall 0 1) Y' (fun z => (P z)⁻¹) h ∧
        Disjoint (closedBall (0 : ℂ) 1) Y' ∧ IsOpen (closedBall (0 : ℂ) 1 ∪ Y') :=
  by
  have hY : IsOpen (ball 0 1 \ 𝒦) := isOpen_ball.sdiff hk.isClosed
  have hh := B.h_pos
  obtain ⟨r, r0, r1, hr⟩ := outer_ball B hk hks (t := h / 4) (by linarith) (by linarith)
  have P0 : ∀ z ∈ S h, P z ≠ 0 := fun z hz e => (B.maps hz).2 (by rw [e]; exact h0)
  have Pn : ∀ z ∈ S h, ‖P z‖ < 1 := fun z hz => mem_ball1.1 (B.maps hz).1
  have Ph : ∀ z ∈ S h, HasDerivAt P (deriv P z) z := fun z hz =>
    (B.diff.differentiableAt ((isOpen_S h).mem_nhds hz)).hasDerivAt
  set R : ℂ → ℂ := fun z => (P z)⁻¹ with hRd
  have Rh : ∀ z ∈ S h, HasDerivAt R (-deriv P z / P z ^ 2) z := fun z hz =>
    (Ph z hz).fun_inv (P0 z hz)
  have Rn : ∀ z ∈ S h, 1 < ‖R z‖ := fun z hz => by
    rw [hRd]; beta_reduce; rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 (P0 z hz))).2 (Pn z hz)
  set Y' : Set ℂ := {w | 1 < ‖w‖} ∩ (fun w => w⁻¹) ⁻¹' (ball 0 1 \ 𝒦) with hY'
  have invm : ∀ w ∈ {w : ℂ | 1 < ‖w‖}, w⁻¹ ∈ ball (0 : ℂ) 1 ∧ w ≠ 0 := fun w hw =>
    by
    have h1 : (0 : ℝ) < ‖w‖ := one_pos.trans hw
    exact
      ⟨by rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw,
        norm_pos_iff.1 h1⟩
  have hinv : ContinuousOn (fun w : ℂ => w⁻¹) {w | 1 < ‖w‖} := fun w hw =>
    (continuousAt_inv₀ (invm w hw).2).continuousWithinAt
  have hY'o : IsOpen Y' :=
    hinv.isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm) hY
  have hon :
    ∀ t, 0 < t → t < h → ∃ r : ℝ, 1 < r ∧ ∀ w : ℂ, ‖w‖ < r → 1 < ‖w‖ → ∃ z ∈ S t, R z = w :=
    fun t t0 th => by
    obtain ⟨r, r0, r1, hr⟩ := outer_ball B hk hks t0 th
    refine ⟨r⁻¹, (one_lt_inv₀ r0).2 r1, fun w h1 h2 => ?_⟩
    obtain ⟨z, hz, he⟩ :=
      hr w⁻¹ (by rw [norm_inv]; exact (lt_inv_comm₀ (one_pos.trans h2) r0).1 h1)
        (mem_ball1.1 (invm w h2).1)
    exact ⟨z, hz, by simp only [hRd, he, inv_inv]⟩
  have Rm : MapsTo R (S h) Y' := fun z hz =>
    ⟨Rn z hz, by rw [mem_preimage]; simp only [hRd]; rw [inv_inv]; exact B.maps hz⟩
  have hdis : Disjoint (closedBall (0 : ℂ) 1) Y' :=
    disjoint_left.2 fun w h1 h2 => absurd (mem_closedBall_zero_iff.1 h1) (not_le.2 h2.1)
  refine
    ⟨Y',
      ⟨hh, fun z hz => (Rh z hz).differentiableAt.differentiableWithinAt, Rm, fun z hz =>
        ?_, fun z hz => by simp only [hRd]; rw [B.period z hz], fun w hw => ?_,
        fun D hD g hg hgm y₀ hy a ha hPa => ?_, fun O hO hKO => ?_,
        ⟨h / 2, by linarith, fun z hz w hw h1 h2 e =>
          hi z ⟨hz.1, h1⟩ w ⟨hw.1, h2⟩ (inv_injective e)⟩,
        fun t ht => ?_⟩,
      hdis, ?_⟩
  · rw [(Rh z hz).deriv];
    exact div_ne_zero (neg_ne_zero.2 (B.deriv_ne z hz)) (pow_ne_zero _ (P0 z hz))
  · obtain ⟨z, hz, he⟩ := B.surj _ hw.2
    exact ⟨z, hz, by simp only [hRd]; rw [he, inv_inv]⟩
  · obtain ⟨G, G1, G2, G3, G4⟩ :=
      af_lift B hY hD (g := fun y => (g y)⁻¹) (hinv.comp hg fun y hy => (hgm hy).1)
        (fun y hy => (hgm hy).2) hy ha (by simp only [← hPa, hRd, inv_inv])
    exact ⟨G, G1, G2, fun y hy => by simp only [hRd]; rw [G3 y hy, inv_inv], G4⟩
  · obtain ⟨η, hη, h1⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO hKO
    rw [thickening_closedBall hη zero_le_one] at h1
    have hs : (1 + η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    obtain ⟨ε, hε, h2⟩ := out_low B (closedBall_subset_ball hs) (isCompact_closedBall _ _)
    refine ⟨ε, hε, fun z hz hzε => h1 ?_⟩
    have h3 : (1 + η)⁻¹ < ‖P z‖ := by
      by_contra! h4; exact h2 z hz hzε (mem_closedBall_zero_iff.2 h4)
    rw [mem_ball_zero_iff]; simp only [hRd]; rw [norm_inv, add_comm]
    exact inv_lt_of_inv_lt₀ (by linarith) h3
  · obtain ⟨r', r1', hr'⟩ :=
      hon (min t (h / 2)) (by positivity) ((min_le_right _ _).trans_lt (by linarith))
    refine ⟨ball 0 r', isOpen_ball, closedBall_subset_ball r1', fun w hw hw1 => ?_⟩
    obtain ⟨z, hz, he⟩ :=
      hr' w (mem_ball_zero_iff.1 hw) (by rwa [mem_closedBall_zero_iff, not_le] at hw1)
    exact
      ⟨z, S_mono ((min_le_right _ _).trans (by linarith)) hz,
        hz.2.trans_le (min_le_left _ _), he⟩
  · obtain ⟨r', r1', hr'⟩ := hon (h / 2) (by linarith) (by linarith)
    have e : closedBall (0 : ℂ) 1 ∪ Y' = ball 0 r' ∪ Y' :=
      by
      refine
        Subset.antisymm (union_subset_union_left _ (closedBall_subset_ball r1'))
          (union_subset (fun w hw => ?_) subset_union_right)
      by_cases h1 : ‖w‖ ≤ 1
      · exact Or.inl (mem_closedBall_zero_iff.2 h1)
      · obtain ⟨z, hz, rfl⟩ := hr' w (mem_ball_zero_iff.1 hw) (not_le.1 h1)
        exact Or.inr (Rm (S_mono (by linarith) hz))
    rw [e]; exact isOpen_ball.union hY'o

lemma deriv_mob_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : deriv (mob a) z ≠ 0 :=
  Koebe.deriv_ne_zero_of_injOn isOpen_ball (differentiableOn_mob ha)
    (fun x hx y hy e => by
      rw [← mob_mob_neg ha (mem_ball1.1 hx), e, mob_mob_neg ha (mem_ball1.1 hy)])
    (mem_ball1.2 hz)

/-- the outer cover in the coordinate `mob (-q)` -/
lemma af_mob {𝒦 : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (B : AF (ball 0 1 \ 𝒦) (outF (ball 0 1)) P h)
    (hks : 𝒦 ⊆ ball 0 1) {q : ℂ} (hq : ‖q‖ < 1) :
    AF (ball 0 1 \ mob (-q) '' 𝒦) (outF (ball 0 1)) (fun z => mob (-q) (P z)) h :=
  by
  have hq' := norm_neg_lt hq
  have Pn : ∀ z ∈ S h, ‖P z‖ < 1 := fun z hz => mem_ball1.1 (B.maps hz).1
  have b1 : ∀ {w}, ‖w‖ < 1 → mob q (mob (-q) w) = w := fun h => mob_neg_mob hq h
  have b2 : ∀ {w}, ‖w‖ < 1 → mob (-q) (mob q w) = w := fun h => mob_mob_neg hq h
  have hY : ∀ {w}, w ∈ ball (0 : ℂ) 1 \ mob (-q) '' 𝒦 → mob q w ∈ ball (0 : ℂ) 1 \ 𝒦 :=
    fun {w} hw => ⟨mapsTo_mob hq hw.1, fun h => hw.2 ⟨_, h, b2 (mem_ball1.1 hw.1)⟩⟩
  refine
    ⟨B.h_pos, (differentiableOn_mob hq').comp B.diff fun z hz => (B.maps hz).1, fun z hz =>
      ⟨mapsTo_mob hq' (B.maps hz).1, ?_⟩, fun z hz => ?_, fun z hz => by
      simp only [B.period z hz], fun y hy => ?_, fun C h1 h2 g h3 h4 y₀ h5 a h6 h7 => ?_,
      fun O ⟨C, h1, h2, h3⟩ => ?_, ?_⟩
  · rintro ⟨w, hw, he⟩
    have := congrArg (mob q) he
    rw [b1 (mem_ball1.1 (hks hw)), b1 (Pn z hz)] at this
    exact (B.maps hz).2 (this ▸ hw)
  · have k1 :=
      ((differentiableOn_mob hq').differentiableAt
          (isOpen_ball.mem_nhds (B.maps hz).1)).hasDerivAt
    have k2 := (B.diff.differentiableAt ((isOpen_S h).mem_nhds hz)).hasDerivAt
    have e : deriv (fun z => mob (-q) (P z)) z = _ := (k1.comp z k2).deriv
    rw [e]; exact mul_ne_zero (deriv_mob_ne hq' (Pn z hz)) (B.deriv_ne z hz)
  · obtain ⟨z, hz, e⟩ := B.surj _ (hY hy)
    exact ⟨z, hz, by simp only [e, b2 (mem_ball1.1 hy.1)]⟩
  · obtain ⟨G, g1, g2, g3, g4⟩ :=
      B.lift C h1 h2 (fun y => mob q (g y))
        ((differentiableOn_mob hq).comp h3 fun y hy => (h4 hy).1) (fun y hy => hY (h4 hy))
        y₀ h5 a h6 (by simp only [← h7, b1 (Pn a h6)])
    exact ⟨G, g1, g2, fun y hy => by simp only [g3 y hy, b2 (mem_ball1.1 (h4 hy).1)], g4⟩
  · obtain ⟨ε, hε, h4⟩ :=
      out_low B (C := mob q '' C) (by rintro _ ⟨w, hw, rfl⟩; exact mapsTo_mob hq (h1 hw))
        (h2.image_of_continuousOn ((differentiableOn_mob hq).continuousOn.mono h1))
    exact ⟨ε, hε, fun z hz hz' => h3 fun h5 => h4 z hz hz' ⟨_, h5, b1 (Pn z hz)⟩⟩
  · obtain ⟨ε, hε, h1⟩ := B.inj
    refine ⟨ε, hε, fun z hz w hw h2 h3 e => h1 z hz w hw h2 h3 ?_⟩
    have := congrArg (mob q) e
    rwa [b1 (Pn z hz), b1 (Pn w hw)] at this

/-- the curves of the outer cover wind once about the points of `𝒦` -/
lemma outer_log {𝒦 : Set ℂ} {h : ℝ} {P : ℂ → ℂ}
    (B : AF (ball 0 1 \ 𝒦) (outF (ball 0 1)) P h)
    (hi : ∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), P z = P w → ∃ n : ℤ, w = z + n)
    (hk : IsCompact 𝒦) (hks : 𝒦 ⊆ ball 0 1) {q : ℂ} (hq : q ∈ 𝒦) :
    ∃ M : ℂ → ℂ,
      ContinuousOn M (S h) ∧
        (∀ z ∈ S h, exp (M z) = P z - q) ∧ ∀ z ∈ S h, M (z + 1) = M z + 2 * π * I * 1 :=
  by
  have hq1 := mem_ball1.1 (hks hq)
  have hq' := norm_neg_lt hq1
  have Pn : ∀ z ∈ S h, ‖P z‖ < 1 := fun z hz => mem_ball1.1 (B.maps hz).1
  have B' := af_mob B hks hq1
  obtain ⟨Y', C, d1, d2⟩ :=
    outer_AC B'
      (fun z hz w hw e =>
        hi z hz w hw
          (by
            have hh := B.h_pos
            have := congrArg (mob q) e
            rwa [mob_neg_mob hq1 (Pn z (S_mono (by linarith) hz)),
              mob_neg_mob hq1 (Pn w (S_mono (by linarith) hw))] at this))
      (hk.image_of_continuousOn ((differentiableOn_mob hq').continuousOn.mono hks))
      (by rintro _ ⟨w, hw, rfl⟩; exact mapsTo_mob hq' (hks hw)) ⟨q, hq, by simp [mob]⟩
  obtain ⟨F, f1, f2, f3⟩ := FunnelFacts.AC_turn C CoreA.ext_ball d1 d2 (q := 0) (by simp)
  have f2 : ∀ z ∈ S h, exp (-(2 * π * I) * F z) = (mob (-q) (P z))⁻¹ - 0 := f2
  set Q : ℂ → ℂ := fun z => mob (-q) (P z) with hQ
  have Qm : MapsTo Q (S h) (ball 0 1) := fun z hz => (B'.maps hz).1
  have hj : InjOn (mob q) (ball 0 1) := fun x hx y hy e => by
    rw [← mob_mob_neg hq1 (mem_ball1.1 hx), e, mob_mob_neg hq1 (mem_ball1.1 hy)]
  have hD : DifferentiableOn ℂ (dslope (mob q) 0) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).2
      (differentiableOn_mob hq1)
  have h0 : ∀ z ∈ ball (0 : ℂ) 1, dslope (mob q) 0 z ≠ 0 := fun z hz =>
    by
    rcases eq_or_ne z 0 with rfl | hne
    · rw [dslope_same]; exact deriv_mob_ne hq1 (by simp)
    · rw [dslope_of_ne _ hne, slope_def_field]
      exact
        div_ne_zero (sub_ne_zero.2 fun h => hne (hj hz (mem_ball_self one_pos) h))
          (sub_ne_zero.2 hne)
  obtain ⟨l, -, h1, h2⟩ := Koebe.exists_log hD h0
  have hD0 := h0 0 (mem_ball_self one_pos)
  refine
    ⟨fun z => 2 * π * I * F z + (l (Q z) + log (dslope (mob q) 0 0)), ?_, fun z hz => ?_,
      fun z hz => ?_⟩
  · exact
      (continuousOn_const.mul f1).add
        (((show ContinuousOn l (ball 0 1) from fun z hz =>
                  (h1 z hz).continuousAt.continuousWithinAt).comp
              B'.diff.continuousOn Qm).add
          continuousOn_const)
  · have e1 : exp (2 * π * I * F z) = Q z := by
      rw [← inv_inj, ← Complex.exp_neg,
        show -(2 * π * I * F z) = -(2 * π * I) * F z by ring, f2 z hz, sub_zero]
    rw [exp_add, exp_add, h2 _ (Qm hz), exp_log hD0, div_mul_cancel₀ _ hD0, e1]
    have := sub_smul_dslope (mob q) 0 (Q z)
    rw [smul_eq_mul, sub_zero, mob_zero] at this
    rw [this, hQ]; beta_reduce; rw [mob_neg_mob hq1 (Pn z hz)]
  · have : Q (z + 1) = Q z := B'.period z hz
    simp only [this, f3 z hz]; ring

/--
**A closed curve near the outer end.** A curve in the disk without the continuum `X ⊇ 𝒦` that
winds once around `X` has a closed lift to the outer strip of `𝒦`.
-/
theorem turn_out (hR : Annul.ExtRiemann) {𝒦 X : Set ℂ} {h : ℝ} {P : ℂ → ℂ}
    (B : AF (ball 0 1 \ 𝒦) (outF (ball 0 1)) P h)
    (hi : ∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), P z = P w → ∃ n : ℤ, w = z + n)
    (hk : IsCompact 𝒦) (hkX : 𝒦 ⊆ X) (CX : Cont X) (hX : X ⊆ ball 0 1) {q : ℂ} (hq : q ∈ 𝒦)
    {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (hc1 : c 0 = c 1)
    (hcm : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ < 1 ∧ c t ∉ X) (hw : wind c q = 1) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ∃ L : ℝ → ℂ,
      ContinuousOn L (Icc 0 1) ∧
        MapsTo L (Icc 0 1) (S h) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, P (L t) = c t) ∧
            L 1 = L 0 + 1 ∧
              ∀ ζ ∈ S h, ε₀ ≤ ζ.im → P ζ ∈ X → wind (fun t => e2 (L t)) (e2 ζ) = 1 :=
  by
  have hh := B.h_pos
  have hY : IsOpen (ball 0 1 \ 𝒦) := isOpen_ball.sdiff hk.isClosed
  obtain ⟨ε, hε, hεh, hεε⟩ : ∃ ε > 0, ε < h / 2 ∧ ε ≤ ε₀ :=
    ⟨min ε₀ (h / 4), by positivity, (min_le_right _ _).trans_lt (by linarith),
      min_le_left _ _⟩
  obtain ⟨r, r0, r1, hr⟩ := outer_ball B hk (hkX.trans hX) hε (by linarith)
  obtain ⟨r', r0', r1', hr'⟩ := exists_rad CX.cpt hX
  set ρ : ℝ := (1 + max r r') / 2 with hρ
  have m1 := max_lt r1 r1'
  have ρ1 : ρ < 1 := by linarith
  have ρr : r < ρ := by have := le_max_left r r'; linarith
  have ρr' : r' < ρ := by have := le_max_right r r'; linarith
  have ρ0 : 0 < ρ := r0.trans ρr
  set c₁ : ℝ → ℂ := fun t => ρ * exp (2 * π * I * t) with hc₁
  have cn : ∀ t, ‖c₁ t‖ = ρ := fun t => by
    simp only [hc₁]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ρ0.le, Complex.norm_exp]; simp
  have cc : ContinuousOn c₁ (Icc 0 1) := by fun_prop
  have ccl : c₁ 0 = c₁ 1 := by simp [hc₁, exp_two_pi_mul_I]
  have cX : ∀ t, c₁ t ∉ X := fun t h => by have := hr' _ h; rw [cn] at this; linarith
  have w1 : wind c₁ q = 1 :=
    by
    have h0 : wind c₁ 0 = 1 :=
      wind_of (L := fun t => 2 * π * I * t + log ρ) (by fun_prop)
        (fun t _ => by
          rw [exp_add, exp_log (by exact_mod_cast ρ0.ne')]
          simp only [hc₁]
          ring)
        (by push_cast; ring)
    rw [← h0]
    refine
      wind_const cc ccl (convex_ball (0 : ℂ) ρ).isPreconnected (fun x hx t _ e => ?_)
        (mem_ball_zero_iff.2 ((hr' q (hkX hq)).trans ρr')) (mem_ball_self ρ0)
    rw [mem_ball_zero_iff, ← e, cn] at hx; exact lt_irrefl _ hx
  obtain ⟨M, m1, m2, m3⟩ := outer_log B hi hk (hkX.trans hX) hq
  obtain ⟨L₁, l1, l2, l3, l4, l5⟩ :=
    low_loop B hY hi (q := q) (ω := 1) one_ne_zero m1 m2 m3 cc ccl hεh
      (fun t _ =>
        by
        obtain ⟨z, z1, z2⟩ := hr (c₁ t) (by rw [cn]; exact ρr) (by rw [cn]; exact ρ1)
        exact ⟨z, S_mono (by linarith) z1, z1.2, z2⟩)
      w1
  obtain ⟨L, a1, a2, a3, a4, a5⟩ :=
    carry B hY (R := ball 0 1 \ X) (f := fun x => x) continuousOn_id
      (fun x hx => ⟨hx.1, fun h => hx.2 (hkX h)⟩)
      (htpy hR CX hX cc hc ccl hc1 (fun t _ => ⟨by rw [cn]; exact ρ1, cX t⟩) hcm (hkX hq)
        (by rw [w1, hw]))
      l1 l2 l3 l4
  exact
    ⟨L, a1, a2, a3, a4, fun ζ hζ hζε hom => by
      rw [a5 ζ hζ fun x hx e => hx.2 (e ▸ hom)]
      exact wind_low l1 l4 fun t ht => (l5 t ht).trans_le (hεε.trans hζε)⟩

end MLC.Pt
