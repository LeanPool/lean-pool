/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonE
public import LeanPool.MandelbrotLocalConnectivity.CanonB

/-!
# Canonical weighted arc diagrams, part F: cells and the area inequality

This replaces Sections 4 to 6 of `notes-canonical-diagram.md` (nets, half balls) by explicit parts
of the Voronoi cells of the ends. A point of the strip `S (h e)` is in the cell of the end `e`
when its
angle is smaller than that of all its images under nontrivial lifts. Good arcs are those with `β <
3`; every pair of intervals of width `> 2` is good (part H).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.CanonProof
open MLC.Funnel MLC.Surf

/-! ## The length of an ideal interval -/

lemma Cf.symm {P P' : ℂ → ℂ} {h h' : ℝ} {T T' : ℂ → ℂ} {a b c d : ℝ} (C : Cf h h' T a b c d)
    (L : Lift P P' h h' T T') : Cf h' h T' d (-b) (-c) a :=
  by
  have hα := C.α_pos; have hβ := C.β_lt; have hγ := C.γ_pos; have hdet := C.det
  have had : a * d < 0 := by linarith
  have hbc : b * c < 0 := by linarith
  have h1 : 0 < a * b := by
    have := mul_pos_of_neg_of_neg hα hbc
    exact pos_of_mul_pos_left (by linarith : 0 < a * b * c ^ 2) (sq_nonneg c)
  have h2 : 0 < c * d := by
    have := mul_pos_of_neg_of_neg hα had
    exact pos_of_mul_pos_left (by linarith : 0 < c * d * a ^ 2) (sq_nonneg a)
  exact ⟨C.toMob.inv L, C.hh', C.hh, by linarith, by linarith, by linarith⟩

namespace Arc
variable {ι : Type*} {P : ι → ℂ → ℂ} {h : ι → ℝ}

/--
`|J| / h`, the length of the ideal interval over the height of the strip; the hyperbolic length of
the associated segment is `π` times this
-/
noncomputable def ell (a : Arc P h) : ℝ :=
  (volume a.J).toReal / h a.e

lemma ell_cf {a : Arc P h} {x b c d : ℝ} (C : Cf (h a.e) (h a.f) a.T x b c d) :
    0 < a.ell ∧ -(x * d + b * c) = 1 + 2 / (Real.exp (π * a.ell) - 1) :=
  by
  have h1 := C.α_pos; have h2 := C.β_lt; have hh := C.hh; have hp := Real.pi_pos
  have p1 : 0 < (-(x * d + b * c) - 1) / (-2 * (x * c)) :=
    div_pos (by linarith) (by linarith)
  have p2 : 0 < (-(x * d + b * c) + 1) / (-2 * (x * c)) :=
    div_pos (by linarith) (by linarith)
  have p3 : 1 < (-(x * d + b * c) + 1) / (-(x * d + b * c) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have e1 :
    ((-(x * d + b * c) + 1) / (-2 * (x * c))) / ((-(x * d + b * c) - 1) / (-2 * (x * c))) =
      (-(x * d + b * c) + 1) / (-(x * d + b * c) - 1) :=
    div_div_div_cancel_right₀ (by linarith) _ _
  have e2 : π * a.ell = Real.log ((-(x * d + b * c) + 1) / (-(x * d + b * c) - 1)) :=
    by
    have h3 := Real.log_pos p3
    rw [← e1, Real.log_div p2.ne' p1.ne'] at h3 ⊢
    rw [ell, J, C.Jv_eq a.L.m, Real.volume_Ioo, ← mul_sub,
      ENNReal.toReal_ofReal (by positivity)]
    field_simp
  constructor
  · exact pos_of_mul_pos_right (by rw [e2]; exact Real.log_pos p3) hp.le
  · rw [e2, Real.exp_log (by linarith)]
    have : -(x * d + b * c) - 1 ≠ 0 := by linarith
    generalize -(x * d + b * c) = β at *
    field_simp; ring

section
variable {Y : Set ℂ} {F : ι → Filter ℂ} (H : Sys Y F P h)
include H

lemma ell_pos (a : Arc P h) : 0 < a.ell := by
  obtain ⟨_, _, _, _, C⟩ := H.cf a.L a.N; exact (ell_cf C).1

lemma ell_rev (a : Arc P h) : (a.rev H.pos).ell = a.ell :=
  by
  obtain ⟨x, b, c, d, C⟩ := H.cf a.L a.N
  obtain ⟨h1, h2⟩ := ell_cf C
  obtain ⟨h3, h4⟩ := ell_cf (a := a.rev H.pos) (C.symm a.L)
  have hp := Real.pi_pos
  have k1 : 0 < Real.exp (π * a.ell) - 1 := by
    have := Real.one_lt_exp_iff.2 (mul_pos hp h1); linarith
  have k2 : 0 < Real.exp (π * (a.rev H.pos).ell) - 1 := by
    have := Real.one_lt_exp_iff.2 (mul_pos hp h3); linarith
  have h5 : 2 / (Real.exp (π * a.ell) - 1) = 2 / (Real.exp (π * (a.rev H.pos).ell) - 1) :=
    by linarith
  rw [div_eq_div_iff k1.ne' k2.ne'] at h5
  have h6 : Real.exp (π * (a.rev H.pos).ell) = Real.exp (π * a.ell) := by linarith
  exact mul_left_cancel₀ hp.ne' (Real.exp_injective h6)

omit H in
lemma Eqv.ell {a b : Arc P h} (E : a.Eqv b) : a.ell = b.ell := by
  obtain ⟨n, hn⟩ := E.J
  rw [Arc.ell, Arc.ell, E.1]
  have : a.J = (fun x : ℝ => x + n) ⁻¹' b.J := by ext x; exact (hn x).symm
  rw [this, measure_preimage_add_right]

lemma Rel.ell {a b : Arc P h} (E : a.Rel H.pos b) : a.ell = b.ell := by
  rcases E with E | E
  · exact E.ell
  · rw [E.ell, ell_rev H]
end

/-- a good arc: `β < 3` -/
def Good (a : Arc P h) : Prop := 2 < Real.exp (π * a.ell)

lemma good_iff {a : Arc P h} {x b c d : ℝ} (C : Cf (h a.e) (h a.f) a.T x b c d) :
    a.Good ↔ -(x * d + b * c) < 3 :=
  by
  obtain ⟨h1, h2⟩ := ell_cf C
  have k1 : 0 < Real.exp (π * a.ell) - 1 := by
    have := Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos h1); linarith
  rw [Good, h2]
  constructor
  · intro h3
    have : 2 / (Real.exp (π * a.ell) - 1) < 2 := by rw [div_lt_iff₀ k1]; linarith
    linarith
  · intro h3
    have : 2 / (Real.exp (π * a.ell) - 1) < 2 := by linarith
    rw [div_lt_iff₀ k1] at this; linarith

end Arc

/-! ## Cells -/

namespace Cf
variable {h h' : ℝ} {T : ℂ → ℂ} {a b c d : ℝ} (C : Cf h h' T a b c d)
include C

lemma cell_out (hm : MapsTo T (S h) (S h')) {z : ℂ} (hz : z ∈ S h)
    (hc : -Real.cos (th h z) < 1 / 2) (ho : z.re ∉ Jv h h' T ∨ 5 ≤ 3 * -(a * d + b * c)) :
    th h z < th h' (T z) := by
  refine C.cell hm hz ?_
  have h1 := C.α_pos; have h2 := C.γ_pos; have h3 := C.β_lt; have h4 := C.disc
  have e1 := Real.exp_pos (tt h z)
  have e2 := Real.exp_pos (-tt h z)
  have h5 : (1 - (a * d + b * c)) * -Real.cos (th h z) < (1 - (a * d + b * c)) * (1 / 2) :=
    mul_lt_mul_of_pos_left hc (by linarith)
  refine h5.trans_le ?_
  rcases ho with ho | ho
  · rw [C.mem_Jv hm, not_lt] at ho
    change
      a * c * Real.exp (tt h z) - (a * d + b * c) + b * d * Real.exp (-tt h z) ≤ 0 at ho
    linarith
  · have e3 : Real.exp (tt h z) * Real.exp (-tt h z) = 1 := by rw [← Real.exp_add]; simp
    set X := -(a * c) * Real.exp (tt h z) + -(b * d) * Real.exp (-tt h z) with hX
    have hX0 : 0 < X := add_pos (mul_pos (by linarith) e1) (mul_pos (by linarith) e2)
    have h6 : (a * d + b * c) ^ 2 - 1 ≤ X ^ 2 :=
      by
      have :
        X ^ 2 - ((a * d + b * c) ^ 2 - 1) =
          (-(a * c) * Real.exp (tt h z) - -(b * d) * Real.exp (-tt h z)) ^ 2 :=
        by rw [h4, hX]; linear_combination (4 * (a * c) * (b * d)) * e3
      nlinarith [sq_nonneg (-(a * c) * Real.exp (tt h z) - -(b * d) * Real.exp (-tt h z))]
    refine le_of_sq_le_sq ?_ hX0.le |> fun h => h
    nlinarith

lemma cell_in (hm : MapsTo T (S h) (S h')) {z : ℂ} (hz : z ∈ S h)
    (hc : -Real.cos (th h z) < gf h a b c d z.re) : th h z < th h' (T z) :=
  by
  refine C.cell hm hz ?_
  have h3 := C.β_lt
  have h5 := C.gf_pos z.re
  have e :
    2 * -(a * d + b * c) * gf h a b c d z.re =
      -(a * c) * Real.exp (tt h z) + -(b * d) * Real.exp (-tt h z) :=
    by rw [gf, tt, mul_div_cancel₀ _ (by linarith)]
  rw [← e]
  have h6 :
    (1 - (a * d + b * c)) * -Real.cos (th h z) <
      (1 - (a * d + b * c)) * gf h a b c d z.re :=
    mul_lt_mul_of_pos_left hc (by linarith)
  nlinarith

end Cf

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}

/-- `z` lies in the cell of the end `e` -/
def Cell (P : ι → ℂ → ℂ) (h : ι → ℝ) (e : ι) (z : ℂ) : Prop :=
  ∀ f T T', Lift (P e) (P f) (h e) (h f) T T' → Nt (h e) (h f) T → th (h e) z < th (h f) (T z)

variable (H : Sys Y F P h)
include H

lemma cell_meet {e f : ι} {z w : ℂ} (hz : z ∈ S (h e)) (hw : w ∈ S (h f))
    (c1 : Cell P h e z) (c2 : Cell P h f w) (he : P e z = P f w) :
    e = f ∧ ∃ n : ℤ, w = z + n :=
  by
  obtain ⟨T, T', L, hT⟩ := (H.af e).exists_lift (H.af f) hz hw he
  rcases H.dich L with N | ⟨h1, n, hn⟩
  · have h1 := c1 f T T' L N
    have h2 := c2 e T' T L.symm (N.symm L (H.pos f))
    rw [hT] at h1; rw [← hT, L.l z hz, hT] at h2; exact absurd h1 (not_lt.2 h2.le)
  · exact ⟨h1, n, by rw [← hT, hn z hz]⟩

lemma cell_core {e : ι} {z : ℂ} (hz : z ∈ S (h e)) (c1 : Cell P h e z)
    (h1 : π / 2 < th (h e) z) (f : ι) : P e z ∉ P f '' S (h f / 2) :=
  by
  rintro ⟨w, hw, he⟩
  have hw' := half_sub (H.pos f) hw
  have h2 := ((th_half (H.pos f)).1 hw).2
  obtain ⟨T, T', L, hT⟩ := (H.af e).exists_lift (H.af f) hz hw' he.symm
  rcases H.dich L with N | ⟨h3, n, hn⟩
  · have := c1 f T T' L N
    rw [hT] at this; linarith
  · subst h3
    rw [← hT, hn z hz, th_add] at h2; linarith

lemma cell_good (a : Arc P h) {x b c d : ℝ} (C : Cf (h a.e) (h a.f) a.T x b c d) {z : ℂ}
    (hz : z ∈ Rg (h a.e) (h a.f) a.T x b c d) : Cell P h a.e z :=
  by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  intro g V V' M N'
  by_cases h5 : z.re ∈ Jv (h a.e) (h g) V
  · obtain ⟨h6, n, hn⟩ := H.same a.L a.N M N' h2 h5
    rw [hn z h1, th_add, ← h6]; exact C.cell_in a.L.m h1 h4
  · obtain ⟨a', b', c', d', C'⟩ := H.cf M N'
    exact C'.cell_out M.m h1 (h4.trans_le (C.gf_le ((C.mem_Jv a.L.m).1 h2).le)) (.inl h5)

lemma cell_bad {e : ι} {z : ℂ} (hz : z ∈ S (h e)) (hc : -Real.cos (th (h e) z) < 1 / 2)
    (hb : ∀ b : Arc P h, b.e = e → b.Good → z.re ∉ b.J) : Cell P h e z :=
  by
  intro g V V' M N'
  obtain ⟨a', b', c', d', C'⟩ := H.cf M N'
  let b : Arc P h := ⟨e, g, V, V', M, N'⟩
  refine C'.cell_out M.m hz hc ?_
  by_cases h1 : b.Good
  · exact .inl (hb b rfl h1)
  · rw [Arc.good_iff (a := b) C', not_lt] at h1; exact .inr (by linarith)
end

/-! ## The area inequality -/

/-- the area of the cell region over the ideal interval of an arc with `|J| / h = ℓ` -/
noncomputable def ang (l : ℝ) : ℝ :=
  2 * Real.arcsin (1 / √(3 * (1 + 2 / (Real.exp (π * l) - 1)) ^ 2 + 1))

lemma ang_nonneg (l : ℝ) : 0 ≤ ang l :=
  mul_nonneg zero_le_two (Real.arcsin_nonneg.2 (by positivity))

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}

/-- the core of `Y`, the complement of the half-strips of all ends -/
noncomputable def core (Y : Set ℂ) (P : ι → ℂ → ℂ) (h : ι → ℝ) : Set ℂ :=
  Y \ ⋃ e, P e '' S (h e / 2)

/-- the part of the cell of `e` over a set `X` of real parts -/
noncomputable def Rb (h : ℝ) (X : Set ℝ) : Set ℂ :=
  {z | z ∈ S h ∧ z.re ∈ X ∧ π / 2 < th h z ∧ -Real.cos (th h z) < 1 / 2}

lemma Rb_meas (h : ℝ) {X : Set ℝ} (hX : MeasurableSet X) : MeasurableSet (Rb h X) :=
  by
  have h1 : Continuous (th h) := by unfold th; fun_prop
  exact
    (isOpen_S h).measurableSet.inter
      ((hX.preimage measurable_re).inter
        ((isOpen_lt continuous_const h1).inter
            (isOpen_lt (Real.continuous_cos.comp h1).neg continuous_const)).measurableSet)

lemma Rb_area {h : ℝ} (hh : 0 < h) {X : Set ℝ} (hX : MeasurableSet X) :
    ENNReal.ofReal (π / h / 2) * volume X ≤ ∫⁻ z in Rb h X, dens h z :=
  by
  refine
    le_trans ?_
      (region_area (Rb_meas h hX) hh hX (f := fun _ => 1 / 2) (fun _ _ => by norm_num)
        (fun _ _ => by norm_num) fun x hx z e1 e2 e3 e4 =>
        ⟨e2, by rw [e1]; exact hx, e3, e4⟩)
  rw [setLIntegral_const]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hp := Real.pi_pos
  have h1 : √(1 - (1 / 2 : ℝ) ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  have h2 : 0 < √(1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  have h3 : (1 / 2 : ℝ) ≤ 1 / 2 / √(1 - (1 / 2 : ℝ) ^ 2) := by rw [le_div_iff₀ h2]; linarith
  calc
    π / h / 2 = π / h * (1 / 2) := by ring
    _ ≤ _ := by gcongr

variable (H : Sys Y F P h)
include H

/--
**The area inequality.** The cells of the ends contain disjoint regions over the intervals of a
family of inequivalent good arcs, and over the points that lie in no good interval.
-/
theorem total [Fintype ι] (hY : IsOpen Y) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∫⁻ z in core Y P h, ENNReal.ofReal (Cusp.lam Y z ^ 2) ≤ ENNReal.ofReal B)
    {κ : Type*} [Fintype κ] (A : κ → Arc P h) (hg : ∀ u, (A u).Good)
    (hA : ∀ u v, u ≠ v → ¬(A u).Eqv (A v)) {X : ι → Set ℝ} (hX : ∀ e, MeasurableSet (X e))
    (hX1 : ∀ e, X e ⊆ Ico 0 1)
    (hXb : ∀ e, ∀ x ∈ X e, ∀ b : Arc P h, b.e = e → b.Good → ∀ n : ℤ, x + n ∉ b.J) :
    ∑ u, ang (A u).ell + ∑ e, π / h e / 2 * (volume (X e)).toReal ≤ B :=
  by
  choose a b c d C using fun u => H.cf (A u).L (A u).N
  let R : κ ⊕ ι → Set ℂ :=
    Sum.elim (fun u => Rg (h (A u).e) (h (A u).f) (A u).T (a u) (b u) (c u) (d u)) fun e =>
      Rb (h e) (X e)
  let E : κ ⊕ ι → ι := Sum.elim (fun u => (A u).e) id
  have hR : ∀ t, MeasurableSet (R t) := by
    rintro (u | e)
    · exact (C u).Rg_meas (A u).L.m
    · exact Rb_meas _ (hX e)
  have hRS : ∀ t, R t ⊆ S (h (E t)) := by rintro (u | e) z hz <;> exact hz.1
  have hRt : ∀ t, ∀ z ∈ R t, π / 2 < th (h (E t)) z := by
    rintro (u | e) z hz <;> exact hz.2.2.1
  have hRc : ∀ t, ∀ z ∈ R t, Cell P h (E t) z :=
    by
    rintro (u | e) z hz
    · exact cell_good H (A u) (C u) hz
    · exact
        cell_bad H hz.1 hz.2.2.2 fun b h1 h2 => by
          simpa using
            hXb e _ hz.2.1 b h1 h2
              0
                -- two points over one point of `Y`
  have key : ∀ s t, ∀ z ∈ R s, ∀ w ∈ R t, P (E s) z = P (E t) w → s = t ∧ z = w :=
    by
    intro s t z hz w hw he
    obtain ⟨h1, n, hn⟩ := cell_meet H (hRS s hz) (hRS t hw) (hRc s z hz) (hRc t w hw) he
    have hr : w.re = z.re + n := by rw [hn]; simp
    have hn0 : n = 0 → z = w := fun h => by rw [hn, h]; simp
    rcases s with u | e <;> rcases t with v | f
    · have h2 : z.re ∈ (A u).J := hz.2.1
      have h3 : z.re + n ∈ (A v).J := by rw [← hr]; exact hw.2.1
      have h4 := Arc.eqv_of_meet H h1 h2 h3
      have h5 : u = v := by by_contra hne; exact hA u v hne h4
      subst h5; exact ⟨rfl, hn0 (H.trans_disj (A u).L (A u).N h2 h3)⟩
    · exfalso
      refine hXb f _ hw.2.1 (A u) h1 (hg u) (-n) ?_
      rw [hr]; push_cast; rw [add_neg_cancel_right]; exact hz.2.1
    · exfalso
      refine hXb e _ hz.2.1 (A v) h1.symm (hg v) n ?_
      rw [← hr]; exact hw.2.1
    · obtain rfl : e = f := h1
      refine ⟨rfl, hn0 ?_⟩
      have h2 := hX1 e hz.2.1
      have h3 := hX1 e hw.2.1
      rw [hr] at h3
      have k1 : (n : ℝ) < 1 := by linarith [h2.1, h3.2]
      have k2 : (-1 : ℝ) < n := by linarith [h2.2, h3.1]
      have k3 : n < 1 := by exact_mod_cast k1
      have k4 : -1 < n := by exact_mod_cast k2
      omega
  have hinj : ∀ t, InjOn (P (E t)) (R t) := fun t z hz w hw he => (key t t z hz w hw he).2
  have hdis : Pairwise (Disjoint on fun t => P (E t) '' R t) := fun s t hst =>
    disjoint_left.2
      (by
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
        exact hst (key s t z hz w hw he.symm).1)
  have hsub : (⋃ t, P (E t) '' R t) ⊆ core Y P h :=
    iUnion_subset fun t => by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(H.af _).maps (hRS t hz), fun h1 => ?_⟩
      obtain ⟨f, h2⟩ := mem_iUnion.1 h1
      exact cell_core H (hRS t hz) (hRc t z hz) (hRt t z hz) f h2
  have h1 : ∑ t, ∫⁻ z in R t, dens (h (E t)) z ≤ ENNReal.ofReal B :=
    by
    refine le_trans (le_of_eq ?_) ((lintegral_mono_set hsub).trans hB)
    rw [lintegral_iUnion (fun t => (H.af _).meas_image (hR t) (hRS t) (hinj t)) hdis,
      tsum_fintype]
    exact
      Finset.sum_congr rfl fun t _ => ((H.af _).push_area hY (hR t) (hRS t) (hinj t)).symm
  rw [Fintype.sum_sum_type] at h1
  have hfin : ∀ e, volume (X e) ≠ ⊤ := fun e =>
    ((measure_mono (hX1 e)).trans_lt (by simp)).ne
  have hnn : ∀ e, 0 ≤ π / h e / 2 * (volume (X e)).toReal := fun e => by
    have := H.pos e
    have := Real.pi_pos; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hB0]
  refine le_trans ?_ h1
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun u _ => ang_nonneg _)
      (Finset.sum_nonneg fun e _ => hnn e),
    ENNReal.ofReal_sum_of_nonneg fun u _ => ang_nonneg _,
    ENNReal.ofReal_sum_of_nonneg fun e _ => hnn e]
  refine add_le_add (Finset.sum_le_sum fun u _ => ?_) (Finset.sum_le_sum fun e _ => ?_)
  · refine le_trans (le_of_eq ?_) ((C u).Rg_area (A u).L.m)
    rw [ang, ← (Arc.ell_cf (C u)).2, neg_sq]
  · have h2 := Rb_area (H.pos e) (hX e)
    rw [ENNReal.ofReal_mul (by have := H.pos e; have := Real.pi_pos; positivity),
      ENNReal.ofReal_toReal (hfin e)]
    exact h2
end

end MLC.CanonProof
