/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LcC
public import LeanPool.MandelbrotLocalConnectivity.SdH
public import LeanPool.MandelbrotLocalConnectivity.CoreAD

/-!
# Light classes, IV: the estimate

`notes-review/AL-blueprint-A.md`, package B3, (G2).

* `gap_area`, `gap_le`: let `A` be a finite list of arcs. The curves from the end `e` whose class
  is an arc that is not in the list have width at most `1 / h e - ∑ ell + 2 #`, summed over the
  arcs of the list at `e`.
  (The metric is `1 / h` over the `h`-neighbourhood of the complement of the ideal intervals of
  the list.)
* `light_gen`, `light_le`: **(G2). The curves from one flower in side classes with full sides and
  width at most `θ` have width at most a constant that depends on `p`, `q`, `θ` only.** The local
  width of the flower has to be at least 1.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Lc
open MLC.CanonProof MLC.Funnel MLC.Pw MLC.Surf MLC.Sd

/-- the measure of a periodic set in a period does not depend on the period -/
lemma vol_per {T : Set ℝ} (hm : MeasurableSet T) (hT : ∀ (n : ℤ) (x : ℝ), x ∈ T → x + n ∈ T)
    (b : ℝ) : volume (Ico 0 1 ∩ T) = volume (Ico b (b + 1) ∩ T) :=
  by
  have hp : Periodic (T.indicator fun _ => (1 : ℝ)) 1 := fun y =>
    by
    have : y + 1 ∈ T ↔ y ∈ T :=
      ⟨fun h => by have := hT (-1) _ h; simpa using this, fun h => by simpa using hT 1 _ h⟩
    by_cases h : y ∈ T
    · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.1 h')]
  have key :
    ∀ c : ℝ,
      volume (Ico c (c + 1) ∩ T) =
        ENNReal.ofReal (∫ y in c..c + 1, T.indicator (fun _ => (1 : ℝ)) y) :=
    fun c =>
    by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator hm,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      ENNReal.ofReal_toReal ((measure_mono inter_subset_left).trans_lt (by simp)).ne]
    rw [inter_comm, ← Measure.restrict_apply hm, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      Measure.restrict_apply hm, inter_comm]
  have h1 := key 0
  rw [zero_add] at h1
  rw [h1, key b]
  have := hp.intervalIntegral_add_eq 0 b
  rw [zero_add] at this; rw [this]

section
variable {κ : Type*} [Fintype κ] {lo hi : κ → ℝ} (hlt : ∀ i, lo i < hi i)
  (hd :
    ∀ i j,
      ∀ n : ℤ, (i ≠ j ∨ n ≠ 0) → Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j + n) (hi j + n)))
include hlt hd

/-- the complement of the translates of the intervals -/
def Cm (lo hi : κ → ℝ) : Set ℝ := {x | ∀ i, ∀ n : ℤ, x - n ∉ Ioo (lo i) (hi i)}

omit [Fintype κ] hlt hd in
lemma Cm_per (n : ℤ) {x : ℝ} (hx : x ∈ Cm lo hi) : x + n ∈ Cm lo hi := fun i m => by
  have := hx i (m - n)
  rwa [show x + n - m = x - ((m - n : ℤ) : ℝ) by push_cast; ring]

omit [Fintype κ] in
lemma Cm_nonempty : (Cm lo hi).Nonempty :=
  by
  rcases isEmpty_or_nonempty κ with h | ⟨⟨i⟩⟩
  · exact ⟨0, fun i => h.elim i⟩
  · refine ⟨lo i, fun j m hm => ?_⟩
    by_cases h : i = j ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := h; simp at hm
    · have h1 := hd i j m (by by_contra! h'; exact h h')
      obtain ⟨x, h2, h3⟩ :=
        exists_between (lt_min (hlt i) (show lo i < hi j + m by linarith [hm.2]))
      rw [lt_min_iff] at h3
      exact disjoint_left.1 h1 ⟨h2, h3.1⟩ ⟨by linarith [hm.1], h3.2⟩

theorem gap_area {H : ℝ} (hh : 0 < H) :
    volume (Ico 0 1 ∩ {x | infDist x (Cm lo hi) ≤ H}) ≤
      ENNReal.ofReal (1 - ∑ i, (hi i - lo i) + 2 * Fintype.card κ * H) :=
  by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ i, ∃ n : ℤ, b ≤ lo i + n ∧ hi i + n ≤ b + 1 :=
    by
    rcases isEmpty_or_nonempty κ with h | ⟨⟨j⟩⟩
    · exact ⟨0, fun i => h.elim i⟩
    refine ⟨lo j, fun i => ⟨-⌊lo i - lo j⌋, ?_, ?_⟩⟩
    · have := Int.floor_le (lo i - lo j); push_cast; linarith
    · by_contra hcon
      push Not at hcon
      have h1 := Int.lt_floor_add_one (lo i - lo j)
      set n := ⌊lo i - lo j⌋ with hn
      push_cast at hcon
      have h4 :=
        hd i j (n + 1)
          (by
            by_cases h2 : i = j
            · right; subst h2; simp [hn]
            · exact .inl h2)
      push_cast at h4
      have h3 := hlt j
      obtain ⟨x, h5, h6⟩ :=
        exists_between
          (lt_min (show lo j + (n + 1) < hi i by linarith)
            (show lo j + (n + 1) < hi j + (n + 1) by linarith))
      rw [lt_min_iff] at h6
      exact disjoint_left.1 h4 ⟨by linarith, h6.1⟩ ⟨h5, h6.2⟩
  choose n hn1 hn2 using hb
  let e := (Fintype.equivFin κ).symm
  have key :=
    Walks.end_area (a := 1 / H) (b := b / H) (r := Fintype.card κ)
      (fun j => (lo (e j) + n (e j)) / H) (fun j => (hi (e j) + n (e j)) / H)
      (fun j => by have := hlt (e j); gcongr) (fun j => by have := hn1 (e j); gcongr)
      (fun j => by rw [← add_div]; have := hn2 (e j); gcongr)
      (fun j k hjk =>
        by
        have h4 := hd (e j) (e k) (n (e k) - n (e j)) (.inl fun h => hjk (e.injective h))
        refine disjoint_left.2 fun x hx hx' => ?_
        have h5 := disjoint_left.1 h4
        refine @h5 (x * H - (n (e j) : ℝ)) ?_ ?_
        · rw [mem_Ioo, div_lt_iff₀ hh, lt_div_iff₀ hh] at hx;
          constructor <;> linarith [hx.1, hx.2]
        · rw [mem_Ioo, div_lt_iff₀ hh, lt_div_iff₀ hh] at hx'; push_cast;
          constructor <;> linarith [hx'.1, hx'.2])
      ((· / H) '' Cm lo hi) ((Cm_nonempty hlt hd).image _)
      (fun j => by
        refine disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ hx'
        rw [mem_Ioo, div_lt_div_iff_of_pos_right hh, div_lt_div_iff_of_pos_right hh] at hx'
        exact hx (e j) (n (e j)) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      (by positivity)
  have e1 :
    (fun x => H * x) ⁻¹' (Ico b (b + 1) ∩ {x | infDist x (Cm lo hi) ≤ H}) =
      Ico (b / H) (b / H + 1 / H) ∩ {x | infDist x ((· / H) '' Cm lo hi) ≤ 1} :=
    by
    ext x
    have h1 := infDist_div hh (H * x) (Cm lo hi)
    rw [mul_div_cancel_left₀ x hh.ne'] at h1
    simp only [mem_preimage, mem_inter_iff, mem_Ico, mem_ofPred_eq, h1, div_le_one hh,
      ← add_div, div_le_iff₀ hh, lt_div_iff₀ hh, mul_comm x]
  have e2 :=
    Real.volume_preimage_mul_left hh.ne' (Ico b (b + 1) ∩ {x | infDist x (Cm lo hi) ≤ H})
  rw [e1] at e2
  have e3 :
    volume (Ico b (b + 1) ∩ {x | infDist x (Cm lo hi) ≤ H}) =
      ENNReal.ofReal H *
        volume (Ico (b / H) (b / H + 1 / H) ∩ {x | infDist x ((· / H) '' Cm lo hi) ≤ 1}) :=
    by
    rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul hh.le, abs_of_pos (by positivity),
      mul_inv_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul]
  rw [vol_per (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet
      (fun m x hx => ?_) b,
    e3]
  · refine (mul_le_mul_right key _).trans ?_
    rw [← ENNReal.ofReal_mul hh.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have e4 :
      ∑ j, ((hi (e j) + n (e j)) / H - (lo (e j) + n (e j)) / H) =
        (∑ i, (hi i - lo i)) / H :=
      by
      rw [← Equiv.sum_comp e, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e4]; field_simp
  · change infDist x _ ≤ H at hx
    change infDist (x + m) _ ≤ H
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨c, hc, h5⟩ :=
      (infDist_lt_iff (Cm_nonempty hlt hd)).1 (hx.trans_lt (lt_add_of_pos_right H hε))
    refine (infDist_le_dist_of_mem (Cm_per m hc)).trans_lt ?_
    rwa [dist_add_right]
end

variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}
  {x : ι → ℤ → ℝ} {q : ℕ}

open scoped Classical in
/-- **The curves of the arcs that are not in the list.** -/
theorem gap_le (Sy : Sys Y F P h) {m : ℕ} {A : Fin m → Arc P h}
    (hA : ∀ i j, i ≠ j → ¬(A i).Rel Sy.pos (A j)) (e : ι) :
    pw
        {c |
          ∃ b : SC P h x,
            b.e = e ∧
              (∃ N, ∀ u, ¬(⟨b.e, b.f, b.T, b.T', b.L, N⟩ : Arc P h).Eqv (ori Sy.pos A u)) ∧
                b.Mem c} ≤
      ENNReal.ofReal (1 / h e - ∑ u with (ori Sy.pos A u).e = e, (A u.1).ell + 4 * m) :=
  by
  have H : Ends Y F P h := ⟨Sy.af, Sy.disj⟩
  have hh := Sy.pos e
  let κ := { u : Fin m × Bool // (ori Sy.pos A u).e = e }
  have hJ : ∀ u : κ, ∃ lo hi : ℝ, lo < hi ∧ (ori Sy.pos A u).J = Ioo lo hi := fun u =>
    Sy.Jv_Ioo (ori Sy.pos A u).L (ori Sy.pos A u).N
  choose lo hi hlt hJ using hJ
  have hd :
    ∀ i j : κ,
      ∀ n : ℤ, (i ≠ j ∨ n ≠ 0) → Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j + n) (hi j + n)) :=
    fun i j n hij => by
    refine disjoint_left.2 fun y h1 h2 => ?_
    have h3 : y - n ∈ (ori Sy.pos A j).J := by
      rw [hJ]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have h4 : y ∈ (ori Sy.pos A i).J := by rw [hJ]; exact h1
    by_cases h5 : i = j
    · subst h5
      have :=
        Sy.trans_disj (ori Sy.pos A i).L (ori Sy.pos A i).N (x := y - n) (n := n) h3
          (by rw [sub_add_cancel]; exact h4)
      exact hij.elim (fun h => h rfl) fun h => h this
    · exact
        ori_neq Sy hA i.val j.val (fun h => h5 (Subtype.ext h))
          (Arc.eqv_of_meet Sy (i.property.trans j.property.symm) h4 (n :=
              -n) (by push_cast; exact h3))
  set N : Set ℂ := {z : ℂ | infDist z.re (Cm lo hi) ≤ h e} with hN
  have hTm : MeasurableSet {y : ℝ | infDist y (Cm lo hi) ≤ h e} :=
    (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet
  have hNm : MeasurableSet N := hTm.preimage measurable_re
  have per :
    ∀ (n : ℤ) (y : ℝ), infDist y (Cm lo hi) ≤ h e → infDist (y + n) (Cm lo hi) ≤ h e :=
    fun n y hy => by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨c, hc, h5⟩ :=
      (infDist_lt_iff (Cm_nonempty hlt hd)).1 (hy.trans_lt (lt_add_of_pos_right (h e) hε))
    refine (infDist_le_dist_of_mem (Cm_per n hc)).trans_lt ?_
    rwa [dist_add_right]
  have hc0 : ENNReal.ofReal (1 / h e) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine
    (w3_per (H.af e).diff (no_crit H e) (H.af e).period (σ :=
          N.indicator fun _ => ENNReal.ofReal (1 / h e)) (measurable_const.indicator hNm)
          (fun z _ => ?_) ?_).trans
      ?_
  · have : z + 1 ∈ N ↔ z ∈ N := by
      constructor
      · intro h; have := per (-1) _ h; simpa [hN] using this
      · intro h; have := per 1 _ h; simpa [hN] using this
    by_cases h : z ∈ N
    · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.1 h')]
  · rintro c ⟨b, rfl, ⟨Nb, h1⟩, g, g1, g2⟩
    refine ⟨g, g1.1, ?_, c, g2, Part.refl c⟩
    obtain ⟨g3, ⟨s, s1, s2⟩, t, t1, t2⟩ := mem_sides.1 g1
    have ev2 : ∀ᶠ r in 𝓝[<] g.b, r ∈ Ioo g.a g.b := Ioo_mem_nhdsLT g.lt
    obtain ⟨_, _, _, _, Cc⟩ := Sy.cf b.L Nb
    obtain ⟨v, hv, h7⟩ := Cc.lim_low b.L t
    have h8 : Tendsto g.γ (𝓝[<] g.b) (𝓝 ((v : ℂ) + h b.e * I)) :=
      by
      refine
        (h7.comp
              (tendsto_nhdsWithin_iff.2 ⟨t2, ev2.mono fun r hr => b.L.m (g3 r hr)⟩)).congr'
          ?_
      filter_upwards [ev2] with r hr using b.L.l _ (g3 r hr)
    have hvC : v ∈ Cm lo hi := fun u n hn =>
      h1 u.val
        (Arc.eqv_of_meet Sy (a := ⟨b.e, b.f, b.T, b.T', b.L, Nb⟩) u.property.symm (x := v) (n :=
          -n) hv (by rw [hJ]; push_cast; exact hn))
    have h9 :=
      near_len g (C := Cm lo hi) hh
        (by simpa [Function.comp_def] using (continuous_im.tendsto _).comp s2)
        (by simpa [Function.comp_def] using (continuous_im.tendsto _).comp h8)
        (.inr
          (by
            simpa [Function.comp_def, infDist_zero_of_mem hvC] using
              ((continuous_infDist_pt (Cm lo hi)).tendsto _).comp
                ((continuous_re.tendsto _).comp h8)))
    have h10 :
      g.len (N.indicator fun _ => ENNReal.ofReal (1 / h b.e)) =
        ENNReal.ofReal (1 / h b.e) * g.len (N.indicator fun _ => 1) :=
      by
      unfold Cv.len
      rw [← lintegral_const_mul' _ _ hc0]
      refine lintegral_congr fun t => ?_
      by_cases h : g.γ t ∈ N <;> simp [h]
    rw [h10]
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal (1 / h b.e) * ENNReal.ofReal (h b.e) := by
        rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hh.ne',
          ENNReal.ofReal_one]
      _ ≤ _ := by gcongr
  · have h1 :
      ∀ z,
        N.indicator (fun _ => ENNReal.ofReal (1 / h e)) z ^ 2 =
          N.indicator (fun _ => ENNReal.ofReal (1 / h e) ^ 2) z :=
      fun z => by by_cases h : z ∈ N <;> simp [h]
    simp only [h1]
    rw [setLIntegral_indicator hNm, setLIntegral_const]
    have e2 : N ∩ Fd (h e) = (Ico 0 1 ∩ {y | infDist y (Cm lo hi) ≤ h e}) ×ℂ Ioo 0 (h e) :=
      by ext z; simp only [hN, Fd, mem_inter_iff, mem_ofPred_eq, mem_reProdIm]; tauto
    rw [e2, vol_rect (measurableSet_Ico.inter hTm) measurableSet_Ioo, Real.volume_Ioo,
      sub_zero]
    have hcard : (Fintype.card κ : ℝ) ≤ 2 * m :=
      by
      have := Fintype.card_subtype_le fun u : Fin m × Bool => (ori Sy.pos A u).e = e
      have h2 : Fintype.card κ ≤ m * 2 := by simpa using this
      have h3 : (Fintype.card κ : ℝ) ≤ (m * 2 : ℕ) := by exact_mod_cast h2
      push_cast at h3; linarith
    have hell : ∑ u with (ori Sy.pos A u).e = e, (A u.1).ell = (∑ i, (hi i - lo i)) / h e :=
      by
      rw [Finset.sum_div, Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_subtype (p := fun u => (ori Sy.pos A u).e = e) _ (fun u => by simp)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← ori_ell Sy A u.val, Arc.ell, hJ u, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [hlt u]), u.property]
    calc
      _ ≤
          ENNReal.ofReal (1 / h e) ^ 2 *
            (ENNReal.ofReal (1 - ∑ i, (hi i - lo i) + 2 * Fintype.card κ * h e) *
              ENNReal.ofReal (h e)) :=
        by gcongr; exact gap_area hlt hd hh
      _ = ENNReal.ofReal ((1 - ∑ i, (hi i - lo i) + 2 * Fintype.card κ * h e) / h e) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul' hh.le, ←
          ENNReal.ofReal_mul (by positivity)];
        congr 1; field_simp
      _ ≤ _ :=
        ENNReal.ofReal_le_ofReal
          (by rw [hell]; rw [add_div, sub_div, mul_div_assoc, div_self hh.ne', mul_one]; linarith)

/--
the classes of `e` whose lift is a translation, that start on the sides `k ≡ r` and go `d` sides
further
-/
def trl (P : ι → ℂ → ℂ) (h : ι → ℝ) (x : ι → ℤ → ℝ) (q : ℕ) (θ : ℝ≥0∞) (e : ι) (r d : ℤ) :
    Set (SC P h x) :=
  {b |
    (b.Full ∧ b.w ≤ θ) ∧
      b.e = e ∧
        b.f = e ∧
          b.k % q = r ∧ ∃ n : ℤ, (∀ z ∈ S (h b.e), b.T z = z + n) ∧ b.k' = b.k + n * q + d}

lemma trl_le (H : Ends Y F P h) (X : Marks q x) (θ : ℝ≥0∞) (e : ι) (r d : ℤ) :
    pw {c | ∃ b ∈ trl P h x q θ e r d, b.Mem c} ≤ θ :=
  by
  refine group H X (fun b hb => hb.1) ?_
  rintro b ⟨-, h1, h2, h3, n, h4, h5⟩ b' ⟨-, h1', h2', h3', n', h4', h5'⟩
  have e2 : (q : ℤ) ∣ b'.k - b.k := Int.ModEq.dvd (h3.trans h3'.symm)
  obtain ⟨j, hj⟩ := e2
  have e1 := h1.trans h1'.symm
  refine
    ⟨fun z => z + j, e1, h2.trans h2'.symm, j, j + n' - n, fun z hz => ⟨rfl, ?_⟩, by
      linear_combination hj, by rw [h5', h5]; linear_combination hj⟩
  have hz' : z + j ∈ S (h b'.e) := by rw [← e1]; exact add_mem hz j
  dsimp only
  rw [h4' _ hz', h4 z hz]; push_cast; ring

open scoped Classical in
/--
**(G2) for a domain with annular covers and a list of arcs** that almost fills the lines. -/
theorem light_gen (Sy : Sys Y F P h) (hQ : QuadMap) (X : Marks q x) {m : ℕ}
    {A : Fin m → Arc P h} (hA : ∀ i j, i ≠ j → ¬(A i).Rel Sy.pos (A j)) {D : ℝ} (e : ι)
    (hD : 1 / h e ≤ D + ∑ u with (ori Sy.pos A u).e = e, (A u.1).ell) (θ : ℝ≥0∞) :
    pw {c | ∃ b : SC P h x, b.e = e ∧ b.Full ∧ b.w ≤ θ ∧ b.Mem c} ≤
      ENNReal.ofReal (h e) + (q * (2 * q + 1) : ℕ) * θ + ENNReal.ofReal (D + 4 * m) +
        (m * 2 : ℕ) * (4 + ((q + 1) ^ 2 : ℕ) * θ) :=
  by
  have H : Ends Y F P h := ⟨Sy.af, Sy.disj⟩
  have hq0 : (0 : ℤ) < q := by have := X.two_le; omega
  have cover :
    {c | ∃ b : SC P h x, b.e = e ∧ b.Full ∧ b.w ≤ θ ∧ b.Mem c} ⊆
      (({c |
              ∃ b : SC P h x,
                b.e = e ∧
                  b.f = e ∧
                    (∃ n : ℤ,
                        (∀ z ∈ S (h b.e), b.T z = z + n) ∧
                          (b.k + q < b.k' - n * q ∨ b.k' - n * q + q < b.k)) ∧
                      b.Mem c} ∪
            ⋃ i ∈ Finset.Ico (0 : ℤ) q ×ˢ Finset.Icc (-(q : ℤ)) q,
              {c | ∃ b ∈ trl P h x q θ e i.1 i.2, b.Mem c}) ∪
          {c |
            ∃ b : SC P h x,
              b.e = e ∧
                (∃ N,
                    ∀ u, ¬(⟨b.e, b.f, b.T, b.T', b.L, N⟩ : Arc P h).Eqv (ori Sy.pos A u)) ∧
                  b.Mem c}) ∪
        ⋃ u ∈ (Finset.univ : Finset (Fin m × Bool)),
          {c |
            ∃ b : SC P h x,
              b.Full ∧
                b.w ≤ θ ∧
                  (∃ N, (⟨b.e, b.f, b.T, b.T', b.L, N⟩ : Arc P h).Eqv (ori Sy.pos A u)) ∧
                    b.Mem c} :=
    by
    rintro c ⟨b, h1, h2, h3, h4⟩
    by_cases N : Nt (h b.e) (h b.f) b.T
    · by_cases h5 : ∃ u, (⟨b.e, b.f, b.T, b.T', b.L, N⟩ : Arc P h).Eqv (ori Sy.pos A u)
      · obtain ⟨u, hu⟩ := h5
        exact .inr (mem_iUnion₂.2 ⟨u, Finset.mem_univ _, b, h2, h3, ⟨N, hu⟩, h4⟩)
      · push Not at h5
        exact .inl (.inr ⟨b, h1, ⟨N, h5⟩, h4⟩)
    · simp only [Nt] at N; push Not at N
      obtain ⟨z, h5, h6⟩ := N
      obtain ⟨h7, n, h8⟩ := Sy.triv b.L h5 h6
      by_cases h9 : b.k + q < b.k' - n * q ∨ b.k' - n * q + q < b.k
      · exact .inl (.inl (.inl ⟨b, h1, h7.symm.trans h1, ⟨n, h8, h9⟩, h4⟩))
      · push Not at h9
        exact
          .inl
            (.inl
              (.inr
                (mem_iUnion₂.2
                  ⟨(b.k % q, b.k' - n * q - b.k),
                    Finset.mem_product.2
                      ⟨Finset.mem_Ico.2
                          ⟨Int.emod_nonneg _ hq0.ne', Int.emod_lt_of_pos _ hq0⟩,
                        Finset.mem_Icc.2 ⟨by linarith [h9.2], by linarith [h9.1]⟩⟩,
                    b, ⟨⟨h2, h3⟩, h1, h7.symm.trans h1, rfl, n, h8, by ring⟩, h4⟩)))
  refine
    (pw_mono cover).trans
      ((pw_union_le _ _).trans
        (add_le_add
          ((pw_union_le _ _).trans
            (add_le_add ((pw_union_le _ _).trans (add_le_add (far_le H X e) ?_)) ?_))
          ?_))
  · refine (pw_fin _ _ fun i _ => trl_le H X θ e i.1 i.2).trans (le_of_eq ?_)
    rw [Finset.card_product, Int.card_Ico, Int.card_Icc]
    congr 3; omega
  · exact (gap_le Sy hA e).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · exact
      (pw_fin _ _ fun u _ => arc_le Sy hQ X (ori Sy.pos A u) θ).trans (le_of_eq (by simp))

/-- the constant of (G2) -/
noncomputable def lightC (p q : ℕ) (θ : ℝ≥0∞) : ℝ≥0∞ :=
  1 + (q * (2 * q + 1) : ℕ) * θ + ENNReal.ofReal (53 * p) +
    (28 * p : ℕ) * (4 + ((q + 1) ^ 2 : ℕ) * θ)

lemma lightC_ne_top (p q : ℕ) {θ : ℝ≥0∞} (hθ : θ ≠ ⊤) : lightC p q θ ≠ ⊤ :=
  by
  unfold lightC
  have h1 : ∀ n : ℕ, (n : ℝ≥0∞) * θ ≠ ⊤ := fun n =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hθ
  exact
    ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2
          ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, h1 _⟩, ENNReal.ofReal_ne_top⟩,
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.add_ne_top.2 ⟨by simp, h1 _⟩)⟩

/--
**(G2), light classes.** `C i` are the flowers of the disk `U`, with annular covers of height at
most 1 (local width at least 1) and any marks. The curves from the flower `e`, in side classes of
full sides and
width at most `θ`, have width at most `lightC p q θ`. -/
theorem light_le {p : ℕ} [NeZero p] {U : Set ℂ} {C : ZMod p → Set ℂ}
    {P : ZMod p → ℂ → ℂ} {h : ZMod p → ℝ} {x : ZMod p → ℤ → ℝ} (H : Holes U C)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, C i) (C i) (h i) (P i))
    (X : Marks q x) (e : ZMod p) (he : h e ≤ 1) (θ : ℝ≥0∞) :
    pw {c | ∃ b : SC P h x, b.e = e ∧ b.Full ∧ b.w ≤ θ ∧ b.Mem c} ≤
      lightC p q θ :=
  by
  classical
  have hR := extRiemann riemannMapping
  obtain ⟨h₀, P₀, O⟩ := outerCoverExists Uz.planeUnif riemannMapping U p C H
  have Sy := sys H hR hA O
  have X' : Marks q (allx q x) := allx_marks X
  obtain ⟨m, A, E, G, -, g⟩ := exists_fam (CoreA.coreArea hR) H hA O Sy
  have hS :
    0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m => 3 * p ≤ k.val), (A k).ell :=
    Finset.sum_nonneg fun k _ => (Arc.ell_pos Sy _).le
  have hE1 : E (some e) ≤ ∑ e, E e :=
    Finset.single_le_sum (fun e _ => G.nonneg e) (Finset.mem_univ (some e))
  have hE0 : 0 ≤ E (some e) := G.nonneg _
  have hm : m ≤ 14 * p :=
    by
    have h1 : (4 * m : ℝ) ≤ 53 * p := by linarith
    have h2 : 4 * m ≤ 53 * p := by exact_mod_cast h1
    omega
  have hsel :
    1 / allh h h₀ (some e) ≤
      E (some e) + ∑ u with (ori Sy.pos A u).e = some e, (A u.1).ell :=
    by
    refine (G.sel (some e)).trans (le_of_eq ?_)
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool]
    have q1 : (ori Sy.pos A (k, true)).e = (A k).e := rfl
    have q2 : (ori Sy.pos A (k, false)).e = (A k).f := rfl
    simp only [q1, q2]
    split_ifs <;> ring
  have key :=
    light_gen (D := E (some e)) Sy QuadMap.quadMap X' G.neq (some e)
      (by convert hsel) θ
  refine (pw_mono ?_).trans (key.trans ?_)
  · rintro c ⟨b, rfl, h2, h3, h4⟩
    exact
      ⟨⟨some b.e, some b.f, b.T, b.T', b.L, b.k, b.k', b.s, b.t, b.u, b.v,
          b.hst, b.huv, b.hI, b.hJ⟩,
        rfl, h2, h3, h4⟩
  · unfold lightC
    have h1 : ENNReal.ofReal (allh h h₀ (some e)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal he
    have h2 : ENNReal.ofReal (E (some e) + 4 * m) ≤ ENNReal.ofReal (53 * p) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h3 : m * 2 ≤ 28 * p := by omega
    gcongr

end MLC.Lc
