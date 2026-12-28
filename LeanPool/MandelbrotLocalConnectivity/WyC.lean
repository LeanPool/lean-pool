/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyB
public import LeanPool.MandelbrotLocalConnectivity.WyA

/-!
# The Wave Lemma, part C: the arcs over a translated side

`G` is a map of the strip `S h` with the period `d ≤ 2 ^ N`. The curves that contain the image
under `G` of an arc over `(u, v) + j` have width at most `6 N + 3`, up to those whose arc enters
the
part `2 ≤ Re` of the rectangle (`bad_le`).
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal Real

namespace MLC.Wy
open MLC.Funnel MLC.CanonProof MLC.Pw MLC.Wv MLC.Surf

variable {h u v K : ℝ} {Φ Ψ G : ℂ → ℂ} {d N : ℕ}

/-! ## 1. The metric `|dΨ|` on a part of the rectangle -/

/-- The length density pulled back by the strip parametrization on the specified subset. -/
noncomputable def mt (h : ℝ) (Ψ : ℂ → ℂ) (A : Set ℂ) : ℂ → ℝ≥0∞ :=
  (S h ∩ Ψ ⁻¹' A).indicator fun z => ENNReal.ofReal ‖deriv Ψ z‖

lemma mt_open (R : Rct h u v K Φ Ψ) {A : Set ℂ} (hA : IsOpen A) : IsOpen (S h ∩ Ψ ⁻¹' A) :=
  R.d'.continuousOn.isOpen_inter_preimage (isOpen_S h) hA

lemma mt_meas (R : Rct h u v K Φ Ψ) {A : Set ℂ} (hA : IsOpen A) : Measurable (mt h Ψ A) :=
  (measurable_deriv Ψ).norm.ennreal_ofReal.indicator (mt_open R hA).measurableSet

lemma mt_area (R : Rct h u v K Φ Ψ) {A : Set ℂ} (hA : IsOpen A) :
    ∫⁻ z, mt h Ψ A z ^ 2 ≤ volume (Bx K ∩ A) :=
  by
  have hi : InjOn Ψ (S h) := fun z hz w hw e => by rw [← R.r z hz, e, R.r w hw]
  have h1 :
    ∀ z,
      mt h Ψ A z ^ 2 =
        (S h ∩ Ψ ⁻¹' A).indicator (fun z => ENNReal.ofReal ‖deriv Ψ z‖ ^ 2) z :=
    fun z => by by_cases hz : z ∈ S h ∩ Ψ ⁻¹' A <;> simp [mt, hz]
  simp_rw [h1]
  rw [lintegral_indicator (mt_open R hA).measurableSet,
    area_image (isOpen_S h) R.d' hi (mt_open R hA).measurableSet inter_subset_left]
  exact measure_mono (by rintro _ ⟨z, hz, rfl⟩; exact ⟨R.m' hz.1, hz.2⟩)

/-! ## 2. Arcs over a side -/

/-- `κ` is an arc over `(u, v) + j` -/
def Ov (h u v : ℝ) (j : ℤ) (κ : Cv) : Prop :=
  In κ (S h) ∧
    ∃ x y : ℝ,
      x ≤ u + j ∧
        v + j ≤ y ∧ Tendsto κ.γ (𝓝[>] κ.a) (𝓝 (x : ℂ)) ∧ Tendsto κ.γ (𝓝[<] κ.b) (𝓝 (y : ℂ))

/-- `κ - j` crosses the rectangle and enters the part `2 ≤ Re` -/
def Gd (Ψ : ℂ → ℂ) (j : ℤ) (κ : Cv) : Prop :=
  Tendsto (fun t => (Ψ (κ.γ t - j)).im) (𝓝[>] κ.a) (𝓝 0) ∧
    Tendsto (fun t => (Ψ (κ.γ t - j)).im) (𝓝[<] κ.b) (𝓝 1) ∧
      ∃ t ∈ Ioo κ.a κ.b, 2 ≤ (Ψ (κ.γ t - j)).re

/-- the curves that contain the image of a curve of `Γ` -/
def Ims (G : ℂ → ℂ) (Γ : Set Cv) : Set Cv := {c | ∃ κ ∈ Γ, ∃ c', Img G κ c' ∧ Part c' c}

lemma ims_le (hG : DifferentiableOn ℂ G (S h)) (hc : {z ∈ S h | deriv G z = 0}.Countable)
    {Γ : Set Cv} (hΓ : ∀ κ ∈ Γ, In κ (S h)) : pw (Ims G Γ) ≤ pw Γ :=
  w3 (isOpen_S h) hG hc hΓ fun _ h => h

lemma dyad' (k : ℕ) {r : ℝ} (h1 : 1 ≤ r) (h2 : r < 2 ^ k) :
    ∃ i < k, 2 ^ i ≤ r ∧ r ≤ 2 ^ (i + 1) :=
  by
  rcases h1.eq_or_lt with rfl | h1
  · refine ⟨0, Nat.pos_of_ne_zero fun e => ?_, by norm_num, by norm_num⟩
    rw [e, pow_zero] at h2; exact lt_irrefl _ h2
  · exact dyad k h1 h2.le

/-- arcs between points at distance `≥ 2 ^ N ≥ d` -/
lemma big_le (hd : 0 < d) (hdN : d ≤ 2 ^ N) (hG : DifferentiableOn ℂ G (S h))
    (hc : {z ∈ S h | deriv G z = 0}.Countable) (hp : ∀ z ∈ S h, G (z + d) = G z) :
    pw
        (Ims G
          {κ |
            In κ (S h) ∧
              ∃ x y : ℝ,
                x + 2 ^ N ≤ y ∧
                  Tendsto κ.γ (𝓝[>] κ.a) (𝓝 (x : ℂ)) ∧
                    Tendsto κ.γ (𝓝[<] κ.b) (𝓝 (y : ℂ))}) ≤
      1 :=
  by
  set r : ℝ := 2 ^ N with hr0
  have hr : 0 < r := by positivity
  have hpos : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hA : MeasurableSet {z : ℂ | z.im ≤ r} :=
    measurableSet_le measurable_im measurable_const
  set a : ℝ≥0∞ := (ENNReal.ofReal r)⁻¹ with ha
  obtain ⟨ρ, h1, h2, h3⟩ :=
    push_per hd hG hp (σ := {z : ℂ | z.im ≤ r}.indicator fun _ => a)
      (measurable_const.indicator hA) fun z _ => by simp [indicator]
  refine (pw_le ⟨h1, ?_⟩).trans (h2.trans ?_)
  · rintro c ⟨κ, ⟨hκ, x, y, hxy, hx, hy⟩, c', hi, hpt⟩
    refine le_trans ?_ ((hi.le_len (isOpen_S h) hG hc h3 hκ).trans (hpt.len_le ρ))
    have g :
      ∀ {s : ℝ} {l : Filter ℝ},
        Tendsto κ.γ l (𝓝 s) →
          Tendsto (fun t => max (infDist (κ.γ t).re { x }) (κ.γ t).im) l
            (𝓝 (max (infDist s { x }) 0)) :=
      fun {s l} hu =>
      by
      have hcn : Continuous fun z : ℂ => max (infDist z.re { x }) z.im :=
        ((continuous_infDist_pt { x }).comp continuous_re).max continuous_im
      simpa [Function.comp_def] using (hcn.tendsto (s : ℂ)).comp hu
    have h4 : r ≤ infDist y {x} := by
      rw [infDist_singleton, Real.dist_eq]
      exact le_trans (by linarith) (le_abs_self _)
    have h5 :=
      exit_len κ (J := { x }) hr (by simpa using g hx) fun ε hε =>
        (((g hy).eventually_const_lt
                (show r - ε < max (infDist y { x }) 0 from
                  (by linarith : r - ε < infDist y { x }).trans_le (le_max_left _ _))).mono
            fun _ h => h.le).frequently
    have h6 :
      κ.len ({z : ℂ | z.im ≤ r}.indicator fun _ => a) =
        a * κ.len ({z : ℂ | z.im ≤ r}.indicator fun _ => 1) :=
      by
      unfold Cv.len
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hpos)]
      refine lintegral_congr fun t => ?_
      by_cases hN : (κ.γ t).im ≤ r <;> simp [hN, ha]
    rw [h6]
    refine
      (ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top).ge.trans
        (mul_le_mul_right (h5.trans (κ.len_mono fun t _ => ?_)) _)
    exact
      indicator_le_indicator_of_subset (s := Nb { x } r) (t := {z : ℂ | z.im ≤ r})
        (fun z hz => hz.2) (fun _ => zero_le) _
  · have h5 :
      ∀ z,
        ({z : ℂ | z.im ≤ r}.indicator (fun _ => a) z) ^ 2 =
          {z : ℂ | z.im ≤ r}.indicator (fun _ => a ^ 2) z :=
      fun z => by by_cases hz : z.im ≤ r <;> simp [hz]
    simp_rw [h5]
    rw [lintegral_indicator_const hA, Measure.restrict_apply hA]
    calc
      a ^ 2 * volume ({z : ℂ | z.im ≤ r} ∩ Fp d h) ≤
          a ^ 2 * volume (Ico 0 (d : ℝ) ×ℂ Icc 0 r) :=
        by gcongr; rintro z ⟨h1, h2⟩; exact ⟨h2.1, h2.2.1.le, h1⟩
      _ ≤ a ^ 2 * (ENNReal.ofReal r * ENNReal.ofReal r) := by
        rw [vol_rect measurableSet_Ico measurableSet_Icc, Real.volume_Ico, Real.volume_Icc,
          sub_zero, sub_zero];
        gcongr; rw [hr0]; exact_mod_cast hdN
      _ = (a * ENNReal.ofReal r) * (a * ENNReal.ofReal r) := by ring
      _ = 1 := by rw [ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]

/-- the arcs that stay in the part `Re < 2` -/
lemma low_le (R : Rct h u v K Φ Ψ) :
    pw
        {κ |
          In κ (S h) ∧
            Tendsto (fun t => (Ψ (κ.γ t)).im) (𝓝[>] κ.a) (𝓝 0) ∧
              Tendsto (fun t => (Ψ (κ.γ t)).im) (𝓝[<] κ.b) (𝓝 1) ∧
                ∀ t ∈ Ioo κ.a κ.b, (Ψ (κ.γ t)).re < 2} ≤
      2 :=
  by
  have hA : IsOpen {w : ℂ | w.re < 2} := isOpen_lt continuous_re continuous_const
  refine (pw_le ⟨mt_meas R hA, ?_⟩).trans ((mt_area R hA).trans ?_)
  · rintro κ ⟨h1, h2, h3, h4⟩
    have h5 := κ.im_le_len (isOpen_S h) R.d' h1 h2 h3
    rw [sub_zero, ENNReal.ofReal_one] at h5
    exact
      h5.trans
        (κ.len_mono fun t ht => by
          rw [mt,
            indicator_of_mem
              (show κ.γ t ∈ S h ∩ Ψ ⁻¹' {w | w.re < 2} from ⟨h1 t ht, h4 t ht⟩)])
  · refine
      (measure_mono (t := Ioo (0 : ℝ) 2 ×ℂ Ioo 0 1)
            (by rintro z ⟨h1, h2⟩; exact ⟨⟨h1.1.1, h2⟩, h1.2⟩)).trans
        ?_
    rw [vol_Bx']; simp

/-- **The arcs over `(u, v)`** -/
lemma bad_le₀ (R : Rct h u v K Φ Ψ) (hd : 0 < d) (hdN : d ≤ 2 ^ N) (hG : DifferentiableOn ℂ G
    (S h)) (hc : {z ∈ S h | deriv G z = 0}.Countable) (hp : ∀ z ∈ S h, G (z + d) = G z)
    (huv : u < v) (hvu : v < u + 1) : pw (Ims G {κ | Ov h u v 0 κ ∧ ¬ Gd Ψ 0 κ}) ≤ 6 * N + 3 := by
  let E : ℝ → Set Cv := fun x => {c | In c (S h) ∧ (Tendsto c.γ (𝓝[>] c.a) (𝓝 (x : ℂ))
      ∨ Tendsto c.γ (𝓝[<] c.b) (𝓝 (x : ℂ)))}
  let A : Fin N → Set Cv := fun i => Pr h (Icc (v - 2 ^ (i.val + 1)) (v - 2 ^ i.val))
      (Icc v (v + 2 ^ N))
  let B : Fin N → Set Cv := fun i => Pr h (Icc (u - 2 ^ N) u) (Icc (u + 2 ^ i.val)
      (u + 2 ^ (i.val + 1)))
  let D : Set Cv := {κ | In κ (S h) ∧ ∃ x y : ℝ, x + 2 ^ N ≤ y ∧ Tendsto κ.γ (𝓝[>] κ.a)
      (𝓝 (x : ℂ)) ∧ Tendsto κ.γ (𝓝[<] κ.b) (𝓝 (y : ℂ))}
  let L : Set Cv := {κ | In κ (S h) ∧ Tendsto (fun t => (Ψ (κ.γ t)).im) (𝓝[>] κ.a) (𝓝 0)
      ∧ Tendsto (fun t => (Ψ (κ.γ t)).im) (𝓝[<] κ.b) (𝓝 1) ∧ ∀ t ∈ Ioo κ.a κ.b, (Ψ (κ.γ t)).re < 2}
  have hE : ∀ x, pw (Ims G (E x)) ≤ 0 := fun x => (ims_le hG hc (by rintro κ hκ; exact
      hκ.1)).trans (pt_zero h x).le
  have hA : ∀ i, pw (Ims G (A i)) ≤ 3 := fun i => by
    have h2 : (0 : ℝ) < 2 ^ i.val := by positivity
    have h3 : (2 : ℝ) ^ (i.val + 1) = 2 * 2 ^ i.val := pow_succ' _ _
    exact (ims_le hG hc (by rintro κ hκ; exact hκ.1)).trans (far_pair h2 (by linarith)
        (by linarith))
  have hB : ∀ i, pw (Ims G (B i)) ≤ 3 := fun i => by
    have h2 : (0 : ℝ) < 2 ^ i.val := by positivity
    have h3 : (2 : ℝ) ^ (i.val + 1) = 2 * 2 ^ i.val := pow_succ' _ _
    exact (ims_le hG hc (by rintro κ hκ; exact hκ.1)).trans (far_pair' h2 (by linarith)
        (by linarith))
  have sum : ∀ H : Fin N → Set Cv, (∀ i, pw (H i) ≤ 3) → pw (⋃ i, H i) ≤ 3 * N :=
      fun H hH => (w2 H).trans (by
    rw [tsum_fintype]
    exact (Finset.sum_le_sum fun i _ => hH i).trans (by simp [mul_comm]))
  have hD : pw (Ims G D) ≤ 1 := big_le hd hdN hG hc hp
  have hL : pw (Ims G L) ≤ 2 := (ims_le hG hc (by rintro κ hκ; exact hκ.1)).trans (low_le R)
  refine (pw_mono (Γ' := (Ims G (E u) ∪ Ims G (E v)) ∪ (((⋃ i, Ims G (A i)) ∪ ⋃ i,
      Ims G (B i)) ∪ (Ims G D ∪ Ims G L))) ?_).trans ?_
  · rintro c ⟨κ, ⟨⟨h1, x, y, h2, h3, h4, h5⟩, h6⟩, hI⟩
    rw [Int.cast_zero, add_zero] at h2 h3
    rcases h2.eq_or_lt with rfl | h2
    · exact .inl (.inl ⟨κ, ⟨h1, .inl h4⟩, hI⟩)
    rcases h3.eq_or_lt with rfl | h3
    · exact .inl (.inr ⟨κ, ⟨h1, .inr h5⟩, hI⟩)
    by_cases b1 : 2 ^ N ≤ v - x
    · exact .inr (.inr (.inl ⟨κ, ⟨h1, x, y, by linarith, h4, h5⟩, hI⟩))
    by_cases b2 : 2 ^ N ≤ y - u
    · exact .inr (.inr (.inl ⟨κ, ⟨h1, x, y, by linarith, h4, h5⟩, hI⟩))
    by_cases b3 : 1 ≤ v - x
    · obtain ⟨i, hi, i1, i2⟩ := dyad' N b3 (not_le.1 b1)
      exact .inr (.inl (.inl (mem_iUnion.2 ⟨⟨i, hi⟩, κ, ⟨h1, x, ⟨by simp only; linarith,
          by simp only; linarith⟩, y, ⟨h3.le, by linarith⟩, h4, h5⟩, hI⟩)))
    by_cases b4 : 1 ≤ y - u
    · obtain ⟨i, hi, i1, i2⟩ := dyad' N b4 (not_le.1 b2)
      exact .inr (.inl (.inr (mem_iUnion.2 ⟨⟨i, hi⟩, κ, ⟨h1, x, ⟨by linarith, h2.le⟩, y,
          ⟨by simp only; linarith, by simp only; linarith⟩, h4, h5⟩, hI⟩)))
    have k1 := (R.bot x ⟨by linarith, h2⟩).comp (tendsto_nhdsWithin_iff.2 ⟨h4,
        by filter_upwards [Ioo_mem_nhdsGT κ.lt] with s hs using h1 s hs⟩)
    have k2 := (R.top y ⟨h3, by linarith⟩).comp (tendsto_nhdsWithin_iff.2 ⟨h5,
        by filter_upwards [Ioo_mem_nhdsLT κ.lt] with s hs using h1 s hs⟩)
    refine .inr (.inr (.inr ⟨κ, ⟨h1, k1, k2, fun t ht => ?_⟩, hI⟩))
    by_contra hcon
    exact h6 ⟨by simpa [Function.comp_def] using k1, by simpa [Function.comp_def] using k2, t,
        ht, by simpa using not_lt.1 hcon⟩
  · calc _ ≤ (pw (Ims G (E u)) + pw (Ims G (E v))) + ((pw (⋃ i, Ims G (A i)) + pw (⋃ i,
      Ims G (B i))) + (pw (Ims G D) + pw (Ims G L))) :=
        (pw_union_le _ _).trans (add_le_add (pw_union_le _ _) ((pw_union_le _ _).trans
            (add_le_add (pw_union_le _ _) (pw_union_le _ _))))
      _ ≤ (0 + 0) + ((3 * N + 3 * N) + (1 + 2)) := add_le_add (add_le_add (hE u) (hE v))
          (add_le_add (add_le_add (sum _ hA) (sum _ hB)) (add_le_add hD hL))
      _ = 6 * N + 3 := by ring

/-- **The arcs over `(u, v) + j`** -/
theorem bad_le (R : Rct h u v K Φ Ψ) (hd : 0 < d) (hdN : d ≤ 2 ^ N)
    (hG : DifferentiableOn ℂ G (S h)) (hc : ∀ z ∈ S h, deriv G z ≠ 0)
    (hp : ∀ z ∈ S h, G (z + d) = G z) (huv : u < v) (hvu : v < u + 1) (j : ℤ) :
    pw (Ims G {κ | Ov h u v j κ ∧ ¬Gd Ψ j κ}) ≤ 6 * N + 3 :=
  by
  have sh : ∀ i : ℤ, ∀ z ∈ S h, z + i ∈ S h := fun i z hz =>
    ⟨by simpa using hz.1, by simpa using hz.2⟩
  have hG' : DifferentiableOn ℂ (fun z => G (z + j)) (S h) := hG.comp (by fun_prop) (sh j)
  have hc' : {z ∈ S h | deriv (fun z => G (z + j)) z = 0} = ∅ :=
    eq_empty_of_forall_notMem fun z hz =>
      hc _ (sh j z hz.1) (by rw [← deriv_comp_add_const]; exact hz.2)
  refine
    (pw_mono ?_).trans
      (bad_le₀ R hd hdN hG' (by rw [hc']; exact countable_empty)
        (fun z hz => by have := hp _ (sh j z hz); rw [← this]; congr 1; ring) huv hvu)
  rintro c ⟨κ, ⟨⟨h1, x, y, h2, h3, h4, h5⟩, h6⟩, c', hI, hP⟩
  have hD : DifferentiableOn ℂ (fun z : ℂ => z - j) (S h) := by fun_prop
  refine
    ⟨κ.map (isOpen_S h) hD h1,
      ⟨⟨fun t ht => ?_, x - j, y - j, by push_cast; linarith, by push_cast; linarith, ?_,
          ?_⟩,
        fun h7 => h6 ?_⟩,
      c', ⟨hI.1, hI.2.1, fun t ht => ?_⟩, hP⟩
  · simpa [Cv.map, sub_eq_add_neg] using sh (-j) _ (h1 t ht)
  · simpa [Cv.map] using h4.sub_const (j : ℂ)
  · simpa [Cv.map] using h5.sub_const (j : ℂ)
  · simpa [Gd, Cv.map] using h7
  · simpa [Cv.map] using hI.2.2 t ht

end MLC.Wy
