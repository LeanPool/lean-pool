/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyC

/-!
# The Wave Lemma, part D: the analytic part

* `good_le`: the curves that contain images of good arcs over `(u, v) + ja` and `(u, v) + jb`,
  with `ja ≢ jb` mod `d`, have width at most `(K - 1) / 2`. Here the translates of the rectangle
  are disjoint.
* `strip_bound`: **the bound of the Wave Lemma**, from the statement that each curve `Q (Φ (s + i
  ·))` contains the image of a vertical arc, or of arcs over two sides.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal Real

namespace MLC.Wy
open MLC.Funnel MLC.CanonProof MLC.Pw MLC.Wv MLC.Surf

variable {h u v K : ℝ} {Φ Ψ G : ℂ → ℂ} {d N : ℕ}

/-- two arcs over sides whose images are parts of `c`, equal or at disjoint times -/
def Two (G : ℂ → ℂ) (A B : Set Cv) : Set Cv :=
  {c |
    ∃ κ ∈ A,
      ∃ κ' ∈ B,
        ∃ e e',
          (Img G κ e ∧ Part e c) ∧
            (Img G κ' e' ∧ Part e' c) ∧ (κ = κ' ∨ Disjoint (Ioo e.a e.b) (Ioo e'.a e'.b))}

lemma sq_tsum {ι : Type*} {f : ι → ℝ≥0∞} (hf : ∀ i j, i ≠ j → f i = 0 ∨ f j = 0) :
    (∑' i, f i) ^ 2 = ∑' i, f i ^ 2 :=
  by
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have h1 : ∀ j ≠ i, f j = 0 := fun j hj => (hf j i hj).resolve_right hi
    rw [tsum_eq_single i h1, tsum_eq_single i fun j hj => by rw [h1 j hj]; simp]
  · push Not at h; simp [h]

theorem good_le (R : Rct h u v K Φ Ψ) (huv : u < v) (hd : 0 < d) (hG : DifferentiableOn ℂ G (S h))
    (hc : ∀ z ∈ S h, deriv G z ≠ 0) (hp : ∀ z ∈ S h, G (z + d) = G z)
    {ja jb : ℤ} (hj : ¬ (d : ℤ) ∣ ja - jb) :
    pw (Two G {κ | In κ (S h) ∧ Gd Ψ ja κ} {κ | In κ (S h) ∧ Gd Ψ jb κ}) ≤ ENNReal.ofReal ((K - 1)
        / 2) := by
  have hA : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
  set m := mt h Ψ {w | 1 < w.re} with hm
  have mm : Measurable m := mt_meas R hA
  have m0 : ∀ z, m z ≠ 0 → z ∈ S h ∧ 1 < (Ψ z).re := fun z hz => by
    by_contra hcon; exact hz (indicator_of_notMem (fun h => hcon h) _)
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  let J : Bool → ℤ := fun b => if b then ja else jb
  let o : Bool × ℤ → ℤ := fun i => J i.1 + i.2 * d
  have oi : Function.Injective o := by
    rintro ⟨b, k⟩ ⟨b', k'⟩ h
    have h' : J b + k * d = J b' + k' * d := h
    have hb : b = b' := by
      by_contra hb
      apply hj
      cases b <;> cases b' <;> simp only [J, reduceCtorEq, not_true_eq_false, not_false_eq_true,
          ite_true, ite_false, Bool.false_eq_true] at hb h'
      · exact ⟨k - k', by linear_combination -h'⟩
      · exact ⟨k' - k, by linear_combination h'⟩
    subst hb
    have h2 : k * (d : ℤ) = k' * d := by linarith
    rw [mul_right_cancel₀ hd' h2]
  have dis : ∀ z i i', i ≠ i' → m (z - o i) = 0 ∨ m (z - o i') = 0 := fun z i i' hi => by
    by_contra! hcon
    obtain ⟨h1, h2⟩ := m0 _ hcon.1
    refine R.trans huv (j := o i - o i') (sub_ne_zero.2 fun e => hi (oi e)) h1 h2 ?_
    rw [show z - o i + ((o i - o i' : ℤ) : ℂ) = z - o i' by push_cast; ring]
    exact (m0 _ hcon.2).2
  set σ : ℂ → ℝ≥0∞ := fun z => 2⁻¹ * ∑' i, m (z - o i) with hσ
  have hσm : Measurable σ := (Measurable.tsum fun i => mm.comp (measurable_id.sub_const
      _)).const_mul _
  have hσp : ∀ z ∈ S h, σ (z + d) = σ z := fun z _ => by
    simp only [hσ]; congr 1
    let e : Bool × ℤ ≃ Bool × ℤ := (Equiv.refl _).prodCongr (Equiv.addRight 1)
    rw [← e.tsum_eq]
    refine tsum_congr fun i => congrArg m ?_
    simp only [o, e, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_addRight];
        push_cast; ring
  obtain ⟨ρ, h1, h2, h3⟩ := push_per hd hG hp hσm hσp
  -- one good arc has length at least 1/2
  have len1 : ∀ b κ, In κ (S h) → Gd Ψ (J b) κ → 1 ≤ κ.len fun z => m (z - J b) := fun b κ h4 ⟨h5,
      h6, t, ht, h7⟩ => by
    have sh : ∀ z ∈ S h, z - J b ∈ S h := fun z hz => ⟨by simpa using hz.1, by simpa using hz.2⟩
    have h8 := good_len κ (isOpen_S h) (F := fun z => Ψ (z - J b)) (R.d'.comp (by fun_prop) sh)
        h4 h5 h6 ht h7
    refine h8.trans (κ.len_mono fun t ht => ?_)
    by_cases h9 : 1 < (Ψ (κ.γ t - J b)).re
    · rw [indicator_of_mem (show κ.γ t ∈ _ from h9), hm, mt, indicator_of_mem (show κ.γ t - J b ∈
        S h ∩ Ψ ⁻¹' {w | 1 < w.re} from ⟨sh _ (h4 t ht), h9⟩)]
      exact le_of_eq (by simp [deriv_comp_sub_const])
    · rw [indicator_of_notMem (show κ.γ t ∉ _ from h9)]; exact zero_le
  have hJ : ∀ b, o (b, 0) = J b := fun b => by simp [o]
  have half : ∀ b κ, In κ (S h) → Gd Ψ (J b) κ → 2⁻¹ ≤ κ.len σ := fun b κ h4 h5 => by
    have h6 : κ.len (fun z => 2⁻¹ * m (z - J b)) = 2⁻¹ * κ.len fun z => m (z - J b) := by
      unfold Cv.len
      rw [← lintegral_const_mul' _ _ (by simp)]
      exact lintegral_congr fun t => by ring
    calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * 1 := by simp
      _ ≤ _ := mul_le_mul_right (len1 b κ h4 h5) _
      _ = _ := h6.symm
      _ ≤ _ := κ.len_mono fun t _ => by
        simp only [hσ]; gcongr
        have := le_tsum (f := fun i => m (κ.γ t - o i)) (b, 0)
        simpa only [hJ] using this
  have full : ∀ κ, In κ (S h) → Gd Ψ (J true) κ → Gd Ψ (J false) κ → 1 ≤ κ.len σ :=
      fun κ h4 h5 h6 => by
    have h7 : 2⁻¹ * (κ.len (fun z => m (z - J true)) + κ.len fun z => m (z - J false))
        ≤ κ.len (fun z => 2⁻¹ * (m (z - J true) + m (z - J false))) := by
      unfold Cv.len
      refine (mul_le_mul_right (le_lintegral_add _ _) _).trans ?_
      rw [← lintegral_const_mul' _ _ (by simp)]
      exact le_of_eq (lintegral_congr fun t => by ring)
    calc (1 : ℝ≥0∞) = 2⁻¹ * (1 + 1) := by rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by simp)
        (by simp)]
      _ ≤ _ := mul_le_mul_right (add_le_add (len1 true κ h4 h5) (len1 false κ h4 h6)) _
      _ ≤ _ := h7
      _ ≤ _ := κ.len_mono fun t _ => by
        simp only [hσ]; gcongr
        have := _root_.sum_le_tsum (f := fun i => m (κ.γ t - o i)) {(true, 0), (false, 0)}
        rw [Finset.sum_pair (by simp)] at this
        simpa only [hJ] using this
  have hc0 : {z ∈ S h | deriv G z = 0}.Countable := by
    rw [show {z ∈ S h | deriv G z = 0} = ∅ from eq_empty_of_forall_notMem fun z hz => hc z hz.1
        hz.2]; exact countable_empty
  refine (pw_le ⟨h1, ?_⟩).trans (h2.trans ?_)
  · rintro c ⟨κ, ⟨a1, a2⟩, κ', ⟨b1, b2⟩, e, e', ⟨i1, p1⟩, ⟨i2, p2⟩, hdj⟩
    have le1 : ∀ {κ e}, In κ (S h) → Img G κ e → κ.len σ ≤ e.len ρ := fun {κ e} hκ hi => hi.le_len
        (isOpen_S h) hG hc0 h3 hκ
    rcases hdj with rfl | hdj
    · exact (full κ a1 a2 b2).trans ((le1 a1 i1).trans (p1.len_le ρ))
    · have q1 : ∀ {e : Cv}, Part e c → e.len ρ ≤ ∫⁻ t in Ioo e.a e.b, ρ (c.γ t) * ENNReal.ofReal
        ‖c.γ' t‖ := fun {e} hP => by
        have := (show Part e ⟨e.a, e.b, c.γ, c.γ', c.X, e.lt, c.cont.mono hP.1, c.cnt,
            fun t ht => c.der t ⟨hP.1 ht.1, ht.2⟩⟩ from ⟨Subset.rfl, hP.2⟩).len_le ρ
        exact this
      calc (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := (ENNReal.inv_two_add_inv_two).symm
        _ ≤ (∫⁻ t in Ioo e.a e.b, ρ (c.γ t) * ENNReal.ofReal ‖c.γ' t‖) + ∫⁻ t in Ioo e'.a e'.b,
            ρ (c.γ t) * ENNReal.ofReal ‖c.γ' t‖ :=
          add_le_add ((half true κ a1 a2).trans ((le1 a1 i1).trans (q1 p1))) ((half false κ' b1
              b2).trans ((le1 b1 i2).trans (q1 p2)))
        _ = ∫⁻ t in Ioo e.a e.b ∪ Ioo e'.a e'.b, ρ (c.γ t) * ENNReal.ofReal ‖c.γ' t‖ :=
            (lintegral_union measurableSet_Ioo hdj).symm
        _ ≤ c.len ρ := lintegral_mono_set (union_subset p1.1 p2.1)
  · -- the area
    have e1 : ∀ z, σ z ^ 2 = 4⁻¹ * ∑' i, m (z - o i) ^ 2 := fun z => by
      simp only [hσ]; rw [mul_pow, sq_tsum (dis z)]; congr 1
      rw [← ENNReal.inv_pow]; norm_num
    have e2 : ∀ b, ∑' k : ℤ, ∫⁻ z in Fp d h, m (z - o (b, k)) ^ 2 ≤ ENNReal.ofReal (K - 1) :=
        fun b => by
      have e3 : ∀ k : ℤ, ∫⁻ z in Fp d h, m (z - o (b, k)) ^ 2 = ∫⁻ z, (Fp d h).indicator (fun _ =>
          1) (z + o (b, k)) * m z ^ 2 := fun k => by
        rw [← lintegral_indicator fp_meas, ← lintegral_add_right_eq_self _ (o (b, k) : ℂ)]
        refine lintegral_congr fun z => ?_
        by_cases hz : z + o (b, k) ∈ Fp d h <;> simp [hz]
      simp_rw [e3]
      rw [← lintegral_tsum (f := fun (k : ℤ) z => (Fp d h).indicator (fun _ => (1 : ℝ≥0∞))
          (z + o (b, k)) * m z ^ 2) fun k => (((measurable_const.indicator fp_meas).comp
          (measurable_id.add_const _)).mul (mm.pow_const 2)).aemeasurable]
      refine (lintegral_mono fun z => ?_).trans ((mt_area R hA).trans ?_)
      · simp only
        rw [ENNReal.tsum_mul_right]
        by_cases hz : m z = 0
        · rw [show mt h Ψ {w | 1 < w.re} z = m z from rfl, hz]; simp
        have hzS : z + J b ∈ S h := ⟨by simpa using (m0 z hz).1.1, by simpa using (m0 z hz).1.2⟩
        rw [tsum_eq_single (-⌊(z + J b).re / d⌋) fun k hk => ?_]
        · exact (mul_le_mul_left (indicator_le_self' (fun _ _ => zero_le) _) _).trans (by rw
            [one_mul])
        · refine indicator_of_notMem (fun hz1 => hk ((fp_mem hd hzS k).1 ?_)) _
          convert hz1 using 1; simp only [o]; push_cast; ring
      · refine (measure_mono (t := Ioo 1 K ×ℂ Ioo 0 1) (by rintro z ⟨h1, h2⟩; exact ⟨⟨h2, h1.1.2⟩,
          h1.2⟩)).trans ?_
        rw [vol_Bx']; simp
    calc ∫⁻ z in Fp d h, σ z ^ 2 = 4⁻¹ * ∑' i, ∫⁻ z in Fp d h, m (z - o i) ^ 2 := by
          simp_rw [e1]
          rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum (f := fun i z => m (z - o i) ^ 2)
              fun i => ((mm.comp (measurable_id.sub_const _)).pow_const 2).aemeasurable]
      _ = 4⁻¹ * ∑' b, ∑' k : ℤ, ∫⁻ z in Fp d h, m (z - o (b, k)) ^ 2 := by rw [tsum_prod']
      _ ≤ 4⁻¹ * (2 * ENNReal.ofReal (K - 1)) := by
          gcongr
          rw [tsum_fintype]
          exact (Finset.sum_le_sum fun b _ => e2 b).trans (by simp)
      _ = ENNReal.ofReal ((K - 1) / 2) := by
          rw [show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal 4⁻¹ by rw
              [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp, show (2 : ℝ≥0∞) =
              ENNReal.ofReal 2 by simp,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring

/-- vertical arcs -/
lemma vert_le (hh : 0 < h) (hd : 0 < d) (hG : DifferentiableOn ℂ G (S h))
    (hc : {z ∈ S h | deriv G z = 0}.Countable) (hp : ∀ z ∈ S h, G (z + d) = G z) :
    pw
        (Ims G
          {κ |
            In κ (S h) ∧
              Tendsto (fun t => (κ.γ t).im) (𝓝[>] κ.a) (𝓝 0) ∧
                Tendsto (fun t => (κ.γ t).im) (𝓝[<] κ.b) (𝓝 h)}) ≤
      ENNReal.ofReal (d / h) :=
  by
  obtain ⟨ρ, h1, h2, h3⟩ :=
    push_per hd hG hp (σ := fun _ => ENNReal.ofReal (1 / h)) measurable_const fun _ _ => rfl
  refine (pw_le ⟨h1, ?_⟩).trans (h2.trans ?_)
  · rintro c ⟨κ, ⟨hκ, k1, k2⟩, c', hi, hpt⟩
    refine le_trans ?_ ((hi.le_len (isOpen_S h) hG hc h3 hκ).trans (hpt.len_le ρ))
    have h5 :=
      κ.im_le_len (F := fun z => (1 / h : ℝ) * z) (isOpen_S h) (by fun_prop) hκ (α :=
        1 / h * 0) (β := 1 / h * h) (by simpa [re_ofReal_mul] using k1.const_mul (1 / h))
        (by simpa using k2.const_mul (1 / h))
    have h6 : (1 / h * h - 1 / h * 0) = 1 := by field_simp; ring
    rw [h6, ENNReal.ofReal_one] at h5
    refine h5.trans (le_of_eq ?_)
    congr 1; funext z
    rw [deriv_const_mul_field, deriv_id'', mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)]
  · rw [setLIntegral_const, fp_vol, ← ENNReal.ofReal_pow (by positivity), ←
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq; congr 1; field_simp

/-- **The bound of the Wave Lemma.** `P` is injective modulo 1; almost every curve `P (Φ (s + i
·))`, `1 < s < K`, contains the image under `G` of a vertical arc, or of arcs over two sides that
are
different modulo the period `d` of `G`. -/
theorem strip_bound (R : Rct h u v K Φ Ψ) (hh : 0 < h) (huv : u < v) (hvu : v < u + 1)
    (hd : 0 < d) (hdN : d ≤ 2 ^ N) (hG : DifferentiableOn ℂ G (S h)) (hc : ∀ z ∈ S h, deriv G z ≠ 0)
    (hp : ∀ z ∈ S h, G (z + d) = G z) {ja jb : ℤ} (hj : ¬ (d : ℤ) ∣ ja - jb) {P : ℂ → ℂ}
        (hP : DifferentiableOn ℂ P (S h)) (hPi : ∀ z ∈ S h, ∀ w ∈ S h, P z = P w → ∃ i : ℤ, w =
        z + i)
    {X : Set ℝ} (hX : volume (Ioo 1 K \ X) = 0)
    (H : ∀ s ∈ X ∩ Ioo 1 K, ∀ c, Leaf (fun w => P (Φ w)) s c → c ∈ Ims G {κ | In κ (S h)
        ∧ Tendsto (fun t => (κ.γ t).im) (𝓝[>] κ.a) (𝓝 0) ∧ Tendsto (fun t => (κ.γ t).im) (𝓝[<]
        κ.b) (𝓝 h)} ∪
      Two G {κ | Ov h u v ja κ} {κ | Ov h u v jb κ}) : om h u v ≤ ENNReal.ofReal (2 ^ (N + 1)
          / h + 24 * N + 13) := by
  refine R.om_le.trans (ENNReal.ofReal_le_ofReal ?_)
  by_contra! hcon
  have hpos : 0 < (2 : ℝ) ^ (N + 1) / h := by positivity
  have hK : 1 < K := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
  -- the leaves, from the rectangle `(1, K)`
  have sub : ∀ w ∈ Bx (K - 1), w + 1 ∈ Bx K ∧ 1 < (w + 1).re := fun w hw => by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp; linarith [hw.1.1]
    · simp; linarith [hw.1.2]
    · simpa using hw.2
    · simp; linarith [hw.1.1]
  have hq : DifferentiableOn ℂ (fun w => P (Φ (w + 1))) (Bx (K - 1)) := hP.comp (R.d.comp (by
      fun_prop) fun w hw => (sub w hw).1) fun w hw => R.m (sub w hw).1
  have hi : InjOn (fun w => P (Φ (w + 1))) (Bx (K - 1)) := fun w hw w' hw' e => by
    obtain ⟨i, hi⟩ := hPi _ (R.m (sub w hw).1) _ (R.m (sub w' hw').1) e
    have h1 : i = 0 := by
      by_contra h0
      refine R.trans huv h0 (R.m (sub w hw).1) (by rw [R.l _ (sub w hw).1]; exact (sub w hw).2) ?_
      rw [← hi, R.l _ (sub w' hw').1]; exact (sub w' hw').2
    rw [h1, Int.cast_zero, add_zero] at hi
    have h2 := congrArg Ψ hi
    rw [R.l _ (sub w hw).1, R.l _ (sub w' hw').1] at h2
    exact (add_right_cancel h2).symm
  set Y : Set ℝ := (fun x : ℝ => x + 1) ⁻¹' (X ∩ Ioo 1 K) with hY
  have h1 := leaf_lower hq hi (X := Y) fun x hx => ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have h2 : ENNReal.ofReal (K - 1) ≤ volume Y := by
    rw [hY, measure_preimage_add_right]
    calc ENNReal.ofReal (K - 1) = volume (Ioo 1 K) := by rw [Real.volume_Ioo]
      _ ≤ volume (X ∩ Ioo 1 K ∪ Ioo 1 K \ X) := measure_mono fun x hx => by
          by_cases h : x ∈ X; exacts [.inl ⟨h, hx⟩, .inr ⟨hx, h⟩]
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hX, add_zero])
  have hc0 : {z ∈ S h | deriv G z = 0}.Countable := by
    rw [show {z ∈ S h | deriv G z = 0} = ∅ from eq_empty_of_forall_notMem fun z hz => hc z hz.1
        hz.2]; exact countable_empty
  have h3 : pw {c | ∃ x ∈ Y, Leaf (fun w => P (Φ (w + 1))) x c} ≤ ENNReal.ofReal (d / h)
      + ((6 * N + 3) + ((6 * N + 3) + ENNReal.ofReal ((K - 1) / 2))) := by
    refine (pw_mono (Γ' := _ ∪ (Ims G {κ | Ov h u v ja κ ∧ ¬ Gd Ψ ja κ} ∪ (Ims G {κ | Ov h u v jb
        κ ∧ ¬ Gd Ψ jb κ} ∪ Two G {κ | In κ (S h) ∧ Gd Ψ ja κ} {κ | In κ (S h) ∧ Gd Ψ jb κ})))
        ?_).trans
      ((pw_union_le _ _).trans (add_le_add (vert_le hh hd hG hc0 hp) ((pw_union_le _ _).trans
          (add_le_add (bad_le R hd hdN hG hc hp huv hvu ja)
        ((pw_union_le _ _).trans (add_le_add (bad_le R hd hdN hG hc hp huv hvu jb)
            (good_le R huv hd hG hc hp hj)))))))
    rintro c ⟨x, hx, hl⟩
    rcases H (x + 1) hx c ⟨hl.1, hl.2.1, fun y hy => by rw [hl.2.2 y hy]; push_cast; ring_nf⟩
        with h4 | ⟨κ, k1, κ', k2, e, e', k3, k4, k5⟩
    · exact .inl h4
    by_cases g1 : Gd Ψ ja κ
    · by_cases g2 : Gd Ψ jb κ'
      · exact .inr (.inr (.inr ⟨κ, ⟨k1.1, g1⟩, κ', ⟨k2.1, g2⟩, e, e', k3, k4, k5⟩))
      · exact .inr (.inr (.inl ⟨κ', ⟨k2, g2⟩, e', k4⟩))
    · exact .inr (.inl ⟨κ, ⟨k1, g1⟩, e, k3⟩)
  have h4 := h2.trans (h1.trans h3)
  have hN : (6 * N + 3 : ℝ≥0∞) = ENNReal.ofReal (6 * N + 3) := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_natCast]; simp
  have dh : (0 : ℝ) ≤ d / h := by positivity
  rw [hN, ← ENNReal.ofReal_add (by positivity) (by linarith), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add dh (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have h5 : (d : ℝ) / h ≤ 2 ^ N / h := by gcongr; exact_mod_cast hdN
  have h6 : (2 : ℝ) ^ (N + 1) / h = 2 * (2 ^ N / h) := by rw [pow_succ]; ring
  linarith

end MLC.Wy
