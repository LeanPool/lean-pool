/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WdF
public import LeanPool.MandelbrotLocalConnectivity.CtF
public import LeanPool.MandelbrotLocalConnectivity.BoettR
public import LeanPool.MandelbrotLocalConnectivity.FlD
public import LeanPool.MandelbrotLocalConnectivity.FlH
public import LeanPool.MandelbrotLocalConnectivity.WdE

/-!
# Package F of `Bounds-blueprint.md`, second part: the disks `{G_c < 2^{-k}}`

At the first levels no bush is used as a base, but the filled Julia set `K(f)` itself: `𝕌^k = {G_c
< 2^{-k}}`, `ι` = the inclusion.

* `gr_height`: `W({G_c < 2^{-k}} ∖ K(f)) ≤ 2π 2^k` (Böttcher coordinate).
* `esc_poly`: the horizontal leaves that are not in `{G_c < 2^{-N}}` have total mass `≤ 2π 2^N`.
  This is hypothesis (ii) of (AL) for the first levels; no count is needed.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Wd
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf MLC.Delay MLC.FinOrb

variable {c : ℂ}

/-- the inverse of the Böttcher coordinate, on a strip -/
noncomputable def Rz (c z : ℂ) : ℂ := Btt.Yb (exp (-(2 * π * I * z))) c

lemma gr_small {O : Set ℂ} (hO : IsOpen O) (h : {z | Gr c z = 0} ⊆ O) :
    ∃ ε > 0, ∀ z, Gr c z < ε → z ∈ O :=
  by
  have hc : IsCompact ({z | Gr c z ≤ 1} \ O) :=
    (Metric.isCompact_of_isClosed_isBounded
          (isClosed_le (Delay.Gr_continuous c) continuous_const) (Btt.level_bdd c 1)).diff
      hO
  rcases ({z | Gr c z ≤ 1} \ O).eq_empty_or_nonempty with h0 | h0
  · exact
      ⟨1, one_pos, fun z hz =>
        by_contra fun h1 =>
          (h0 ▸ (⟨hz.le, h1⟩ : z ∈ {z | Gr c z ≤ 1} \ O) : z ∈ (∅ : Set ℂ))⟩
  obtain ⟨a, ha, ha'⟩ := hc.exists_isMinOn h0 (Delay.Gr_continuous c).continuousOn
  have hp : 0 < Gr c a := lt_of_le_of_ne (Gr_nonneg c a) fun h1 => ha.2 (h h1.symm)
  refine ⟨min 1 (Gr c a), lt_min one_pos hp, fun z hz => by_contra fun h1 => ?_⟩
  exact
    absurd (ha' ⟨(hz.trans_le (min_le_left _ _)).le, h1⟩ : Gr c a ≤ Gr c z)
      (not_le.2 (hz.trans_le (min_le_right _ _)))

/-- **`W({G_c < 2^{-k}} ∖ K(f)) ≤ 2π 2^k`** -/
theorem gr_height (hc : c ∈ M) (k : ℕ) {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ}
    {ρ E : ℂ → ℂ}
    (F : Fl.Filled (Om c k) {z | Gr c z = 0} {z | Gr c z = 0} h P D K' ρ E) :
    1 / h ≤ 2 * π * 2 ^ k :=
  by
  have h0 := Btt.Gr_M hc
  have hs : {z | Gr c z = 0} ⊆ Om c k := fun z hz => by
    rw [mem_Om, show Gr c z = 0 from hz]; positivity
  obtain ⟨h', P', A, -⟩ :=
    Pw.exists_annular_family (isOpen_Om c k) ⟨⟨0, hs h0⟩, Om_conn h0 k⟩
      (Om_bdd c k) (ι := Unit) (K := fun _ => {z | Gr c z = 0})
      (fun _ => McL.K_cpt c) (fun _ => ⟨⟨0, h0⟩, McL.K_conn h0⟩)
      (fun _ => Fl.KJ_full c) (fun _ => Fl.KJ_nontrivial c)
      (fun i j hij => absurd rfl hij) (fun _ => hs) ()
  rw [iUnion_const] at A
  have h1 := filled_height F A
  set m : ℝ := (2 : ℝ) ^ (-(k : ℝ)) / (2 * π) with hm
  have hm0 : 0 < m := by positivity
  have e1 : ∀ z : ℂ, Rz c z = Btt.Rb c (-z.re) (2 * π * z.im) := fun z =>
    by
    rw [Rz, Btt.Rb, Crossing.rayG]
    congr 2
    conv_lhs => rw [← re_add_im z]
    push_cast; linear_combination (-2 * π * z.im : ℂ) * I_sq
  have e2 : ∀ z : ℂ, 0 < z.im → Gr c (Rz c z) = 2 * π * z.im := fun z hz => by
    rw [e1, Btt.Rb_gr hc _ (by positivity)]
  have e3 : ∀ z : ℂ, z.im < m → 2 * π * z.im < (2 : ℝ) ^ (-(k : ℝ)) :=
    fun z hz => by rw [hm, lt_div_iff₀ (by positivity)] at hz; linarith
  have h2 : m ≤ h' :=
    by
    refine
      collar_le A Subset.rfl hm0 (R := Rz c) ?_ (fun z hz => ⟨?_, ?_⟩)
        (fun z hz => ?_) (fun O hO hKO => ?_)
        ⟨1, one_pos, fun z hz w hw _ _ e => ?_⟩ fun t ht => ?_
    · refine (Btt.boett hc).diff.comp (by fun_prop) fun z hz => ?_
      have : (-(2 * π * I * z)).re = 2 * π * z.im := by simp
      rw [mem_ofPred_eq, norm_exp, this]
      exact Real.one_lt_exp_iff.2 (mul_pos (by positivity) hz.1)
    · rw [mem_Om, e2 z hz.1]; exact e3 z hz.2
    · rw [mem_ofPred_eq, e2 z hz.1]; exact (mul_pos (by positivity) hz.1).ne'
    · rw [Rz, Rz,
        show -(2 * π * I * (z + 1)) = -(2 * π * I * z) - 2 * π * I by ring,
        exp_sub, exp_two_pi_mul_I, div_one]
    · obtain ⟨ε, hε, h3⟩ := gr_small hO hKO
      refine ⟨ε / (2 * π), by positivity, fun z hz h4 => h3 _ ?_⟩
      rw [e2 z hz.1]; rw [lt_div_iff₀ (by positivity)] at h4; linarith
    · rw [e1, e1,
        Btt.Rb_inj hc (mul_pos (by positivity) hz.1)
          (mul_pos (by positivity) hw.1)] at e
      obtain ⟨e4, n, e5⟩ := e
      refine ⟨-n, Complex.ext ?_ ?_⟩
      · push_cast; simp; linarith
      · have := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) e4
        push_cast
        simpa only [add_im, neg_im, intCast_im, neg_zero, add_zero] using this.symm
    · have hp : 0 < 2 * π * min t m := by have := lt_min ht hm0; positivity
      refine
        ⟨{z | Gr c z < 2 * π * min t m},
          isOpen_lt (Delay.Gr_continuous c) continuous_const, fun z hz => by
          rw [mem_ofPred_eq, show Gr c z = 0 from hz]; exact hp, fun u hu hu' =>
          ?_⟩
      have h3 : 0 < Gr c u := lt_of_le_of_ne (Gr_nonneg c u) fun h => hu' h.symm
      obtain ⟨θ, hθ⟩ := RayL.exists_ray (Btt.boett hc) h3
      have h4 : Gr c u / (2 * π) < min t m := by
        rw [div_lt_iff₀ (by positivity)];
        have h5 : Gr c u < 2 * π * min t m := hu; linarith
      have e6 : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * I).im = y := fun x y => by simp
      have e7 : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * I).re = x := fun x y => by simp
      refine
        ⟨((-θ : ℝ) : ℂ) + ((Gr c u / (2 * π) : ℝ) : ℂ) * I, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [e6]; positivity
      · rw [e6]; exact h4.trans_le (min_le_right _ _)
      · rw [e6]; exact h4.trans_le (min_le_left _ _)
      · rw [e1, e6, e7, neg_neg, mul_div_cancel₀ _ (by positivity)];
        exact hθ.symm
  calc
    1 / h ≤ 1 / m := one_div_le_one_div_of_le hm0 (h2.trans h1)
    _ = 2 * π * 2 ^ k := by
      rw [hm, one_div_div, Real.rpow_neg zero_le_two, Real.rpow_natCast,
        div_inv_eq_mul]

/-- **The leaves that leave `{G_c < 2^{-N}}` have mass `≤ 2π 2^N`.** -/
theorem esc_poly (hc : c ∈ M) {p : ℕ} [NeZero p] {C : ZMod p → Set ℂ} (hC : ∀ i, C i ⊆ {z | Gr c z =
  0}) {lw : ZMod p → ℝ} {Ce : ℝ} (D : Canon (Om c (0 : ℕ)) C lw Ce) (N : ℕ) :
    lm D.XH {ℓ | ℓ ∈ Lv D.XH ∧ ¬ Ct.Full (U := fun k => Om c k) (C := fun _ => C) (fun _ => id)
      N D ℓ} ≤ ENNReal.ofReal (2 * π * 2 ^ N) := by
  have h0 := Btt.Gr_M hc
  have hK : {z | Gr c z = 0} ⊆ Om c N := fun z hz => by
    rw [mem_Om, show Gr c z = 0 from hz]
    positivity
  obtain ⟨h, P, F⟩ := Fl.filled_self (isOpen_Om c N) ⟨⟨0, hK h0⟩, Om_conn h0 N⟩ (Om_bdd c N)
    (fun Q hQ hQ' x hx hb => Fl.unif_hull (Tw.om_unif h0 N) hQ' hQ hb (mem_connectedComponentIn hx))
    hK (McL.K_cpt c) ⟨⟨0, h0⟩, McL.K_conn h0⟩
    (Fl.KJ_full c) (Fl.KJ_nontrivial c)
  refine (mass_cross F D.rh fun ℓ hℓ hℓ' l hl => ?_).trans (ENNReal.ofReal_le_ofReal (gr_height hc N
    F))
  obtain ⟨l1, l2, l3⟩ := hl
  -- the leaf is not in `Om c N`
  have hst : ∀ O, IsOpen O → {z | Gr c z = 0} ⊆ O → ∀ᶠ y in 𝓝[>] (0 : ℝ), l.γ y ∈ O :=
    fun O hO hKO => by
    filter_upwards [Ioo_mem_nhdsGT one_pos, D.h_start ℓ.1 ℓ.2 hℓ' O hO ((hC _).trans hKO)]
      with y hy h2
    rw [l3 y hy]; exact h2
  obtain ⟨y₁, hy₁, hy₁'⟩ : ∃ y ∈ Ioo (0 : ℝ) 1, l.γ y ∉ Om c N := by
    by_contra! hcon
    refine hℓ.2 ⟨l.γ, by have := l.cont; rwa [l1, l2] at this, fun y hy => ⟨hcon y hy,
      by rw [Tw.ft_id, l3 y hy]; rfl⟩, ?_, ?_⟩
    · intro O hO
      obtain ⟨O', o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 hO
      change ∀ᶠ y in 𝓝[>] (0 : ℝ), l.γ y ∈ O
      filter_upwards [Ioo_mem_nhdsGT one_pos, D.h_start ℓ.1 ℓ.2 hℓ' O' o1 o2] with y hy h2
      rw [l3 y hy]; exact o3 h2
    · intro O hO
      obtain ⟨O', o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 hO
      change ∀ᶠ y in 𝓝[<] (1 : ℝ), l.γ y ∈ O
      filter_upwards [Ioo_mem_nhdsLT one_pos, D.h_end ℓ.1 ℓ.2 hℓ' O' o1 o2] with y hy h2
      rw [l3 y hy]; exact o3 h2
  -- the first exit
  set T : Set ℝ := {y | y ∈ Ioo (0 : ℝ) 1 ∧ l.γ y ∉ Om c N} with hT
  have hne : T.Nonempty := ⟨y₁, hy₁, hy₁'⟩
  obtain ⟨v, hv, hv'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).1 (hst _ (isOpen_Om c N) hK)
  have hTv : ∀ y ∈ T, v ≤ y := fun y hy => not_lt.1 fun h2 => hy.2 (hv' ⟨hy.1.1, h2⟩)
  have hbd : BddBelow T := ⟨v, hTv⟩
  have hs : sInf T ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hv (le_csInf hne hTv), (csInf_le hbd ⟨hy₁,
    hy₁'⟩).trans_lt hy₁.2⟩
  have hcs : ContinuousAt l.γ (sInf T) := l.cont.continuousAt
    (by rw [l1, l2]; exact Ioo_mem_nhds hs.1 hs.2)
  have hsO : l.γ (sInf T) ∉ Om c N := (isOpen_Om c N).isClosed_compl.mem_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.1 (csInf_mem_closure hne hbd)).mono fun t ht => ht.2) hcs.tendsto
  have hs0 : l.a < sInf T := by rw [l1]; exact hs.1
  have hs1 : sInf T ≤ l.b := by rw [l2]; exact hs.2.le
  refine ⟨rest l hs0 le_rfl hs1, rest_part _ _ _ _, fun t ht => ?_, ?_, fun Q hQ hQ' => ?_⟩
  · by_contra h2
    have ht : t ∈ Ioo l.a (sInf T) := ht
    rw [l1] at ht
    exact not_lt.2 (csInf_le hbd ⟨⟨ht.1, ht.2.trans hs.2⟩, h2⟩) ht.2
  · intro O hO
    obtain ⟨O', o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 hO
    change ∀ᶠ y in 𝓝[>] l.a, l.γ y ∈ O
    rw [l1]
    exact (hst O' o1 o2).mono fun y hy => o3 hy
  · exact (hcs.eventually (hQ'.isClosed.isOpen_compl.mem_nhds fun h2 => hsO (hQ
    h2))).filter_mono nhdsWithin_le_nhds

end MLC.Wd
