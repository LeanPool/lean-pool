/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlF
public import LeanPool.MandelbrotLocalConnectivity.MrB

/-!
# The filled annular cover exists

`notes-review/Bounds-blueprint.md`, package A6a. **`fillExists : FillExists`.**

*Proof.* Let `P : S h → U ∖ 𝒦` be the annular cover at `K`. For small `ε` it is injective modulo
`1` on `S ε`, so `D₀ = K ∪ P(S ε) ⊆ U` is `K` with an annulus. Stretch the annulus: `σ(x + iy) = x
+ i s(y)`, with `s(y) = y` for `y ≤ ε/2` and `s(ε) = h`,
is a diffeomorphism of `S ε` onto `S h` with bounded dilatation. So `g : D₀ → U`, `g = id` near
`K`, `g(P z) = P(σ z)`, is smooth with bounded dilatation. By the measurable Riemann mapping
theorem (`Mr.smoothMRMT`) there is a homeomorphism `w` of the plane
such that `ρ = g ∘ w⁻¹` is holomorphic on `D = w(D₀)`. With `K' = w(K)` and `E = w ∘ P ∘ σ⁻¹` this
is the filled cover. No reflection principle and no welding of circles is needed, since `g = id`
near `K`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped ContDiff

namespace MLC.Fl
open MLC.CanonProof MLC.Funnel MLC.CoverFacts
open MLC.Pseudo (QR)
open MLC.Unif (Hull)

/-! ## The stretch -/

/-- a smooth increasing function, the identity for small `y`, with `s ε = h` -/
lemma exists_stretch {ε h : ℝ} (hε : 0 < ε) (hh : ε < h) :
    ∃ (s : ℝ ≃o ℝ) (κ : ℝ), 1 ≤ κ ∧ ContDiff ℝ ∞ s ∧ (∀ y ≤ ε / 2, s y = y) ∧
      s ε = h ∧ ∀ y ∈ Icc 0 ε, 1 ≤ deriv s y ∧ deriv s y ≤ κ := by
  set l : ℝ → ℝ := fun y => (y - ε / 2) / (ε / 2) with hl
  set r : ℝ → ℝ := fun y => (h - ε) * Real.smoothTransition (l y) with hr
  have hlm : Monotone l := fun a b hab => by simp only [hl]; gcongr
  have hrm : Monotone r := fun a b hab =>
    mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (hlm hab)) (by linarith)
  have hrs : ContDiff ℝ ∞ r :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (by simp only [hl]; fun_prop))
  have hr0 : ∀ y, 0 ≤ r y := fun y => mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  have hsm : StrictMono fun y => y + r y := strictMono_id.add_monotone hrm
  have hsc : ContDiff ℝ ∞ fun y => y + r y := contDiff_id.add hrs
  have h0 : ∀ y ≤ ε / 2, r y = 0 := fun y hy => by
    have hly : l y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp only [hr, Real.smoothTransition.zero_of_nonpos hly, mul_zero]
  have hsurj : Surjective fun y => y + r y :=
    hsc.continuous.surjective
      (tendsto_atTop_mono (fun y => le_add_of_nonneg_right (hr0 y)) tendsto_id)
      (tendsto_id.congr' (by
        filter_upwards [eventually_le_atBot (ε / 2)] with y hy using by rw [h0 y hy]; simp))
  have hd : ∀ y, deriv (fun y => y + r y) y = 1 + deriv r y := fun y =>
    ((hasDerivAt_id y).add (hrs.differentiable (by simp) y).hasDerivAt).deriv
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ε)).exists_bound_of_continuousOn
    (hrs.continuous_deriv (by simp)).continuousOn
  refine ⟨hsm.orderIsoOfSurjective _ hsurj, 1 + |M|, by linarith [abs_nonneg M],
    hsc, fun y hy => ?_, ?_, fun y hy => ?_⟩
  · change y + r y = y; rw [h0 y hy, add_zero]
  · change ε + r ε = h
    have hle : l ε = 1 := by
      rw [hl]
      field_simp
      ring
    change ε + (h - ε) * Real.smoothTransition (l ε) = h
    rw [hle, Real.smoothTransition.one]
    ring
  · change 1 ≤ deriv (fun y => y + r y) y ∧ deriv (fun y => y + r y) y ≤ _
    rw [hd]
    have h1 := hM y hy
    rw [Real.norm_eq_abs] at h1
    exact ⟨by linarith [hrm.deriv_nonneg (x := y)],
      by linarith [le_abs_self (deriv r y), le_abs_self M]⟩

/-- the stretch of the strip -/
noncomputable def str (s : ℝ → ℝ) (z : ℂ) : ℂ := z.re + s z.im * I

private lemma continuous_str {s : ℝ → ℝ} (hs : Continuous s) : Continuous (str s) := by
  unfold str
  exact (continuous_ofReal.comp continuous_re).add
    ((continuous_ofReal.comp (hs.comp continuous_im)).mul continuous_const)

@[simp] lemma str_re (s : ℝ → ℝ) (z : ℂ) : (str s z).re = z.re := by simp [str]
@[simp] lemma str_im (s : ℝ → ℝ) (z : ℂ) : (str s z).im = s z.im := by simp [str]

lemma str_add (s : ℝ → ℝ) (z : ℂ) (n : ℤ) : str s (z + n) = str s z + n := by
  apply Complex.ext <;> simp

lemma str_dil {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) {κ : ℝ} {z : ℂ}
    (h1 : 1 ≤ deriv s z.im) (h2 : deriv s z.im ≤ κ) :
    ContDiffAt ℝ ∞ (str s) z ∧ 0 < (fderiv ℝ (str s) z).det ∧ QR κ (fderiv ℝ (str s) z) := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => ((z.re : ℝ) : ℂ) := ofRealCLM.contDiff.comp reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => ((s z.im : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (hs.comp imCLM.contDiff)
  have hc : ContDiff ℝ ∞ (str s) := hre.add (him.mul contDiff_const)
  have hD : ∀ v, fderiv ℝ (str s) z v = v.re + (deriv s z.im * v.im : ℝ) * I := fun v => by
    have e1 : HasFDerivAt (fun z : ℂ => ((z.re : ℝ) : ℂ)) (ofRealCLM.comp reCLM) z :=
      (ofRealCLM.comp reCLM).hasFDerivAt
    have e2 : HasFDerivAt (fun z : ℂ => ((s z.im : ℝ) : ℂ))
        (ofRealCLM.comp (deriv s z.im • imCLM)) z :=
      ofRealCLM.hasFDerivAt.comp z
        ((hs.differentiable (by simp) z.im).hasDerivAt.comp_hasFDerivAt z imCLM.hasFDerivAt)
    have e3 : HasFDerivAt (str s) _ z := e1.add (e2.mul_const I)
    rw [e3.fderiv]; simp [mul_comm]
  have hdet : (fderiv ℝ (str s) z).det = deriv s z.im := by rw [Pseudo.det_eq, hD, hD]; simp
  refine ⟨hc.contDiffAt, by rw [hdet]; linarith, ?_⟩
  rw [QR, hdet]
  have hn : ‖fderiv ℝ (str s) z‖ ≤ deriv s z.im :=
    ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => by
    rw [hD]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← normSq_eq_norm_sq, mul_pow, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp
    nlinarith [mul_nonneg (mul_self_nonneg v.re) (by nlinarith : (0 : ℝ) ≤ deriv s z.im ^ 2 - 1)]
  nlinarith [norm_nonneg (fderiv ℝ (str s) z)]

/-! ## A continuum with an annulus around it -/

section
variable {K Y : Set ℂ} {P : ℂ → ℂ} {h ε : ℝ} (A : AC K Y P h) (hKY : Disjoint K Y)
  (hK : IsCompact K) (hε : 0 < ε) (hεh : ε ≤ h)
  (hi : ∀ z ∈ S ε, ∀ w ∈ S ε, P z = P w → ∃ n : ℤ, w = z + n)
include A

lemma ac_open : ∀ G ⊆ S h, IsOpen G → IsOpen (P '' G) := fun G hG ho =>
  isOpen_iff_mem_nhds.2
    (by
      rintro _ ⟨z, hz, rfl⟩
      rw [← (A.strict (hG hz)).map_nhds_eq (A.deriv_ne z (hG hz))];
      exact image_mem_map (ho.mem_nhds hz))

lemma ann_open {t : ℝ} (ht : 0 < t) (hth : t ≤ h) : IsOpen (K ∪ P '' S t) :=
  isOpen_iff_mem_nhds.2
    (by
      rintro x (hx | hx)
      · obtain ⟨G, g1, g2, g3⟩ := A.onto t ht
        filter_upwards [g1.mem_nhds (g2 hx)] with u hu
        by_cases h' : u ∈ K
        · exact .inl h'
        · obtain ⟨z, hz, hz', rfl⟩ := g3 u hu h'
          exact .inr ⟨z, ⟨hz.1, hz'⟩, rfl⟩
      · exact
          mem_of_superset ((ac_open A _ (S_mono hth) (isOpen_S t)).mem_nhds hx)
            subset_union_right)

include hK hεh in
lemma ann_closed {t : ℝ} (ht : t < ε) : IsClosed (K ∪ P '' {z | 0 < z.im ∧ z.im ≤ t}) :=
  by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hxK : x ∉ K := fun h => hx (.inl h)
  obtain ⟨O, O', o1, o2, o3, o4, o5⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK (isCompact_singleton (x := x))
      (disjoint_singleton_right.2 hxK)
  obtain ⟨δ, d1, d2⟩ := A.low O o1 o3
  have h1 : IsCompact (P '' (Icc 0 1 ×ℂ Icc δ t)) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      (A.diff.continuousOn.mono fun z hz =>
        ⟨d1.trans_le hz.2.1, hz.2.2.trans_lt (ht.trans_le hεh)⟩)
  have h2 : x ∉ P '' (Icc 0 1 ×ℂ Icc δ t) := by rintro ⟨z, hz, rfl⟩; exact hx (.inr ⟨z,
      ⟨d1.trans_le hz.2.1, hz.2.2⟩, rfl⟩)
  filter_upwards [o2.mem_nhds (o4 rfl), h1.isClosed.isOpen_compl.mem_nhds h2] with u hu hu'
  rintro (hu2 | ⟨z, ⟨hz1, hz2⟩, rfl⟩)
  · exact disjoint_left.1 o5 (o3 hu2) hu
  · have hz : z ∈ S h := ⟨hz1, hz2.trans_lt (ht.trans_le hεh)⟩
    by_cases h3 : z.im < δ
    · exact disjoint_left.1 o5 (d2 z hz h3) hu
    · have e : P (z + (-⌊z.re⌋ : ℤ)) = P z := by
        have :=
          per_int (f := P) (c := 0) (fun z hz => by rw [A.period z hz, add_zero]) hz
            (-⌊z.re⌋);
        simpa using this
      refine hu' ⟨z + (-⌊z.re⌋ : ℤ), ⟨?_, ?_⟩, e⟩
      · have h4 := Int.floor_le z.re; have h5 := (Int.lt_floor_add_one z.re).le
        simp only [mem_preimage, add_re, intCast_re, mem_Icc]; push_cast;
        constructor <;> linarith
      · simp only [mem_preimage, add_im, intCast_im, add_zero, mem_Icc];
        exact ⟨not_lt.1 h3, hz2⟩

include hKY hK hεh hi in
/-- **The complement of `K` with an annulus is connected.** -/
lemma ann_full {t : ℝ} (ht0 : 0 < t) (ht : t < ε) : IsPreconnected (K ∪ P '' {z | 0 < z.im ∧ z.im ≤
  t})ᶜ := by
  set C := K ∪ P '' {z | 0 < z.im ∧ z.im ≤ t} with hC
  have hCc : IsClosed C := ann_closed A hK hεh ht
  have hKP : ∀ z ∈ S h, P z ∉ K := fun z hz hz' => disjoint_left.1 hKY hz' (A.maps hz)
  have hSε : S ε ⊆ S h := S_mono hεh
  set R := P '' {z | t < z.im ∧ z.im < ε} with hR
  have hRc : IsConnected R := by
    refine IsConnected.image ⟨⟨((t + ε) / 2 : ℝ) * I,
      by simp only [mem_ofPred_eq, im_ofReal_mul, I_im]; constructor
      <;> linarith⟩, ?_⟩ _ (A.diff.continuousOn.mono fun z hz => hSε ⟨ht0.trans hz.1, hz.2⟩)
    exact ((convex_halfSpace_im_gt t).inter (convex_halfSpace_im_lt ε)).isPreconnected
  have hout : ∀ z ∈ S ε, t < z.im → P z ∉ C := by
    rintro z hz hz' (h1 | ⟨w, ⟨hw, hw'⟩, e⟩)
    · exact hKP z (hSε hz) h1
    · obtain ⟨n, hn⟩ := hi w ⟨hw, hw'.trans_lt ht⟩ z hz e
      rw [hn] at hz'; simp at hz'; linarith
  have hRC : R ⊆ Cᶜ := by rintro _ ⟨z, hz, rfl⟩; exact hout z ⟨ht0.trans hz.1, hz.2⟩ hz.1
  have key : ∀ x ∈ Cᶜ, R ⊆ connectedComponentIn Cᶜ x := fun x hx => by
    set V := connectedComponentIn Cᶜ x
    have hxV : x ∈ V := mem_connectedComponentIn hx
    have hVs : V ⊆ Cᶜ := connectedComponentIn_subset _ _
    obtain ⟨y, hy⟩ : (frontier V).Nonempty := nonempty_frontier_iff.2 ⟨⟨x, hxV⟩, fun h => by
      have h1 : ((t / 2 : ℝ) : ℂ) * I ∈ {z : ℂ | 0 < z.im ∧ z.im ≤ t} :=
        by simp only [mem_ofPred_eq, im_ofReal_mul, I_im]; constructor <;> linarith
      exact hVs (h ▸ mem_univ (P (((t / 2 : ℝ) : ℂ) * I))) (.inr ⟨_, h1, rfl⟩)⟩
    have hyV := frontier_subset_closure hy
    have hyC : y ∈ C := frontier_comp_subset hCc x hy
    -- a point of the curve at height `t`
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ S ε, P z = y := by
      by_contra hcon
      have h1 : y ∈ K ∪ P '' S t := hyC.imp id fun ⟨z, hz, e⟩ => absurd ⟨z, ⟨hz.1, hz.2.trans_lt
        ht⟩, e⟩ hcon
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hyV _ (ann_open A ht0 (ht.le.trans hεh)) h1
      exact hVs hv' (hv.imp id fun ⟨z, hz, e⟩ => ⟨z, ⟨hz.1, hz.2.le⟩, e⟩)
    obtain ⟨_, ⟨u, hu, rfl⟩, huV⟩ := mem_closure_iff.1 hyV _ (ac_open A _ hSε (isOpen_S ε)) ⟨z, hz,
      rfl⟩
    have hut : t < u.im := by
      by_contra! hcon; exact hVs huV (.inr ⟨u, ⟨hu.1, hcon⟩, rfl⟩)
    have h9 := hRc.isPreconnected.subset_connectedComponentIn (x := P u) ⟨u, ⟨hut, hu.2⟩, rfl⟩ hRC
    rwa [← connectedComponentIn_eq huV] at h9
  obtain ⟨r, hr⟩ := hRc.nonempty
  have e : Cᶜ = connectedComponentIn Cᶜ r := Subset.antisymm (fun x hx => connectedComponentIn_eq
    (key x hx hr) ▸ mem_connectedComponentIn hx) (connectedComponentIn_subset _ _)
  rw [e]; exact isPreconnected_connectedComponentIn

include hKY hK hε hεh hi in
lemma ann_hull (hb : Bornology.IsBounded (K ∪ P '' S ε)) : Hull (K ∪ P '' S ε) :=
  by
  intro Q hQs hQ x hxQ hxb
  by_contra hx
  have : Nonempty (Ioo 0 ε) := ⟨⟨ε / 2, by constructor <;> linarith⟩⟩
  obtain ⟨⟨t, ht0, ht⟩, htQ⟩ :=
    hQ.elim_directed_cover (fun t : Ioo 0 ε => K ∪ P '' S t)
      (fun t => ann_open A t.property.1 (t.property.2.le.trans hεh))
      (fun y hy => by
        rcases hQs hy with h1 | ⟨z, hz, rfl⟩
        · exact mem_iUnion.2 ⟨⟨ε / 2, by constructor <;> linarith⟩, .inl h1⟩
        · refine
            mem_iUnion.2
              ⟨⟨(z.im + ε) / 2, by constructor <;> linarith [hz.1, hz.2]⟩,
                .inr ⟨z, ⟨hz.1, ?_⟩, rfl⟩⟩
          change z.im < (z.im + ε) / 2; linarith [hz.2])
      (fun a b =>
        ⟨⟨max a b, lt_max_of_lt_left a.property.1, max_lt a.property.2 b.property.2⟩,
          union_subset_union_right _ (image_mono (S_mono (le_max_left _ _))),
          union_subset_union_right _ (image_mono (S_mono (le_max_right _ _)))⟩)
  set C := K ∪ P '' {z | 0 < z.im ∧ z.im ≤ t}
  have hCs : C ⊆ K ∪ P '' S ε :=
    union_subset_union_right _ (image_mono fun z hz => ⟨hz.1, hz.2.trans_lt ht⟩)
  have h1 : Cᶜ ⊆ connectedComponentIn Qᶜ x :=
    (ann_full A hKY hK hεh hi ht0 ht).subset_connectedComponentIn (fun h => hx (hCs h))
      (compl_subset_compl.2
        (htQ.trans (union_subset_union_right _ (image_mono fun z hz => ⟨hz.1, hz.2.le⟩))))
  exact
    NormedSpace.unbounded_univ ℝ ℂ
      (((hb.subset hCs).union (hxb.subset h1)).subset (by rw [union_compl_self]))
end

lemma bdd_image (w : ℂ ≃ₜ ℂ) {B : Set ℂ} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (w '' B) :=
  (hB.isCompact_closure.image w.continuous).isBounded.subset (image_mono subset_closure)

/-- the hull property is topological -/
lemma hull_image (w : ℂ ≃ₜ ℂ) {D : Set ℂ} (hD : Hull D) : Hull (w '' D) := by
  intro Q hQs hQ x hxQ hxb
  have h1 : w.symm x ∉ w.symm '' Q := by rintro ⟨q, hq, e⟩; exact hxQ (w.symm.injective e ▸ hq)
  refine ⟨w.symm x, hD (w.symm '' Q) ?_ (hQ.image w.symm.continuous) _ h1 ?_, w.apply_symm_apply x⟩
  · rintro _ ⟨q, hq, rfl⟩; obtain ⟨d, hd, rfl⟩ := hQs hq; rwa [w.symm_apply_apply]
  · have h2 := w.symm.image_connectedComponentIn (s := Qᶜ) (x := x) hxQ
    rw [image_compl_eq w.symm.bijective] at h2
    rw [← h2]; exact bdd_image w.symm hxb

/-! ## The theorem -/

/-- **A6a.** The annular cover of `U ∖ 𝒦` at `K` can be filled in. -/
theorem fillExists : FillExists :=
  by
  intro U 𝒦 K h P hUo hUc hUb h𝒦 h𝒦U hK𝒦 hK hKc hKf hKn hcl hA A
  have hKY : Disjoint K (U \ 𝒦) := disjoint_left.2 fun x hx hx' => hx'.2 (hK𝒦 hx)
  obtain ⟨ε₁, e1, e2⟩ := A.inj
  have hh := A.h_pos
  set ε := min ε₁ h / 2 with hεd
  have hm : 0 < min ε₁ h := lt_min e1 hh
  have hε : 0 < ε := by positivity
  have hεh : ε < h := by have := min_le_right ε₁ h; linarith
  have hεε : ε < ε₁ := by have := min_le_left ε₁ h; linarith
  have hSε : S ε ⊆ S h := S_mono hεh.le
  have hi : ∀ z ∈ S ε, ∀ w ∈ S ε, P z = P w → ∃ n : ℤ, w = z + n := fun z hz w hw e =>
    e2 z (hSε hz) w (hSε hw) (hz.2.trans hεε) (hw.2.trans hεε) e
  have hPi : ∀ (n : ℤ), ∀ z ∈ S h, P (z + n) = P z := fun n z hz => by
    have := per_int (f := P) (c := 0) (fun z hz => by rw [A.period z hz, add_zero]) hz n;
    simpa using this
  have hKP : ∀ z ∈ S h, P z ∉ K := fun z hz hz' => disjoint_left.1 hKY hz' (A.maps hz)
  obtain ⟨s, κ, hκ, s1, s2, s3, s4⟩ := exists_stretch hε hεh
  have hs0 : s 0 = 0 := s2 0 (by positivity)
  have hσ : ∀ z ∈ S ε, str s z ∈ S h := fun z hz =>
    ⟨by rw [str_im, ← hs0]; exact s.strictMono hz.1, by rw [str_im, ← s3]; exact s.strictMono hz.2⟩
  have hσ' : ∀ z ∈ S h, str s.symm z ∈ S ε := fun z hz =>
    ⟨by rw [str_im, ← s.symm_apply_apply 0, hs0]; exact s.symm.strictMono hz.1, by
      rw [str_im, ← s.symm_apply_apply ε, s3]; exact s.symm.strictMono hz.2⟩
  have hσσ : ∀ z, str s (str s.symm z) = z := fun z => by apply Complex.ext <;> simp
  have hσi : ∀ z : ℂ, z.im < ε / 2 → str s z = z := fun z hz => by
    apply Complex.ext <;> simp [s2 _ hz.le]
  have hσi' : ∀ z : ℂ, z.im < ε / 2 → str s.symm z = z := fun z hz => by
    apply Complex.ext <;>
      simp [s.symm_apply_eq, s2 _ hz.le]
        -- the smooth map
  classical
  set g : ℂ → ℂ := fun x => if H : ∃ z ∈ S ε, P z = x then P (str s H.choose) else x with hg
  have gP : ∀ z ∈ S ε, g (P z) = P (str s z) := fun z hz =>
    by
    have H : ∃ z' ∈ S ε, P z' = P z := ⟨z, hz, rfl⟩
    simp only [hg]; rw [dite_eq_left H]
    obtain ⟨n, hn⟩ := hi _ H.choose_spec.1 z hz H.choose_spec.2
    conv_rhs => rw [hn, str_add, hPi n _ (hσ _ H.choose_spec.1)]
  have gK : ∀ x ∈ K, g x = x := fun x hx => by
    simp only [hg]
    rw [dite_eq_right]
    rintro ⟨z, hz, rfl⟩
    exact hKP z (hSε hz) hx
  have gid : ∀ x ∈ K ∪ P '' S (ε / 2), g x = x :=
    by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · exact gK x hx
    · rw [gP z ⟨hz.1, by linarith [hz.2]⟩, hσi z hz.2]
  set D₀ := K ∪ P '' S ε with hD₀
  have hD₀o : IsOpen D₀ := ann_open A hε hεh.le
  have hD₁o : IsOpen (K ∪ P '' S (ε / 2)) := ann_open A (by positivity) (by linarith)
  have hD₀U : D₀ ⊆ U :=
    union_subset (hK𝒦.trans h𝒦U) (by rintro _ ⟨z, hz, rfl⟩; exact (A.maps (hSε hz)).1)
  have hD₀b := hUb.subset hD₀U
  have hD₀c : IsConnected D₀ :=
    by
    refine
      ⟨hKc.nonempty.mono subset_union_left, ?_⟩
        -- both parts are connected and `K` meets the closure of the annulus
    have h1 : IsPreconnected (P '' S ε) :=
      (convex_S ε).isPreconnected.image _ (A.diff.continuousOn.mono hSε)
    have h2 : (closure (P '' S ε) ∩ K).Nonempty :=
      by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty] at hcon
      obtain ⟨δ, d1, d2⟩ :=
        A.low (closure (P '' S ε))ᶜ isClosed_closure.isOpen_compl fun x hx hx' =>
          (hcon ▸ ⟨hx', hx⟩ : x ∈ (∅ : Set ℂ))
      have h3 : 0 < min ε δ := lt_min hε d1
      have hz : ((min ε δ / 2 : ℝ) : ℂ) * I ∈ S (min ε δ) := by
        constructor <;> simp only [im_ofReal_mul, I_im, mul_one] <;> linarith
      have hz1 := S_mono (min_le_left ε δ) hz
      exact d2 _ (hSε hz1) (hz.2.trans_le (min_le_right _ _)) (subset_closure ⟨_, hz1, rfl⟩)
    obtain ⟨x, hx, hxK⟩ := h2
    have h3 : IsPreconnected (insert x (P '' S ε)) :=
      h1.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
    have h4 := hKc.isPreconnected.union x hxK (mem_insert _ _) h3
    rwa [union_insert, insert_eq_of_mem (mem_union_left _ hxK)] at h4
  have hdil : ∀ x ∈ D₀, ContDiffAt ℝ ∞ g x ∧ 0 < (fderiv ℝ g x).det ∧ QR κ (fderiv ℝ g x) := by
    intro x hx
    by_cases h1 : x ∈ K ∪ P '' S (ε / 2)
    · have h2 : g =ᶠ[𝓝 x] id := by filter_upwards [hD₁o.mem_nhds h1] with u hu using gid u hu
      refine ⟨contDiffAt_id.congr_of_eventuallyEq h2, ?_⟩
      have h3 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by rw [Pseudo.det_eq]; simp
      rw [h2.fderiv_eq, fderiv_id, QR, h3]
      exact ⟨one_pos, by rw [ContinuousLinearMap.norm_id]; linarith⟩
    · obtain ⟨z, hz, rfl⟩ := hx.resolve_left fun h => h1 (.inl h)
      obtain ⟨V, v1, v2, v3, v4⟩ :=
        inj_near (isOpen_S ε) (A.diff.mono hSε) hz (A.deriv_ne z (hSε hz))
      obtain ⟨Q, q1, q2, q3, q4, q5⟩ := exists_inv v1 (A.diff.mono (v3.trans hSε)) v4
      have hzQ : P z ∈ P '' V := mem_image_of_mem _ v2
      have hQz : Q (P z) = z := q5 z v2
      have hQi : InjOn Q (P '' V) := fun a ha b hb e => by rw [← q4 a ha, e, q4 b hb]
      have hsz := s4 z.im ⟨hz.1.le, hz.2.le⟩
      have hstr := str_dil s1 hsz.1 hsz.2
      refine comp_dil (P := P) (Q := Q) (W := str s)
        (by rw [hQz]; exact A.diff.analyticAt ((isOpen_S h).mem_nhds (hσ z hz)))
        (by rw [hQz]; exact A.deriv_ne _ (hσ z hz)) (q2.analyticAt (q1.mem_nhds hzQ))
        (Koebe.deriv_ne_zero_of_injOn q1 q2 hQi hzQ) ?_ ?_ ?_
      · rw [hQz]; exact hstr.1
      · rw [hQz]; exact hstr.2
      · filter_upwards [q1.mem_nhds hzQ] with u hu
        rw [← gP _ (v3 (q3 hu)), q4 u hu]
  obtain ⟨w, w1, w2, w3⟩ := Mr.smoothMRMT κ D₀ g hκ hD₀o
    (fun x hx => (hdil x hx).1.contDiffWithinAt) fun x hx => (hdil x hx).2
  set ρ : ℂ → ℂ := fun u => g (w.symm u) with hρ
  have hρw : ∀ x, ρ (w x) = g x := fun x => by simp only [hρ, w.symm_apply_apply]
  have hDo : IsOpen (w '' D₀) := w.isOpenMap _ hD₀o
  -- `g` is locally injective
  have gloc : ∀ x ∈ D₀, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ D₀ ∧ InjOn g V := by
    intro x hx
    by_cases h1 : x ∈ K ∪ P '' S (ε / 2)
    · exact ⟨_, hD₁o, h1, union_subset_union_right _ (image_mono (S_mono (by linarith))),
        fun a ha b hb e => by rwa [gid a ha, gid b hb] at e⟩
    · obtain ⟨z, hz, rfl⟩ := hx.resolve_left fun h => h1 (.inl h)
      obtain ⟨V, v1, v2, v3, v4⟩ := inj_near (isOpen_S h) A.diff (hσ z hz) (A.deriv_ne _ (hσ z hz))
      have hsc := continuous_str s1.continuous
      refine ⟨P '' (S ε ∩ str s ⁻¹' V),
        ac_open A _ (inter_subset_left.trans hSε) ((isOpen_S ε).inter (v1.preimage hsc)),
        ⟨z, ⟨hz, v2⟩, rfl⟩, (by rintro _ ⟨u, hu, rfl⟩; exact .inr ⟨u, hu.1, rfl⟩), ?_⟩
      rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩ _ ⟨b, ⟨hb, hb'⟩, rfl⟩ e
      rw [gP a ha, gP b hb] at e
      have h2 := v4 ha' hb' e
      have h3 := congrArg re h2; have h4 := congrArg im h2
      rw [str_re, str_re] at h3; rw [str_im, str_im] at h4
      rw [Complex.ext h3 (s.injective h4)]
  have hρd : ∀ u ∈ w '' D₀, deriv ρ u ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨V, v1, v2, v3, v4⟩ := gloc x hx
    refine Koebe.deriv_ne_zero_of_injOn (w.isOpenMap _ v1) (w3.mono (image_mono v3)) ?_
      (mem_image_of_mem _ v2)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hρw, hρw] at e; rw [v4 ha hb e]
  have gU : ∀ x ∈ D₀, g x ∈ U := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · rw [gK x hx]; exact h𝒦U (hK𝒦 hx)
    · rw [gP z hz]; exact (A.maps (hσ z hz)).1
  -- the strip chart
  set E : ℂ → ℂ := fun z => w (P (str s.symm z)) with hE
  have hρE : ∀ z ∈ S h, ρ (E z) = P z := fun z hz => by
    simp only [hE]
    rw [hρw, gP _ (hσ' z hz), hσσ]
  have hEm : ∀ z ∈ S h, E z ∈ w '' D₀ := fun z hz => ⟨_, .inr ⟨_, hσ' z hz, rfl⟩, rfl⟩
  have hsc' := continuous_str s.symm.continuous
  have hEc : ContinuousOn E (S h) :=
    w.continuous.comp_continuousOn
      (A.diff.continuousOn.comp hsc'.continuousOn fun z hz => hSε (hσ' z hz))
  obtain ⟨a, ha⟩ := hD₀c.nonempty
  have hDb := bdd_image w hD₀b
  have hDc : IsConnected (w '' D₀) := hD₀c.image _ w.continuous.continuousOn
  obtain ⟨ψ, χ, r1, r2, r3, r4, r5, r6, r7⟩ :=
    Unif.riemannMapping Uz.planeUnif schoenflies _ hDo hDc.isPreconnected
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hDb))
      (hull_image w (ann_hull A hKY hK hε hεh.le hi hD₀b)) _ (mem_image_of_mem w ha)
  refine ⟨w '' D₀, w '' K, ρ, E,
    { k_cpt := hK, k_conn := hKc, k_full := hKf, k_nt := hKn, k_sub := hK𝒦, ac := A
      disk := ⟨ψ, w a, r1, fun x hx y hy e => by rw [← r5 x hx, e, r5 y hy],
        Subset.antisymm (image_subset_iff.2 r2) fun z hz => ⟨χ z, r4 hz, r6 z hz⟩, r7⟩
      bdd := hDb, sub := image_mono subset_union_left, cpt := hK.image w.continuous
      conn := hKc.image _ w.continuous.continuousOn
      full := by rw [← image_compl_eq w.bijective]; exact hKf.image _ w.continuous.continuousOn
      holo := w3, imm := hρd, maps := ?_
      near := ⟨w '' (K ∪ P '' S (ε / 2)), w.isOpenMap _ hD₁o, image_mono subset_union_left,
        image_mono (union_subset_union_right _ (image_mono (S_mono (by linarith)))), ?_⟩
      img := ?_, pre := ?_, e_holo := ?_, e_per := fun z hz => ?_, e_img := ?_
      e_inj := fun z hz z' hz' e => ?_, e_lift := hρE, e_low := fun O hO hKO => ?_ }⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [hρw]; exact gU x hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e; rw [hρw, hρw, gid x hx, gid y hy] at e; rw [e]
  · rw [image_image]; ext x; constructor
    · rintro ⟨y, hy, rfl⟩; dsimp only; rw [hρw, gK y hy]; exact hy
    · intro hx; exact ⟨x, hx, (hρw x).trans (gK x hx)⟩
  · ext u; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hu⟩
      rcases hx with hx | ⟨z, hz, rfl⟩
      · exact mem_image_of_mem _ hx
      · rw [mem_preimage, hρw, gP z hz] at hu; exact absurd hu (A.maps (hσ z hz)).2
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ (.inl hx), by rw [mem_preimage, hρw, gK x hx]; exact hK𝒦 hx⟩
  · exact Harnack.differentiableOn_of_lift (isOpen_S h) A.diff hEc hρE fun z hz =>
      ⟨deriv ρ (E z), hρd _ (hEm z hz), (w3.analyticAt (hDo.mem_nhds (hEm z hz))).hasStrictDerivAt⟩
  · have h1 : str s.symm (z + 1) = str s.symm z + (1 : ℤ) := by rw [← str_add]; push_cast; rfl
    simp only [hE]; rw [h1, hPi 1 _ (hSε (hσ' z hz))]
  · ext u; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hEm z hz, ?_⟩
      rintro ⟨x, hx, e⟩; exact hKP _ (hSε (hσ' z hz)) (w.injective e ▸ hx)
    · rintro ⟨⟨x, hx, rfl⟩, hu⟩
      obtain ⟨z, hz, rfl⟩ := hx.resolve_left fun h => hu (mem_image_of_mem _ h)
      exact ⟨str s z, hσ z hz, by simp only [hE]; congr 2; apply Complex.ext <;> simp⟩
  · obtain ⟨n, hn⟩ := hi _ (hσ' z hz) _ (hσ' z' hz') (w.injective e)
    exact ⟨n, by rw [← hσσ z', hn, str_add, hσσ]⟩
  · obtain ⟨δ, d1, d2⟩ := A.low (w ⁻¹' O) (hO.preimage w.continuous) (image_subset_iff.1 hKO)
    refine ⟨min δ (ε / 2), lt_min d1 (by positivity), fun z hz hz' => ?_⟩
    simp only [hE]; rw [hσi' z (hz'.trans_le (min_le_right _ _))]
    exact d2 z hz (hz'.trans_le (min_le_left _ _))

end MLC.Fl
