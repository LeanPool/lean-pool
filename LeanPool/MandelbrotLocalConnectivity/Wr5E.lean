/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyL
public import LeanPool.MandelbrotLocalConnectivity.WuA
public import LeanPool.MandelbrotLocalConnectivity.PbO
public import LeanPool.MandelbrotLocalConnectivity.TnJA
public import LeanPool.MandelbrotLocalConnectivity.StrD

/-!
# Waves, E5, part E: the plane under a disk

* `ac_fill`: the annular cover of `{G < 1} ∖ fill c` is `ζ ↦ Rb c (-Re ζ) (2π Im ζ)` on the strip
  of height `1 / 2π`; the rays are the vertical lines;
* `om_hull`: `{G < 1}` contains the filled hulls of its compact subsets;
* **`chart`**: for a disk `D` with a projection `r` (`Wy.Dsk`), the image `T = r '' A` is a full
  continuum with a cover `P₁` in the plane, and near `A` the projection `r` is a map `χ` of the
  low strips, with increasing boundary values.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Wr5
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Wy MLC.FinOrb MLC.StarRot MLC.Wv
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Delay (Om)

variable {c : ℂ}

/-- the cover of the outside of the filled Julia set -/
def Ef (c ζ : ℂ) : ℂ := Rb c (-ζ.re) (2 * π * ζ.im)

/-- the height of its strip -/
def hf : ℝ := 1 / (2 * π)

lemma hf_pos : 0 < hf := by unfold hf; positivity

lemma ef_im {ζ : ℂ} (h : ζ ∈ S hf) : 0 < 2 * π * ζ.im ∧ 2 * π * ζ.im < 1 := by
  have h2 : ζ.im < 1 / (2 * π) := h.2
  exact ⟨mul_pos (by positivity) h.1, by rwa [lt_div_iff₀ (by positivity), mul_comm] at h2⟩

lemma ef_X (hc : c ∈ M) {ζ : ℂ} (h : 0 < ζ.im) : Ef c ζ = Str.X c (-(2 * π * I) * ζ) := by
  have h1 : ((2 * π * ζ.im : ℝ) : ℂ) + 2 * π * I * ((-ζ.re : ℝ) : ℂ) = -(2 * π * I) * ζ := by
    conv_rhs => rw [← re_add_im ζ]
    push_cast; linear_combination (2 * π * ζ.im) * I_sq
  rw [← h1]; exact Pb.rb_X hc _ (by positivity)

lemma ef_fib (hc : c ∈ M) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (e : Ef c z = Ef c w) :
    ∃ n : ℤ, w = z + n :=
  by
  obtain ⟨h1, n, h2⟩ := (Btt.Rb_inj hc (by positivity) (by positivity)).1 e
  refine ⟨-n, Complex.ext ?_ ?_⟩
  · simp; linarith
  · simp only [Int.cast_neg, add_im, neg_im, intCast_im, neg_zero, add_zero]
    exact (mul_left_cancel₀ (by positivity) h1).symm

lemma om_iff {z : ℂ} : z ∈ Om c 0 ↔ Gr c z < 1 := by rw [Delay.mem_Om, neg_zero, Real.rpow_zero]

/-- lifts through `exp` on convex sets -/
lemma exp_lift {C : Set ℂ} (hC : Convex ℝ C) {g : ℂ → ℂ} (hg : ContinuousOn g C)
    (h0 : ∀ y ∈ C, g y ≠ 0) {y₀ a : ℂ} (hy : y₀ ∈ C) (ha : exp a = g y₀) :
    ∃ L : ℂ → ℂ, ContinuousOn L C ∧ (∀ y ∈ C, exp (L y) = g y) ∧ L y₀ = a := by
  classical
  have : ContractibleSpace C := hC.contractibleSpace ⟨_, hy⟩
  have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
  obtain ⟨L, ⟨h1, h2⟩, -⟩ :=
    isCoveringMap_exp.existsUnique_continuousMap_lifts
      (⟨fun y : C => (⟨g y, h0 y y.property⟩ : { z : ℂ // z ≠ 0 }),
          (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩ :
        C(C, { z : ℂ // z ≠ 0 }))
      (⟨y₀, hy⟩ : C) a (Subtype.ext ha)
  have h2 : ∀ y : C, exp (L y) = g y := fun y => congrArg Subtype.val (congrFun h2 y)
  refine ⟨fun y => if h : y ∈ C then L ⟨y, h⟩ else 0, ?_, fun y hy => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have :
      (C.domRestrict fun y => if h : y ∈ C then (L ⟨y, h⟩ : ℂ) else 0) = fun y =>
        (L y : ℂ) :=
      by ext y; simp [Set.domRestrict]
    rw [this]; exact L.continuous
  · simp only [hy, dite_true]; rw [h2]
  · simp only [hy, dite_true]; rw [h1]

/-- **The cover of the outside of the filled Julia set.** -/
theorem ac_fill (hc : c ∈ M) : AC (fill c) (Om c 0 \ fill c) (Ef c) hf :=
  by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hπ' : (2 * π * I : ℂ) ≠ 0 := by simp
  have h00 := Btt.Gr_M hc
  have ef : ∀ z, z ∈ fill c ↔ Gr c z = 0 := fun z => by rw [Tn.fill_eq]; rfl
  have gr : ∀ ζ : ℂ, 0 < ζ.im → Gr c (Ef c ζ) = 2 * π * ζ.im := fun ζ h =>
    Btt.Rb_gr hc _ (by positivity)
  have re1 : ∀ ζ : ℂ, (-(2 * π * I) * ζ).re = 2 * π * ζ.im := fun ζ => by simp
  have hd : DifferentiableOn ℂ (Ef c) (S hf) :=
    ((Str.X_hol hc).comp (g := Str.X c) (f := fun ζ : ℂ => -(2 * π * I) * ζ) (by fun_prop)
          fun ζ (hζ : ζ ∈ S hf) =>
          show 0 < (-(2 * π * I) * ζ).re by rw [re1]; exact (ef_im hζ).1).congr
      fun ζ hζ => ef_X hc hζ.1
  have sj : ∀ y ∈ Om c 0, y ∉ fill c → ∃ z ∈ S hf, Ef c z = y := fun y h1 h2 =>
    by
    obtain ⟨θ, u, hu, rfl⟩ := ray_pt hc h2
    have h3 : u < 1 := by have := om_iff.1 h1; rwa [Btt.Rb_gr hc _ hu] at this
    refine ⟨((-θ : ℝ) : ℂ) + ((u / (2 * π) : ℝ) : ℂ) * I, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]; positivity
      · simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add, hf];
        exact div_lt_div_of_pos_right h3 hπ
    · unfold Ef; congr 1
      · simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, neg_neg]
      · simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]; field_simp
  refine
    ⟨hf_pos, hd, fun ζ hζ =>
      ⟨om_iff.2 (by rw [gr ζ hζ.1]; exact (ef_im hζ).2), fun h1 => ?_⟩, fun z hz => ?_,
      fun z hz => ?_, fun y hy => sj y hy.1 hy.2, fun C hC g hg hgm y₀ hy₀ a ha h1 => ?_,
      fun O hO hKO => ?_, ⟨1, one_pos, fun z hz w hw _ _ e => ef_fib hc hz.1 hw.1 e⟩,
      fun t ht =>
      ⟨{z | Gr c z < 2 * π * min t hf}, isOpen_lt (Delay.Gr_continuous c) continuous_const,
        fun z hz =>
        show Gr c z < _ by rw [(ef z).1 hz]; exact mul_pos hπ (lt_min ht hf_pos),
        fun u hu hu' => ?_⟩⟩
  · have := (ef _).1 h1; rw [gr ζ hζ.1] at this; exact (ef_im hζ).1.ne' this
  · have ho : IsOpen (S hf ∩ ball z (1 / 2)) := (isOpen_S hf).inter isOpen_ball
    refine
      Koebe.deriv_ne_zero_of_injOn ho (hd.mono inter_subset_left) (fun x hx y hy e => ?_)
        ⟨hz, mem_ball_self (by norm_num)⟩
    obtain ⟨n, rfl⟩ := ef_fib hc hx.1.1 hy.1.1 e
    have h1 : ‖(n : ℂ)‖ < 1 :=
      by
      have h2 := mem_ball_iff_norm.1 hx.2
      have h3 := mem_ball_iff_norm.1 hy.2
      have : (n : ℂ) = (x + n - z) - (x - z) := by ring
      rw [this]; exact (norm_sub_le _ _).trans_lt (by linarith)
    have h2 : |(n : ℝ)| < 1 := by simpa using h1
    have h3 : n = 0 := by
      rw [abs_lt] at h2
      have a1 : (-1 : ℤ) < n := by exact_mod_cast h2.1
      have a2 : n < (1 : ℤ) := by exact_mod_cast h2.2
      omega
    simp [h3]
  · have h1 := (dynM hc).add (-z.re) (-1) (ef_im hz).1
    unfold Ef; rw [← h1]; congr 1
    · simp; ring
    · simp
  · have pos : ∀ y ∈ C, 0 < Gr c (g y) := fun y hy =>
      (Gr_nonneg c _).lt_of_ne' fun h => (hgm hy).2 ((ef _).2 h)
    obtain ⟨L, l1, l2, l3⟩ :=
      exp_lift hC (g := fun y => Str.Bo c (g y))
        ((Str.Bo_hol hc).continuousOn.comp hg fun y hy => pos y hy)
        (fun y hy h => by
          have := (Str.Bo_spec hc (pos y hy)).1; rw [h, norm_zero] at this
          linarith)
        (y₀ := y₀) (a := -(2 * π * I) * a) hy₀
        (by
          rw [← h1, ef_X hc ha.1]
          exact (Str.Bo_Yb hc (Str.one_lt_exp (by rw [re1]; exact (ef_im ha).1))).symm)
    have e1 : ∀ y, -(2 * π * I) * (L y / (-(2 * π * I))) = L y := fun y =>
      mul_div_cancel₀ _ (neg_ne_zero.2 hπ')
    have e2 : ∀ y ∈ C, 0 < (L y / (-(2 * π * I))).im := fun y hy =>
      by
      have h2 : 0 < (L y).re :=
        by
        have := (Str.Bo_spec hc (pos y hy)).1
        rw [← l2 y hy, norm_exp] at this; exact Real.one_lt_exp_iff.1 this
      rw [← e1 y, re1] at h2; exact pos_of_mul_pos_right h2 hπ.le
    have e3 : ∀ y ∈ C, Ef c (L y / (-(2 * π * I))) = g y := fun y hy => by
      rw [ef_X hc (e2 y hy), e1, Str.X, l2 y hy]; exact (Str.Bo_spec hc (pos y hy)).2
    refine
      ⟨fun y => L y / (-(2 * π * I)), l1.div_const _, fun y hy => ⟨e2 y hy, ?_⟩, e3, by
        simp only; rw [l3, mul_div_cancel_left₀ _ (neg_ne_zero.2 hπ')]⟩
    have h2 := om_iff.1 (hgm hy).1
    rw [← e3 y hy, gr _ (e2 y hy)] at h2
    change _ < 1 / (2 * π)
    rw [lt_div_iff₀ hπ, mul_comm]; exact h2
  · obtain ⟨ε, h1, h2⟩ :=
      Str.exists_level hc hO
        (fun z hz => hKO ((ef z).2 (by rw [Str.FJ_eq] at hz; exact hz)))
    refine ⟨ε / (2 * π), by positivity, fun z hz h3 => h2 (show Gr c _ < ε from ?_)⟩
    rw [gr z hz.1, mul_comm]; exact (lt_div_iff₀ hπ).1 h3
  · have h1 : Gr c u < 2 * π * min t hf := hu
    have h2 : 2 * π * hf = 1 := by unfold hf; field_simp
    obtain ⟨z, hz, rfl⟩ :=
      sj u
        (om_iff.2 (h1.trans_le (h2 ▸ mul_le_mul_of_nonneg_left (min_le_right _ _) hπ.le)))
        hu'
    rw [gr z hz.1] at h1
    exact ⟨z, hz, (lt_of_mul_lt_mul_left h1 hπ.le).trans_le (min_le_left _ _), rfl⟩

lemma om_hull (c : ℂ) : Unif.Hull (Om c 0) := fun K hK hKc x hx hb =>
  by
  have hx' : x ∈ closure (connectedComponentIn Kᶜ x) :=
    subset_closure (mem_connectedComponentIn hx)
  have hfr : frontier (connectedComponentIn Kᶜ x) ⊆ K := fun z hz =>
    ((clos_comp K x (frontier_subset_closure hz)).resolve_left fun h => by
      rw [hKc.isClosed.isOpen_compl.connectedComponentIn.frontier_eq] at hz; exact hz.2 h)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ] at hb
    exact absurd hb (NormedSpace.unbounded_univ ℝ ℂ)
  · obtain ⟨z, hz, hm⟩ := hKc.exists_isMaxOn hne (Delay.Gr_continuous c).continuousOn
    exact
      om_iff.2
        ((Gr_max hb (fun w hw => hm (hfr hw)) hx' (Gr_nonneg c z)).trans_lt
          (om_iff.1 (hK hz)))

lemma om_conn (hc : c ∈ M) : IsConnected (Om c 0) :=
  ⟨⟨0, om_iff.2 (by rw [Btt.Gr_M hc]; exact one_pos)⟩, Om_conn (Btt.Gr_M hc) 0⟩

lemma fill_om (c : ℂ) : fill c ⊆ Om c 0 := fun z hz => by
  rw [Tn.fill_eq] at hz
  exact om_iff.2 (by rw [show Gr c z = 0 from hz]; exact one_pos)

lemma fill_full (hc : c ∈ M) : IsPreconnected (fill c)ᶜ := by
  have e : (fill c)ᶜ = (fun q : ℝ × ℝ => Rb c q.1 q.2) '' (univ ×ˢ Ioi 0) := by
    ext z; constructor
    · intro hz; obtain ⟨θ, u, hu, rfl⟩ := ray_pt hc hz; exact ⟨(θ, u), ⟨mem_univ _, hu⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact (dynM hc).esc _ _ hq.2
  rw [e]; exact (isPreconnected_univ.prod isPreconnected_Ioi).image _ (dynM hc).cont

/-- a full continuum of the plane in the filled Julia set -/
lemma plane_dsk (hc : c ∈ M) {T : Set ℂ} (h1 : IsCompact T) (h2 : IsConnected T)
    (h3 : IsPreconnected Tᶜ) (h4 : T.Nontrivial) (h5 : T ⊆ fill c) :
    ∃ h P, Dsk c (Om c 0) id T P h :=
  by
  have hT := h5.trans (fill_om c)
  obtain ⟨h, P, H⟩ :=
    exists_ac (Delay.isOpen_Om c 0) (om_conn hc) (Om_bdd c 0) hT h1 h2 h3 h4
  exact
    ⟨h, P, Delay.isOpen_Om c 0, om_conn hc, Om_bdd c 0, om_hull c, differentiableOn_id,
      fun z _ => by simp, ⟨_, Delay.isOpen_Om c 0, hT, Subset.rfl, injOn_id _⟩, h1, h2, h3,
      h4, by rw [image_id]; exact h5, H,
      Fl.ann (Delay.isOpen_Om c 0) (om_conn hc) (Om_bdd c 0) (om_hull c) hT h1 h2 h3 h4 H⟩

/-- the filled Julia set itself -/
lemma fill_dsk (hc : c ∈ M) (h : (fill c).Nontrivial) :
    Dsk c (Om c 0) id (fill c) (Ef c) hf :=
  ⟨Delay.isOpen_Om c 0, om_conn hc, Om_bdd c 0, om_hull c, differentiableOn_id, fun z _ =>
    by simp, ⟨_, Delay.isOpen_Om c 0, fill_om c, Subset.rfl, injOn_id _⟩,
    Tn.fill_compact hc, Tn.fill_connected hc, fill_full hc, h, by rw [image_id], ac_fill hc,
    fun z hz w hw e => ef_fib hc hz.1 hw.1 e⟩

/-- **The projection near `A`, in the strips.** -/
theorem chart {D A : Set ℂ} {r P : ℂ → ℂ} {h : ℝ} (hc : c ∈ M) (C : Dsk c D r A P h) :
    ∃ h₁ P₁,
      Dsk c (Om c 0) id (r '' A) P₁ h₁ ∧
        ∃ m χ β, 0 < m ∧ m ≤ h ∧ Tw.Bd χ m h₁ β ∧ ∀ z ∈ S m, P₁ (χ z) = r (P z) :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := C.near
  have hrO := C.holo.mono o3
  have T1 : IsCompact (r '' A) := C.cpt.image_of_continuousOn (hrO.continuousOn.mono o2)
  obtain ⟨h₁, P₁, H⟩ :=
    plane_dsk hc T1 (C.aconn.image _ (hrO.continuousOn.mono o2))
      (Tn.borsuk A r C.cpt C.full (hrO.continuousOn.mono o2) (o4.mono o2))
      (C.ntr.image_of_injOn (o4.mono o2)) C.fill
  refine ⟨h₁, P₁, H, ?_⟩
  have hTO : r '' A ⊆ Om c 0 := C.fill.trans (fill_om c)
  have go : ∀ V ⊆ O, IsOpen V → IsOpen (r '' V) := fun V hV ho =>
    Chains.open_image hrO o4 ho hV
  have hh := C.ac.h_pos
  obtain ⟨ε, e1, e2⟩ :=
    C.ac.low (O ∩ r ⁻¹' Om c 0)
      (hrO.continuousOn.isOpen_inter_preimage o1 (Delay.isOpen_Om c 0)) fun z hz =>
      ⟨o2 hz, hTO (mem_image_of_mem r hz)⟩
  set m := min ε h with hm
  have hm0 : 0 < m := lt_min e1 hh
  have mh : m ≤ h := min_le_right _ _
  have sm : S m ⊆ S h := S_mono mh
  have hO : ∀ z ∈ S m, P z ∈ O ∧ r (P z) ∈ Om c 0 := fun z hz =>
    e2 z (sm hz) (hz.2.trans_le (min_le_left _ _))
  have hE : DifferentiableOn ℂ (fun z => r (P z)) (S m) :=
    C.holo.comp (C.ac.diff.mono sm) fun z hz => (C.ac.maps (sm hz)).1
  obtain ⟨J, J1, J2⟩ :=
    H.ac.lift_LM disjoint_sdiff_right hm0 (E := fun z => r (P z)) hE.continuousOn
      (fun z hz =>
        ⟨(hO z hz).2, fun ⟨a, ha, e⟩ =>
          (C.ac.maps (sm hz)).2 (by rw [← o4 (o2 ha) (hO z hz).1 e]; exact ha)⟩)
      (fun z hz => by simp only [C.ac.period z (sm hz)])
      (fun V hV hKV =>
        by
        obtain ⟨δ, h1, h2⟩ :=
          C.ac.low (O ∩ r ⁻¹' V) (hrO.continuousOn.isOpen_inter_preimage o1 hV) fun z hz =>
            ⟨o2 hz, hKV (mem_image_of_mem _ hz)⟩
        exact ⟨δ, h1, fun z hz h3 => (h2 z (sm hz) h3).2⟩)
      ⟨1, one_pos, fun z hz w hw _ _ e =>
        C.fib z (sm hz) w (sm hw) (o4 (hO z hz).1 (hO w hw).1 e)⟩
      (fun t ht =>
        by
        obtain ⟨V, h1, h2, h3⟩ := C.ac.onto (min t m) (lt_min ht hm0)
        refine
          ⟨r '' (V ∩ O), go _ inter_subset_right (h1.inter o1),
            image_mono (subset_inter h2 o2), ?_⟩
        rintro _ ⟨z, hz, rfl⟩ h4
        obtain ⟨w, hw, hw', rfl⟩ := h3 z hz.1 fun h => h4 (mem_image_of_mem _ h)
        exact
          ⟨w, ⟨hw.1, hw'.trans_le (min_le_right _ _)⟩, hw'.trans_le (min_le_left _ _), rfl⟩)
      ⟨1, one_pos, hE.mono inter_subset_left⟩
  have hJ : DifferentiableOn ℂ J (S m) := H.ac.lift_diff (isOpen_S m) hE J1.cont J1.maps J2
  obtain ⟨b, hb⟩ := Tw.exists_bd hm0 (J := J) (h := h₁) ⟨hJ, J1.period, J1.maps, J1.lower⟩
  exact ⟨m, J, b, hm0, mh, hb, J2⟩

end MLC.Wr5
