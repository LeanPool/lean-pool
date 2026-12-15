/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
import LeanPool.FPPFluctuations.Array.Locality
import LeanPool.FPPFluctuations.Shift.Basic
import LeanPool.FPPFluctuations.Shift.Explore
import LeanPool.FPPFluctuations.Shift.Transport
import LeanPool.FPPFluctuations.Strip.Counting
import LeanPool.FPPFluctuations.Strip.Metric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Assembly of Proposition `shift`

The old and new marginals of the copy coupling identify the expected minimum costs.
The strict winning source condition holds for almost every offset.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open scoped ENNReal NNReal

namespace FPPFluctuations.Shift

universe u

open Strip

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

variable (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
  (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {n : ℝ}

include hm hX in
private theorem shift_density_bounds (ω : X.Ω) : DensityBounds m M (X.ρ ω) :=
  ⟨hm, X.measurable_ρ.comp (measurable_const.prodMk measurable_id),
    fun x => (hX ω x).1, fun x => (hX ω x).2⟩

include hm hX in
private theorem shift_continuous_stripDist {S : Set (Pt 1)} (hS : S ⊆ strip n)
    (ω : X.Ω) {z : Pt 1} (hz : z ∈ strip n) :
    Continuous (fun x : S => stripDist M (X.ρ ω) n z x) := by
  have hb := shift_density_bounds X hm hX ω
  apply (LipschitzWith.of_dist_le_mul (K := ⟨M, hb.upper_pos.le⟩) ?_).continuous
  intro x y
  have hxy := (stripDist_triangle hb hz (hS y.property) (hS x.property)).trans
    (add_le_add_right (stripDist_le_mul_dist hb (hS y.property) (hS x.property)) _)
  have hyx := (stripDist_triangle hb hz (hS x.property) (hS y.property)).trans
    (add_le_add_right (stripDist_le_mul_dist hb (hS x.property) (hS y.property)) _)
  rw [dist_comm (y : Pt 1) (x : Pt 1)] at hxy
  rw [Real.dist_eq, abs_le]
  change -(M * dist (x : Pt 1) (y : Pt 1)) ≤ _ ∧ _ ≤ M * dist (x : Pt 1) (y : Pt 1)
  exact ⟨by linarith only [hyx], by linarith only [hxy]⟩

include hX in
private theorem shift_aemeasurable_dist (x y : Pt 1) :
    AEMeasurable (fun ω => stripDist M (X.ρ ω) n x y) X.P :=
  Infra.Slab.aemeasurable_slabTime X (fun ω x => (hX ω x).2) _ x y

include hm hX in
private theorem shift_aemeasurable_terminal (hn : 1 ≤ n) {x : Pt 1} (hx : x ∈ strip n) :
    AEMeasurable (fun ω => toTerminal M (X.ρ ω) n x) X.P := by
  let : Nonempty (terminal n) := ⟨⟨pt n 0, rfl⟩⟩
  have hS : terminal n ⊆ strip n := by
    intro y hy
    change Pt.lon y = n at hy
    exact ⟨hy ▸ zero_le_one.trans hn, hy.le⟩
  let e := TopologicalSpace.denseSeq (terminal n)
  have he (ω : X.Ω) :
      toTerminal M (X.ρ ω) n x = ⨅ j, stripDist M (X.ρ ω) n x (e j) := by
    have hb := shift_density_bounds X hm hX ω
    let f := fun y : terminal n => stripDist M (X.ρ ω) n x y
    have hnonneg (y : terminal n) : 0 ≤ f y :=
      (mul_nonneg hm.le dist_nonneg).trans (mul_dist_le_stripDist hb hx (hS y.property))
    change (⨅ y, f y) = ⨅ j, f (e j)
    refine le_antisymm (le_ciInf fun j => ciInf_le ⟨0, forall_mem_range.mpr hnonneg⟩ (e j)) ?_
    apply le_ciInf
    intro y
    exact (TopologicalSpace.denseRange_denseSeq _).induction_on y
      (isClosed_le continuous_const (shift_continuous_stripDist X hm hX hS ω hx))
      (fun j => ciInf_le ⟨0, forall_mem_range.mpr fun k => hnonneg (e k)⟩ j)
  simp_rw [he]
  exact AEMeasurable.iInf fun j => shift_aemeasurable_dist X hX x (e j)

include hm hX in
private theorem shift_flat_bounds (hn : 1 ≤ n) (a : ℝ) (ω : X.Ω) :
    0 ≤ flatRV X M n a ω ∧ flatRV X M n a ω ≤ M * n := by
  have hb := shift_density_bounds X hm hX ω
  have h := toTerminal_bounds hb (pt_zero_mem_strip (zero_le_one.trans hn) a)
  change m * (n - 0) ≤ _ ∧ _ ≤ M * (n - 0) at h
  rw [sub_zero] at h
  exact ⟨(mul_nonneg hm.le (zero_le_one.trans hn)).trans h.1, h.2⟩

include hm hX in
private theorem shift_type_witness_nullMeasurable (hn : 1 ≤ n) (a b c : ℝ)
    {S : Set (Pt 1)} (hS : S ⊆ strip n) :
    NullMeasurableSet {ω | ∃ x ∈ S,
      stripDist M (X.ρ ω) n (pt 0 a) x < stripDist M (X.ρ ω) n (pt 0 b) x + c} X.P := by
  by_cases hs : S.Nonempty
  · let := hs.to_subtype
    let e := TopologicalSpace.denseSeq S
    let f := fun ω (x : S) => stripDist M (X.ρ ω) n (pt 0 a) x
    let g := fun ω (x : S) => stripDist M (X.ρ ω) n (pt 0 b) x + c
    have he : {ω | ∃ x ∈ S, stripDist M (X.ρ ω) n (pt 0 a) x <
          stripDist M (X.ρ ω) n (pt 0 b) x + c} =
        ⋃ j, {ω | f ω (e j) < g ω (e j)} := by
      ext ω
      rw [mem_iUnion]
      constructor
      · rintro ⟨x, hx, hlt⟩
        have hclosed : IsClosed {y : S | g ω y ≤ f ω y} :=
          isClosed_le ((shift_continuous_stripDist X hm hX hS ω
            (pt_zero_mem_strip (zero_le_one.trans hn) b)).add continuous_const)
            (shift_continuous_stripDist X hm hX hS ω
              (pt_zero_mem_strip (zero_le_one.trans hn) a))
        by_contra! h
        have hall (j : ℕ) : e j ∈ {y : S | g ω y ≤ f ω y} := by
          change g ω (e j) ≤ f ω (e j)
          exact le_of_not_gt (h j)
        have hx' : (⟨x, hx⟩ : S) ∈ {y : S | g ω y ≤ f ω y} :=
          (TopologicalSpace.denseRange_denseSeq S).induction_on
          (⟨x, hx⟩ : S) hclosed hall
        exact (not_le_of_gt hlt) hx'
      · rintro ⟨j, hj⟩
        exact ⟨e j, (e j).property, hj⟩
    rw [he]
    exact NullMeasurableSet.iUnion fun j =>
      nullMeasurableSet_lt (shift_aemeasurable_dist X hX (pt 0 a) (e j))
        ((shift_aemeasurable_dist X hX (pt 0 b) (e j)).add_const c)
  · have he : {ω | ∃ x ∈ S, stripDist M (X.ρ ω) n (pt 0 a) x <
          stripDist M (X.ρ ω) n (pt 0 b) x + c} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨x, hx, _⟩ => hs ⟨x, hx⟩
    rw [he]
    exact MeasurableSet.empty.nullMeasurableSet

private theorem shift_contact_nullMeasurable (a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
    (h c : ℝ) (p : ℤ × ℤ) :
    NullMeasurableSet {ω | p ∈ (frameOf X hm hX n a b hn hab ω).contacts h c} X.P := by
  let S := {x ∈ strip n | dist x (label p) ≤ h}
  have hS : S ⊆ strip n := fun _ hx => hx.1
  by_cases hp : label p ∈ strip n
  · have hA := shift_aemeasurable_dist X hX (pt 0 a) (label p) (n := n)
    have hB := shift_aemeasurable_dist X hX (pt 0 b) (label p) (n := n)
    have hV := shift_aemeasurable_terminal X hm hX hn hp
    have hU := (measurable_flatRV X hm hX n a hn).min
      ((measurable_flatRV X hm hX n b hn).add_const c)
    have hnear := nullMeasurableSet_le ((hA.min (hB.add_const c)).add hV) (hU.add_const h)
    have hwA := shift_type_witness_nullMeasurable X hm hX hn a b c hS
    have hwB := shift_type_witness_nullMeasurable X hm hX hn b a (-c) hS
    refine (hnear.inter (hwA.inter hwB)).congr (Filter.Eventually.of_forall fun ω => ?_)
    have hflip (x : Pt 1) :
        stripDist M (X.ρ ω) n (pt 0 b) x < stripDist M (X.ρ ω) n (pt 0 a) x + -c ↔
          stripDist M (X.ρ ω) n (pt 0 b) x + c < stripDist M (X.ρ ω) n (pt 0 a) x := by
      rw [← sub_eq_add_neg, lt_sub_iff_add_lt]
    simp only [mem_inter_iff, mem_ofPred_eq, Frame.contacts, Frame.IsContact, Frame.IsTypeA,
      Frame.IsTypeB, Frame.D, Frame.U, Frame.Fa, Frame.Fb, Frame.V, Frame.A, Frame.B, Frame.d,
      frameOf, flatRV, hp, true_and, S, and_assoc, Pi.add_apply, hflip]
  · have he : {ω | p ∈ (frameOf X hm hX n a b hn hab ω).contacts h c} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hcontact => hp hcontact.1
    rw [he]
    exact MeasurableSet.empty.nullMeasurableSet

private theorem shift_contact_count_aemeasurable (a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h c : ℝ) :
    AEMeasurable (fun ω => ∑' p : ℤ × ℤ,
      ((frameOf X hm hX n a b hn hab ω).contacts h c).indicator (fun _ => (1 : ℝ≥0∞)) p) X.P := by
  classical
  refine AEMeasurable.tsum fun p => ?_
  let S := {ω | p ∈ (frameOf X hm hX n a b hn hab ω).contacts h c}
  have hv := (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀
    (shift_contact_nullMeasurable X hm hX a b hn hab h c p)
  convert hv using 1
  ext ω
  by_cases hp : ω ∈ S <;> simp [S, Set.indicator, hp, show
    (p ∈ (frameOf X hm hX n a b hn hab ω).contacts h c) ↔ ω ∈ S from Iff.rfl]

include hm hX in
private theorem shift_ae_strict (a b : ℝ) (hn : 1 ≤ n) :
    ∀ᵐ c : ℝ, ∀ᵐ ω ∂X.P, flatRV X M n a ω ≠ flatRV X M n b ω + c := by
  have hd := (measurable_flatRV X hm hX n a hn).sub
    (measurable_flatRV X hm hX n b hn)
  obtain ⟨D, hD, he⟩ := hd
  have hset : MeasurableSet {p : X.Ω × ℝ | D p.1 ≠ p.2} :=
    (measurableSet_eq_fun (hD.comp measurable_fst) measurable_snd).compl
  have hgood : ∀ᵐ c : ℝ, ∀ᵐ ω ∂X.P, D ω ≠ c :=
    (Measure.ae_ae_comm hset).mp (Filter.Eventually.of_forall fun ω =>
      (volume.ae_ne (D ω)).mono fun _ hc => Ne.symm hc)
  filter_upwards [hgood] with c hc
  filter_upwards [hc, he] with ω hw hEq
  intro ht
  exact hw (hEq.symm.trans (sub_eq_iff_eq_add'.mpr ht))

private theorem shift_norm_min_le {f g B : ℝ} (hf : 0 ≤ f ∧ f ≤ B) (hg : 0 ≤ g)
    (c : ℝ) : ‖min f (g + c)‖ ≤ B + |c| := by
  rw [Real.norm_eq_abs, abs_le]
  have hB := hf.1.trans hf.2
  exact ⟨le_min (by linarith only [hf.1, hB, abs_nonneg c])
      (by linarith only [hg, hB, neg_abs_le c]),
    (min_le_left _ _).trans (by linarith only [hf.2, abs_nonneg c])⟩

private theorem shift_ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hmax : Integrable (fun x => max (f x) 0) μ :=
    ⟨(hf.1.aemeasurable.max aemeasurable_const).aestronglyMeasurable, hf.2.max_zero⟩
  calc
    _ ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
      ENNReal.ofReal_le_ofReal (integral_mono hf hmax fun _ => le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hmax (Filter.Eventually.of_forall fun _ => le_max_right _
        _)
    _ = _ := lintegral_congr fun x => by
      by_cases hx : 0 ≤ f x
      · rw [max_eq_left hx]
      · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]

include hm hX in
private theorem shift_integrable_min (hn : 1 ≤ n) (a b c : ℝ) :
    Integrable (fun ω => min (flatRV X M n a ω) (flatRV X M n b ω + c)) X.P :=
  (integrable_const (M * n + |c|)).mono'
    ((measurable_flatRV X hm hX n a hn).min
      ((measurable_flatRV X hm hX n b hn).add_const c)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω =>
      shift_norm_min_le (shift_flat_bounds X hm hX hn a ω)
        (shift_flat_bounds X hm hX hn b ω).1 c)

private theorem shift_count_eq_ncard {m M : ℝ} (Fr : Frame m M) {h c : ℝ}
    (hf : (Fr.contacts h c).Finite) :
    (∑' p, (Fr.contacts h c).indicator (fun _ => (1 : ℝ≥0∞)) p) =
      (Fr.contacts h c).ncard := by
  classical
  rw [← hf.coe_toFinset, ← sum_eq_tsum_indicator, Finset.sum_const,
    nsmul_eq_mul, mul_one, Set.ncard_coe_finset]

/-- The expected cost estimate follows from the array coupling and deterministic transport. -/
private theorem integral_U_shift_le_of_coupling (m M : ℝ)
    (couple : ∀ (X : Setting.{u} 1) (A : Array.SquareArray X.toNoiseModel)
      (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ)
      (hn : 1 ≤ n) (hab : a < b),
      ∀ᵐ c, ∃ π : Measure ((ℤ × ℤ → A.Ξ) × (ℤ × ℤ → A.Ξ)),
        π.map Prod.fst = Measure.infinitePi (fun _ => A.ν) ∧
        π.map Prod.snd = Measure.infinitePi (fun _ => A.ν) ∧
        ∀ᵐ q ∂π, ∃ lab : ℤ × ℤ → Bool,
          (∀ i, relevantCell n i → lab i = true →
            ∃ x ∈ cellK n i, (frameOf X hm hX n a b hn hab (A.glue q.1)).IsTypeA c x) ∧
          (∀ i, relevantCell n i → lab i = false →
            ∃ x ∈ cellK n i, (frameOf X hm hX n a b hn hab (A.glue q.1)).IsTypeB c x) ∧
          (∀ i, relevantCell n i →
            q.2 (dest lab i) = q.1 i ∨ lab (i + (0, 1)) ≠ lab i ∨ lab (i - (0, 1)) ≠ lab i)) :
    ∃ h₀ C : ℝ, 1 ≤ h₀ ∧ 0 < C ∧
    ∀ (X : Setting.{u} 1) (_ : Array.SquareArray X.toNoiseModel) (hm : 0 < m)
      (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
      (_hab1 : a + 1 < b),
      ∀ᵐ c, ENNReal.ofReal
          ((∫ ω, min (flatRV X M n (a + 1) ω) (flatRV X M n b ω + c) ∂X.P) -
            ∫ ω, min (flatRV X M n a ω) (flatRV X M n b ω + c) ∂X.P) ≤
        ENNReal.ofReal C * ∫⁻ ω, ∑' p : ℤ × ℤ,
          ((frameOf X hm hX n a b hn hab ω).contacts h₀ c).indicator (fun _ => (1 : ℝ≥0∞)) p
            ∂X.P := by
  classical
  obtain ⟨h₀, C, hh₀, hC, htransport⟩ := U_copy_le m M
  obtain ⟨_, _, hfinite⟩ := crude_contacts m M
  refine ⟨h₀, C, hh₀, hC, ?_⟩
  intro X A hm hX n a b hn hab hab1
  filter_upwards [couple X A hm hX n a b hn hab, shift_ae_strict X hm hX a b hn] with c hc hs
  obtain ⟨π, hfst, hsnd, hlabels⟩ := hc
  let old (q : (ℤ × ℤ → A.Ξ) × (ℤ × ℤ → A.Ξ)) := A.glue q.1
  let new (q : (ℤ × ℤ → A.Ξ) × (ℤ × ℤ → A.Ξ)) := A.glue q.2
  have hold := A.measurePreserving_glue.comp (⟨measurable_fst, hfst⟩ :
    MeasurePreserving Prod.fst π (Measure.infinitePi fun _ => A.ν))
  have hnew := A.measurePreserving_glue.comp (⟨measurable_snd, hsnd⟩ :
    MeasurePreserving Prod.snd π (Measure.infinitePi fun _ => A.ν))
  have hgood₁ := (show MeasurePreserving Prod.fst π (Measure.infinitePi fun _ => A.ν)
    from ⟨measurable_fst, hfst⟩).quasiMeasurePreserving.ae A.ae_good
  have hgood₂ := (show MeasurePreserving Prod.snd π (Measure.infinitePi fun _ => A.ν)
    from ⟨measurable_snd, hsnd⟩).quasiMeasurePreserving.ae A.ae_good
  let U (ω : X.Ω) := min (flatRV X M n a ω) (flatRV X M n b ω + c)
  let U' (ω : X.Ω) := min (flatRV X M n (a + 1) ω) (flatRV X M n b ω + c)
  let N (ω : X.Ω) := ∑' p : ℤ × ℤ,
    ((frameOf X hm hX n a b hn hab ω).contacts h₀ c).indicator (fun _ => (1 : ℝ≥0∞)) p
  let Δ := fun q => U' (new q) - U (old q)
  have hi := shift_integrable_min X hm hX hn a b c
  have hi' := shift_integrable_min X hm hX hn (a + 1) b c
  have hiold : Integrable (fun q => U (old q)) π := (hold.map_eq.symm ▸ hi).comp_measurable
    hold.measurable
  have hinew : Integrable (fun q => U' (new q)) π := (hnew.map_eq.symm ▸ hi').comp_measurable
    hnew.measurable
  have hΔ : Integrable Δ π := hinew.sub hiold
  have hΔint : (∫ q, Δ q ∂π) = (∫ ω, U' ω ∂X.P) - ∫ ω, U ω ∂X.P := by
    change (∫ q, U' (new q) - U (old q) ∂π) = _
    rw [integral_sub hinew hiold]
    have h₁ := integral_map hnew.measurable.aemeasurable
      (hnew.map_eq.symm ▸ hi'.aestronglyMeasurable)
    have h₂ := integral_map hold.measurable.aemeasurable
      (hold.map_eq.symm ▸ hi.aestronglyMeasurable)
    rw [hnew.map_eq] at h₁
    rw [hold.map_eq] at h₂
    exact congrArg₂ (· - ·) h₁.symm h₂.symm
  have hbound : ∀ᵐ q ∂π, ENNReal.ofReal (Δ q) ≤ ENNReal.ofReal C * N (old q) := by
    filter_upwards [hlabels, hgood₁, hgood₂, hold.quasiMeasurePreserving.ae hs] with q hl hg₁ hg₂ ht
    obtain ⟨lab, ha, hb, hcopy⟩ := hl
    have hdet := htransport X A hm hX n a b hn hab hab1 c q.1 q.2 hg₁ hg₂ lab ha hb hcopy ht
    let Fr := frameOf X hm hX n a b hn hab (old q)
    have hcard := shift_count_eq_ncard Fr (hfinite Fr h₀ c hh₀).1
    change U' (new q) ≤ U (old q) + C * ((Fr.contacts h₀ c).ncard : ℝ) at hdet
    change _ ≤ ENNReal.ofReal C * ∑' p, (Fr.contacts h₀ c).indicator (fun _ => (1 : ℝ≥0∞)) p
    rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.2 hdet)
  change ENNReal.ofReal ((∫ ω, U' ω ∂X.P) - ∫ ω, U ω ∂X.P) ≤
    ENNReal.ofReal C * ∫⁻ ω, N ω ∂X.P
  have hN : AEMeasurable N X.P := shift_contact_count_aemeasurable X hm hX a b hn hab h₀ c
  calc
    _ = ENNReal.ofReal (∫ q, Δ q ∂π) := congrArg _ hΔint.symm
    _ ≤ ∫⁻ q, ENNReal.ofReal (Δ q) ∂π := shift_ofReal_integral_le_lintegral hΔ
    _ ≤ ∫⁻ q, ENNReal.ofReal C * N (old q) ∂π := lintegral_mono_ae hbound
    _ = ENNReal.ofReal C * ∫⁻ ω, N ω ∂X.P :=
      calc
        _ = ∫⁻ ω, ENNReal.ofReal C * N ω ∂X.P := by
          rw [← hold.map_eq, lintegral_map' (hold.map_eq.symm ▸ (aemeasurable_const.mul hN))
            hold.measurable.aemeasurable]
          rfl
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

include hm hX in
private theorem shift_integrable_window_min (hn : 1 ≤ n) (a b : ℝ) (L : ℝ) :
    Integrable (fun q : ℝ × X.Ω => min (flatRV X M n a q.2) (flatRV X M n b q.2 + q.1))
      ((volume.restrict (Ioc (-L) L)).prod X.P) := by
  refine (integrable_const (M * n + L)).mono'
    (((measurable_flatRV X hm hX n a hn).comp_snd).min
      (((measurable_flatRV X hm hX n b hn).comp_snd).add
        measurable_fst.aemeasurable)).aestronglyMeasurable
    ?_
  have hwin : ∀ᵐ c ∂volume.restrict (Ioc (-L) L), |c| ≤ L :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hc => abs_le.mpr ⟨hc.1.le, hc.2⟩
  have hwin' := Measure.ae_prod_iff_ae_ae
    (μ := volume.restrict (Ioc (-L) L)) (ν := X.P) (p := fun q : ℝ × X.Ω => |q.1| ≤ L)
    (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const)
  filter_upwards [hwin'.mpr (hwin.mono fun _ hc => Filter.Eventually.of_forall fun _ =>
    hc)] with q hq
  exact (shift_norm_min_le (shift_flat_bounds X hm hX hn a q.2)
    (shift_flat_bounds X hm hX hn b q.2).1 q.1).trans (add_le_add_right hq _)

include hm hX in
private theorem shift_integrable_sq_diff (hn : 1 ≤ n) (a b : ℝ) :
    Integrable (fun ω => (flatRV X M n a ω - flatRV X M n b ω) ^ 2) X.P := by
  refine (integrable_const ((M * n) ^ 2)).mono'
    (((measurable_flatRV X hm hX n a hn).sub
      (measurable_flatRV X hm hX n b hn)).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have ha := shift_flat_bounds X hm hX hn a ω
  have hb := shift_flat_bounds X hm hX hn b ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr ((abs_le.mpr ⟨by linarith only [ha.1, hb.2],
    by linarith only [ha.2, hb.1]⟩).trans (le_abs_self _))

/-- Integration in the offset converts the pointwise cost bound into the second-moment bound. -/
private theorem shift_increment_of_integral_U_bound (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
    (h₀ C : ℝ)
    (hcost : ∀ᵐ c, ENNReal.ofReal
        ((∫ ω, min (flatRV X M n (a + 1) ω) (flatRV X M n b ω + c) ∂X.P) -
          ∫ ω, min (flatRV X M n a ω) (flatRV X M n b ω + c) ∂X.P) ≤
      ENNReal.ofReal C * ∫⁻ ω, ∑' p : ℤ × ℤ,
        ((frameOf X hm hX n a b hn hab ω).contacts h₀ c).indicator (fun _ => (1 : ℝ≥0∞)) p
          ∂X.P) :
    ENNReal.ofReal ((1 / 2) *
        ((∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P) -
          ∫ ω, (flatRV X M n (a + 1) ω - flatRV X M n b ω) ^ 2 ∂X.P)) ≤
      ENNReal.ofReal C * contactMass X hm hX n a b hn hab h₀ := by
  let L : ℝ := |M * n| + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hends : -L ≤ L := by linarith only [hL]
  let μ := volume.restrict (Ioc (-L) L)
  let F (k : ℝ) := flatRV X M n k
  let u (k c : ℝ) (ω : X.Ω) := min (F k ω) (F b ω + c)
  let D (c : ℝ) := (∫ ω, u (a + 1) c ω ∂X.P) - ∫ ω, u a c ω ∂X.P
  let K (c : ℝ) := ∫⁻ ω, ∑' p : ℤ × ℤ,
    ((frameOf X hm hX n a b hn hab ω).contacts h₀ c).indicator (fun _ => (1 : ℝ≥0∞)) p ∂X.P
  have hprod (k : ℝ) : Integrable (fun q : ℝ × X.Ω => u k q.1 q.2) (μ.prod X.P) :=
    shift_integrable_window_min X hm hX hn k b L
  have hD : Integrable D μ := ((hprod (a + 1)).integral_prod_left).sub
    ((hprod a).integral_prod_left)
  have hgap (k : ℝ) (ω : X.Ω) : |F k ω - F b ω| ≤ L := by
    have hk := shift_flat_bounds X hm hX hn k ω
    have hb := shift_flat_bounds X hm hX hn b ω
    have hML : M * n ≤ L := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    exact abs_le.mpr ⟨by linarith only [hk.1, hb.2, hML],
      by linarith only [hk.2, hb.1, hML]⟩
  have hswap (k : ℝ) : (∫ c, (∫ ω, u k c ω ∂X.P) ∂μ) =
      ∫ ω, (∫ c in (-L)..L, u k c ω) ∂X.P := by
    simp_rw [intervalIntegral.integral_of_le hends]
    exact integral_integral_swap (hprod k)
  have hf (k : ℝ) : Integrable (F k) X.P := by
    refine (integrable_const (M * n)).mono' (measurable_flatRV X hm hX n k hn).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    obtain ⟨hnonneg, hle⟩ := shift_flat_bounds X hm hX hn k ω
    rw [show ‖F k ω‖ = F k ω from Real.norm_of_nonneg hnonneg]
    exact hle
  have hstation : (∫ ω, F (a + 1) ω ∂X.P) = ∫ ω, F a ω ∂X.P :=
    integral_flatRV_add X hm hX n a 1 hn
  have hsq (k : ℝ) : Integrable (fun ω => (F k ω - F b ω) ^ 2) X.P :=
    shift_integrable_sq_diff X hm hX hn k b
  have hslice (k : ℝ) (ω : X.Ω) :
      (∫ c in (-L)..L, u k c ω) =
        L * F k ω + L * F b ω - L ^ 2 / 2 - (1 / 2) * (F k ω - F b ω) ^ 2 := by
    change (∫ c in (-L)..L, min (F k ω) (F b ω + c)) = _
    rw [integral_min_add_eq (hgap k ω)]
    ring
  have hcalc (k : ℝ) :
      (∫ c, (∫ ω, u k c ω ∂X.P) ∂μ) =
        L * (∫ ω, F k ω ∂X.P) + L * (∫ ω, F b ω ∂X.P) -
          (∫ _ : X.Ω, L ^ 2 / 2 ∂X.P) -
          (1 / 2) * ∫ ω, (F k ω - F b ω) ^ 2 ∂X.P := by
    rw [hswap]
    simp_rw [hslice]
    have h₁ := (hf k).const_mul L
    have h₂ := (hf b).const_mul L
    have h₃ : Integrable (fun _ : X.Ω => L ^ 2 / 2) X.P := integrable_const _
    have h₁₂ : Integrable (fun ω => L * F k ω + L * F b ω) X.P := h₁.add h₂
    have h₁₂₃ : Integrable (fun ω => L * F k ω + L * F b ω - L ^ 2 / 2) X.P := h₁₂.sub h₃
    rw [integral_sub h₁₂₃ ((hsq k).const_mul (1 / 2)), integral_sub h₁₂ h₃,
      integral_add h₁ h₂]
    simp only [integral_const_mul]
  have hidentity :
      (∫ c, D c ∂μ) =
        (1 / 2) * ((∫ ω, (F a ω - F b ω) ^ 2 ∂X.P) -
          ∫ ω, (F (a + 1) ω - F b ω) ^ 2 ∂X.P) := by
    dsimp only [D]
    rw [integral_sub (hprod (a + 1)).integral_prod_left (hprod a).integral_prod_left,
      hcalc, hcalc, hstation]
    ring
  change ENNReal.ofReal _ ≤ ENNReal.ofReal C * ∫⁻ c, K c
  rw [← hidentity]
  calc
    _ ≤ ∫⁻ c, ENNReal.ofReal (D c) ∂μ := shift_ofReal_integral_le_lintegral hD
    _ ≤ ∫⁻ c, ENNReal.ofReal C * K c ∂μ := lintegral_mono_ae (ae_restrict_of_ae hcost)
    _ ≤ ∫⁻ c, ENNReal.ofReal C * K c := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

-- The stipulated `hab1` binder is used by transport and does not occur in the result type.
/-- The pointwise-in-`c` coupling inequality of the proof (l.141–143), for almost every `c`:
`E UTilde − E U ≤ C E ∑_p 1_{E_p(h₀, c)}`. Internal node `G-shift-c`. -/
theorem integral_U_shift_le (m M : ℝ) : ∃ h₀ C : ℝ, 1 ≤ h₀ ∧ 0 < C ∧
    ∀ (X : Setting.{u} 1) (_ : Array.SquareArray X.toNoiseModel) (hm : 0 < m)
      (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
      (_hab1 : a + 1 < b),
      ∀ᵐ c, ENNReal.ofReal
          ((∫ ω, min (flatRV X M n (a + 1) ω) (flatRV X M n b ω + c) ∂X.P) -
            ∫ ω, min (flatRV X M n a ω) (flatRV X M n b ω + c) ∂X.P) ≤
        ENNReal.ofReal C * ∫⁻ ω, ∑' p : ℤ × ℤ,
          ((frameOf X hm hX n a b hn hab ω).contacts h₀ c).indicator (fun _ => (1 : ℝ≥0∞)) p
            ∂X.P := by
  exact integral_U_shift_le_of_coupling m M (ae_exists_shift_coupling m M)

-- Retain the stipulated binder name in the exact statement of Proposition `shift`.
/-- **Proposition `shift`** (eq. `increment`): there are `h₀, C` depending only on the metric bounds
such that `½ E[(F(a) − F(b))² − (F(a+1) − F(b))²] ≤ C J(h₀)`. -/
theorem shift_increment (m M : ℝ) : ∃ h₀ C : ℝ, 1 ≤ h₀ ∧ 0 < C ∧
    ∀ (X : Setting.{u} 1) (_ : Array.SquareArray X.toNoiseModel) (hm : 0 < m)
      (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
      (_hab1 : a + 1 < b),
      ENNReal.ofReal ((1 / 2) *
          ((∫ ω, (flatRV X M n a ω - flatRV X M n b ω) ^ 2 ∂X.P) -
            ∫ ω, (flatRV X M n (a + 1) ω - flatRV X M n b ω) ^ 2 ∂X.P)) ≤
        ENNReal.ofReal C * contactMass X hm hX n a b hn hab h₀ := by
  obtain ⟨h₀, C, hh₀, hC, hbound⟩ := integral_U_shift_le m M
  refine ⟨h₀, C, hh₀, hC, ?_⟩
  intro X A hm hX n a b hn hab hab1
  exact shift_increment_of_integral_U_bound X hm hX n a b hn hab h₀ C
    (hbound X A hm hX n a b hn hab hab1)

end FPPFluctuations.Shift
