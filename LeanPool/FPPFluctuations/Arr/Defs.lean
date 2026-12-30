/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
public import LeanPool.FPPFluctuations.Strip.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.SettingBounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Time-indexed fields and prelimit laws for Lemma `arr`

The fields of `paper/growth.tex` l.254–277 form a countable product of spaces of
continuous functions with the compact-open topology. The prelimit laws use the
normalization of (DL), with `A` in place of `Q = R(L)`.
-/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology TopologicalSpace

open FPPFluctuations.Record FPPFluctuations.Strip

namespace FPPFluctuations.Arr

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-! ## Rational time pairs -/

/-- Rational time pairs `u < v` (l.254). -/
abbrev TimePair : Type := {p : ℚ × ℚ // p.1 < p.2}

namespace TimePair

/-- The initial time. -/
def u (p : TimePair) : ℚ := p.val.1

/-- The terminal time. -/
def v (p : TimePair) : ℚ := p.val.2

/-- The duration `v − u`. -/
def dur (p : TimePair) : ℚ := p.val.2 - p.val.1

theorem dur_pos (p : TimePair) : 0 < p.dur := sub_pos.mpr p.property

theorem u_lt_v (p : TimePair) : p.u < p.v := p.property

/-- Concatenation of consecutive pairs `(u, w)`, `(w, v)` into `(u, v)`. -/
def join (p q : TimePair) (h : p.v = q.u) : TimePair :=
  ⟨(p.u, q.v), by
    have h1 := p.u_lt_v
    have h2 := q.u_lt_v
    change p.u < q.v
    rw [h] at h1
    exact h1.trans h2⟩

end TimePair

/-- The pair `(u, v)` from `u < v`. -/
def pair (u v : ℚ) (h : u < v) : TimePair := ⟨(u, v), h⟩

/-- The unit pair `(0, 1)` of (unity) and Lemma `negative`. -/
def unitPair : TimePair := pair 0 1 one_pos

/-! ## Fields and arrays -/

/-- A field at one time pair: a continuous function of the two spatial arguments `(x, y)`. -/
abbrev FieldMap : Type := C(ℝ × ℝ, ℝ)

/-- The whole array: one field per rational time pair. -/
abbrev FieldArray : Type := TimePair → FieldMap

instance : MeasurableSpace FieldMap := borel FieldMap

instance : BorelSpace FieldMap := ⟨rfl⟩

/-- Not found by instance search at the pin; supplied explicitly (then `PolishSpace FieldArray`,
`BorelSpace FieldArray`, `MetrizableSpace (ProbabilityMeasure FieldArray)` all synthesize). -/
instance : IsCompletelyMetrizableSpace FieldArray := IsCompletelyMetrizableSpace.pi_countable

/-- The kinetic cost `K_r(x, y) = (y − x)² / (2r)` (l.257). -/
def kin (r x y : ℝ) : ℝ := (y - x) ^ 2 / (2 * r)

/-- Time shift by a rational `r` (time stationarity, l.264). -/
def timeShift (r : ℚ) (ζ : FieldArray) : FieldArray := fun p =>
  ζ ⟨(p.val.1 + r, p.val.2 + r), add_lt_add_left p.property r⟩

theorem continuous_timeShift (r : ℚ) : Continuous (timeShift r) := by
  exact continuous_pi fun _ => continuous_apply _

/-- The time pairs inside `[a, b]`. -/
def pairsIn (a b : ℚ) : Set TimePair := {p | a ≤ p.u ∧ p.v ≤ b}

/-- The sub-array of the pairs inside `[a, b]` (independence, l.264). -/
def restrictIn (a b : ℚ) (ζ : FieldArray) : pairsIn a b → FieldMap := fun p => ζ p

/-- The square `[−N, N]²` of spatial arguments. -/
def box (N : ℝ) : Set (ℝ × ℝ) := Set.Icc (-N) N ×ˢ Set.Icc (-N) N

/-- The modulus of continuity of a field on `[−N, N]²` at scale `δ`. -/
def fieldModulus (f : FieldMap) (N δ : ℝ) : ℝ :=
  ⨆ (z : box N) (z' : box N) (_ : dist (z : ℝ × ℝ) z' ≤ δ), |f z - f z'|

/-- The minimum over cells of (pressure), l.272: `Y_j = min_{x ∈ I₀, y ∈ I_j} ζ_p(x, y)` with
`I_j = h[j − 1/2, j + 1/2]`. -/
def cellMin (ζ : FieldArray) (p : TimePair) (h : ℝ) (j : ℤ) : ℝ :=
  ⨅ (x : Set.Icc (-h / 2) (h / 2)) (y : Set.Icc (h * j - h / 2) (h * j + h / 2)),
    ζ p ((x : ℝ), (y : ℝ))

/-- Composition (comp), l.266, at every pair of consecutive time pairs and all spatial
arguments: the infimum over the crossing `z` is attained and equals the joined field. -/
def IsComposable (ζ : FieldArray) : Prop :=
  ∀ (p q : TimePair) (h : p.v = q.u) (x y : ℝ),
    (∀ z : ℝ, ζ (p.join q h) (x, y) ≤ ζ p (x, z) + ζ q (z, y)) ∧
      ∃ z : ℝ, ζ (p.join q h) (x, y) = ζ p (x, z) + ζ q (z, y)

/-! ## Prelimit fields (l.255–257) with a trial scale `A` in place of `Q = R(L)` -/

/-- `W = (L A)^{1/2}`; equals `trialW L A L` for `L > 0`. -/
def arrW (L A : ℝ) : ℝ := Real.sqrt (L * A)

/-- `𝒟^L_{u,v}(x, y) = A⁻¹ (T((uL, xW), (vL, yW)) − (v − u)L)` at real times. -/
def prelimReal (X : Setting.{u} 1) (L A : ℝ) (ω : X.Ω) (u v : ℝ) (z : ℝ × ℝ) : ℝ :=
  (X.passTime ω (pt (u * L) (z.1 * arrW L A)) (pt (v * L) (z.2 * arrW L A)) - (v - u) * L) / A

/-- Every passage time is Lipschitz in its endpoints (AB `lipschitzWith_passageTime` with
`X.bounds`, through `Infra.TimeConstant.passage_eq_surface`). -/
theorem continuous_prelimReal (X : Setting.{u} 1) (L A : ℝ) (ω : X.Ω) (u v : ℝ) :
    Continuous (prelimReal X L A ω u v) := by
  obtain ⟨b, hb, hbound⟩ := Infra.TimeConstant.setting_passTime_endpoint_bound X
  have hpass : LipschitzWith (2 * Real.toNNReal b)
      (fun p : Pt 1 × Pt 1 => X.passTime ω p.1 p.2) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    rw [Real.dist_eq]
    calc
      _ ≤ b * (dist p.1 q.1 + dist p.2 q.2) := hbound ω _ _ _ _
      _ ≤ b * (dist p q + dist p q) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hb
      _ = _ := by
        rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal b hb]
        ring
  have hsingle : Continuous (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1)) :=
    (show Isometry (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1)) from
      Isometry.of_dist_eq fun a b =>
        PiLp.dist_single_same 2 (fun _ : Fin 1 => ℝ) 0 a b).continuous
  have hpt (t : ℝ) : Continuous (pt t) :=
    (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin 1))).comp
      (continuous_const.prodMk hsingle)
  have hends := ((hpt (u * L)).comp (continuous_fst.mul_const (arrW L A))).prodMk
    ((hpt (v * L)).comp (continuous_snd.mul_const (arrW L A)))
  exact ((hpass.continuous.comp hends).sub continuous_const).div_const A

/-- The prelimit array of one outcome. -/
def prelimField (X : Setting.{u} 1) (L A : ℝ) (ω : X.Ω) : FieldArray := fun p =>
  ⟨prelimReal X L A ω p.u p.v, continuous_prelimReal X L A ω _ _⟩

/-- The prelimit array is a random element of `FieldArray` (AB
`exists_jointlyMeasurable_passageTime_version`; the Borel σ-algebra of the Polish space
  `FieldArray` is
generated by the rational evaluations, `Continuous.measurableEmbedding`). -/
theorem aemeasurable_prelimField (X : Setting.{u} 1) (L A : ℝ) :
    AEMeasurable (prelimField X L A) X.P := by
  let castPair : ℚ × ℚ → ℝ × ℝ := Prod.map Rat.cast Rat.cast
  have hdense : DenseRange castPair :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  let evalRat : FieldMap → (ℚ × ℚ → ℝ) := fun f z => f (castPair z)
  have hemb : MeasurableEmbedding evalRat := by
    refine (continuous_pi fun z => continuous_eval_const (castPair z)).measurableEmbedding ?_
    intro f g hfg
    exact ContinuousMap.coe_injective (hdense.equalizer f.continuous g.continuous hfg)
  refine aemeasurable_pi_iff.mpr fun p => hemb.aemeasurable_comp_iff.mp ?_
  refine aemeasurable_pi_iff.mpr fun z => ?_
  exact ((Infra.TimeConstant.aestronglyMeasurable_passTime X _ _).aemeasurable.sub
    aemeasurable_const).div_const A

/-- The law of the prelimit array. -/
def prelimLaw (X : Setting.{u} 1) (L A : ℝ) : ProbabilityMeasure FieldArray :=
  ⟨X.P.map (prelimField X L A), inferInstance⟩

/-- A diverging sequence of records (l.254). -/
def IsRecordSeq (X : Setting.{u} 1) (L : ℕ → ℝ) : Prop :=
  (∀ k, IsRecord X (L k)) ∧ Tendsto L atTop atTop

/-- `μ` is a limit of Lemma `arr` along the record sequence `L`, with `Q = R(L)` and
`W = (L R(L))^{1/2}` (l.254–262). -/
def IsArrLimit (X : Setting.{u} 1) (L : ℕ → ℝ) (μ : ProbabilityMeasure FieldArray) : Prop :=
  Tendsto (fun k => prelimLaw X (L k) (envelope X (L k))) atTop (𝓝 μ)

/-- The unit-pair field at the origin is the normalized axial cost (used for (unity), `negative`
and `ratio`): `pt 0 0 = 0`, `pt L 0 = L • e₁`. -/
theorem prelimField_unitPair_zero (X : Setting.{u} 1) (L A : ℝ) (ω : X.Ω) :
    prelimField X L A ω unitPair (0, 0) = (X.TRV L ω - L) / A := by
  have haxis (t : ℝ) : pt t 0 = t • (e₁ : Pt 1) := by
    simp [pt, Pt.mk, e₁, ← WithLp.toLp_smul]
  have hzero : pt 0 0 = 0 := (haxis 0).trans (zero_smul _ _)
  change prelimReal X L A ω (↑(0 : ℚ)) (↑(1 : ℚ)) (0, 0) = _
  simp only [prelimReal, Rat.cast_zero, Rat.cast_one, zero_mul,
    one_mul, sub_zero, hzero, haxis, Setting.TRV]

theorem IsRecordSeq.comp {X : Setting.{u} 1} {L : ℕ → ℝ} (hL : IsRecordSeq X L) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsRecordSeq X (L ∘ φ) := by
  exact ⟨fun k => hL.1 (φ k), hL.2.comp hφ.tendsto_atTop⟩

end FPPFluctuations.Arr
