/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.AlgebraicTopology.SimplexHomotopy.Boundary

/-!
Radial expansion retracts a cylinder onto the union of its bottom and side. Taking the maximum
of the two radial coordinates gives the corresponding construction for products.
-/

namespace ExoticFourSphere

@[expose] public section

namespace AlgebraicTopology.SimplexHomotopy
open SingularChains SingularChains.Chains Function Set Filter Topology TopologicalSpace Metric
open scoped unitInterval
noncomputable section
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {U V : Set X}
/-- binary patching -/
lemma paste_closed (p : IsClosed U) (q : IsClosed V) (h : U ∪ V = univ) (f : C(U, Y))
    (g : C(V, Y)) (w : ∀ x (a : x ∈ U) (b : x ∈ V), f ⟨x, a⟩ = g ⟨x, b⟩) : ∃ l : C(X, Y),
    (∀ x : U, l x.val = f x) ∧ ∀ x : V, l x.val = g x := by
  classical
  have mem_right {x : X} (hx : x ∉ U) : x ∈ V :=
    (show x ∈ U ∪ V from h ▸ mem_univ _).resolve_left hx
  let l (x : X) := if hx : x ∈ U then f ⟨x, hx⟩ else g ⟨x, mem_right hx⟩
  have left_agrees (x : U) : l x.val = f x := dite_eq_left x.prop
  have right_agrees (x : V) : l x.val = g x := by
    unfold l
    split_ifs with hx
    · exact w _ hx x.prop
    · rfl
  have continuous_left : ContinuousOn l U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show U.domRestrict l = f from funext left_agrees]
    exact map_continuous f
  have continuous_right : ContinuousOn l V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show V.domRestrict l = g from funext right_agrees]
    exact map_continuous g
  exact ⟨⟨l, continuousOn_univ.mp (h ▸ continuous_left.union_of_isClosed continuous_right p q)⟩,
    left_agrees, right_agrees⟩

/-- The subset of `x` satisfying `1 ≤ x.2 ∧ x.2*f x.1 ≤ 1`. -/
abbrev expansionDomain (f : X → ℝ) : Set (X×ℝ) := {x|1 ≤ x.2 ∧ x.2*f x.1 ≤ 1}
/-- Regard a point in the unit sublevel set as a point of scale one. -/
def unitScale {f : X → ℝ} (x : X) (p : f x ≤ 1) : expansionDomain f :=
    ⟨(x, 1), le_rfl, by change 1*f x ≤ 1; rwa [one_mul]⟩
/-- Precise HEP tool. No issue with corners. -/
structure RadialExpansion (U : Set X) where
 /-- Gauge of `RadialExpansion`, of type `C(X, ℝ)`. -/
 gauge : C(X, ℝ)
 le (x : X) : gauge x ≤ 1
 lower (x : X) : 0 ≤ gauge x
 rim : U = {x | gauge x = 1}
 /-- Expand of `RadialExpansion`, of type `C(expansionDomain (gauge), X)`. -/
 expand : C(expansionDomain (gauge), X)
 expand_unit (x : X) : expand (unitScale x (le x)) = x
 gauge_expand (x : expansionDomain gauge) : gauge (expand x) = x.val.2 * gauge x.val.1
namespace RadialExpansion
variable {V : Set Y} (p : RadialExpansion U) (q : RadialExpansion V)
lemma mem_iff_gauge_eq_one (x : X) : x ∈ U ↔ p.gauge x = 1 := Set.ext_iff.mp p.rim x
/-- max level for product -/
def product : RadialExpansion (U ×ˢ (univ : Set Y) ∪ univ ×ˢ V) := by
  let g (x : X × Y) := max (p.gauge x.1) (q.gauge x.2)
  let e : C(X × Y, ℝ) := ⟨g,
    Continuous.max (p.gauge.continuous.comp continuous_fst)
      (q.gauge.continuous.comp continuous_snd)⟩
  have top (x : X × Y) : e x ≤ 1 := max_le (p.le _) (q.le _)
  let f (x : expansionDomain e) : expansionDomain p.gauge :=
    ⟨(x.val.1.1, x.val.2), x.prop.1,
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans x.prop.1)).trans x.prop.2⟩
  let h (x : expansionDomain e) : expansionDomain q.gauge :=
    ⟨(x.val.1.2, x.val.2), x.prop.1,
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans x.prop.1)).trans x.prop.2⟩
  refine ⟨e, top, fun x => (p.lower x.1).trans (le_max_left _ _), ?_,
    ⟨fun x => (p.expand (f x), q.expand (h x)), ?_⟩,
    fun x => Prod.ext (p.expand_unit x.1) (q.expand_unit x.2), ?_⟩
  · ext x
    change _ ↔ max (p.gauge x.1) (q.gauge x.2) = 1
    constructor
    · rintro (hx | hx)
      · rw [(mem_iff_gauge_eq_one p _).1 hx.1, max_eq_left (q.le _)]
      · rw [(mem_iff_gauge_eq_one q _).1 hx.2, max_eq_right (p.le _)]
    · intro hx
      rcases le_total (p.gauge x.1) (q.gauge x.2) with hle | hle
      · rw [max_eq_right hle] at hx
        exact Or.inr ⟨mem_univ _, (mem_iff_gauge_eq_one q _).2 hx⟩
      · rw [max_eq_left hle] at hx
        exact Or.inl ⟨(mem_iff_gauge_eq_one p _).2 hx, mem_univ _⟩
  · unfold f h
    fun_prop
  · intro x
    change max (p.gauge (p.expand (f x))) (q.gauge (q.expand (h x))) = _
    rw [p.gauge_expand (f x), q.gauge_expand (h x)]
    exact (mul_max_of_nonneg _ _ (zero_le_one.trans x.prop.1)).symm

-- cylinder boundary-bottom.Y not assumed compact.
/-- The subset of `x : I × X` satisfying `x.1 = 0 ∨ x.2 ∈ U`. -/
def relativeCylinder (U : Set X) := {x : I × X| x.1 = 0 ∨ x.2 ∈ U}
/-- Scale defined by `max (2-(x.1 : ℝ)) (2*p.gauge x.2)`. -/
def scale (x : I × X) := max (2-(x.1 : ℝ)) (2*p.gauge x.2)
/-- Scale factor defined by `2/(scale p x)`. -/
def scaleFactor (x : I × X) := 2/(scale p x)
lemma scale_lower (x : I × X) : 0 < scale p x :=
    lt_of_lt_of_le (by linarith [x.1.prop.2] : (0 : ℝ)<2 - x.1.val) (le_max_left _ _)
lemma scale_upper (x : I × X) : scale p x ≤ 2 :=
    max_le (by linarith [x.1.prop.1]) (by linarith [p.le x.2])
lemma factor_mul_scale (x : I × X) : scaleFactor p x*scale p x = 2 :=
    div_mul_cancel₀ _ (scale_lower p x).ne'
lemma one_le_factor (x : I × X) :
    1 ≤ scaleFactor p x := by
  unfold scaleFactor
  apply (le_div_iff₀ (scale_lower p x)).mpr
  simpa only [one_mul] using scale_upper p x
lemma scaled_gauge_le_one (x : I × X) : scaleFactor p x*p.gauge x.2 ≤ 1 := by
 have L := mul_le_mul_of_nonneg_left (le_max_right (2 - x.1.val) (2*p.gauge x.2))
   (zero_le_one.trans (one_le_factor p x)); change scaleFactor p x*(2*_ )
   ≤ scaleFactor p x*scale p x at L; rw [factor_mul_scale] at L; linarith
/-- Pair the spatial component with its selected expansion scale. -/
def scaledPoint (x : I × X) : expansionDomain p.gauge :=
    ⟨(x.2, scaleFactor p x), one_le_factor .., scaled_gauge_le_one ..⟩
/-- The reparameterized time for the contraction on the expansion domain. -/
def timeChange (x : I × X) : I := by
  refine ⟨2 - scaleFactor p x * (2 - (x.1 : ℝ)), ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_left (le_max_left (2 - x.1.val) (2 * p.gauge x.2))
      (zero_le_one.trans (one_le_factor p x))).trans_eq (factor_mul_scale p x)
    linarith
  · have h := one_le_factor p x
    have ht : 1 ≤ (2 : ℝ) - x.1 := by linarith [x.1.prop.2]
    nlinarith

/-- Retraction of the cylinder onto its bottom and its part over the rim. -/
def retraction : C(I × X, relativeCylinder U) := by
  let g (x : I × X) := (timeChange p x, p.expand (scaledPoint p x))
  have hg (x : I × X) : g x ∈ relativeCylinder U := by
    have hs := factor_mul_scale p x
    unfold scale at hs
    rcases le_total (2 - x.1.val) (2 * p.gauge x.2) with h | h
    · rw [max_eq_right h] at hs
      apply Or.inr
      apply (mem_iff_gauge_eq_one p _).2
      change p.gauge (p.expand (scaledPoint p x)) = 1
      rw [p.gauge_expand]
      change scaleFactor p x * p.gauge x.2 = 1
      linarith
    · rw [max_eq_left h] at hs
      exact Or.inl (Subtype.ext (sub_eq_zero.mpr hs.symm))
  have h : Continuous (scaleFactor p) :=
    continuous_const.div (Continuous.max (by fun_prop) (by fun_prop))
      (fun x => (scale_lower p x).ne')
  exact ⟨fun x => ⟨g x, hg x⟩, Continuous.subtype_mk (f := g)
    ((Continuous.subtype_mk (by fun_prop) ..).prodMk
      (p.expand.continuous.comp (f := scaledPoint p) (by unfold scaledPoint; fun_prop))) _⟩

theorem retreat_rim {x : I × X} (t : x ∈ relativeCylinder U) : p.retraction x = ⟨x, t⟩ := by
  have hs : scale p x = 2 := by
    apply le_antisymm (scale_upper p x)
    obtain h | h := t
    · have hzero : x.1.val = 0 := congrArg (fun z : I => z.val) h
      simp [scale, hzero]
    · apply le_trans _ (le_max_right (2 - x.1.val) (2 * p.gauge x.2))
      rw [(mem_iff_gauge_eq_one p _).1 h]
      norm_num
  have hfactor : scaleFactor p x = 1 := by
    rw [scaleFactor, hs]
    norm_num
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
  · change 2 - scaleFactor p x * (2 - x.1.val) = x.1.val
    rw [hfactor]
    ring
  · change p.expand (scaledPoint p x) = x.2
    rw [show scaledPoint p x = unitScale x.2 (p.le _) from Subtype.ext (Prod.ext rfl hfactor),
      p.expand_unit]

end RadialExpansion
end
end AlgebraicTopology.SimplexHomotopy

end

end ExoticFourSphere
