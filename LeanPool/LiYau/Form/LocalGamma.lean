/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GammaLocality
public import LeanPool.LiYau.Form.Glue

/-! # A Borel energy density on the maximal open set of local membership -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {f g : X → ℝ} {O : Set X}

/-- A local representative up to a constant. -/
def patches (D : FormData μ F) (f : X → ℝ) : Set (Set X × F) :=
  {p | IsOpen p.1 ∧ ∃ c : ℝ, ∀ᵐ x ∂μ, x ∈ p.1 → D.j p.2 x = f x + c}

/-- The union of regions on which a function has a local form representative. -/
def region (D : FormData μ F) (f : X → ℝ) : Set X :=
  ⋃ i : patches D f, i.val.1

/-- The conditions for a density agreeing with each local form representative. -/
def IsLocalGamma (S : Set (Set X × F)) (γ : X → ℝ) : Prop :=
  Measurable γ ∧ (∀ x, 0 ≤ γ x) ∧ (∀ x, x ∉ ⋃ i : S, i.val.1 → γ x = 0) ∧
  ∀ i : S, γ =ᵐ[μ.restrict i.val.1] h.formGamma d i.val.2

theorem exists_localGamma (f : X → ℝ) : ∃ γ, h.IsLocalGamma d (patches D f) γ := by
  classical
  let V := fun i : patches D f => i.val.1
  have o (i) : IsOpen (V i) := i.property.1
  obtain ⟨s,hs,eq⟩ := TopologicalSpace.isOpen_iUnion_countable V o
  have sub (i) : V i ⊆ region D f := subset_iUnion V i
  have op : IsOpen (region D f) := isOpen_iUnion o
  have covers (x : region D f) : ∃ i : s, x.val ∈ V i.val := by
    have j : x.val ∈ ⋃ i ∈ s, V i := by rw [eq]; exact x.property
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp j
    exact ⟨⟨i,hi⟩,hx⟩
  choose I hI using covers
  let w := fun x => if hx : x ∈ region D f then
    h.formGamma d (I ⟨x,hx⟩).val.val.2 x else 0
  have overlap (i j : patches D f) :
      ∀ᵐ x ∂μ, x ∈ V i ∩ V j → h.formGamma d i.val.2 x = h.formGamma d j.val.2 x := by
    obtain ⟨a,ha⟩ := i.property.2
    obtain ⟨b,hb⟩ := j.property.2
    rw [← ae_restrict_iff' ((o i).inter (o j)).measurableSet]
    apply h.formGamma_local d ((o i).inter (o j)) (c := a-b)
    filter_upwards [ha,hb] with x hi hj hx
    rw [hi hx.1,hj hx.2]
    ring
  have agree (i : patches D f) : w =ᵐ[μ.restrict (V i)] h.formGamma d i.val.2 := by
    have r : ∀ᵐ x ∂μ, ∀ j ∈ s, x ∈ V j ∩ V i →
        h.formGamma d j.val.2 x = h.formGamma d i.val.2 x :=
      (ae_ball_iff hs).mpr fun j _ => overlap j i
    filter_upwards [ae_restrict_mem (o i).measurableSet,ae_restrict_of_ae r] with x hx he
    have hx' := sub i hx
    unfold w
    rw [dite_eq_left hx']
    exact he _ (I ⟨x,hx'⟩).property ⟨hI ⟨x,hx'⟩,hx⟩
  have m : AEMeasurable w (μ.restrict (region D f)) := by
    have r : region D f = ⋃ i : s, V i.val := by rw [iUnion_subtype,eq]; rfl
    have := hs.to_subtype
    rw [r,aemeasurable_iUnion_iff]
    intro i
    exact (h.formGamma_integrable d _).aemeasurable.restrict.congr (agree i.val).symm
  let γ := (region D f).indicator (fun x => max (m.mk w x) 0)
  refine ⟨γ,(m.measurable_mk.max measurable_const).indicator op.measurableSet,
    fun x => indicator_nonneg (fun _ _ => le_max_right _ _) x,
    fun _ hx => indicator_of_notMem hx _,?_⟩
  intro i
  filter_upwards [ae_restrict_mem (o i).measurableSet,agree i,
    ae_restrict_of_ae_restrict_of_subset (sub i) m.ae_eq_mk] with x hx he hj
  unfold γ
  rw [indicator_of_mem (sub i hx),← hj,he,max_eq_left (h.formGamma_nonneg d _ _)]

/-- The patched measurable energy density of a local form function. -/
def localGamma (f : X → ℝ) : X → ℝ := (h.exists_localGamma d f).choose

theorem localGamma_measurable (f : X → ℝ) : Measurable (h.localGamma d f) :=
  (h.exists_localGamma d f).choose_spec.1

theorem localGamma_nonneg (f : X → ℝ) (x : X) : 0 ≤ h.localGamma d f x :=
  (h.exists_localGamma d f).choose_spec.2.1 x

theorem localGamma_patch {u : F} {c : ℝ} (o : IsOpen O)
    (e : ∀ᵐ x ∂μ, x ∈ O → D.j u x = f x + c) :
    h.localGamma d f =ᵐ[μ.restrict O] h.formGamma d u :=
  (h.exists_localGamma d f).choose_spec.2.2.2 ⟨(O,u),o,c,e⟩

theorem localGamma_rep {u : F} (o : IsOpen O) (e : ∀ᵐ x ∂μ, x ∈ O → D.j u x = f x) :
    h.localGamma d f =ᵐ[μ.restrict O] h.formGamma d u :=
  h.localGamma_patch d o (c := 0) (by simpa)

end
end LiYau.FormData.IsDirichlet
