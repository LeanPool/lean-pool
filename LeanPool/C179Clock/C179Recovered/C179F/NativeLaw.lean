/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.FullHeight
public import LeanPool.C179Clock.C179Recovered.C179F.AreaHost
public import LeanPool.C179Clock.C179Recovered.C179.ShortClock

/-! # Native Law

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open C179 A62U5.Deck A62U5.Verify UpperHalfPlane MeasureTheory MeasureTheory.Measure Set Matrix
open scoped MatrixGroups UpperHalfPlane
noncomputable section
local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩
/-- The local Borel measurable structure used for the native upper-half-plane chart. -/
local instance nativeUpperHalfPlaneMeasure : MeasurableSpace ℍ := borel _
local instance : BorelSpace ℍ := ⟨rfl⟩
/-- Replace a nonpositive chart height by the positive height one. -/
def padded (s : ℝ) := if 0<s then s else 1
theorem pad_pos (s : ℝ) : 0<padded s := by by_cases h : 0<s <;> simp [padded,h]
/-- Recover a source port from two real coordinates, padding its height to stay positive. -/
def source (v : Fin 2 → ℝ) : ℍ := port (v 0) (padded (v 1)) (pad_pos _)
theorem source_meas : Measurable source := by
  apply isOpenEmbedding_coe.measurableEmbedding.measurable_comp_iff.mp
  have hp : Measurable padded := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_id measurable_const
  change Measurable (fun z : Fin 2 → ℝ => (⟨z 0,padded (z 1)⟩ : ℂ))
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).add
    ((Complex.continuous_ofReal.measurable.comp (hp.comp (measurable_pi_apply _))).mul
      measurable_const)

/-- Product coordinates for a two-coordinate source and a receiver abscissa. -/
abbrev P3 := (Fin 2 → ℝ) × ℝ
/-- Product coordinates with a separate receiver height. -/
abbrev P4 := P3 × ℝ
/-- Move the first of three coordinates after the remaining pair. -/
def arrange3 : (Fin 3 → ℝ) → P3 := Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
/-- Reorder four port coordinates into source coordinates, receiver abscissa, and receiver height.
-/
def arrange : (Fin 4 → ℝ) → P4 :=
  Prod.map arrange3 id ∘ Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 1
theorem arrange_law : MeasurePreserving arrange volume volume := by
  have h3 : MeasurePreserving arrange3 volume volume :=
    measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  exact (h3.prod (MeasurePreserving.id (volume : Measure ℝ))).comp
    (measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 1))
theorem arrange_exact (u v : ℍ) :
    source (arrange (portTuple u v)).1.1=v ∧ (arrange (portTuple u v)).1.2=u.re ∧
      (arrange (portTuple u v)).2=u.im := by
  refine ⟨?_,rfl,rfl⟩
  refine UpperHalfPlane.ext_re_im rfl ?_
  change padded v.im=v.im
  simp [padded,v.im_pos]

/-- Sign and root certificates for every strictly ordered adaptive choice of host centers. -/
def HostRadicals (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) : Prop :=
  ∀ k : Cell → Γ, StrictMono (fun i => dist u (k i • v)) →
      Nonempty (SignChart (fun i => dist u (k i • v)) 1) ∧
      ∀ q, 0<q → RootInput (fun i => dist u (k i • v)) q
/-- Conull for all adaptive ordered tuples and every denominator on the SAME
native 4-coordinate chart as the frozen zero-bias fold theorem. -/
theorem ae_native_radicals (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] :
    ∀ᵐ x : Fin 4 → ℝ, ∀ u v, x=portTuple u v → HostRadicals Γ u v := by
  have : Countable Γ := countable_of_proper UpperHalfPlane.I
  have allK : ∀ᵐ x : Fin 4 → ℝ, ∀ k : Cell → Γ,
      let p := arrange x
      let w (i : Cell) := k i • source p.1.1
      transverse w p.1.2 ∧ Transcendental (constants w p.1.2) (p.2:ℂ) := by
    apply ae_all_iff.mpr; intro k
    let w (z : Fin 2 → ℝ) (i : Cell) := k i • source z
    have H (i : Cell) : Measurable (fun z => w z i) :=
      ((Isometry.of_dist_eq (subgroup_dist Γ (k i))).continuous.measurable.comp source_meas)
    exact arrange_law.quasiMeasurePreserving.ae (joint_sites volume w
      (fun i => UpperHalfPlane.continuous_re.measurable.comp (H i))
      (fun i => UpperHalfPlane.continuous_im.measurable.comp (H i)))
  filter_upwards [allK] with _ all
  rintro u v rfl k hm
  have hx := all k
  obtain ⟨s,x,t⟩ := arrange_exact u v
  dsimp only at hx
  rw [s,x,t] at hx
  exact physical_all u (fun i => k i • v) (fun i j eq => hm.injective (congrArg (dist u) eq)) hx.1
    hx.2
end
end C179F
