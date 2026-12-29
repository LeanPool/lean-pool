/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimGridData

/-!
# The disk as a quotient of radial sectors

The norm recovers the radial parameter. At a positive radius the only
identifications are the rim identifications. At radius zero all sectors
map to the same point.
-/

@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.RimGrid

variable {n : ℕ} (g : RimGrid n)

theorem radius (i : Fin n) (r s : I) :
    ‖(r : ℝ) • (g.arc i s).val‖ = (r : ℝ) := by
  rw [norm_smul_of_nonneg r.property.1,mem_sphere_zero_iff_norm.mp (g.arc i s).property,mul_one]

/-- Scale a point of a chosen rim arc by the radial coordinate. -/
def point (i : Fin n) (r s : I) : Disk 2 :=
  ⟨(r : ℝ) • (g.arc i s).val,mem_closedBall_zero_iff.mpr ((g.radius i r s).le.trans r.property.2)⟩

theorem norm (i : Fin n) (r s : I) : ‖(g.point i r s).val‖ = (r : ℝ) :=
  g.radius i r s

theorem point_one (i : Fin n) (s : I) : (g.point i 1 s).val = (g.arc i s).val :=
  one_smul ℝ _

theorem seam (i : Fin n) (r : I) : g.point i r 1 = g.point (g.next i) r 0 := by
  apply Subtype.ext
  exact congrArg (fun z : Period.S => (r : ℝ) • z.val) (g.joins i)

theorem apex (i k : Fin n) (s t : I) : g.point i 0 s = g.point k 0 t := by
  apply Subtype.ext
  simp [point]

theorem hits (z : Disk 2) : ∃ i r s, g.point i r s = z := by
  by_cases h : ‖z.val‖ = 0
  · obtain ⟨i,s,_⟩ := g.onto ⟨1,by simp [Period.S]⟩
    exact ⟨i,0,s,Subtype.ext ((zero_smul ℝ _).trans (norm_eq_zero.mp h).symm)⟩
  let r : I := ⟨‖z.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp z.property⟩
  let y : Period.S := ⟨‖z.val‖⁻¹ • z.val,by
    rw [mem_sphere_zero_iff_norm,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ h]⟩
  obtain ⟨i,s,hi⟩ := g.onto y
  refine ⟨i,r,s,Subtype.ext ?_⟩
  change (r : ℝ) • (g.arc i s).val = z.val
  rw [hi]
  exact smul_inv_smul₀ h _

theorem point_eq {i k : Fin n} {r s u t : I} (e : g.point i r s = g.point k u t) :
    r = u ∧ (r = 0 ∨ g.arc i s = g.arc k t) := by
  have he : r = u := Subtype.ext (by rw [← g.norm i r s,e,g.norm])
  subst u
  refine ⟨rfl,or_iff_not_imp_left.mpr fun h => ?_⟩
  have h' : (r : ℝ) ≠ 0 := fun h₀ => h (Subtype.ext h₀)
  exact Subtype.ext (smul_right_injective _ h' (congrArg Subtype.val e))

theorem continuous_point (i : Fin n) : Continuous fun z : I × I => g.point i z.1 z.2 :=
  ((continuous_subtypeVal.comp continuous_fst).smul
    (continuous_subtypeVal.comp ((g.arc i).continuous.comp continuous_snd))).subtype_mk _

/-- Parametrize the disk by the square sectors indexed by its rim arcs. -/
def sectors : C((Σ _ : Fin n, I × I),Disk 2) :=
  ⟨fun z => g.point z.1 z.2.1 z.2.2,continuous_sigma_iff.mpr g.continuous_point⟩

theorem quotient_sectors : IsQuotientMap ⇑g.sectors := by
  apply IsQuotientMap.of_surjective_continuous _ g.sectors.continuous
  intro z
  obtain ⟨i,r,s,h⟩ := g.hits z
  exact ⟨⟨i,r,s⟩,h⟩

theorem fill {Y : Type*} [TopologicalSpace Y] (d : Fin n → I → I → Y)
    (con : ∀ i, Continuous fun z : I × I => d i z.1 z.2)
    (zero : ∀ i k s t, d i 0 s = d k 0 t)
    (joins : ∀ i r, d i r 1 = d (g.next i) r 0) :
    ∃ f : C(Disk 2,Y), ∀ i r s, f (g.point i r s) = d i r s := by
  let F : C((Σ _ : Fin n, I × I),Y) :=
    ⟨fun z => d z.1 z.2.1 z.2.2,continuous_sigma_iff.mpr con⟩
  have fact : Function.FactorsThrough F g.sectors := by
    rintro ⟨i,r,s⟩ ⟨k,u,t⟩ he
    change g.point i r s = g.point k u t at he
    obtain ⟨rfl,eq⟩ := g.point_eq he
    rcases eq with rfl|e
    · exact zero i k s t
    rcases g.unique i k s t e with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rfl
    · exact joins i r
    · exact (joins k r).symm
  exact ⟨g.quotient_sectors.lift F fact,fun i r s =>
    DFunLike.congr_fun (g.quotient_sectors.lift_comp F fact) ⟨i,r,s⟩⟩

end WhiteheadDirect.RimGrid
