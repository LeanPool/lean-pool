/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.NullHomotopy
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Tube

/-!
The seam detects nullity of a cap gauge.
-/

namespace ExoticFourSphere

public section

namespace Yamabe.TorusCap

section

variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {f g : X → G}

theorem HomotopicToOne.conj (hf : HomotopicToOne f) (hg : Continuous g) :
    HomotopicToOne (fun x => (g x)⁻¹ * f x * g x) :=
  hf.map (g := fun x h => (g x)⁻¹ * h * g x)
    (((hg.comp continuous_fst).inv.mul continuous_snd).mul (hg.comp continuous_fst))
    (fun x => by rw [mul_one, inv_mul_cancel])

theorem HomotopicToOne.conj_iff (hg : Continuous g) :
    HomotopicToOne (fun x => (g x)⁻¹ * f x * g x) ↔ HomotopicToOne f := by
  refine ⟨fun h => (h.conj hg.inv).congr ?_, fun h => h.conj hg⟩
  intro x
  simp only [Pi.inv_apply, inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

end

namespace Marking.ReferenceSolution

open Manifolds DiskBundle
open scoped unitInterval

variable {G : Type*} [TopologicalSpace G] [One G]

/-- Nullity on the cap in a global cap frame can already be detected
on the seam. Contract the disk factor to its point 1. -/
theorem cNull_mid_iff (p : Slope) (f : DiskBundle → G) (cf : Continuous f) :
    HomotopicToOne (f ∘ (DiskBundle.tube p).centralSlice) ↔ HomotopicToOne f := by
  constructor
  · intro h
    let seam (d : DiskBundle) : Tor3 := ![d.2.1, 0, d.2.2]
    have cs : Continuous seam := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_snd.fst
      · exact continuous_const
      · exact continuous_snd.snd
    let disk (t : I) (w : Disk) := (1 - (t : ℝ)) • w.val + (t : ℝ) • (1 : ℂ)
    have hdisk (t : I) (w : Disk) : ‖disk t w‖ ≤ 1 := by
      apply le_trans (norm_add_le _ _)
      have h := mul_le_mul_of_nonneg_left w.property (sub_nonneg.mpr t.property.2)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
        Real.norm_of_nonneg t.property.1, norm_one]
      linarith
    let H (z : I × DiskBundle) : DiskBundle := (⟨disk z.1 z.2.1, hdisk _ _⟩, z.2.2)
    have cH : Continuous H := by
      unfold H disk
      fun_prop
    refine (h.comp cs).of_homotopy (f ∘ H) (cf.comp cH) ?_ ?_
    · intro d
      refine congrArg f (Prod.ext (Subtype.ext ?_) rfl)
      simp [H, disk]
    · intro d
      refine congrArg f ?_
      change H (1,d) = (DiskBundle.tube p) (0, seam d)
      apply DiskBundle.val_injective
      rw [DiskBundle.val_tube (DiskBundle.mem_tube_domain.mpr ⟨le_rfl,
        (DiskBundle.tube p).width_pos⟩)]
      simp [H, disk, DiskBundle.val, DiskBundle.diskCoordinate, markedPolar, reverseRadius,
        polar, seam]
  · intro h
    apply h.comp
    change Continuous (fun y => ann p (reverseRadius (0,y)))
    unfold ann reverseRadius markedPolar polar
    fun_prop

end Marking.ReferenceSolution
end Yamabe.TorusCap

end

end ExoticFourSphere
