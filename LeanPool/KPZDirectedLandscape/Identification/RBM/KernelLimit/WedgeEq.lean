/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.KernelConvergenceOn
import all LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.KernelConvergenceOn
import all LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.ConvergenceTarget

/-!
# The list of sites of a wedge and the defining equations of NQR's approximate wedges
-/

public section

open Set

namespace KPZIdentification.RBM.KernelLimit

open KPZDirectedLandscape KPZIdentification.RBM.TasepLimit KPZIdentification.RBM.LimitKernel

/-- The pair (reflected time `−s`, height) of a site. -/
@[expose] noncomputable def klSite (h : FiniteWedge) (s : ℝ) : ℝ × ℝ := (-s, nqrWedgeHeight h s)

/-- The sites from right to left. -/
@[expose] noncomputable def klSiteList (h : FiniteWedge) : List ℝ := h.sites.sort (· ≥ ·)

theorem klWedgeHeight_coe (h : FiniteWedge) (s : h.sites) :
    nqrWedgeHeight h s = h.height s := by
  unfold nqrWedgeHeight
  exact dite_eq_left s.property

theorem mem_klSiteList {h : FiniteWedge} {s : ℝ} : s ∈ klSiteList h ↔ s ∈ h.sites := by
  unfold klSiteList
  exact Finset.mem_sort _

theorem pairwise_klSiteList (h : FiniteWedge) : (klSiteList h).Pairwise (· > ·) :=
  (Finset.sortedGT_sort h.sites).pairwise

theorem exists_klSiteList_eq (h : FiniteWedge) :
    ∃ S : List ℝ, klSiteList h = nqrRightmostSite h :: S := by
  rcases hS : klSiteList h with _ | ⟨s, S⟩
  · obtain ⟨s, hs⟩ := h.nonempty
    have := mem_klSiteList.mpr hs
    rw [hS] at this
    exact absurd this List.not_mem_nil
  · refine ⟨S, ?_⟩
    have hp := pairwise_klSiteList h
    rw [hS] at hp
    have hs : s ∈ h.sites := mem_klSiteList.mp (hS ▸ List.mem_cons_self)
    have hmax : s = nqrRightmostSite h := by
      refine le_antisymm (Finset.le_max' _ _ hs) (Finset.max'_le _ _ _ fun y hy => ?_)
      have hy' := mem_klSiteList.mpr hy
      rw [hS] at hy'
      rcases List.mem_cons.mp hy' with rfl | hy'
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hp).1 y hy').le
    rw [hmax]

theorem klWedgeRow_eq (ε : TASEP.Positive) (s : ℝ) :
    nqrWedgeRow ε s = (⌈-2 * ε.val⁻¹ * s⌉).toNat := by rfl

theorem klWedgeActiveSite_eq (h : FiniteWedge) (ε : TASEP.Positive) (i : ℕ) :
    nqrWedgeActiveSite h ε i = sInf {s : ℝ | s ∈ h.sites ∧ nqrWedgeRow ε s ≤ i} := by rfl

theorem klWedgeData_eq (h : FiniteWedge) (ε : TASEP.Positive) (r : ℕ) :
    nqrWedgeData h ε r =
      2 * ε.val⁻¹ * nqrWedgeActiveSite h ε (r - 1 + nqrWedgeRow ε (nqrRightmostSite h)) -
        ε.val ^ (-(1 / 2) : ℝ) * nqrWedgeHeight h
          (nqrWedgeActiveSite h ε (r - 1 + nqrWedgeRow ε (nqrRightmostSite h))) := by rfl

theorem klWedgeRows_eq {m : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) (i : Fin m) :
    nqrWedgeRows h t x ε i = (⌈ε.val ^ (-(3 / 2) : ℝ) * t.val - 2 * ε.val⁻¹ * x i⌉).toNat + 1 -
      nqrWedgeRow ε (nqrRightmostSite h) := by rfl

theorem klScaledKernel_eq {m : ℕ} (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x : Fin m → ℝ)
    (ε : TASEP.Positive) (p q : Fin m × ℝ) :
    nqrRbmScaledKernel h t x ε p q =
      ε.val ^ (-(1 / 2) : ℝ) *
        (Real.exp ((-2 * ε.val ^ (-(3 / 2) : ℝ) * t.val + 2 * ε.val⁻¹ * x q.1 +
            ε.val ^ (-(1 / 2) : ℝ) * q.2) -
          (-2 * ε.val ^ (-(3 / 2) : ℝ) * t.val + 2 * ε.val⁻¹ * x p.1 +
            ε.val ^ (-(1 / 2) : ℝ) * p.2)) *
        rbmHitKernelAt (nqrWedgeData h ε) (ε.val ^ (-(3 / 2) : ℝ) * t.val)
          (nqrWedgeRows h t x ε p.1, -2 * ε.val ^ (-(3 / 2) : ℝ) * t.val + 2 * ε.val⁻¹ * x p.1 +
            ε.val ^ (-(1 / 2) : ℝ) * p.2)
          (nqrWedgeRows h t x ε q.1, -2 * ε.val ^ (-(3 / 2) : ℝ) * t.val + 2 * ε.val⁻¹ * x q.1 +
            ε.val ^ (-(1 / 2) : ℝ) * q.2)) := by rfl

end KPZIdentification.RBM.KernelLimit

end
