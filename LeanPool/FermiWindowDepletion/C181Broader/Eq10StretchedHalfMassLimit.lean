/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10CommonRoofMass
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10StretchedRoofControl
import Mathlib.Topology.Order.LiminfLimsup

/-! Recover the *same* three stretched roofs and half-masses directly from the
unscaled finite-mesh bodies and pressure integrals. No assumed stretched mass,
uniform cap, prior subsequence or limiting-body certificate. -/
public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Pointwise
namespace C181Broader

private def roofD (d : ℕ) (s : ℝ) : ((Fin d → ℝ) × ℝ) →ₗ[ℝ] ((Fin d → ℝ) × ℝ) :=
  (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).prodMap ((s^(d + 1))⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ]
    ℝ))
private theorem roofD_eq (d : ℕ) (s : ℝ) : ⇑(roofD d s) = eq10Stretch s := by
  funext z
  simp only
    [roofD, eq10Stretch, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.smul_apply,
      smul_eq_mul, div_eq_inv_mul]

/-- The first two native roofs fit into the third at every mesh. At the
limit of the unscaled pressure integrals, the same actual dilation of those
three witnesses produces compact convex roofs with masses J_i/2. -/
theorem eq10_raw_mesh_to_half_mass_roofs {d : ℕ}
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (P : Fin 3 → Set (Fin d → ℝ)) (pK : ∀ i, IsCompact (P i))
    (piN : ∀ i, (interior (P i)).Nonempty)
    (H : ℕ → Fin 3 → Set ((Fin d → ℝ) × ℝ))
    (hK : ∀ n i, IsCompact (H n i)) (hC : ∀ n i, Convex ℝ (H n i))
    (low : ∀ n i, H n i ⊆ P i ×ˢ Ici (0 : ℝ))
    (floor : ∀ n i, ∀ p ∈ P i, (p, (0 : ℝ)) ∈ H n i)
    (addH : ∀ n, H n 0 + H n 1 ⊆ H n 2)
    (J : Fin 3 → ℝ)
    (lim : ∀ i, Tendsto (fun n ↦ 2 * (volume (H n i)).toReal / (s n) ^ (d + 1)) atTop (𝓝 (J i))) :
    ∃ (K : Fin 3 → Set ((Fin d → ℝ) × ℝ)) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ i, IsCompact (K i) ∧ (K i).Nonempty ∧ Convex ℝ (K i) ∧
        Prod.fst '' K i = P i ∧ (volume (K i)).toReal = J i / 2 ∧
        Tendsto (fun n => hausdorffDist (K i) (eq10Stretch (s (σ n)) '' H (σ n) i)) atTop (𝓝 0)) ∧
      K 0 + K 1 ⊆ K 2 := by
  classical
  let Z n i := eq10Stretch (s n) '' H n i
  let T i n := 2 * (volume (H n i)).toReal / (s n) ^ (d + 1)
  obtain ⟨C, hC'⟩ : ∃ C : Fin 3 → ℝ, ∀ i, ∀ n, T i n ≤ C i := by
    have bound (i : Fin 3) : ∃ c, ∀ n, T i n ≤ c := by
      obtain ⟨c, hc⟩ := (lim i).bddAbove_range
      exact ⟨c, fun n => hc (mem_range_self n)⟩
    choose c hc using bound
    exact ⟨c, hc⟩
  let U i := P i ×ˢ Icc (0 : ℝ) ((2 : ℝ)^d * C i / (volume (P i)).toReal)
  have box : IsCompact (⋃ i, U i) := isCompact_iUnion (fun i => (pK i).prod isCompact_Icc)
  have ub (n i) : Z n i ⊆ ⋃ i, U i := by
    intro z hz
    have bound := eq10Stretch_height (hs n) (hK n i) (hC n i) (pK i) (piN i) (low n i) (floor n
      i) hz
    refine mem_iUnion.mpr ⟨i, bound.1, bound.2.1, bound.2.2.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC' i n) (by positivity))
      ENNReal.toReal_nonneg
  have hproj (n i) : Prod.fst '' Z n i = P i := by
    ext p; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact (low n i hz).1
    · intro hp
      exact ⟨eq10Stretch (s n) (p, 0), ⟨(p, 0), floor n i p hp, rfl⟩, rfl⟩
  have zne (n i) : (Z n i).Nonempty := by
    obtain ⟨p, hp⟩ := (piN i).mono interior_subset
    exact ⟨_, ⟨(p, 0), floor n i p hp, rfl⟩⟩
  have zc (n i) : Convex ℝ (Z n i) := by
    change Convex ℝ (eq10Stretch (s n) '' H n i)
    rw [← roofD_eq]; exact (hC n i).linear_image _
  have zk (n i) : IsCompact (Z n i) := by
    apply (hK n i).image
    exact continuous_fst.prodMk (continuous_snd.div_const _)
  have addZ (n) : Z n 0 + Z n 1 ⊆ Z n 2 := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨x + y, addH n (Set.add_mem_add hx hy), ?_⟩
    rw [← roofD_eq, map_add]
  have mass (i) : Tendsto (fun n => (volume (Z n i)).toReal) atTop (𝓝 (J i / 2)) := by
    have eq (n) : (volume (Z n i)).toReal = T i n / 2 := by
      rw [show (volume (Z n i)).toReal = _ from eq10Stretch_exact_mass (hs n) (H n i)]
      dsimp [T];ring
    simp_rw [eq]; exact (lim i).div_const 2
  obtain ⟨K, σ, hσ, h, ha⟩ := eq10_common_roof_half_masses (⋃ i, U i) box P J Z zk zne zc ub hproj
    addZ mass
  exact ⟨K, σ, hσ, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2.2⟩, ha⟩

end C181Broader
