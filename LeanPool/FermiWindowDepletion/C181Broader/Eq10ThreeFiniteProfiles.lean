/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClosedProfileReadback
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10StretchedHalfMassLimit
import Mathlib.Topology.Algebra.Group.Pointwise

/-! A single simultaneous limit for the literal closures of the three native
finite-mesh directional profiles. Hypotheses are pointwise/convergence facts
of individual finite profiles, not geometric body or mass certificates. -/
public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Pointwise Topology
namespace C181Broader

private theorem profile_add {d : ℕ} {F G : Set (Fin d → ℝ)} (f g h : (Fin d → ℝ) → ℝ)
    (add : ∀ p ∈ interior F, ∀ q ∈ interior G, f p + g q ≤ h (p + q)) :
    eq10ClosedProfile F f + eq10ClosedProfile G g ⊆ eq10ClosedProfile (F + G) h := by
  let raw := fun (B : Set (Fin d → ℝ)) (g' : (Fin d → ℝ) → ℝ) =>
    {z : (Fin d → ℝ) × ℝ | z.1 ∈ interior B ∧ 0 ≤ z.2 ∧ z.2 ≤ g' z.1}
  have plus : MapsTo (fun a : ((Fin d → ℝ) × ℝ) × ((Fin d → ℝ) × ℝ) => a.1 + a.2)
      (raw F f ×ˢ raw G g) (raw (F + G) h) := by
    rintro ⟨⟨p, z⟩, ⟨q, w⟩⟩ ⟨⟨hp, z0, zp⟩, ⟨hq, w0, wq⟩⟩
    exact ⟨subset_interior_add (Set.add_mem_add hp hq), add_nonneg z0 w0,
      (add_le_add zp wq).trans (add p hp q hq)⟩
  have cl := plus.closure (continuous_fst.add continuous_snd)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  apply cl (x := (a, b))
  rw [closure_prod_eq]
  exact ⟨ha, hb⟩

/-- Produces the three limiting roof masses J_i/2 directly from the three
directional profiles and the approach of their actual normalized integrals. -/
theorem eq10_three_profiles_to_actual_roofs {d : ℕ}
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (P : Fin 3 → Set (Fin d → ℝ))
    (pC : ∀ i, Convex ℝ (P i)) (pK : ∀ i, IsCompact (P i))
    (pI : ∀ i, (interior (P i)).Nonempty) (psum : P 2 = P 0 + P 1)
    (g : ℕ → Fin 3 → (Fin d → ℝ) → ℝ) (u : ℕ → Fin 3 → ℝ)
    (bound : ∀ n i x, g n i x ∈ Icc 0 (u n i)) (gi : ∀ n i, Integrable (g n i) volume)
    (conc : ∀ n i, ConcaveOn ℝ (interior (P i)) (g n i))
    (addition : ∀ n, ∀ p ∈ interior (P 0), ∀ q ∈ interior (P 1), g n 0 p + g n 1 q ≤ g n 2 (p + q))
    (J : Fin 3 → ℝ) (pressure : ∀ i, Tendsto (fun n => 2 * (∫ p in P i, g n i p) / (s n) ^ (d + 1))
      atTop
      (𝓝 (J i))) :
    ∃ (K : Fin 3 → Set ((Fin d → ℝ) × ℝ)) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ i, IsCompact (K i) ∧ (K i).Nonempty ∧ Convex ℝ (K i) ∧
        Prod.fst '' K i = P i ∧ (volume (K i)).toReal = J i / 2 ∧
        Tendsto (fun n => hausdorffDist (K i) (eq10Stretch (s (σ n)) ''
          eq10ClosedProfile (P i) (g (σ n) i))) atTop (𝓝 0)) ∧ K 0 + K 1 ⊆ K 2 := by
  let H n i := eq10ClosedProfile (P i) (g n i)
  have control n i := eq10ClosedProfile_readback (P i) (pC i) (pK i) (pI i)
    (g n i) (bound n i) (gi n i) (conc n i)
  have plus n : H n 0 + H n 1 ⊆ H n 2 := by
    change _ ⊆ eq10ClosedProfile (P 2) _
    rw [psum]
    exact profile_add _ _ _ (addition n)
  have hvol (n i) : (volume (H n i)).toReal = ∫ p in P i, g n i p := (control n i).2.2.2.2.1
  apply eq10_raw_mesh_to_half_mass_roofs s hs P pK pI H (fun n i => (control n i).1)
    (fun n i => (control n i).2.1) (fun n i => (control n i).2.2.1)
    (fun n i => (control n i).2.2.2.1) plus J
  intro i
  simpa only [hvol] using pressure i

end C181Broader
