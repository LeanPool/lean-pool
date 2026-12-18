/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.FaceFlow
public import LeanPool.WhiteheadAsphericity.IdentitySystem.AnalysisImports

/-! The scalar end of the phase proof. Only the phase of a single group
element needs a continuity hypothesis. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open Filter Set
open scoped Topology

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V) [Fintype D]

open scoped Classical in
/-- Every ordinary face contributes `1 - ε`. The remaining phase is
bounded by the positive turn of the root, which tends to zero from the
right (or is identically zero for a diagram with a single face). -/
theorem trivial_of_phase_bound (root : C.Faces) (c : C.Faces → G)
    (hc : ∀ z, z ≠ root → c z = 1) (p : ℝ → G → ℝ)
    (hlim : ∀ g, Tendsto (fun t => p t g) (𝓝[≥] 0) (𝓝 (p 0 g)))
    (hpos : ∀ g, 0 ≤ p 0 g) (hfaith : ∀ g, p 0 g = 0 → g = 1)
    (hone : ∀ ε : ℝ, 0 < ε → ε < 1 → p (-ε) 1 = 1 - ε)
    (hb : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∑ z, p (C.faceTurns root ε z) (c z)) ≤ (Fintype.card C.Faces : ℝ) - 1) :
    c root = 1 := by
  let k := (Fintype.card C.Faces : ℝ) - 1
  have hk : 0 ≤ k := by
    let : Nonempty C.Faces := ⟨root⟩
    exact sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := C.Faces))
  have ht : Tendsto (fun ε => k * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul k
  have ht' : Tendsto (fun ε => k * ε) (𝓝[>] (0 : ℝ)) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_nonneg hk (le_of_lt hε)
  refine hfaith _ (le_antisymm
    (le_of_tendsto_of_tendsto ((hlim _).comp ht') ht ?_) (hpos _))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with ε hε
  change p (k * ε) (c root) ≤ k * ε
  have h := hb ε hε.1 hε.2
  have he (z : C.Faces) : p (C.faceTurns root ε z) (c z) =
      (1 - ε) + if z = root then p (k * ε) (c root) - (1 - ε) else 0 := by
    by_cases hz : z = root
    · subst z
      simp [faceTurns_root, k]
    · simp [C.faceTurns_other root ε hz, hc z hz, hone ε hε.1 hε.2, hz]
  rw [Finset.sum_congr rfl (fun z _ => he z)] at h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  dsimp only [k] at h ⊢
  linarith

end IdentitySystem.Diagrams.ClosedDiagram
