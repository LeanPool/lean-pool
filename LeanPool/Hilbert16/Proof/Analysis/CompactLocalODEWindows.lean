/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothNonautonomousFlow
public import Mathlib.Analysis.ODE.Basic

/-! # Uniform local existence windows on a compact time-state set
Source: the finite-existence step in the corrected forward passage,
manuscript §2.4, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2 item 4. -/

@[expose] public section

open Set
open scoped ContDiff
namespace Hilbert16

/-- A compact set of initial time-state data admits a common positive forward existence window.
Source: manuscript §2.4, lines 265–267, compact continuation expansion.
Proof: at each point of K apply smoothNonautonomousFlow to the singleton reference interval,
with a dummy real parameter. Its open initial-data neighborhood and open time interval allow
shrinking the initial time to within half the time radius of the center. Every initial datum
in that smaller neighborhood then has a solution on a closed forward interval of half that
radius. These open neighborhoods cover K. Take a finite subcover and a positive common lower
bound for its finitely many half-radii. Restrict each chosen local solution to this common
window. The empty-cover case admits any positive window. This is only local existence;
solutions are required to stay in the open field domain, not in K.
-/
theorem compactLocalODEWindows
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)) (F : ℝ → E → E) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ F z.1 z.2) Ω)
    (K : Set (ℝ × E)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K, ∃ x : ℝ → E,
      x q.1 = q.2 ∧ IsIntegralCurveOn x F (Icc q.1 (q.1 + δ)) ∧
        ∀ t ∈ Icc q.1 (q.1 + δ), (t, x t) ∈ Ω := by
  classical
  let Ω' : Set (ℝ × ℝ × E) := {z | z.2 ∈ Ω}
  have hΩ' : IsOpen Ω' := hΩ.preimage continuous_snd
  have hF' : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × E ↦ F z.2.1 z.2.2) Ω' :=
    hF.comp contDiffOn_snd (fun z hz ↦ hz)
  have hlocal (q : K) : ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set (ℝ × E),
      IsOpen U ∧ (q : ℝ × E) ∈ U ∧ ∀ z ∈ U, ∃ x : ℝ → E,
        x z.1 = z.2 ∧ IsIntegralCurveOn x F (Icc z.1 (z.1 + δ)) ∧
          ∀ t ∈ Icc z.1 (z.1 + δ), (t, x t) ∈ Ω := by
    obtain ⟨ε, W, Φ, hε, hW, hbase, _, _, hi, hm, hd, _, _⟩ :=
      smoothNonautonomousFlow Ω' (fun _ ↦ F) hΩ' hF'
        q.val.1 q.val.1 q.val.1 0 (fun _ ↦ q.val.2) le_rfl ⟨le_rfl, le_rfl⟩
        continuousOn_const (by simp) (fun t ht ↦ by
          have : t = q.val.1 := le_antisymm ht.2 ht.1
          subst t
          exact hKΩ q.property)
    let U : Set (ℝ × E) := {z | (0, z) ∈ W ∧ q.val.1 - ε / 2 < z.1 ∧
      z.1 < q.val.1 + ε / 2}
    have hU : IsOpen U :=
      (hW.preimage (continuous_const.prodMk continuous_id)).inter
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const))
    refine ⟨ε / 2, half_pos hε, U, hU, ⟨hbase, by linarith, by linarith⟩, ?_⟩
    intro z hz
    have htime (t : ℝ) (ht : t ∈ Icc z.1 (z.1 + ε / 2)) :
        t ∈ Ioo (q.val.1 - ε) (q.val.1 + ε) := by
      constructor <;> linarith [hz.2.1, hz.2.2, ht.1, ht.2]
    exact ⟨Φ (0, z), hi _ hz.1,
      fun t ht ↦ (hd _ hz.1 t (htime t ht)).hasDerivWithinAt,
      fun t ht ↦ hm _ hz.1 t (htime t ht)⟩
  choose d hd U hU hmem hsol using hlocal
  obtain ⟨C, hC⟩ := hK.elim_finite_subcover U hU (fun q hq ↦ mem_iUnion.mpr
    ⟨⟨q, hq⟩, hmem ⟨q, hq⟩⟩)
  have hmin (C : Finset K) : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ C, δ ≤ d q := by
    induction C using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert q C hq ih =>
      obtain ⟨δ, hδ, hb⟩ := ih
      refine ⟨min (d q) δ, lt_min (hd q) hδ, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hb r hr)
  obtain ⟨δ, hδ, hδd⟩ := hmin C
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  obtain ⟨r, hr, hqr⟩ := mem_iUnion₂.mp (hC hq)
  obtain ⟨x, hx, hxd, hxΩ⟩ := hsol r q hqr
  have hsub : Icc q.1 (q.1 + δ) ⊆ Icc q.1 (q.1 + d r) :=
    fun t ht ↦ ⟨ht.1, ht.2.trans (add_le_add le_rfl (hδd r hr))⟩
  exact ⟨x, hx, fun t ht ↦ (hxd t (hsub ht)).mono hsub, fun t ht ↦ hxΩ t (hsub ht)⟩

end Hilbert16
