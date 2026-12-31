/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.EastFirstExtensionGeodesic

/-!
# Measurability and covariance of east-first selection

Finite greedy decisions give a measurable selected ray on the extendability event. Translating
the environment and prefix commutes with every decision and hence with the selected ray. This
supports Lemma 6.2(b) and (c) of *Geodesics with a common direction in the planar corner growth
model*.
-/

@[expose] public section

open MeasureTheory Set LPPDifferentiability

namespace LPP.NoThreeGeodesics

-- Finite paths form a countable discrete state space for measurable decisions.
/-- Use the discrete sigma-algebra on the countable path-extension space. -/
local instance (u : Lattice) : MeasurableSpace (ExtensionPath u) := ⊤
local instance (u : Lattice) : MeasurableSingletonClass (ExtensionPath u) := ⟨fun _ => trivial⟩

private theorem measurable_greedyPathStep (u : Lattice) :
    Measurable (fun x : WeightEnvironment × ExtensionPath u => greedyPathStep x.1 x.2) := by
  classical
  apply measurable_from_prod_countable_left
  intro p
  have heast : MeasurableSet {ω : WeightEnvironment | HasEastGeodesicExtension ω p.2} := by
    have h := measurableSet_extendableEnvironments (eastPathExtension p.2)
    convert h using 1
    ext ω
    exact east_test_iff_extendable ω p.2
  change Measurable (fun ω : WeightEnvironment => if HasEastGeodesicExtension ω p.2 then
    (⟨p.1 + (1, 0), eastPathExtension p.2⟩ : ExtensionPath u) else
      ⟨p.1 + (0, 1), northPathExtension p.2⟩)
  exact Measurable.ite heast measurable_const measurable_const

private theorem measurable_greedyPathIter {u : Lattice} (p : ExtensionPath u) (n : ℕ) :
    Measurable (fun ω : WeightEnvironment => (greedyPathStep ω)^[n] p) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (measurable_greedyPathStep u).comp (measurable_id.prodMk ih)

-- A fixed coordinate is either in the prescribed prefix or a finite-stage endpoint.
/-- The east-first selected path is measurable on its extendability domain, Lemma 6.2(b). -/
theorem measurable_eastFirstExtension {u : Lattice} {d : ℕ × ℕ} (σ : Path u d) :
    Measurable (eastFirstExtension σ) := by
  classical
  apply Measurable.of_eval
  intro n
  by_cases hn : n < d.1 + d.2 + 1
  · have h : (fun ω : ExtendableEnvironment σ => eastFirstExtension σ ω n) =
        fun _ => σ.vertex ⟨n, hn⟩ := by
      funext ω
      simp only [eastFirstExtension, hn, ↓reduceDIte]
    rw [h]
    exact measurable_const
  · let endpoint : ExtensionPath u → Lattice := fun p =>
      p.2.vertex (Fin.last (p.1.1 + p.1.2))
    have hendpoint : Measurable endpoint := measurable_of_countable endpoint
    have hiter := measurable_greedyPathIter (⟨d, σ⟩ : ExtensionPath u) (n - (d.1 + d.2))
    have h : (fun ω : ExtendableEnvironment σ => eastFirstExtension σ ω n) =
        fun ω => endpoint ((greedyPathStep ω.val)^[n - (d.1 + d.2)] ⟨d, σ⟩) := by
      funext ω
      exact eastFirstExtension_after_prefix σ ω n hn
    rw [h]
    exact hendpoint.comp (hiter.comp measurable_subtypeVal)

-- Translating a finite path commutes with either one-step extension.
private theorem eastPathExtension_translate {u : Lattice} {d : ℕ × ℕ}
    (p : Path u d) (z : Lattice) :
    eastPathExtension (p.translate z) = (eastPathExtension p).translate z := by
  apply LPPDifferentiability.Path.ext
  have ht : List.ofFn (eastPathExtension (p.translate z)).vertex =
      List.ofFn ((eastPathExtension p).translate z).vertex := by
    rw [eastPathExtension_trace]
    change List.ofFn (fun i => z + p.vertex i) ++
        [z + p.vertex (Fin.last (d.1 + d.2)) + (1, 0)] =
      List.ofFn (fun i => z + (eastPathExtension p).vertex i)
    rw [List.ofFn_comp' p.vertex (fun x => z + x),
      List.ofFn_comp' (eastPathExtension p).vertex (fun x => z + x),
      eastPathExtension_trace]
    simp [add_assoc]
  exact fun i => congrFun (List.ofFn_injective ht) i

private theorem northPathExtension_translate {u : Lattice} {d : ℕ × ℕ}
    (p : Path u d) (z : Lattice) :
    northPathExtension (p.translate z) = (northPathExtension p).translate z := by
  apply LPPDifferentiability.Path.ext
  have ht : List.ofFn (northPathExtension (p.translate z)).vertex =
      List.ofFn ((northPathExtension p).translate z).vertex := by
    rw [northPathExtension_trace]
    change List.ofFn (fun i => z + p.vertex i) ++
        [z + p.vertex (Fin.last (d.1 + d.2)) + (0, 1)] =
      List.ofFn (fun i => z + (northPathExtension p).vertex i)
    rw [List.ofFn_comp' p.vertex (fun x => z + x),
      List.ofFn_comp' (northPathExtension p).vertex (fun x => z + x),
      northPathExtension_trace]
    simp [add_assoc]
  exact fun i => congrFun (List.ofFn_injective ht) i

private def translateExtensionPath {u : Lattice} (z : Lattice)
    (p : ExtensionPath u) : ExtensionPath (z + u) := ⟨p.1, p.2.translate z⟩

-- The east decision is unchanged when both environment and path are translated.
private theorem greedyPathStep_translate {u : Lattice} (z : Lattice)
    (ω : WeightEnvironment) (p : ExtensionPath u) :
    greedyPathStep ω (translateExtensionPath z p) =
      translateExtensionPath z (greedyPathStep (shiftEnvironment z ω) p) := by
  classical
  have he : HasEastGeodesicExtension ω (p.2.translate z) ↔
      HasEastGeodesicExtension (shiftEnvironment z ω) p.2 := by
    rw [east_test_iff_extendable, eastPathExtension_translate,
      extendable_prefix_translate_iff, ← east_test_iff_extendable]
  by_cases h : HasEastGeodesicExtension (shiftEnvironment z ω) p.2
  · have h' := he.mpr h
    have horig : greedyPathStep (shiftEnvironment z ω) p =
        ⟨p.1 + (1, 0), eastPathExtension p.2⟩ := by
      unfold greedyPathStep
      simp only [h, ↓reduceIte]
    have htrans : greedyPathStep ω (translateExtensionPath z p) =
        ⟨p.1 + (1, 0), eastPathExtension (p.2.translate z)⟩ := by
      unfold greedyPathStep
      change (if HasEastGeodesicExtension ω (p.2.translate z) then _ else _) = _
      simp only [h', ↓reduceIte, translateExtensionPath]
    rw [horig, htrans]
    change _ = (⟨p.1 + (1, 0), (eastPathExtension p.2).translate z⟩ : ExtensionPath (z + u))
    rw [eastPathExtension_translate]
  · have h' : ¬ HasEastGeodesicExtension ω (p.2.translate z) := fun h' => h (he.mp h')
    have horig : greedyPathStep (shiftEnvironment z ω) p =
        ⟨p.1 + (0, 1), northPathExtension p.2⟩ := by
      unfold greedyPathStep
      simp only [h, ↓reduceIte]
    have htrans : greedyPathStep ω (translateExtensionPath z p) =
        ⟨p.1 + (0, 1), northPathExtension (p.2.translate z)⟩ := by
      unfold greedyPathStep
      change (if HasEastGeodesicExtension ω (p.2.translate z) then _ else _) = _
      simp only [h', ↓reduceIte, translateExtensionPath]
    rw [horig, htrans]
    change _ = (⟨p.1 + (0, 1), (northPathExtension p.2).translate z⟩ : ExtensionPath (z + u))
    rw [northPathExtension_translate]

private theorem greedyPathIter_translate {u : Lattice} (z : Lattice)
    (ω : WeightEnvironment) (p : ExtensionPath u) (n : ℕ) :
    (greedyPathStep ω)^[n] (translateExtensionPath z p) =
      translateExtensionPath z ((greedyPathStep (shiftEnvironment z ω))^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact greedyPathStep_translate z ω _

-- Corresponding finite-stage endpoints yield equal translated selections.
/-- East-first selections commute with lattice shifts, Lemma 6.2(c). -/
theorem eastFirstExtension_translate {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) (z : Lattice) (ω : WeightEnvironment)
    (hTranslated : IsExtendablePrefix ω (σ.translate z))
    (hOriginal : IsExtendablePrefix (shiftEnvironment z ω) σ) (n : ℕ) :
    eastFirstExtension (σ.translate z) ⟨ω, hTranslated⟩ n =
      z + eastFirstExtension σ ⟨shiftEnvironment z ω, hOriginal⟩ n := by
  by_cases hn : n < d.1 + d.2 + 1
  · simp only [eastFirstExtension, hn, ↓reduceDIte, Path.translate_vertex]
  · rw [eastFirstExtension_after_prefix _ _ n hn,
      eastFirstExtension_after_prefix _ _ n hn]
    have hiter := greedyPathIter_translate z ω (⟨d, σ⟩ : ExtensionPath u)
      (n - (d.1 + d.2))
    change (greedyPathStep ω)^[n - (d.1 + d.2)] ⟨d, σ.translate z⟩ = _ at hiter
    rw [hiter]
    rfl

/-- *Geodesics with a common direction*, Lemma 6.2.

The east-first selection extends its finite prefix to a semi-infinite geodesic. Its domain
and the selected ray are measurable, and selection commutes with lattice shifts. -/
theorem Proof.eastFirstExtension_spec {u : Lattice} {d : ℕ × ℕ} (σ : Path u d) :
    MeasurableSet (extendableEnvironments σ) ∧
    Measurable (eastFirstExtension σ) ∧
    (∀ ω : ExtendableEnvironment σ,
      eastFirstExtension σ ω ∈ 𝒢[ω.val,u] ∧ IsPrefix σ (eastFirstExtension σ ω)) ∧
    ∀ z : Lattice,
      (∀ ω : WeightEnvironment,
        IsExtendablePrefix ω (σ.translate z) ↔ IsExtendablePrefix (shiftEnvironment z ω) σ) ∧
      (∀ (ω : WeightEnvironment) (hTranslated : IsExtendablePrefix ω (σ.translate z))
        (hOriginal : IsExtendablePrefix (shiftEnvironment z ω) σ) (n : ℕ),
        eastFirstExtension (σ.translate z) ⟨ω, hTranslated⟩ n =
          z + eastFirstExtension σ ⟨shiftEnvironment z ω, hOriginal⟩ n) := by
  refine ⟨measurableSet_extendableEnvironments σ, measurable_eastFirstExtension σ,
    eastFirstExtension_geodesic σ, ?_⟩
  intro z
  exact ⟨extendable_prefix_translate_iff σ z, eastFirstExtension_translate σ z⟩

end LPP.NoThreeGeodesics
