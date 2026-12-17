/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalClusterCovariance

/-! # Thermal Simple Bridge -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

variable {Γ : Type*} [DecidableEq Γ]

/-- A simple conflict path with its actual ordered occupied species. -/
inductive SpeciesPath (C : Γ → Γ → Prop) (U : Finset Γ) (a : Γ) : Γ → List Γ → Prop
  | single (ha : a ∈ U) : SpeciesPath C U a a [a]
  |
  extend {b c : Γ} {xs : List Γ} (p : SpeciesPath C U a b xs) (hc : c ∈ U) (hab : C b c)
    (hfresh : c ∉ xs) : SpeciesPath C U a c (xs ++ [c])

omit [DecidableEq Γ] in
theorem SpeciesPath.nodup {C : Γ → Γ → Prop} {U : Finset Γ} {a b : Γ} {xs : List Γ}
    (p : SpeciesPath C U a b xs) : xs.Nodup := by
  induction p with
  | single ha => simp
  | extend p hc hab hfresh ih =>
    refine List.nodup_append.mpr ⟨ih, by simp, ?_⟩
    intro z hz w hw he
    exact hfresh ((he.trans (List.mem_singleton.mp hw)) ▸ hz)

omit [DecidableEq Γ] in
theorem SpeciesPath.members {C : Γ → Γ → Prop} {U : Finset Γ} {a b : Γ} {xs : List Γ}
    (p : SpeciesPath C U a b xs) : ∀ z ∈ xs, z ∈ U := by
  induction p with
  | single ha => simpa
  | extend p hc hab hfresh ih =>
    intro z hz
    rcases List.mem_append.mp hz with ht | ht
    · exact ih _ ht
    · simp only [List.mem_singleton] at ht
      rwa [ht]

omit [DecidableEq Γ] in
theorem SpeciesPath.prefix {C : Γ → Γ → Prop} {U : Finset Γ} {a b : Γ} {xs : List Γ}
    (p : SpeciesPath C U a b xs) {c : Γ} (hc : c ∈ xs) : ∃ ys, SpeciesPath C U a c ys := by
  induction p with
  | single ha =>
    have h : c = a := List.mem_singleton.mp hc
    subst c
    exact ⟨_, .single ha⟩
  | @extend b d xs p hd hab hfresh
    ih =>
    rcases List.mem_append.mp hc with ht | ht
    · exact ih ht
    · have he := List.mem_singleton.mp ht
      subst c
      exact ⟨_, .extend p hd hab hfresh⟩

omit [DecidableEq Γ] in
/-- Erase loops from an occupied conflict chain without requiring a new graph package. -/
theorem exists_speciesPath_of_reachable (C : Γ → Γ → Prop) (U : Finset Γ) (a b : Γ)
    (ha : a ∈ U) (hr : Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ C x y) a b) :
    ∃ xs, SpeciesPath C U a b xs := by
  classical
  induction hr with
  | refl => exact ⟨_, .single ha⟩
  | @tail y z hstep hEdge ih =>
    obtain ⟨xs, p⟩ := ih
    by_cases hz : z ∈ xs
    · exact p.prefix hz
    · exact ⟨_, p.extend hEdge.2.1 hEdge.2.2 hz⟩

/-- A nontrivial valid bridge supplies a simple occupied species path from a root fill
to a remote fill. Invalid pairs, which are assigned zero mass, are excluded. -/
theorem clusterBridge_has_path {V W : Type*} (C : Γ → Γ → Prop)
    (fill : Γ → V → Bit) (root : V) (remote : W → V) (p : Finset Γ × Finset Γ)
    (hValid : pairAllowed C p.1 ∧ pairAllowed C p.2)
    (hBridge : clusterBridge C fill root remote p) :
    ∃ a b : Γ,
      ∃ x : W,
        ∃ xs, fill a root ≠ 0 ∧ fill b (remote x) ≠ 0 ∧ SpeciesPath C (p.1 ∪ p.2) a b xs :=
  by
  obtain ⟨b, hb, hcl, ⟨x, hx⟩⟩ := hBridge.resolve_left (by simp [hValid])
  obtain ⟨a, ha, hroot, hp⟩ := hcl
  obtain ⟨xs, hs⟩ := exists_speciesPath_of_reachable C (p.1 ∪ p.2) a b ha hp
  exact ⟨a, b, x, xs, hroot, hx, hs⟩

omit [DecidableEq Γ] in
/-- Weighted path length along a metric site space. A shape radius and the constraint
on adjacent roots imply that every long bridge has large total syndrome mass. -/
theorem SpeciesPath.metric_budget {V : Type*} [PseudoMetricSpace V] {C : Γ → Γ → Prop}
    {U : Finset Γ} {a b : Γ} {xs : List Γ} (p : SpeciesPath C U a b xs) (root : Γ → V)
    (m : Γ → ℝ) (D : ℝ) (_hm : ∀ γ, 0 ≤ m γ) (_hD : 0 ≤ D)
    (hf : ∀ γ ζ, C γ ζ → dist (root γ) (root ζ) ≤ D * (m γ + m ζ)) :
    dist (root a) (root b) + D * m a + D * m b ≤ 2 * D * (xs.map m).sum := by
  induction p with
  | single ha =>
    simp [dist_self]
    ring_nf
    exact le_rfl
  | @extend b c xs p hc hbc hfresh
    ih =>
    have ht := dist_triangle (root a) (root b) (root c)
    have he := hf b c hbc
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    linarith only [ht, he, ih]

omit [DecidableEq Γ] in
/-- Total path mass seats the exact local-to-remote distance once endpoint fills are
also localized. This is the analytic geometry used by the contour bridge tail. -/
theorem SpeciesPath.bridge_distance {V : Type*} [PseudoMetricSpace V] {C : Γ → Γ → Prop}
    {U : Finset Γ} {a b : Γ} {xs : List Γ} (p : SpeciesPath C U a b xs) (root : Γ → V)
    (m : Γ → ℝ) (D : ℝ) (hm : ∀ γ, 0 ≤ m γ) (hD : 0 ≤ D)
    (hf : ∀ γ ζ, C γ ζ → dist (root γ) (root ζ) ≤ D * (m γ + m ζ)) (x y : V)
    (hx : dist x (root a) ≤ D * m a) (hy : dist (root b) y ≤ D * m b) :
    dist x y ≤ 2 * D * (xs.map m).sum :=
  by
  have h₁ := dist_triangle x (root a) y
  have h₂ := dist_triangle (root a) (root b) y
  have h₃ := p.metric_budget root m D hm hD hf
  linarith only [h₁, h₂, h₃, hx, hy]

end
end U1.OpenFace
