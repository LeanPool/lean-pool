/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSmallComponentChart

/-! # Cubic Small Component Realize -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Finite Laurent bitmap with coefficient one at each listed site. -/
def cubicBitmap (S : Finset Site) : CubicLaurent :=
  ∑ p ∈ S, cubicShift p

theorem cubicBitmap_coeff (S : Finset Site) (p : Site) :
    (cubicBitmap S).coeff p = if p ∈ S then 1 else 0 := by
  classical
  simp only [cubicBitmap, AddMonoidAlgebra.coeff_sum, _root_.sum_apply, cubicShift,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : p ∈ S
  · rw [ite_eq_left h, sum_eq_single p]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · exact fun hn => False.elim (hn h)
  · rw [ite_eq_right h]
    exact
      sum_eq_zero fun b hb =>
        by
        have hn : b ≠ p := fun h' => h (h' ▸ hb)
        simp [Ne.symm hn]

/-- Extract the sites of one of the two types from a typed support. -/
def typedBitmap (S : Finset TypedCheckSite) (c : Bool) : CubicLaurent :=
  cubicBitmap ((S.filter (fun t => t.1 = c)).image Prod.snd)

theorem mem_typed_sites (S : Finset TypedCheckSite) (c : Bool) (p : Site) :
    p ∈ (S.filter (fun t => t.1 = c)).image Prod.snd ↔ (c, p) ∈ S :=
  by
  constructor
  · rintro h
    obtain ⟨⟨d, q⟩, hq, e⟩ := mem_image.mp h
    change q = p at e
    subst q
    obtain ⟨hm, he⟩ := mem_filter.mp hq
    change d = c at he
    exact he ▸ hm
  · intro h
    exact mem_image.mpr ⟨(c, p), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem typedBitmap_value (S : Finset TypedCheckSite) (b : TypedCheckSite) :
    typedSyndromeBit (typedBitmap S false) (typedBitmap S true) b = if b ∈ S then 1 else 0 :=
  by
  rcases b with ⟨c, p⟩
  cases c <;> simp [typedSyndromeBit, typedBitmap, cubicBitmap_coeff]

/-- The actual lifted finite typed support. -/
def liftedSmallSupport (N : ℕ) [NeZero N] (s : TorusCheckPair N) (root : TypedTorusCheck N)
    (hr : torusTypedBit N s root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N s root).card + 1 < N) : Finset TypedCheckSite :=
  (torusSyndromeComponent N s root).attach.image (smallComponentChart N s root hr hN)

theorem liftedSmallSupport_value_active (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    (root : TypedTorusCheck N) (hr : torusTypedBit N s root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N s root).card + 1 < N) (b : TypedCheckSite)
    (hb : b ∈ liftedSmallSupport N s root hr hN) :
    torusTypedBit N s (projectTypedCheck N b) ≠ 0 :=
  by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  rw [smallComponentChart_project]
  exact (mem_filter.mp (mem_filter.mp a.property).1).2

/-- The actual lifted small periodic component satisfies every signed Laurent
compatibility equation, without adding artificial support at a torus seam. -/
theorem liftedSmallSupport_compatible (N : ℕ) [NeZero N] (q : TorusSpin N)
    (root : TypedTorusCheck N) (hr : torusTypedBit N (torusSyndrome N q) root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N (torusSyndrome N q) root).card + 1 < N) :
    let S := liftedSmallSupport N (torusSyndrome N q) root hr hN
    cubicLaurentG * typedBitmap S false = cubicLaurentF * typedBitmap S true :=
  by
  classical
  let s := torusSyndrome N q
  let S := liftedSmallSupport N s root hr hN
  let A := typedBitmap S false
  let B := typedBitmap S true
  have hb' (p : Site) : ((incidentChecks p).map (typedSyndromeBit A B)).sum = 0 :=
    by
    by_cases h : ∃ a ∈ incidentChecks p, a ∈ S
    · obtain ⟨a, ha, hS⟩ := h
      obtain ⟨a₀, _, rfl⟩ := mem_image.mp hS
      have hcomp :
        (incidentChecks p).map (typedSyndromeBit A B) =
          (incidentChecks p).map (torusTypedBit N s ∘ projectTypedCheck N) :=
        by
        apply List.map_congr_left
        intro b hb
        rw [typedBitmap_value]
        by_cases hn : torusTypedBit N s (projectTypedCheck N b) ≠ 0
        · obtain ⟨v, hv⟩ := smallComponentChart_incident_exact N s root hr hN p a₀ ha b hb hn
          have hV : b ∈ S := mem_image.mpr ⟨v, mem_attach _ _, hv⟩
          have he :=
            (show ∀ a : F₂, a = 0 ∨ a = 1 by decide)
              (torusTypedBit N s (projectTypedCheck N b))
          simp [hV, he.resolve_left hn]
        · have hv : b ∉ S := fun hv =>
            hn (liftedSmallSupport_value_active N s root hr hN b hv)
          simp [hv, not_ne_iff.mp hn]
      rw [hcomp, ← List.map_map, torusIncidentChecks_project]
      exact torusSyndrome_actual_compatible N q _
    · have hcomp :
        (incidentChecks p).map (typedSyndromeBit A B) =
          (incidentChecks p).map (fun _ => (0 : F₂)) :=
        by
        apply List.map_congr_left
        intro b hb
        rw [typedBitmap_value, ite_eq_right (fun hs => h ⟨b, hb, hs⟩)]
      simp [hcomp]
  change cubicLaurentG * A = cubicLaurentF * B
  apply AddMonoidAlgebra.coeff_injective
  ext p
  have hh := hb' p
  rw [cubic_compatibility_coeff, AddMonoidAlgebra.coeff_add, add_apply] at hh
  simpa only [zero_add] using
    (ground_add_of_sum_zero
        (show 0 + (cubicLaurentG * A).coeff p + (cubicLaurentF * B).coeff p = 0 by
          simpa using hh)).symm

/-- No coefficient collisions occur when projecting one color of a lifted small
support. Exactly the selected periodic bitmap is recovered. -/
theorem smallBitmap_project (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    (root : TypedTorusCheck N) (hr : torusTypedBit N s root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N s root).card + 1 < N) (c : Bool) (p : TorusSite N) :
    cubicLaurentPhysical N (typedBitmap (liftedSmallSupport N s root hr hN) c) p =
      if (c, -p) ∈ torusSyndromeComponent N s root then 1 else 0 :=
  by
  classical
  let U := torusSyndromeComponent N s root
  let S := liftedSmallSupport N s root hr hN
  let A := (S.filter (fun t => t.1 = c)).image Prod.snd
  let P : Finset (TorusSite N) := A.image (torusProject N)
  have hInj : Set.InjOn (torusProject N) (↑A) :=
    by
    intro x hx y hy he
    have h₁ := (mem_typed_sites S c x).mp hx
    have h₂ := (mem_typed_sites S c y).mp hy
    obtain ⟨a, _, ha⟩ := mem_image.mp h₁
    obtain ⟨b, _, hb⟩ := mem_image.mp h₂
    have hEq : a.val = b.val :=
      by
      rw [← smallComponentChart_project N s root hr hN a, ←
        smallComponentChart_project N s root hr hN b, ha, hb]
      exact Prod.ext rfl he
    have hSub : a = b := Subtype.ext hEq
    rw [hSub, hb] at ha
    exact (congrArg Prod.snd ha).symm
  have hP : -p ∈ P ↔ (c, -p) ∈ U := by
    constructor
    · intro hp
      obtain ⟨x, hx, he⟩ := mem_image.mp hp
      have hl := (mem_typed_sites S c x).mp hx
      obtain ⟨a, _, ha⟩ := mem_image.mp hl
      have heq := a.property
      rw [← smallComponentChart_project N s root hr hN a, ha] at heq
      change (c, torusProject N x) ∈ U at heq
      rwa [he] at heq
    · intro hu
      let a : ↥U := ⟨(c, -p), hu⟩
      let x := (smallComponentChart N s root hr hN a).2
      have hm : (c, x) ∈ S := mem_image.mpr ⟨a, mem_attach _ _, rfl⟩
      exact
        mem_image.mpr
          ⟨x, (mem_typed_sites S c x).mpr hm,
            congrArg Prod.snd (smallComponentChart_project N s root hr hN a)⟩
  change (cubicLaurentProject N (cubicBitmap A)).coeff (-p) = _
  rw [cubicBitmap, map_sum, AddMonoidAlgebra.coeff_sum, _root_.sum_apply]
  simp only [cubicLaurentProject_shift]
  rw [←
    sum_image (f := fun t : TorusSite N => (AddMonoidAlgebra.single t (1 : F₂)).coeff (-p))
      hInj]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  change (∑ x ∈ P, if -p = x then (1 : F₂) else 0) = if (c, -p) ∈ U then 1 else 0
  by_cases hp : -p ∈ P
  · rw [ite_eq_left (hP.mp hp), sum_eq_single (-p)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun h => False.elim (h hp)
  · rw [ite_eq_right (fun h => hp (hP.mpr h))]
    exact
      sum_eq_zero fun b hb =>
        by
        have h : b ≠ -p := fun he => hp (he ▸ hb)
        simp [Ne.symm h]

/-- The exact small connected torus component, with false/true check types kept
separate, is in the actual realizable torus syndrome range. -/
theorem small_periodic_component_realizable (N : ℕ) [NeZero N] (q : TorusSpin N)
    (root : TypedTorusCheck N) (hr : torusTypedBit N (torusSyndrome N q) root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N (torusSyndrome N q) root).card + 1 < N) :
    let U := torusSyndromeComponent N (torusSyndrome N q) root
    ((fun p => if (false, -p) ∈ U then 1 else 0),
        (fun p => if (true, -p) ∈ U then 1 else 0)) ∈
      LinearMap.range (torusSyndrome N) :=
  by
  let s := torusSyndrome N q
  let S := liftedSmallSupport N s root hr hN
  have hc := liftedSmallSupport_compatible N q root hr hN
  have h :=
    cubicLaurent_pair_realizable_on_torus N (typedBitmap S false) (typedBitmap S true) hc
  have h₁ := funext (smallBitmap_project N s root hr hN false)
  have h₂ := funext (smallBitmap_project N s root hr hN true)
  rw [h₁, h₂] at h
  exact h

end
end U1.Chi
