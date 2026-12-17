/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSmallGasLaw

/-! # Cubic Small Gas Local Fill -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A common letterbox half-radius in all three signed cubic coordinates. -/
def cubicBoxDiag (R : ℕ) : Site :=
  ((R : ℤ), (R : ℤ), (R : ℤ))

theorem cubicBoxDiag_axis (R : ℕ) (i : CubicPrime) :
    axisCoordinate i (cubicBoxDiag R) = (R : ℤ) := by cases i <;> rfl

theorem cubicAxis_sub (i : CubicPrime) (p q : Site) :
    axisCoordinate i (p - q) = axisCoordinate i p - axisCoordinate i q := by cases i <;> rfl

/-- The original no-wrap lift seats both syndrome types inside radius s about the
one lifted root, where s is the actual total size of the component. -/
theorem liftedSmallSupport_in_box (N : ℕ) [NeZero N] (s : TorusCheckPair N)
    (root : TypedTorusCheck N) (hr : torusTypedBit N s root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N s root).card + 1 < N) (c : Bool) :
    let a := torusRepresentative N root.2
    let R := cubicBoxDiag (torusSyndromeComponent N s root).card
    cubicSupportBox (typedBitmap (liftedSmallSupport N s root hr hN) c) (a - R) (a + R) :=
  by
  classical
  intro a R p hp i
  have hs : (c, p) ∈ liftedSmallSupport N s root hr hN :=
    by
    have he := Finsupp.mem_support_iff.mp hp
    change (typedBitmap (liftedSmallSupport N s root hr hN) c).coeff p ≠ 0 at he
    rw [typedBitmap, cubicBitmap_coeff] at he
    apply (mem_typed_sites _ _ _).mp
    by_contra hn
    rw [ite_eq_right hn] at he
    exact he rfl
  obtain ⟨v, hv, hp'⟩ := mem_image.mp hs
  have hΔ :=
    (small_torus_component_displacements N s root hr hN v.val v.property).choose_spec.1.1 i
  have he :
    p = a + (small_torus_component_displacements N s root hr hN v.val v.property).choose :=
    (congrArg Prod.snd hp').symm
  rw [he, cubicAxis_add, cubicAxis_sub, cubicAxis_add]
  have hR : axisCoordinate i R = ((torusSyndromeComponent N s root).card : ℤ) :=
    cubicBoxDiag_axis _ _
  exact ⟨by omega, by omega⟩

/-- Each actual small component has a realized periodic filling whose *physical*
nonzero spins can be reached from its reflected root by a signed displacement
of coordinate size at most the mass; there is no additional radius factor. -/
theorem actualSmallComponent_local_fill (N : ℕ) [NeZero N] (q : TorusSpin N)
    (root : TypedTorusCheck N) (hr : torusTypedBit N (torusSyndrome N q) root ≠ 0)
    (hN : 2 * (torusSyndromeComponent N (torusSyndrome N q) root).card + 1 < N) :
    let U := torusSyndromeComponent N (torusSyndrome N q) root
    ∃ w : TorusSpin N,
      torusSyndrome N w = torusTypedBitmap N U ∧
        ∀ p, w p ≠ 0 → ∃ d : Site, cubicShort U.card d ∧ -p = root.2 + torusProject N d :=
  by
  classical
  let s := torusSyndrome N q
  let U := torusSyndromeComponent N s root
  let S := liftedSmallSupport N s root hr hN
  let a := torusRepresentative N root.2
  let R := cubicBoxDiag U.card
  obtain ⟨v, ⟨hv₁, hv₂⟩, _⟩ :=
    cubicLaurent_unique_filling _ _ (liftedSmallSupport_compatible N q root hr hN)
  refine ⟨cubicLaurentPhysical N v, ?_, ?_⟩
  · rw [cubicLaurentPhysical_syndrome, ← hv₁, ← hv₂]
    exact
      Prod.ext (funext (smallBitmap_project N s root hr hN false))
        (funext (smallBitmap_project N s root hr hN true))
  · intro p hp
    have hV : cubicSupportBox v (a - R) (a + R) :=
      by
      apply
        cubicLaurent_filling_in_box _ _ _ _ _ _
          (liftedSmallSupport_in_box N s root hr hN false)
          (liftedSmallSupport_in_box N s root hr hN true) hv₁ hv₂
      intro i
      rw [cubicAxis_add, cubicAxis_sub]
      simp only [cubicBoxDiag_axis]
      omega
    have hm : -p ∈ ((cubicLaurentProject N v).coeff).support := Finsupp.mem_support_iff.mpr hp
    have hm' : -p ∈ v.coeff.support.image (torusProject N) := Finsupp.mapDomain_support hm
    obtain ⟨x, hx, hEq⟩ := mem_image.mp hm'
    let d := x - a
    refine ⟨d, ?_, ?_⟩
    · intro i
      have he := hV x hx i
      change
        -(U.card : ℤ) ≤ axisCoordinate i (x - a) ∧ axisCoordinate i (x - a) ≤ (U.card : ℤ)
      rw [cubicAxis_sub]
      rw [cubicAxis_sub, cubicAxis_add] at he
      have hR : axisCoordinate i R = (U.card : ℤ) := cubicBoxDiag_axis _ _
      exact ⟨by omega, by omega⟩
    · change -p = root.2 + torusProject N (x - a)
      rw [map_sub, torusRepresentative_rightInv N root.2, hEq]
      abel

/-- For every actual small species and any root in its support one can choose a
physical periodic filling localized to its mass. -/
theorem nativeSmallSpec_has_local_fill (N : ℕ) [NeZero N] (ell : ℕ) (hEll : 2 * ell + 1 ≤ N)
    (U : TorusSmallSpec N ell) (a : TypedTorusCheck N) (ha : a ∈ U.val) :
    ∃ w : TorusSpin N,
      torusSyndrome N w = torusTypedBitmap N U.val ∧
        ∀ p, w p ≠ 0 → ∃ d : Site, cubicShort U.val.card d ∧ -p = a.2 + torusProject N d :=
  by
  classical
  obtain ⟨q, hq⟩ := LinearMap.mem_range.mp U.property.2.2
  have hAct : a ∈ torusActiveSet N (torusSyndrome N q) := by
    rw [hq, torusActiveSet_bitmap]
    exact ha
  have hco : torusAllComponents N (torusSyndrome N q) = { U.val } :=
    by
    rw [hq]
    have h := torusComponents_of_compatible_bitmaps N { U.val } ?_ ?_
    · simpa using h
    · intro A hA B hB hAB
      have heA := mem_singleton.mp hA
      have heB := mem_singleton.mp hB
      exact False.elim (hAB (heA.trans heB.symm))
    · intro A hA
      rw [mem_singleton.mp hA]
      exact U.property.2.1
  have hV : torusSyndromeComponent N (torusSyndrome N q) a = U.val :=
    by
    have he := mem_image_of_mem (torusSyndromeComponent N (torusSyndrome N q)) hAct
    change
      torusSyndromeComponent N (torusSyndrome N q) a ∈
        torusAllComponents N (torusSyndrome N q) at he
    rw [hco] at he
    exact mem_singleton.mp he
  have hsmall : 2 * (torusSyndromeComponent N (torusSyndrome N q) a).card + 1 < N :=
    by
    rw [hV]
    have hx := U.property.1
    omega
  have hh := actualSmallComponent_local_fill N q a (mem_filter.mp hAct).2 hsmall
  simpa only [hV] using hh

end
end U1.Chi
