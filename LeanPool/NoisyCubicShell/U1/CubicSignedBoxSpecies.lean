/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicCenteredLaurentFaithful

/-! # Cubic Signed Box Species -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Signed typed vertices of a fixed lattice box, independent of torus period. -/
def cubicTypedBox (R : ℕ) : Finset TypedCheckSite :=
  univ ×ˢ cubicSignedSites R

theorem mem_cubicTypedBox (R : ℕ) (a : TypedCheckSite) :
    a ∈ cubicTypedBox R ↔ cubicShort R a.2 :=
  by
  rw [cubicTypedBox, mem_product, mem_cubicSignedSites]
  simp

theorem projectTypedCheck_injOn_box (N R : ℕ) (hN : 2 * R < N) :
    Set.InjOn (projectTypedCheck N) (↑(cubicTypedBox R) : Set TypedCheckSite) :=
  by
  intro a ha b hb h
  have hf : a.1 = b.1 := congrArg (fun x : TypedTorusCheck N => x.1) h
  exact
    Prod.ext hf
      (torusShort_injective N R R (by omega) _ _ ((mem_cubicTypedBox R a).mp ha)
        ((mem_cubicTypedBox R b).mp hb) (congrArg Prod.snd h))

/-- The original signed lattice rule adjacency. -/
def cubicRuleEdge (a b : TypedCheckSite) : Prop :=
  ∃ p : Site, a ∈ incidentChecks p ∧ b ∈ incidentChecks p

theorem typed_incident_translate (p d : Site) (a : TypedCheckSite)
    (ha : a ∈ incidentChecks p) : (a.1, a.2 + d) ∈ incidentChecks (p + d) :=
  by
  simp only [incidentChecks, List.mem_cons, List.mem_nil_iff, or_false] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sub_eq_add_neg, add_left_comm, add_comm, add_assoc]

theorem incident_difference_short (p : Site) (a b : TypedCheckSite)
    (ha : a ∈ incidentChecks p) (hb : b ∈ incidentChecks p) : cubicShort 1 (b.2 - a.2) :=
  by
  intro i
  have h₁ := incidentChecks_coordinate_bounds p a ha i
  have h₂ := incidentChecks_coordinate_bounds p b hb i
  rw [cubicAxis_sub]
  norm_num at *
  omega

/-- Projected adjacency of fixed-box support exactly matches the signed lattice
edge. Periodic seam identifications cannot create an additional conflict. -/
theorem cubicRuleEdge_project_iff (N R : ℕ) (hN : 2 * R + 1 < N) (a b : TypedCheckSite)
    (ha : cubicShort R a.2) (hb : cubicShort R b.2) :
    torusRuleEdge N (projectTypedCheck N a) (projectTypedCheck N b) ↔ cubicRuleEdge a b :=
  by
  constructor
  · rintro ⟨p, hpa, hpb⟩
    let x := torusRepresentative N p
    have hx : torusProject N x = p := torusRepresentative_rightInv N p
    rw [← hx, ← torusIncidentChecks_project] at hpa hpb
    obtain ⟨u, hu, hu₀⟩ := List.mem_map.mp hpa
    obtain ⟨v, hv, hv₀⟩ := List.mem_map.mp hpb
    let d := a.2 - u.2
    have hux : torusProject N u.2 = torusProject N a.2 := congrArg Prod.snd hu₀
    have huf : u.1 = a.1 := congrArg (fun x : TypedTorusCheck N => x.1) hu₀
    have hvf : v.1 = b.1 := congrArg (fun x : TypedTorusCheck N => x.1) hv₀
    have hd : torusProject N d = 0 := by
      dsimp [d]
      rw [map_sub, hux, sub_self]
    have hoa : u.2 + d = a.2 := by dsimp [d]; abel
    have hov : v.2 + d = a.2 + (v.2 - u.2) := by dsimp [d]; abel
    have hNear : cubicShort (R + 1) (v.2 + d) :=
      by
      rw [hov]
      exact cubicShort_add ha (incident_difference_short x u v hu hv)
    have hproj : torusProject N (v.2 + d) = torusProject N b.2 :=
      by
      rw [map_add, hd, add_zero]
      exact congrArg Prod.snd hv₀
    have hob := torusShort_injective N (R + 1) R (by omega) _ _ hNear hb hproj
    refine ⟨x + d, ?_, ?_⟩
    · simpa only [huf, hoa, Prod.eta] using typed_incident_translate x d u hu
    · simpa only [hvf, hob, Prod.eta] using typed_incident_translate x d v hv
  · rintro ⟨p, hpa, hpb⟩
    refine ⟨torusProject N p, ?_, ?_⟩
    all_goals rw [← torusIncidentChecks_project]; apply List.mem_map_of_mem; assumption

theorem typedBitmap_short_of_box (R : ℕ) (S : Finset TypedCheckSite)
    (hS : S ⊆ cubicTypedBox R) (c : Bool) : cubicLaurentShort R (typedBitmap S c) :=
  by
  apply cubicBitmap_cubicShort
  intro p hp
  exact
    (mem_cubicSignedSites R p).mpr
      ((mem_cubicTypedBox R (c, p)).mp (hS ((mem_typed_sites S c p).mp hp)))

/-- Projected signed bitmap has exactly the original typed torus support bits. -/
theorem cubicTypedBox_bitmap_project (N R : ℕ) (hN : 2 * R < N) (S : Finset TypedCheckSite)
    (hS : S ⊆ cubicTypedBox R) (c : Bool) (p : TorusSite N) :
    cubicLaurentPhysical N (typedBitmap S c) p =
      if (c, -p) ∈ S.image (projectTypedCheck N) then 1 else 0 :=
  by
  by_cases hp : (c, -p) ∈ S.image (projectTypedCheck N)
  · obtain ⟨x, hx, he⟩ := mem_image.mp hp
    have hc : x.1 = c := congrArg Prod.fst he
    have hpr : torusProject N x.2 = -p := congrArg Prod.snd he
    unfold cubicLaurentPhysical
    rw [ite_eq_left hp, ← hpr,
      cubicLaurentProject_coeff_cubicShort N R hN _ (typedBitmap_short_of_box R S hS c) _
        ((mem_cubicTypedBox R x).mp (hS hx)),
      typedBitmap, cubicBitmap_coeff]
    have hxc : x = ((c, x.2) : TypedCheckSite) := Prod.ext hc rfl
    have hx' : (c, x.2) ∈ S := hxc ▸ hx
    rw [ite_eq_left ((mem_typed_sites S c x.2).mpr hx')]
  · rw [ite_eq_right hp]
    change Finsupp.mapDomain (torusProject N) (typedBitmap S c).coeff (-p) = 0
    apply Finsupp.mapDomain_of_notMem_image_support
    rintro ⟨x, hx, hxp⟩
    have h := Finsupp.mem_support_iff.mp hx
    rw [typedBitmap, cubicBitmap_coeff] at h
    have hmem : (c, x) ∈ S := by
      by_contra hh
      exact h (ite_eq_right (fun h' => hh ((mem_typed_sites S c x).mp h')))
    exact hp (mem_image.mpr ⟨(c, x), hmem, Prod.ext rfl hxp⟩)

/-- Realizability is equivalent before and after signed projection for a fixed
box. The reverse implication uses the actual torus compatibility equation, not
an assumption that every syndrome is realizable. -/
theorem cubicTypedBox_compatible_iff (N R : ℕ) (hN : 2 * (R + 2) < N)
    (S : Finset TypedCheckSite) (hS : S ⊆ cubicTypedBox R) :
    torusTypedBitmap N (S.image (projectTypedCheck N)) ∈ LinearMap.range (torusSyndrome N) ↔
      cubicLaurentG * typedBitmap S false = cubicLaurentF * typedBitmap S true :=
  by
  let A := typedBitmap S false
  let B := typedBitmap S true
  let t := torusTypedBitmap N (S.image (projectTypedCheck N))
  have ht : (cubicLaurentPhysical N A, cubicLaurentPhysical N B) = t :=
    Prod.ext (funext (cubicTypedBox_bitmap_project N R (by omega) S hS false))
      (funext (cubicTypedBox_bitmap_project N R (by omega) S hS true))
  have ha := typedBitmap_short_of_box R S hS false
  have hb := typedBitmap_short_of_box R S hS true
  constructor
  · rintro ⟨w, hw⟩
    apply AddMonoidAlgebra.coeff_injective
    ext p
    by_cases hp : cubicShort (R + 1) p
    · have hij (a : TypedCheckSite) (ha' : a ∈ incidentChecks p) : cubicShort (R + 2) a.2 :=
        by
        intro i
        have h := hp i
        have h' := incidentChecks_coordinate_bounds p a ha' i
        omega
      have hh (a : TypedCheckSite) (ha' : a ∈ incidentChecks p) :
        typedSyndromeBit A B a =
          torusTypedBit N (torusSyndrome N w) (projectTypedCheck N a) :=
        by
        have he : torusSyndrome N w = (cubicLaurentPhysical N A, cubicLaurentPhysical N B) :=
          hw.trans ht.symm
        rw [he]
        rcases a with ⟨c, x⟩
        cases c <;>
          simp only [typedSyndromeBit, torusTypedBit, projectTypedCheck, Bool.false_eq_true,
            ite_true, ite_false, cubicLaurentPhysical, neg_neg]
        · exact
            (cubicLaurentProject_coeff_cubicShort N (R + 2) hN _
                (cubicLaurentShort_mono (by omega) ha) x (hij _ ha')).symm
        · exact
            (cubicLaurentProject_coeff_cubicShort N (R + 2) hN _
                (cubicLaurentShort_mono (by omega) hb) x (hij _ ha')).symm
      have hm :
        ((incidentChecks p).map (typedSyndromeBit A B)).sum =
          ((incidentChecks p).map
              (torusTypedBit N (torusSyndrome N w) ∘ projectTypedCheck N)).sum :=
        by exact congrArg List.sum (List.map_congr_left (fun a haa => hh a haa))
      rw [← List.map_map, torusIncidentChecks_project, torusSyndrome_actual_compatible,
        cubic_compatibility_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
      simpa only [zero_add] using
        (ground_add_of_sum_zero
            (show 0 + (cubicLaurentG * A).coeff p + (cubicLaurentF * B).coeff p = 0 by
              simpa using hm)).symm
    · have h₁ : (cubicLaurentG * A).coeff p = 0 :=
        Finsupp.notMem_support_iff.mp (fun h => hp (cubicLaurentShort_mul_G ha p h))
      have h₂ : (cubicLaurentF * B).coeff p = 0 :=
        Finsupp.notMem_support_iff.mp (fun h => hp (cubicLaurentShort_mul_F hb p h))
      exact h₁.trans h₂.symm
  · intro h
    change t ∈ LinearMap.range (torusSyndrome N)
    rw [← ht]
    exact cubicLaurent_pair_realizable_on_torus N A B h

end
end U1.Chi
