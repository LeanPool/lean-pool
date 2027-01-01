/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.UnitInterval
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Topology.Sheaves.Presheaf

/-! # Continuation of a local homomorphism along a path -/

@[expose] public section

open Set Filter Topology
open scoped unitInterval
namespace LiYau.LocalHom
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [Group X] [IsTopologicalGroup X] [Group Y]
  {f : X → Y} {γ β : I → X} {g h : I → Y} {U : Set X} {a b : I}


/-- The local multiplication law on a neighborhood of the group identity. -/
structure Law (f : X → Y) (U : Set X) : Prop where
  nhds : U ∈ 𝓝 1
  one : f 1 = 1
  mul : ∀ x ∈ U, ∀ y ∈ U, f (x*y) = f x * f y

/-- Transport along a curve by multiplying local increments up to the specified time. -/
def Track (f : X → Y) (γ : I → X) (g : I → Y) (a : I) : Prop :=
  g 0 = 1 ∧ ∀ s ≤ a, ∀ᶠ t in 𝓝 s, t ≤ a → g t = g s * f ((γ s)⁻¹*γ t)

omit [TopologicalSpace X] [IsTopologicalGroup X] in
theorem Track.extend (l : ∀ x ∈ U, ∀ y ∈ U, f (x * y) = f x * f y)
    (j : Track f γ g a) (i : a ≤ b)
    (q : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, (γ s)⁻¹ * γ t ∈ U) :
    ∃ h, Track f γ h b := by
  let h := fun t => if t ≤ a then g t else g a * f ((γ a)⁻¹*γ t)
  have e (t) (p : t ≤ a) : h t = g t := ite_eq_left p
  refine ⟨h,(e _ bot_le).trans j.1,fun s hs => ?_⟩
  rcases lt_trichotomy s a with p|rfl|p
  · filter_upwards [j.2 s p.le,gt_mem_nhds p] with t ht k _
    rw [e _ k.le,e _ p.le,ht k.le]
  · filter_upwards [j.2 s le_rfl] with t ht _
    rw [e _ le_rfl]
    by_cases p : t ≤ s
    · exact (e t p).trans (ht p)
    exact ite_eq_right p
  filter_upwards [lt_mem_nhds p] with t ht k
  have E := l _ (q a ⟨le_rfl,i⟩ s ⟨p.le,hs⟩) _ (q s ⟨p.le,hs⟩ t ⟨ht.le,k⟩)
  rw [mul_assoc,mul_inv_cancel_left] at E
  simp only [h,ite_eq_right ht.not_ge,ite_eq_right p.not_ge,mul_assoc,E]

theorem Law.increment (L : Law f U) (c : Continuous γ) (s : I) :
    ∀ᶠ t in 𝓝 s, (γ s)⁻¹ * γ t ∈ U := by
  have k := (continuous_const.mul c : Continuous (fun t => (γ s)⁻¹ * γ t)).tendsto s
  rw [Pi.mul_apply,inv_mul_cancel] at k
  exact k.eventually L.nhds

theorem Law.track (L : Law f U) (c : Continuous γ) : ∃ g, Track f γ g 1 := by
  have l (s : I) : ∃ V ∈ 𝓝 s, ∀ x ∈ V, ∀ y ∈ V, (γ x)⁻¹*γ y ∈ U := by
    have q := ((c.comp continuous_fst).inv.mul (c.comp continuous_snd)).tendsto (s,s)
    simp only [Pi.mul_apply,Pi.inv_apply,Function.comp_apply,inv_mul_cancel] at q
    have j := q.eventually L.nhds
    rw [nhds_prod_eq] at j
    obtain ⟨A,i,B,k,b⟩ := mem_prod_iff.mp j
    exact ⟨A ∩ B,inter_mem i k,fun _ a _ z => b (mk_mem_prod a.1 z.2)⟩
  choose V v q using l
  obtain ⟨t,t₀,m,⟨N,n⟩,d⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c:=fun s => interior (V s)) (fun _ => isOpen_interior)
    (fun s _ => mem_iUnion.mpr ⟨s,mem_interior_iff_mem_nhds.mpr (v s)⟩)
  have h (k : ℕ) : ∃ g, Track f γ g (t k) := by
    induction k with
    | zero =>
      rw [t₀]
      refine ⟨fun _ => 1,rfl,fun x hx => Eventually.of_forall fun y hy => ?_⟩
      rw [le_bot_iff.mp hx,le_bot_iff.mp hy,inv_mul_cancel,L.one,mul_one]
    | succ k ih =>
      obtain ⟨g,j⟩ := ih
      obtain ⟨s,i⟩ := d k
      exact j.extend L.mul (m (Nat.le_succ k))
        (fun x hx y hy => q s x (interior_subset (i hx)) y (interior_subset (i hy)))
  simpa [n N le_rfl] using h N

end
end LiYau.LocalHom
