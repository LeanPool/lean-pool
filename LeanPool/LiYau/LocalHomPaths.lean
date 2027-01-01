/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Topology.Path
public import LeanPool.LiYau.LocalHomTrack

/-! # Homotopy invariance of products of small path increments -/

@[expose] public section

open Set Filter Topology
open scoped unitInterval
namespace LiYau.LocalHom
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [Group X] [IsTopologicalGroup X] [Group Y]
  {f : X → Y} {γ β : I → X} {g h : I → Y} {U : Set X} {a b : I}


omit [TopologicalSpace X] [IsTopologicalGroup X] in
theorem Track.unique (p : Track f γ g 1) (q : Track f γ h 1) : g = h := by
  let r := fun t => g t * (h t)⁻¹
  have E (t : I) : r 0 = r t := by
    refine PreconnectedSpace.induction₂' (fun s t => r s = r t) ?_
      ⟨fun _ _ _ a b => a.trans b⟩ 0 t
    intro s
    filter_upwards [p.2 s le_top,q.2 s le_top] with u hu hv
    have d : r u = r s := by
      unfold r
      rw [hu le_top,hv le_top,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
    exact ⟨d.symm,d⟩
  ext t
  exact mul_inv_eq_one.mp ((E t).symm.trans (by simp [r,p.1,q.1]))

theorem Law.close (L : Law f U) (c : Continuous γ) (d : Continuous β)
    (p : Track f γ g 1) (q : Track f β h 1) (e : γ 0 = β 0)
    (k : ∀ s, (γ s)⁻¹ * β s ∈ U) :
    h 1 = g 1 * f ((γ 1)⁻¹*β 1) := by
  let l := fun s => g s * f ((γ s)⁻¹*β s)
  have a : Track f β l 1 := by
    refine ⟨by simp [l,p.1,e,L.one],fun s hs => ?_⟩
    filter_upwards [p.2 s hs,L.increment c s,L.increment d s] with t ht hx hy j
    unfold l
    rw [ht j,mul_assoc,mul_assoc,← L.mul _ hx _ (k t),← L.mul _ (k s) _ hy,
      mul_assoc,mul_inv_cancel_left,mul_assoc,mul_inv_cancel_left]
  exact congrFun (q.unique a) 1

variable {x y : X}

/-- Evaluate the multiplicative transport along a path at its endpoint. -/
def value (L : Law f U) (γ : Path x y) := (L.track γ.continuous).choose 1

theorem Law.near (L : Law f U) {γ β : Path x y} (H : γ.Homotopy β) (s : I) :
    ∀ᶠ u in 𝓝 s, ∀ t, (H (s,t))⁻¹ * H (u,t) ∈ U := by
  let D := fun z : I × I => (H (s,z.2))⁻¹ * H z
  have c : Continuous D := ((H.continuous.comp (continuous_const.prodMk continuous_snd)).inv.mul
    H.continuous)
  obtain ⟨A,B,a,_,j,k,m⟩ := generalized_tube_lemma (isCompact_singleton (x:=s))
    (isCompact_univ (X:=I)) (isOpen_interior.preimage c) (by
      rintro ⟨u,t⟩ ⟨h,_⟩
      change u = s at h
      subst u
      change D (s,t) ∈ interior U
      simpa [D] using mem_interior_iff_mem_nhds.mpr L.nhds)
  filter_upwards [a.mem_nhds (j (mem_singleton s))] with u hu t
  exact interior_subset (m (mk_mem_prod hu (k (mem_univ t))))

theorem Law.homotopy (L : Law f U) {γ β : Path x y} (H : γ.Homotopy β) :
    value L γ = value L β := by
  suffices value L (H.eval 0) = value L (H.eval 1) by simpa using this
  refine PreconnectedSpace.induction₂' (fun s t => value L (H.eval s) = value L (H.eval t))
    ?_ ⟨fun _ _ _ a b => a.trans b⟩ 0 1
  intro s
  filter_upwards [L.near H s] with t ht
  have b := L.close (H.eval s).continuous (H.eval t).continuous
    (L.track (H.eval s).continuous).choose_spec (L.track (H.eval t).continuous).choose_spec
    (by simp) ht
  rw [Path.target,Path.target,inv_mul_cancel,L.one,mul_one] at b
  exact ⟨b.symm,b⟩

end
end LiYau.LocalHom
