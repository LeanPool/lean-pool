/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9ChainRoot
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part3Retained
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part10InPointDown

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:510-516
- step: By induction on n, using the projections of Theorem 9.3 and downward absoluteness of P, the
  P-points in the top of every $ C_{n} $ object are precisely those in its root.
- note: the induction (`points`). The top of a `C_{n+1}` object `A` is the top of its upper layer,
  so a P-point of `A` lies in the root of the upper layer (induction hypothesis), i.e. in the
  last-axis face of `A`. That face is the top of the one-axis object retaining the last axis
  (Theorem 9.3, `infra_9_3_retained_objects`). The point is a P-point there by downward
  absoluteness (`infra_10_10_inPoint_down`), hence in its root by the one-step claim
  (`points_one`), which is the root of `A`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

namespace NamedChainAt

variable [CategoricalUnbounded K] {D : MinimalData K} {lam : Cardinal.{u}}
  (N : NamedChainAt K D lam)

/-- The copy of `M₀`, read in the top vertex. -/
abbrev topCopy {n : ℕ} (X : N.Obj n) :
    Language.Embedding K.τ D.M0.carrier ((N.faces X).obj Set.univ).carrier :=
  ((N.faces X).incl (Set.empty_subset _)).comp (N.rootCopyAt n X)

theorem topCopy_strong {n : ℕ} (X : N.Obj n) : K.Strong (N.topCopy X) :=
  K.strong_trans _ _ (N.rootCopyAt_strong n X) ((N.faces X).incl_strong _)

theorem topCopy_delta {n : ℕ} (X : N.Obj n) :
    D.Delta ((N.faces X).obj Set.univ) (N.topCopy X) :=
  D.Delta_strong _ _ _ _ ((N.faces X).inK ∅) ((N.faces X).inK Set.univ)
    ((N.faces X).incl_strong _) (N.rootCopyAt_delta n X)

/-- The top of a `C_n` object at `λ` with its copy of `M₀`. -/
abbrev topPointed {n : ℕ} (X : N.Obj n) : PointedModel K D :=
  ⟨(N.faces X).obj Set.univ, N.topCopy X, N.topCopy_strong X, N.topCopy_delta X⟩

/-- **One axis.** The top of a one-axis object is the root of its upper layer, the target of a
one-step all-dominated increment; it has no new P-points. -/
theorem points_one (Y : N.Obj 1) (y : ((N.faces Y).obj Set.univ).carrier)
    (hy : InPointSet D ((N.faces Y).obj Set.univ) (N.topCopy Y) y) :
    ∃ z, (N.faces Y).incl (Set.empty_subset _) z = y := by
  have hroot : ((N.ch.step 0).upper.vmap ⟨∅⟩).down = Set.univ := by
    rw [(N.ch.step 0).upper.upper_root]
    exact Set.eq_univ_of_forall fun i => Set.mem_singleton_iff.2 (Fin.ext (Nat.lt_one_iff.1 i.isLt))
  let Ψ := ((N.faces Y).incl (Set.subset_univ ((N.ch.step 0).upper.vmap ⟨∅⟩).down)).comp
    ((N.ch.step 0).upper.iso Y ⟨∅⟩).symm.toEmbedding
  have hΨ : Function.Bijective Ψ :=
    (FaceFamily.incl_bijective_of_eq _ _ hroot).comp (Language.Equiv.bijective _)
  have hc : Ψ.comp (N.copy ((N.ch.step 0).upper.obj Y)) = N.topCopy Y :=
    Language.Embedding.ext fun a => (N.top_root_pull 0 Y a).symm
  obtain ⟨x, rfl, hx⟩ := inPointSet_reflect D ((N.faces Y).inK Set.univ) Ψ hΨ hc hy
  obtain ⟨z, rfl⟩ := N.one_step ((N.ch.step 0).axis Y).pair rfl x hx
  refine ⟨(N.faces Y).incl (N.ch.step 0).lower.lower_root.subset
    (((N.ch.step 0).lower.iso Y ⟨∅⟩).symm z), ?_⟩
  exact (FaceFamily.top_incl _ _ _).trans (((N.ch.step 0).axis Y).top_pullOcc ⟨⟨∅⟩, z⟩)

/-- **The P-points in the top of every `C_n` object are those in its root.** -/
theorem points (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) :
    ∀ (n : ℕ) (X : N.Obj n) (y : ((N.faces X).obj Set.univ).carrier),
      InPointSet D ((N.faces X).obj Set.univ) (N.topCopy X) y →
      ∃ z, (N.faces X).incl (Set.empty_subset _) z = y
  | 0, X, y, _ =>
    (FaceFamily.incl_bijective_of_eq (N.faces X) (Set.empty_subset _)
      (Set.eq_univ_of_forall fun i => i.elim0)).2 y
  | n + 1, A, y, hy => by
    let Φ := ((N.faces A).incl (Set.subset_univ ((N.ch.step n).upper.vmap ⟨Set.univ⟩).down)).comp
      ((N.ch.step n).upper.iso A ⟨Set.univ⟩).symm.toEmbedding
    have hΦ : Function.Bijective Φ :=
      (FaceFamily.incl_bijective_of_eq _ _ (N.ch.step n).upper.upper_top).comp
        (Language.Equiv.bijective _)
    have hc : Φ.comp (N.topCopy ((N.ch.step n).upper.obj A)) = N.topCopy A :=
      Language.Embedding.ext fun a => (N.top_root_upper n A a).symm
    obtain ⟨x, rfl, hx⟩ := inPointSet_reflect D ((N.faces A).inK Set.univ) Φ hΦ hc hy
    obtain ⟨w, rfl⟩ := points hD hls0 n ((N.ch.step n).upper.obj A) x hx
    have hy1 : Φ ((N.faces ((N.ch.step n).upper.obj A)).incl (Set.empty_subset _) w) =
        (N.faces A).top ⟨((N.ch.step n).upper.vmap ⟨∅⟩).down,
          ((N.ch.step n).upper.iso A ⟨∅⟩).symm w⟩ :=
      ((N.ch.step n).upper.top_pullOcc A ⟨⟨∅⟩, w⟩).symm
    let u : Fin 1 ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono (fun _ => Fin.last n)
      fun a b h => absurd (Subsingleton.elim a b) (ne_of_lt h)
    obtain ⟨hμ', Y, ι, hι1, -⟩ := infra_9_3_retained_objects N.ch u A
    let ψ := ((N.faces A).incl (Set.subset_univ (u '' Set.univ))).comp (ι.on Set.univ)
    have hψ : K.Strong ψ := K.strong_trans _ _ (ι.strong _) ((N.faces A).incl_strong _)
    have hcψ : ψ.comp (N.topCopy Y) = N.topCopy A := by
      refine Language.Embedding.ext fun a => ?_
      obtain ⟨i, hk, hd⟩ := N.rootCopyAt_mark 1 Y a
      obtain ⟨j, hkj, hj⟩ := hι1 i
      rw [hd] at hj
      have hv : ((N.ch.C (n + 1)).markData.dat A j).1 = ⟨∅⟩ :=
        ULift.ext ((congrArg Sigma.fst hj).trans (Set.image_empty u))
      rw [N.dat_root_eq A j a (hkj.trans hk) hv] at hj
      calc ψ (N.topCopy Y a)
          = (N.faces A).incl (Set.subset_univ _)
              (((N.faces A).restrict u).top ⟨∅, ι.on ∅ (N.rootCopyAt 1 Y a)⟩) :=
            (congrArg ((N.faces A).incl (Set.subset_univ _)) (ι.top_on ∅ _)).symm
        _ = (N.faces A).top ⟨u '' ∅, ι.on ∅ (N.rootCopyAt 1 Y a)⟩ :=
            FaceFamily.restrict_top _ _ _ _
        _ = N.topCopy A a := (congrArg (N.faces A).top hj).symm
    have hlast : ((N.ch.step n).upper.vmap ⟨∅⟩).down = u '' Set.univ := by
      rw [(N.ch.step n).upper.upper_root]
      ext i
      constructor
      · rintro rfl
        exact ⟨0, trivial, rfl⟩
      · rintro ⟨_, _, rfl⟩
        rfl
    obtain ⟨v', hv'⟩ := (ι.bij Set.univ).2
      ((N.faces A).incl hlast.subset (((N.ch.step n).upper.iso A ⟨∅⟩).symm w))
    have hyψ : ψ v' = Φ ((N.faces ((N.ch.step n).upper.obj A)).incl (Set.empty_subset _) w) := by
      rw [hy1]
      change (N.faces A).incl _ (ι.on Set.univ v') = _
      rw [hv']
      exact FaceFamily.top_incl _ _ _
    obtain ⟨x', hx'ψ, hx'⟩ := infra_10_10_inPoint_down hD hls0 (A := N.topPointed Y)
      (B := N.topPointed A) ψ hψ hcψ hy ⟨v', hyψ⟩
    obtain ⟨z, rfl⟩ := N.points_one Y x' hx'
    refine ⟨(N.faces A).incl (Set.image_empty u).subset (ι.on ∅ z), ?_⟩
    rw [← hx'ψ]
    calc (N.faces A).incl _ ((N.faces A).incl _ (ι.on ∅ z))
        = (N.faces A).top ⟨u '' ∅, ι.on ∅ z⟩ := FaceFamily.top_incl _ _ _
      _ = (N.faces A).incl (Set.subset_univ _) (((N.faces A).restrict u).top ⟨∅, ι.on ∅ z⟩) :=
          (FaceFamily.restrict_top _ _ _ _).symm
      _ = ψ ((N.faces Y).incl (Set.empty_subset _) z) :=
          congrArg ((N.faces A).incl (Set.subset_univ _)) (ι.top_on ∅ z)

end NamedChainAt

end
end AEC
