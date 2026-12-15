/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Distributive.DistributiveQuasiDuo
public import LeanPool.Dart.Proofs.RingProperties.P148.Def
public import LeanPool.Dart.RingProperties.P64.Def

/-! # Left distributive rings with enough maximal submodules are left duo

Tuganbaev, *Semidistributive Modules and Rings* (Kluwer 1998), 7.27(1)–(3), mirrored to this
repo's left-handed convention.  The engine is 3.47 ("every subfactor of a distributive module is
quasi-invariant") in the special case needed here, `mul_mem_of_isMaxIn`: in a left distributive
ring, a left ideal `G` that is a maximal submodule of a two-sided ideal `F` satisfies `G r ⊆ G`.
Indeed if `g r ∉ G` then `x ↦ (x + G, x r + G)` maps `F` onto `(F/G)²`, whose submodule lattice
is not distributive (`DistributiveQuasiDuo.eq_zero_of_distrib_prod`).

Then 7.27(1): if `H` is a left ideal and `F` the intersection of all two-sided ideals containing
`H`, a maximal submodule `G` of `F` above `H` (if `H ≠ F`) would be a smaller two-sided ideal
containing `H`.  So `H = F` as soon as every `F/H` (`F` two-sided, `H < F`) has a maximal
submodule — true over a left max ring (`P148.left`) and over a left Noetherian ring. -/

@[expose] public section

universe u

namespace DartLean



namespace DistributiveMaxDuo

open DistributiveQuasiDuo

variable {R : Type u} [Ring R]

/-- `G` is a maximal submodule of `F` (both left ideals of `R`). -/
def IsMaxIn (G F : Ideal R) : Prop :=
  G ≤ F ∧ G ≠ F ∧ ∀ G' : Ideal R, G ≤ G' → G' ≤ F → G' = G ∨ G' = F

/-- **Tuganbaev 3.47, ring case**: in a left distributive ring, a maximal submodule `G` of a
two-sided ideal `F` is closed under right multiplication. -/
theorem mul_mem_of_isMaxIn (hd : P104.left R) {F G : Ideal R} [F.IsTwoSided]
    (hG : IsMaxIn G F) {x : R} (hx : x ∈ G) (r : R) : x * r ∈ G := by
  obtain ⟨hGF, -, hmax⟩ := hG
  by_contra hxr
  have hxrF : x * r ∈ F := F.mul_mem_right r (hGF hx)
  have hsup : G ⊔ Ideal.span {x * r} = F := by
    rcases hmax _ le_sup_left (sup_le hGF ((Ideal.span_singleton_le_iff_mem _).mpr hxrF))
      with h | h
    · exact absurd (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hxr
    · exact h
  have hgen : ∀ w ∈ F, ∃ a : R, w - a * (x * r) ∈ G := by
    intro w hw
    rw [← hsup] at hw
    obtain ⟨m, hm, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨a, by simpa using hm⟩
  set K : Submodule R F := Submodule.comap F.subtype G with hK
  let ρ : F →ₗ[R] F := (LinearMap.mulRight R r).restrict (fun y hy => F.mul_mem_right r hy)
  let f : F →ₗ[R] (F ⧸ K) × (F ⧸ K) := LinearMap.prod K.mkQ (K.mkQ ∘ₗ ρ)
  have hf : Function.Surjective f := by
    rintro ⟨u, v⟩
    obtain ⟨u, rfl⟩ := K.mkQ_surjective u
    obtain ⟨v, rfl⟩ := K.mkQ_surjective v
    obtain ⟨a, ha⟩ := hgen (v.val - u.val * r) (F.sub_mem v.property (F.mul_mem_right r u.property))
    refine ⟨u + ⟨a * x, hGF (G.mul_mem_left a hx)⟩, Prod.ext ?_ ?_⟩
    · change K.mkQ _ = K.mkQ u
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      simpa [hK] using G.mul_mem_left a hx
    · change K.mkQ (ρ _) = K.mkQ v
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hK,
        Submodule.mem_comap]
      have : F.subtype (ρ (u + ⟨a * x, hGF (G.mul_mem_left a hx)⟩) - v) =
          -(v.val - u.val * r - a * (x * r)) := by
        change ((u : R) + a * x) * r - (v : R) = _
        noncomm_ring
      rw [this]
      exact G.neg_mem ha
  have hdF := distrib_of_injective F.subtype Subtype.val_injective hd
  have hd' := distrib_of_surjective f hf hdF
  refine hxr ?_
  have := eq_zero_of_distrib_prod hd' (Submodule.Quotient.mk (p := K) ⟨x * r, hxrF⟩)
  rw [Submodule.Quotient.mk_eq_zero, hK, Submodule.mem_comap] at this
  simpa using this

/-- **Tuganbaev 7.27(1), ring case**: a left distributive ring in which, for every two-sided
ideal `F` and left ideal `H < F`, some maximal submodule of `F` contains `H`, is left duo. -/
theorem P84_left_of_exists_isMaxIn (hd : P104.left R)
    (h : ∀ H F : Ideal R, F.IsTwoSided → H < F → ∃ G, H ≤ G ∧ IsMaxIn G F) : P84.left R := by
  intro H
  let F : Ideal R := sInf {T : Ideal R | H ≤ T ∧ T.IsTwoSided}
  have hFts : F.IsTwoSided := ⟨fun b ha => Submodule.mem_sInf.mpr fun T hT =>
    hT.2.mul_mem_of_left b (Submodule.mem_sInf.mp ha T hT)⟩
  have hHF : H ≤ F := le_sInf fun T hT => hT.1
  rcases hHF.lt_or_eq with hlt | heq
  · exfalso
    obtain ⟨G, hHG, hG⟩ := h H F hFts hlt
    have hGts : G.IsTwoSided := ⟨fun b ha => mul_mem_of_isMaxIn hd hG ha b⟩
    exact hG.2.1 (le_antisymm hG.1 (sInf_le ⟨hHG, hGts⟩))
  · rw [heq]
    exact hFts

/-- A maximal submodule of `F ⧸ H` pulls back to a maximal submodule of `F` containing `H`. -/
theorem exists_isMaxIn_of_isCoatom {H F : Ideal R} (hHF : H ≤ F) {K : Submodule R F}
    (hK : ∀ z : F, z ∈ K ↔ (z : R) ∈ H) {N : Submodule R (F ⧸ K)} (hN : IsCoatom N) :
    ∃ G, H ≤ G ∧ IsMaxIn G F := by
  have hmemG : ∀ y (hy : y ∈ F), K.mkQ ⟨y, hy⟩ ∈ N → y ∈ (N.comap K.mkQ).map F.subtype :=
    fun y hy h => ⟨⟨y, hy⟩, h, rfl⟩
  have hGmem : ∀ y (hy : y ∈ F), y ∈ (N.comap K.mkQ).map F.subtype → K.mkQ ⟨y, hy⟩ ∈ N := by
    rintro y hy ⟨z, hz, rfl⟩
    exact hz
  refine ⟨(N.comap K.mkQ).map F.subtype, fun y hy => hmemG y (hHF hy) ?_,
    ⟨Submodule.map_subtype_le _ _, ?_, ?_⟩⟩
  · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr ((hK _).mpr hy)]
    exact N.zero_mem
  · intro hGF
    refine hN.1 (eq_top_iff.mpr fun q _ => ?_)
    obtain ⟨z, rfl⟩ := K.mkQ_surjective q
    exact hGmem z.val z.property (hGF.ge z.property)
  · intro G' hGG' hG'F
    set N' : Submodule R (F ⧸ K) := (Submodule.comap F.subtype G').map K.mkQ with hN'
    have hNN' : N ≤ N' := by
      intro q hq
      obtain ⟨z, rfl⟩ := K.mkQ_surjective q
      exact ⟨z, hGG' (hmemG z.val z.property hq), rfl⟩
    rcases hNN'.lt_or_eq with hlt | heq
    · right
      have htop := hN.2 _ hlt
      refine le_antisymm hG'F fun y hy => ?_
      obtain ⟨z, hz, hzy⟩ := (htop ▸ Submodule.mem_top : K.mkQ ⟨y, hy⟩ ∈ N')
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hK] at hzy
      have h1 : (z : R) - y ∈ G' :=
        hGG' (hmemG _ (F.sub_mem z.property hy) (by
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
            ((hK _).mpr (by simpa using hzy))]
          exact N.zero_mem))
      have h2 : (z : R) ∈ G' := hz
      simpa using G'.sub_mem h2 h1
    · left
      refine le_antisymm (fun y hy => hmemG y (hG'F hy) ?_) hGG'
      rw [heq]
      exact ⟨⟨y, hG'F hy⟩, hy, rfl⟩

/-- **Tuganbaev 7.27(2) over a left max ring**: left distributive + left max ring ⟹ left duo. -/
theorem P84_left_of_P148_left (hd : P104.left R) (hmax : P148.left R) : P84.left R := by
  refine P84_left_of_exists_isMaxIn hd fun H F _ hHF => ?_
  obtain ⟨y, hyF, hyH⟩ := IsConcreteLE.exists_of_lt hHF
  have : Nontrivial (F ⧸ Submodule.comap F.subtype H) := ⟨⟨Submodule.Quotient.mk ⟨y, hyF⟩, 0, by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hyH⟩⟩
  obtain ⟨N, hN⟩ := hmax (F ⧸ Submodule.comap F.subtype H) this
  exact exists_isMaxIn_of_isCoatom hHF.le (fun _ => Iff.rfl) hN

/-- **Tuganbaev 7.27(3), proof**: left distributive + left Noetherian ⟹ left duo. -/
theorem P84_left_of_P64_left (hd : P104.left R) (hN : P64.left R) : P84.left R := by
  refine P84_left_of_exists_isMaxIn hd fun H F _ hHF => ?_
  have hN' : IsNoetherian R R := hN
  obtain ⟨G, ⟨hHG, hGF⟩, hGmax⟩ := set_has_maximal_iff_noetherian.mpr hN'
    {G : Ideal R | H ≤ G ∧ G < F} ⟨H, le_rfl, hHF⟩
  refine ⟨G, hHG, hGF.le, hGF.ne, fun G' hGG' hG'F => ?_⟩
  rcases hG'F.lt_or_eq with hlt | heq
  · rcases hGG'.lt_or_eq with hlt' | heq'
    · exact absurd hlt' (hGmax G' ⟨hHG.trans hGG', hlt⟩)
    · exact Or.inl heq'.symm
  · exact Or.inr heq

end DistributiveMaxDuo

end DartLean
