/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.CrystallineRank
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.RibetFirstOrder
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.TiltingLemma

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Ribet's method with congruent blocks and tied auxiliary primes (see
New.Selmer.RibetElement).

This file: Cocycles in a Tate twist cost only local loss and odd classes. -/

@[expose] public section

namespace GRH

open LinearMap Module Finset
variable {ℓ} [ThePrime ℓ] {E J : Type} [Field E] [UnramCMField E] {O : CoeffRing ℓ}
attribute [local simp] tateTwist cycInv sub_smul funext_iff idOrConjInv eq_neg_iff_add_eq_zero

/-- Let e ≠ 0 and c be a continuous cocycle in O(−e)/ℓ^ν, unramified off ℓ, S, SBar and zero on
`shaLocalSet`. Then g ↦ c(g) + c(g^c) lies in `evenClasses`. -/
lemma add_conjGal_mem_evenClasses {e S ν c} (he : e ≠ 0) (h :
  c ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ ∪ .conjClosure S) ∅ _ ⊓ .pi
  (shaLocalSet ℓ E e) ⊥) : c + c ∘ conjGal ∈ evenClasses O S ν e := by
  simp_all only [ne_eq, tateTwist, RingHom.toMonoidHom_eq_coe, cycInv, MonoidHom.coe_comp,
    MonoidHom.coe_ofClass, shaLocalSet, ↓reduceIte, MulAction.mem_stabilizer_iff, Submodule.mem_inf,
    mem_selmerModule_iff, Function.comp_apply, MonoidHom.pow_apply, MonoidHom.inv_apply,
    Units.coeHom_apply, Units.coe_map_inv, Matrix.scalar_apply, Matrix.Module.diagonal_const_smul,
    funext_iff, Pi.add_apply, Pi.smul_apply, compl_sup, Set.star_preimage, Pi.zero_apply, obeying,
    Set.mem_empty_iff_false, relEval, iInf_of_isEmpty, sInf_empty, iInf_top, Submodule.mem_top,
    true_and, Submodule.mem_pi, Set.mem_ofPred_eq, Pi.bot_apply, Submodule.mem_bot,
    forall_exists_index, and_imp, evenClasses, one_ne_zero, map_mul, cycChar_conjGal,
    add_add_add_comm _ (_ • _), smul_add, implies_true, zero_add, conjGal_conjGal]
  exact h.elim fun ⟨_, u, l⟩ h ↦ ⟨⟨fun _ ⟨_, _, _, b, c⟩ ↦ u _ ⟨_, by aesop, _, b.conjPlace_star,
    c.conjPlace_conjGal⟩, l.add (l.comp_continuous (by fun_prop))⟩, by simp [add_comm], by
    intros; simp [*, h _ ‹_›, h _ _ _ (decompGroup.map cmConj_conjGal_smul ‹_›), ↓val_comap_lt_one]⟩

/-- Assume `IsPrimeTriangle`. Let Z be a module of cocycles of O(−e)/ℓ^ν unramified off ℓ, the
w_j, wBar_j, whose coboundaries are killed by cyc(γ)^{−e} − 1. If b bounds its local loss at ℓ
plus length `shaOdd`, `HasTriangleCost` holds with ℓ^h, b. -/
lemma hasTriangleCost_tateTwist [Fintype J] [LinearOrder J] {ν w τ φ t γ h c} {e : Fin t} {ty : J →o
  _} (tri : IsPrimeTriangle ν w τ φ γ t ty h c) {Z : Submodule O _} (N : Z ≤ selmerModule (tateTwist
  ℓ E O e) (placesDividing E ℓ ∪ .conjClosure (.range w)) ∅ (QuotSpan (ℓ ^ ν : ↑O))) (H : ∀ c ∈ Z,
  ∀ m, (∀ g, c g = (cycInv ℓ E O g ^ e.val - 1) • m) → ∀ g, (cycInv ℓ E O γ ^ e.val - 1) • c g =
  0) {b}
  (hb : relLength Z (obeying (crysRels (tateTwist ℓ E O e)) _) + length O (shaOdd ℓ E O e ν) ≤ b) :
  HasTriangleCost Z (withConjInv τ) (withConjInv φ) {j | (ty j).val = e}
  (ℓ ^ h) b := have C {z} k := (mem_selmerModule_iff.1 (@N z k)).1
  have F j := by simpa using
    (tri.isNewPlaces.cycInv_withConjInv O (j, false)).imp_right (smul_quot_eq_zero_of_dvd <| · e)
  ⟨shaLocalSet ℓ E e, fun j hj z k ↦ by
    cases (mem_filter.1 hj).2
    simpa [F, cocycle_apply_inv (C k.1), ← Nat.cast_smul_eq_nsmul O] using
      tri.step O j _ (add_conjGal_mem_evenClasses (ty j).property.ne' ⟨N k.1, k.2⟩), fun S hS a ↦
  have K {z} k := tri.isNewPlaces.mem_selmerModule_of_tame_eq_zero (N (hS k).1) (a z k).1 .rfl
  hb.trans' (add_le_add (relLength_le_of_inj 1 (by simp) fun _ k l g ⟨_, h, a⟩ ↦ by
    let ⟨v, p⟩ := exists_isPlaceOver_of_val_ne_one E NeZero.out h.ne
    let ⟨x, n⟩ := p.exists_smul Gal(Ω/E) v.isPlaceOver_placeOver
    split_ifs at a with i <;> have d := n ▸ conj_mem_decompGroup_smul a.1 <;> simpa [← mul_assoc,
      C k g, a, i, by simpa using mem_obeying.1 l _ ⟨_, ⟨⟨v, p.valuation_natCast_lt_one_iff.1 h⟩,
      rfl⟩, .single ⟨_, d⟩ 1, fun z y ↦ by simp [crysCocycles.apply_eq_zero_of_cyclotomicGp (𝒥 :=
      _) (tateTwist_smul e) y (s := ⟨_, d⟩) (ext (by simp [*])) fun c ↦
      (localChart ..).isWeilPair_zero_iff.2 (n ▸ IsFrob.conj (by tauto) x :)], rfl⟩] using
      C k x⁻¹ (x * g * x⁻¹)) ((relLength_bot _).le.trans' (if n :
    e.val = 0 then relLength_mono (fun z k ↦ ⟨⟨(hS k).2, by simp [n]⟩,
    K k⟩) bot_le else have A {z} k :=
      add_conjGal_mem_evenClasses (S := ∅) n ⟨selmerModule_mono (@K z k) .rfl, (hS k).2⟩
    (tri.coboundary O ⟨e, by omega⟩).elim fun D L ↦ D.elim fun q t ↦
      relLength_le_of_inj (funLeft _ _ conjGal - 1) (fun z k ↦ ⟨⟨sub_mem ((add_mem_cancel_left
      (hS k).2).1 (by simpa [shaLocalSet, n] using (A k).2.2)) (hS k).2, by simp⟩,
      sub_mem ((add_mem_cancel_left (K k)).1 (selmerModule_mono (A k).1 .rfl)) (K k)⟩) fun
    z k v ↦ by
      have conj : z ∘ conjGal = z := sub_eq_zero.1 v
      have at_frobenius : ∀ j, ty j = ⟨e, by omega⟩ → (z + z ∘ conjGal) (φ j) = 0 := by
        simpa [cocycle_apply_inv (C (hS k).1), F, Subtype.ext_iff] using (a z k).2
      let d (g : Gal(Ω/E)) := cycInv ℓ E O g ^ e.val - 1
      let four := (z + z) + (z + z)
      have coboundary (g : Gal(Ω/E)) : d γ • four g = d g • four γ := by
        simpa only [conj] using L _ (A k) at_frobenius g
      have member : d γ • four ∈ S :=
        S.smul_mem _ (S.add_mem (S.add_mem k k) (S.add_mem k k))
      have killed g : d γ • (d γ • four g) = 0 :=
        H _ (hS member).1 _ coboundary g
      funext g
      change (ℓ ^ h : ↑O) • z g = 0
      calc
        _ = q • (d γ • (d γ • four g)) := by
          rw [t]
          simp only [four, Pi.add_apply, smul_smul]
          module
        _ = 0 := by rw [killed, smul_zero])))⟩

end GRH
