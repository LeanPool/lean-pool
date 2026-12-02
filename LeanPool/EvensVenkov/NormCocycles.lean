/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.EvenCentrality
import Mathlib.Tactic.Group

/-! # Norm cocycles on tensor powers indexed by subgroup cosets -/

@[expose] public section

/- The norm cocycles on the tensor power indexed by the cosets of a subgroup -/

namespace OMA.EV

open Function Finset

universe u

noncomputable section NormA

theorem lsum_comp {k : Type*} [CommRing k] {M N P : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P] {ι' : Type*} (s : Finset ι')
    (F : ι' → N →ₗ[k] P) (A : M →ₗ[k] N) : (∑ i ∈ s, F i) ∘ₗ A = ∑ i ∈ s, F i ∘ₗ A := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]

namespace ParCx

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M] (C : ParCx k M)
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- A product of cocycles is a cocycle of the tensor power. -/
theorem Phi_D (F : ι → M →ₗ[k] k) (hF : ∀ i, F i ∘ₗ C.d = 0) : Phi F ∘ₗ C.D = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, D, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
  refine sum_eq_zero fun l _ => ?_
  change (Phi F ∘ₗ PiTensorProduct.map (C.famD l)) v = 0
  rw [Phi_tmap, Phi_zero _ l]
  · rfl
  · simp only [famD, update_self]
    exact hF l

end ParCx

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)
variable (f : StdM k G →ₗ[k] k) (hf : ∀ h : H, f ∘ₗ ρM k G (h : G) = f)

/-- The conjugates of an invariant cochain of the subgroup, indexed by the cosets. -/
def conjF : G ⧸ H → (StdM k G →ₗ[k] k) :=
  Quotient.lift (fun t : G => f ∘ₗ ρM k G t⁻¹) (by
    intro a b hab
    have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have h1 := hf ⟨(a⁻¹ * b)⁻¹, H.inv_mem hmem⟩
    have h2 : (b⁻¹ : G) = (a⁻¹ * b)⁻¹ * a⁻¹ := by group
    change f ∘ₗ ρM k G a⁻¹ = f ∘ₗ ρM k G b⁻¹
    rw [h2, map_mul]
    change _ = (f ∘ₗ ρM k G ((a⁻¹ * b)⁻¹)) ∘ₗ ρM k G a⁻¹
    rw [h1])

theorem conjF_mk (t : G) : conjF H f hf (t : G ⧸ H) = f ∘ₗ ρM k G t⁻¹ := rfl

theorem conjF_smul (g : G) (q : G ⧸ H) :
    conjF H f hf (g • q) ∘ₗ ρM k G g = conjF H f hf q := by
  induction q using QuotientGroup.induction_on with
  | H t =>
    change (f ∘ₗ ρM k G (g * t)⁻¹) ∘ₗ ρM k G g = f ∘ₗ ρM k G t⁻¹
    rw [LinearMap.comp_assoc]
    congr 1
    change ρM k G (g * t)⁻¹ * ρM k G g = _
    rw [← map_mul]
    congr 1
    group

theorem conjF_one : conjF H f hf ((1 : G) : G ⧸ H) = f := by
  change f ∘ₗ ρM k G (1 : G)⁻¹ = f
  rw [_root_.inv_one, map_one]
  rfl

theorem conjF_d (hcoc : f ∘ₗ dM k G = 0) (q : G ⧸ H) : conjF H f hf q ∘ₗ dM k G = 0 := by
  induction q using QuotientGroup.induction_on with
  | H t =>
    change (f ∘ₗ ρM k G t⁻¹) ∘ₗ dM k G = 0
    have h : ρM k G t⁻¹ ∘ₗ dM k G = dM k G ∘ₗ ρM k G t⁻¹ := ρM_dM t⁻¹
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hcoc, LinearMap.zero_comp]

theorem conjF_P (hodd : f ∘ₗ PM k G 1 = 0) (q : G ⧸ H) : conjF H f hf q ∘ₗ PM k G 1 = 0 := by
  induction q using QuotientGroup.induction_on with
  | H t =>
    change (f ∘ₗ ρM k G t⁻¹) ∘ₗ PM k G 1 = 0
    have h : ρM k G t⁻¹ ∘ₗ PM k G 1 = PM k G 1 ∘ₗ ρM k G t⁻¹ := ρM_PM t⁻¹ 1
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hodd, LinearMap.zero_comp]

variable [Fintype (G ⧸ H)] [LinearOrder (G ⧸ H)]

/-- The conjugate cocycle on the slots in `S` and the augmentation on the other slots. -/
def famN (S : Finset (G ⧸ H)) : G ⧸ H → (StdM k G →ₗ[k] k) :=
  fun q => if q ∈ S then conjF H f hf q else εM k G

/-- The product cocycle attached to a set of cosets. -/
def PhiS (S : Finset (G ⧸ H)) : TP k (G ⧸ H) (StdM k G) →ₗ[k] k := Phi (famN H f hf S)

/-- The `r`-th norm cocycle: the sum over all sets of `r` cosets. -/
def Phir (r : ℕ) : TP k (G ⧸ H) (StdM k G) →ₗ[k] k :=
  ∑ S : Finset (G ⧸ H), if S.card = r then PhiS H f hf S else 0

/-- The part of the norm cocycle avoiding the coset of the subgroup itself. -/
def Psir (r : ℕ) : TP k (G ⧸ H) (StdM k G) →ₗ[k] k :=
  ∑ S : Finset (G ⧸ H), if S.card = r ∧ ((1 : G) : G ⧸ H) ∉ S then PhiS H f hf S else 0

omit [Fintype (G ⧸ H)] in
theorem famN_d (hcoc : f ∘ₗ dM k G = 0) (S : Finset (G ⧸ H)) (q : G ⧸ H) :
    famN H f hf S q ∘ₗ (stdCx k G).d = 0 := by
  unfold famN
  split_ifs
  · exact conjF_d H f hf hcoc q
  · exact (stdCx k G).ε_d

omit [Fintype (G ⧸ H)] in
theorem famN_P (hodd : f ∘ₗ PM k G 1 = 0) (S : Finset (G ⧸ H)) (q : G ⧸ H) :
    famN H f hf S q ∘ₗ (stdCx k G).P 1 = 0 := by
  unfold famN
  split_ifs
  · exact conjF_P H f hf hodd q
  · exact (stdCx k G).ε_P

theorem PhiS_D (hcoc : f ∘ₗ dM k G = 0) (S : Finset (G ⧸ H)) :
    PhiS H f hf S ∘ₗ (stdCx k G).D = 0 :=
  (stdCx k G).Phi_D _ (famN_d H f hf hcoc S)

theorem Phir_D (hcoc : f ∘ₗ dM k G = 0) (r : ℕ) : Phir H f hf r ∘ₗ (stdCx k G).D = 0 := by
  rw [Phir, lsum_comp]
  refine sum_eq_zero fun S _ => ?_
  split_ifs
  · exact PhiS_D H f hf hcoc S
  · exact LinearMap.zero_comp _

theorem Psir_D (hcoc : f ∘ₗ dM k G = 0) (r : ℕ) : Psir H f hf r ∘ₗ (stdCx k G).D = 0 := by
  rw [Psir, lsum_comp]
  refine sum_eq_zero fun S _ => ?_
  split_ifs
  · exact PhiS_D H f hf hcoc S
  · exact LinearMap.zero_comp _

section Action

variable {Γ : Type*} [Group Γ] (t : Triv Γ G)

/-- The permutation action on the cosets of a group mapping to `G`. -/
def cosetPerm : Γ →* Equiv.Perm (G ⧸ H) := (MulAction.toPermHom G (G ⧸ H)).comp t.φ

omit [Fintype (G ⧸ H)] [LinearOrder (G ⧸ H)] in
theorem cosetPerm_apply (γ : Γ) (q : G ⧸ H) : cosetPerm H t γ q = t.φ γ • q := rfl

theorem PhiS_act (hodd : f ∘ₗ PM k G 1 = 0) (γ : Γ) (S : Finset (G ⧸ H)) :
    PhiS H f hf S ∘ₗ (t.tgt (cosetPerm H t)).ρ γ =
      PhiS H f hf (S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding) := by
  have h := (stdCx k G).Phi_act (cosetPerm H t) t.ρm (fun γ a => ρM_PM (t.φ γ) a)
    (famN H f hf S) (famN_P H f hf hodd S) γ
  refine h.trans ?_
  unfold PhiS
  congr 1
  funext q
  have hmem : q ∈ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding ↔ t.φ γ • q ∈ S := by
    rw [mem_map_equiv, MulAction.toPerm_symm_apply, inv_inv]
  by_cases hq : t.φ γ • q ∈ S
  · have hq' : q ∈ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding := hmem.mpr hq
    simp only [famN, cosetPerm_apply, hq, hq', ↓reduceIte]
    exact conjF_smul H f hf (t.φ γ) q
  · have hq' : q ∉ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding := fun h => hq (hmem.mp h)
    simp only [famN, cosetPerm_apply, hq, hq', ↓reduceIte]
    exact εM_ρM (t.φ γ)

theorem Phir_act (hodd : f ∘ₗ PM k G 1 = 0) (r : ℕ) (γ : Γ) :
    Phir H f hf r ∘ₗ (t.tgt (cosetPerm H t)).ρ γ = Phir H f hf r := by
  rw [Phir, lsum_comp]
  rw [← Equiv.sum_comp (Equiv.finsetCongr (MulAction.toPerm (t.φ γ)⁻¹))
    (fun S => if S.card = r then PhiS H f hf S else 0)]
  refine sum_congr rfl fun S _ => ?_
  rw [Equiv.finsetCongr_apply, card_map]
  split_ifs
  · exact PhiS_act H f hf t hodd γ S
  · exact LinearMap.zero_comp _

theorem Psir_act (hodd : f ∘ₗ PM k G 1 = 0)
    (hfix : ∀ γ, t.φ γ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)) (r : ℕ) (γ : Γ) :
    Psir H f hf r ∘ₗ (t.tgt (cosetPerm H t)).ρ γ = Psir H f hf r := by
  rw [Psir, lsum_comp]
  rw [← Equiv.sum_comp (Equiv.finsetCongr (MulAction.toPerm (t.φ γ)⁻¹))
    (fun S => if S.card = r ∧ ((1 : G) : G ⧸ H) ∉ S then PhiS H f hf S else 0)]
  refine sum_congr rfl fun S _ => ?_
  have hmem : ((1 : G) : G ⧸ H) ∈ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding ↔
      ((1 : G) : G ⧸ H) ∈ S := by
    rw [mem_map_equiv, MulAction.toPerm_symm_apply, inv_inv, hfix γ]
  rw [Equiv.finsetCongr_apply, card_map]
  by_cases hc : S.card = r ∧ ((1 : G) : G ⧸ H) ∉ S
  · have hc' : S.card = r ∧
        ((1 : G) : G ⧸ H) ∉ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding :=
      ⟨hc.1, fun h => hc.2 (hmem.mp h)⟩
    rw [ite_eq_left hc, ite_eq_left hc']
    exact PhiS_act H f hf t hodd γ S
  · have hc' : ¬ (S.card = r ∧
        ((1 : G) : G ⧸ H) ∉ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding) :=
      fun h => hc ⟨h.1, fun h' => h.2 (hmem.mpr h')⟩
    rw [ite_eq_right hc, ite_eq_right hc']
    exact LinearMap.zero_comp _

end Action

theorem Phir_zero : Phir H f hf 0 = (stdCx k G).εT := by
  rw [Phir, sum_eq_single ∅]
  · rw [ite_eq_left card_empty]
    rfl
  · intro S _ hS
    rw [ite_eq_right]
    rwa [card_eq_zero]
  · intro h
    exact absurd (mem_univ _) h

theorem Psir_zero : Psir H f hf 0 = (stdCx k G).εT := by
  rw [Psir, sum_eq_single ∅]
  · rw [ite_eq_left ⟨card_empty, notMem_empty _⟩]
    rfl
  · intro S _ hS
    rw [ite_eq_right]
    rintro ⟨h0, -⟩
    exact hS (card_eq_zero.mp h0)
  · intro h
    exact absurd (mem_univ _) h

theorem Psir_card : Psir H f hf (Fintype.card (G ⧸ H)) = 0 := by
  rw [Psir]
  refine sum_eq_zero fun S _ => ?_
  rw [ite_eq_right]
  rintro ⟨hc, hq⟩
  have hS : S = univ := (card_eq_iff_eq_univ S).mp hc
  exact hq (hS ▸ mem_univ _)

theorem PhiS_insert (L : Module.End k (StdM k G)) (hL : εM k G ∘ₗ L = f)
    (S : Finset (G ⧸ H)) (hq : ((1 : G) : G ⧸ H) ∉ S) :
    PhiS H f hf (insert ((1 : G) : G ⧸ H) S) =
      PhiS H f hf S ∘ₗ ParCx.slot ((1 : G) : G ⧸ H) L := by
  unfold PhiS
  rw [ParCx.slot, ParCx.Phi_slot]
  congr 1
  funext q
  by_cases hqq : q = ((1 : G) : G ⧸ H)
  · subst hqq
    rw [update_self]
    simp only [famN, mem_insert_self, ite_true, ite_eq_right hq]
    rw [conjF_one, hL]
  · rw [update_of_ne hqq]
    simp only [famN, mem_insert, hqq, false_or]

/-- Splitting off the slot of the subgroup itself. -/
theorem Phir_succ (L : Module.End k (StdM k G)) (hL : εM k G ∘ₗ L = f) (r : ℕ) :
    Phir H f hf (r + 1) =
      Psir H f hf (r + 1) + Psir H f hf r ∘ₗ ParCx.slot ((1 : G) : G ⧸ H) L := by
  have hsplit : Phir H f hf (r + 1) = Psir H f hf (r + 1) +
      ∑ S : Finset (G ⧸ H),
        if S.card = r + 1 ∧ ((1 : G) : G ⧸ H) ∈ S then PhiS H f hf S else 0 := by
    rw [Phir, Psir, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases hc : S.card = r + 1 <;> by_cases hq : ((1 : G) : G ⧸ H) ∈ S <;> simp [hc, hq]
  have hre : (∑ S : Finset (G ⧸ H),
        if S.card = r + 1 ∧ ((1 : G) : G ⧸ H) ∈ S then PhiS H f hf S else 0) =
      ∑ S : Finset (G ⧸ H), if S.card = r ∧ ((1 : G) : G ⧸ H) ∉ S then
        PhiS H f hf (insert ((1 : G) : G ⧸ H) S) else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fun S => S.erase ((1 : G) : G ⧸ H))
      (fun S => insert ((1 : G) : G ⧸ H) S) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hc, hq⟩ := (mem_filter.mp hS).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [card_erase_of_mem hq, hc]; rfl,
        notMem_erase _ _⟩
    · intro S hS
      obtain ⟨hc, hq⟩ := (mem_filter.mp hS).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [card_insert_of_notMem hq, hc],
        mem_insert_self _ _⟩
    · intro S hS
      exact insert_erase (mem_filter.mp hS).2.2
    · intro S hS
      exact erase_insert (mem_filter.mp hS).2.2
    · intro S hS
      rw [insert_erase (mem_filter.mp hS).2.2]
  rw [hsplit, hre]
  congr 1
  rw [Psir, lsum_comp]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with h
  · exact PhiS_insert H f hf L hL S h.2
  · exact (LinearMap.zero_comp _).symm

end NormA

end OMA.EV

/- The classes of the norm cocycles and their restriction to the subgroup -/

namespace OMA.EV

open CategoryTheory Abelian Function Finset

universe u

noncomputable section NormB

local instance normHasExt (k' G' : Type u) [Field k'] [Group G'] :
    HasExt.{u} (Rep.{u} k' G') :=
  hasExt_of_enoughProjectives.{u} (Rep.{u} k' G')

variable {k G : Type u} [Field k] [Group G] (H : Subgroup G)

theorem coset_one_fixed (h : H) :
    (Triv.ofSubgroup H).φ h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  change (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
  rw [QuotientGroup.eq, mul_one, mul_one]
  exact H.inv_mem h.property

omit [Group G] in
/-- A cochain concentrated in an even degree vanishes on odd simplices. -/
theorem odd_of_degree (f : StdM k G →ₗ[k] k) (a : ℕ) (ha : Even a)
    (hdeg : ∀ m, m ≠ a → f ∘ₗ lofN k G m = 0) : f ∘ₗ PM k G 1 = 0 := by
  refine stdM_ext fun m => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, PM_lof]
  split_ifs with hm
  · have hne : m ≠ a := by
      rintro rfl
      rw [(ZMod.natCast_eq_zero_iff_even).mpr ha] at hm
      exact zero_ne_one hm
    exact congrArg (fun F : Nn k G m →ₗ[k] k => F x) (hdeg m hne)
  · exact map_zero _

variable [Fintype (G ⧸ H)] [LinearOrder (G ⧸ H)]
variable (f : StdM k G →ₗ[k] k) (hf : ∀ h : H, f ∘ₗ ρM k G (h : G) = f)
  (hcoc : f ∘ₗ dM k G = 0) (a : ℕ) (ha : Even a)
  (hdeg : ∀ m, m ≠ a → f ∘ₗ lofN k G m = 0)

/-- The comparison map from the standard resolution of the group to the tensor power indexed by
the cosets. -/
def normΔ : StdM k G →ₗ[k] TP k (G ⧸ H) (StdM k G) :=
  (Triv.self G).Δ (cosetPerm H (Triv.self G))

theorem normΔ_H (h : H) : normΔ (k := k) H ∘ₗ (Triv.ofSubgroup H).ρm h =
    ((Triv.ofSubgroup H).tgt (cosetPerm H (Triv.ofSubgroup H))).ρ h ∘ₗ normΔ H :=
  (Triv.self G).Δ_equivariant (cosetPerm H (Triv.self G)) (h : G)

theorem normΔ_D : (stdCx k G).D ∘ₗ normΔ (k := k) H = normΔ H ∘ₗ dM k G :=
  (Triv.self G).D_Δ (cosetPerm H (Triv.self G))

theorem normΔ_ε : (stdCx k G).εT ∘ₗ normΔ (k := k) H = εM k G :=
  (Triv.self G).ε_Δ (cosetPerm H (Triv.self G))

include hcoc ha hdeg in
theorem Phir_cocycle (r : ℕ) :
    (∀ g : G, (Phir H f hf r ∘ₗ normΔ H) ∘ₗ (Triv.self G).ρm g = Phir H f hf r ∘ₗ normΔ H) ∧
      (Phir H f hf r ∘ₗ normΔ H) ∘ₗ dM k G = 0 :=
  (Triv.self G).cocycle_Δ (cosetPerm H (Triv.self G)) (Phir H f hf r) (Phir_D H f hf hcoc r)
    (Phir_act H f hf (Triv.self G) (odd_of_degree f a ha hdeg) r)

include hcoc ha hdeg in
theorem Psir_cocycle (r : ℕ) :
    (∀ h : H, (Psir H f hf r ∘ₗ normΔ H) ∘ₗ (Triv.ofSubgroup H).ρm h =
      Psir H f hf r ∘ₗ normΔ H) ∧ (Psir H f hf r ∘ₗ normΔ H) ∘ₗ dM k G = 0 := by
  constructor
  · intro h
    rw [LinearMap.comp_assoc, normΔ_H, ← LinearMap.comp_assoc,
      Psir_act H f hf (Triv.ofSubgroup H) (odd_of_degree f a ha hdeg) (coset_one_fixed H) r h]
  · rw [LinearMap.comp_assoc, ← normΔ_D, ← LinearMap.comp_assoc, Psir_D H f hf hcoc r,
      LinearMap.zero_comp]

/-- The class of the `r`-th norm cocycle in a given degree. -/
def normClass (r n : ℕ) : Ext (Rep.trivial k G k) (Rep.trivial k G k) n :=
  (Triv.self G).cls n (Phir H f hf r ∘ₗ normΔ H) (Phir_cocycle H f hf hcoc a ha hdeg r).1
    (Phir_cocycle H f hf hcoc a ha hdeg r).2

/-- The class of the part of the `r`-th norm cocycle avoiding the subgroup's own coset. -/
def quotClass (r n : ℕ) : Ext (Rep.trivial k H k) (Rep.trivial k H k) n :=
  (Triv.ofSubgroup H).cls n (Psir H f hf r ∘ₗ normΔ H) (Psir_cocycle H f hf hcoc a ha hdeg r).1
    (Psir_cocycle H f hf hcoc a ha hdeg r).2

theorem normClass_zero :
    normClass H f hf hcoc a ha hdeg 0 0 = Ext.mk₀ (𝟙 (Rep.trivial k G k)) := by
  have h : Phir H f hf 0 ∘ₗ normΔ H = εM k G := by
    rw [Phir_zero, normΔ_ε]
  exact ((Triv.self G).cls_eq 0 _ _ _ _ _ _ h).trans (Triv.self G).cls_unit

theorem quotClass_zero :
    quotClass H f hf hcoc a ha hdeg 0 0 = Ext.mk₀ (𝟙 (Rep.trivial k H k)) := by
  have h : Psir H f hf 0 ∘ₗ normΔ H = εM k G := by
    rw [Psir_zero, normΔ_ε]
  exact ((Triv.ofSubgroup H).cls_eq 0 _ _ _ _ _ _ h).trans (Triv.ofSubgroup H).cls_unit

theorem quotClass_card (n : ℕ) :
    quotClass H f hf hcoc a ha hdeg (Fintype.card (G ⧸ H)) n = 0 := by
  have h : Psir H f hf (Fintype.card (G ⧸ H)) ∘ₗ normΔ H = 0 := by
    rw [Psir_card, LinearMap.zero_comp]
  exact ((Triv.ofSubgroup H).cls_eq n _ _ _ _ (fun γ => LinearMap.zero_comp _)
    (LinearMap.zero_comp _) h).trans ((Triv.ofSubgroup H).cls_zero n _ _)

/-- The restriction of a norm class splits off the factor contributed by the subgroup's own
coset. -/
theorem res_normClass (r n m : ℕ) (hn : a + m = n) :
    (normClass H f hf hcoc a ha hdeg (r + 1) n).mapExactFunctor (Rep.resFunctor H.subtype) =
      quotClass H f hf hcoc a ha hdeg (r + 1) n +
        ((Triv.ofSubgroup H).cls a f hf hcoc).comp (quotClass H f hf hcoc a ha hdeg r m) hn := by
  let tH := Triv.ofSubgroup H
  let πH := cosetPerm H tH
  let q₀ : G ⧸ H := ((1 : G) : G ⧸ H)
  have hodd := odd_of_degree f a ha hdeg
  have ha0 : ((a : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr ha
  have hLP : ∀ a', tH.lf f * (stdCx k G).P a' = (stdCx k G).P a' * tH.lf f := fun a' => by
    have h := tH.lf_PM f a hdeg a'
    rw [ha0, add_zero] at h
    exact h
  have hLd : tH.lf f * (stdCx k G).d = (stdCx k G).d * tH.lf f := (tH.dM_lf f hf hcoc).symm
  have hLε : εM k G ∘ₗ tH.lf f = f := tH.εM_lf f hf
  have hD : ParCx.slot q₀ (tH.lf f) * (stdCx k G).D = (stdCx k G).D * ParCx.slot q₀ (tH.lf f) :=
    (stdCx k G).slot_D q₀ (tH.lf f) hLd (fun _ => (stdCx k G).κ_comm (tH.lf f) hLP)
  have heq : ∀ h, (tH.tgt πH).ρ h * ParCx.slot q₀ (tH.lf f) =
      ParCx.slot q₀ (tH.lf f) * (tH.tgt πH).ρ h := fun h =>
    (stdCx k G).act_slot πH tH.ρm (fun γ a => ρM_PM (tH.φ γ) a) h q₀ (coset_one_fixed H h)
      (tH.lf f) hLP (tH.lf_equivariant f h).symm
  obtain ⟨w, hw, hcw⟩ := tH.slot_cobound πH (normΔ H) (normΔ_H H) (normΔ_D H) (normΔ_ε H) q₀
    (coset_one_fixed H) f hf hcoc hD heq (Psir H f hf r) (Psir_D H f hf hcoc r)
    (Psir_act H f hf tH hodd (coset_one_fixed H) r)
  have hsplit : Phir H f hf (r + 1) ∘ₗ normΔ H =
      (Psir H f hf (r + 1) ∘ₗ normΔ H + (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) +
        w ∘ₗ dM k G := by
    rw [Phir_succ H f hf (tH.lf f) hLε r, LinearMap.add_comp, LinearMap.comp_assoc, hcw,
      LinearMap.comp_assoc, add_assoc]
  have hP := Psir_cocycle H f hf hcoc a ha hdeg
  have hinv2 : ∀ h : H, ((Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) ∘ₗ tH.ρm h =
      (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f := tH.lf_comp_inv f _ (hP r).1
  have hcoc2 : ((Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) ∘ₗ dM k G = 0 :=
    tH.lf_comp_coc f _ hf hcoc (hP r).2
  have hinv3 : ∀ h : H, (Psir H f hf (r + 1) ∘ₗ normΔ H +
      (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) ∘ₗ tH.ρm h =
      Psir H f hf (r + 1) ∘ₗ normΔ H + (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f := fun h => by
    rw [LinearMap.add_comp, (hP (r + 1)).1 h, hinv2 h]
  have hcoc3 : (Psir H f hf (r + 1) ∘ₗ normΔ H +
      (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) ∘ₗ dM k G = 0 := by
    rw [LinearMap.add_comp, (hP (r + 1)).2, hcoc2, add_zero]
  have hG := Phir_cocycle H f hf hcoc a ha hdeg (r + 1)
  have step1 : (normClass H f hf hcoc a ha hdeg (r + 1) n).mapExactFunctor
      (Rep.resFunctor H.subtype) =
      tH.cls n (Phir H f hf (r + 1) ∘ₗ normΔ H) (fun h => hG.1 (h : G)) hG.2 :=
    res_cls H n _ hG.1 hG.2
  have step2 : tH.cls n (Phir H f hf (r + 1) ∘ₗ normΔ H) (fun h => hG.1 (h : G)) hG.2 =
      tH.cls n (Psir H f hf (r + 1) ∘ₗ normΔ H + (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f)
        hinv3 hcoc3 :=
    tH.cls_congr n _ _ w _ _ hinv3 hcoc3 hw hsplit
  have step3 := tH.cls_add n (Psir H f hf (r + 1) ∘ₗ normΔ H)
    ((Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) (hP (r + 1)).1 (hP (r + 1)).2 hinv2 hcoc2
    hinv3 hcoc3
  have step4 := tH.cls_comp a m n hn f (Psir H f hf r ∘ₗ normΔ H) hf hcoc (hP r).1 (hP r).2
    hdeg hinv2 hcoc2
  rw [step1, step2, step3, ← step4]
  rfl

end NormB

end OMA.EV
