/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.WhitneyTransformations
public import LeanPool.WhitneyTwoIsomorphism.Graphes.SignedCircuitsCocircuits

/-!
# Whitney transformations and circuit invariance
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

section WhitneySupport

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem whitney_forest_iff_no_integral_cycle [Finite V] (G : Network V E)
    (S : Finset E) :
    G.IsEdgeForest S ↔
      ∀ x : E → ℤ, x ∈ G.intCycleLattice →
        (∀ e ∉ S, x e = 0) → x = 0 := by
  let := Fintype.ofFinite V
  constructor
  · intro h x hx hs
    exact intCycle_eq_zero_of_forest_support G S h x hx hs
  · intro h
    by_contra hf
    obtain ⟨C, hCS, hC⟩ := exists_circuit_subset_of_not_forest G S hf
    obtain ⟨e, he⟩ := D1_circuit_nonempty G hC
    obtain ⟨x, hx, hxe, hsup⟩ := D3_exists_signed_circuit G hC he
    have hz : x = 0 := h x hx.1 (by
      intro f hf
      by_contra hn
      exact hf (hCS ((hsup f).mp hn)))
    have hh := congrFun hz e
    change x e = 0 at hh
    omega

end WhitneySupport

section WhitneyTransport

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E] [DecidableEq E]

omit [Fintype V] [Fintype W] in
theorem whitney_forest_of_cycle_transport [Finite V] [Finite W] (G : Network V E)
    (H : Network W E)
    (h : ∀ x : E → ℤ, x ∈ H.intCycleLattice →
      ∃ y : E → ℤ, y ∈ G.intCycleLattice ∧
        ∀ e, y e = 0 ↔ x e = 0)
    (S : Finset E) (hS : G.IsEdgeForest S) : H.IsEdgeForest S := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  apply (whitney_forest_iff_no_integral_cycle H S).mpr
  intro x hx hs
  obtain ⟨y, hy, hxy⟩ := h x hx
  have hz := intCycle_eq_zero_of_forest_support G S hS y hy
    (fun e he => (hxy e).mpr (hs e he))
  funext e
  exact (hxy e).mp (congrFun hz e)

omit [Fintype V] [Fintype W] [Fintype E] in
theorem whitney_circuit_of_forest_iff (G : Network V E)
    (H : Network W E)
    (h : ∀ S : Finset E, G.IsEdgeForest S ↔ H.IsEdgeForest S)
    (C : Finset E) : IsCircuit G C ↔ IsCircuit H C := by
  simp only [IsCircuit, h]

end WhitneyTransport

open scoped BigOperators Matrix

section WhitneyBalance

variable {V E : Type*} [Fintype V] [Fintype E]

theorem whitney_sum_balance (G : Network V E) (x : E → ℤ) :
    (∑ v : V, (G.incidence ℤ *ᵥ x) v) = 0 := by
  classical
  change (∑ v : V, ∑ e : E, G.incidence ℤ v e * x e) = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.sum_mul, G.incidence_column_sum, zero_mul]

end WhitneyBalance

section WhitneyContacts

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem whitney_one_contact_balance [Finite V] (G : Network V E)
    (x : E → ℤ) (a : V)
    (h : ∀ v, v ≠ a → (G.incidence ℤ *ᵥ x) v = 0) :
    (G.incidence ℤ *ᵥ x) a = 0 := by
  classical
  let := Fintype.ofFinite V
  have hs := whitney_sum_balance G x
  rw [Finset.sum_eq_single a] at hs
  · exact hs
  · intro v _ hv
    exact h v hv
  · simp

omit [Fintype V] in
theorem whitney_two_contact_balance [Finite V] (G : Network V E)
    (x : E → ℤ) (a b : V) (hab : a ≠ b)
    (h : ∀ v, v ≠ a → v ≠ b → (G.incidence ℤ *ᵥ x) v = 0) :
    (G.incidence ℤ *ᵥ x) a + (G.incidence ℤ *ᵥ x) b = 0 := by
  classical
  let := Fintype.ofFinite V
  have hs := whitney_sum_balance G x
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset V))
    (fun v => (G.incidence ℤ *ᵥ x) v) (Finset.mem_univ a)
  have hb : (∑ v ∈ (Finset.univ : Finset V).erase a,
      (G.incidence ℤ *ᵥ x) v) = (G.incidence ℤ *ᵥ x) b := by
    apply Finset.sum_eq_single b
    · intro v hv hvb
      exact h v (Finset.mem_erase.mp hv).1 hvb
    · intro hn
      exact (hn (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)).elim
  rw [hb, hs] at he
  omega

end WhitneyContacts
section WhitneyIdentificationBalance

variable {V E : Type*} [DecidableEq V] [Fintype E]

omit [Fintype E] in
theorem whitneyIdentify_incidence_other (G : Network V E)
    (a b : V) (hab : a ≠ b) (v : V)
    (hva : v ≠ a) (hvb : v ≠ b) (e : E) :
    (whitneyIdentify G a b hab).incidence ℤ ⟨v, hvb⟩ e =
      G.incidence ℤ v e := by
  classical
  have hp (w : V) :
      whitneyIdentifyVertex a b hab w = (⟨v, hvb⟩ : {z : V // z ≠ b}) ↔
        w = v := by
    by_cases hw : w = b
    · simp [whitneyIdentifyVertex, hw, Subtype.ext_iff, Ne.symm hva, Ne.symm hvb]
    · simp [whitneyIdentifyVertex, hw, Subtype.ext_iff]
  simp only [Network.incidence, Matrix.of_apply, whitneyIdentify, hp]
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [ht, hh]

theorem whitneyIdentify_balance_other (G : Network V E)
    (a b : V) (hab : a ≠ b) (v : V)
    (hva : v ≠ a) (hvb : v ≠ b) (x : E → ℤ) :
    ((whitneyIdentify G a b hab).incidence ℤ *ᵥ x) ⟨v, hvb⟩ =
      (G.incidence ℤ *ᵥ x) v := by
  change (∑ e : E, (whitneyIdentify G a b hab).incidence ℤ ⟨v, hvb⟩ e * x e) =
    ∑ e : E, G.incidence ℤ v e * x e
  simp only [whitneyIdentify_incidence_other G a b hab v hva hvb]

end WhitneyIdentificationBalance

section WhitneyMergedBalance

variable {V E : Type*} [DecidableEq V] [Fintype E]

omit [Fintype E] in
theorem whitneyIdentify_incidence_merged (G : Network V E)
    (a b : V) (hab : a ≠ b) (e : E) :
    (whitneyIdentify G a b hab).incidence ℤ ⟨a, hab⟩ e =
      G.incidence ℤ a e + G.incidence ℤ b e := by
  classical
  have hp (w : V) :
      whitneyIdentifyVertex a b hab w = (⟨a, hab⟩ : {z : V // z ≠ b}) ↔
        w = a ∨ w = b := by
    by_cases hw : w = b
    · simp [whitneyIdentifyVertex, hw]
    · simp [whitneyIdentifyVertex, hw, Subtype.ext_iff]
  simp only [Network.incidence, Matrix.of_apply, whitneyIdentify, hp]
  by_cases hta : G.tail e = a <;> by_cases htb : G.tail e = b <;>
    by_cases hha : G.head e = a <;> by_cases hhb : G.head e = b <;>
    simp_all [Ne.symm hab]

theorem whitneyIdentify_balance_merged (G : Network V E)
    (a b : V) (hab : a ≠ b) (x : E → ℤ) :
    ((whitneyIdentify G a b hab).incidence ℤ *ᵥ x) ⟨a, hab⟩ =
      (G.incidence ℤ *ᵥ x) a + (G.incidence ℤ *ᵥ x) b := by
  change (∑ e : E, (whitneyIdentify G a b hab).incidence ℤ ⟨a, hab⟩ e * x e) =
    (∑ e : E, G.incidence ℤ a e * x e) + (∑ e : E, G.incidence ℤ b e * x e)
  simp only [whitneyIdentify_incidence_merged, add_mul, Finset.sum_add_distrib]

end WhitneyMergedBalance

section WhitneyStableBalance

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem whitney_sum_balance_stable (G : Network V E)
    (S : Finset V) (x : E → ℤ)
    (hS : ∀ e : E, G.tail e ∈ S ↔ G.head e ∈ S) :
    (∑ v ∈ S, (G.incidence ℤ *ᵥ x) v) = 0 := by
  classical
  change (∑ v ∈ S, ∑ e : E, G.incidence ℤ v e * x e) = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.sum_mul]
  have hz : (∑ v ∈ S, G.incidence ℤ v e) = 0 := by
    simp only [Network.incidence, Matrix.of_apply, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases ht : G.tail e ∈ S
    · have hh := (hS e).mp ht
      simp [ht, hh]
    · have hh : G.head e ∉ S := fun h => ht ((hS e).mpr h)
      simp [ht, hh]
  rw [hz, zero_mul]

end WhitneyStableBalance

section WhitneyIdentificationCycles

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] in
theorem whitneyIdentify_cycle_iff (G : Network V E)
    (a b : V) (hab : a ≠ b) (S : Finset V)
    (ha : a ∈ S) (hb : b ∉ S)
    (hS : ∀ e : E, G.tail e ∈ S ↔ G.head e ∈ S)
    (x : E → ℤ) :
    x ∈ (whitneyIdentify G a b hab).intCycleLattice ↔
      x ∈ G.intCycleLattice := by
  classical
  constructor
  · intro hx
    have hx0 : (whitneyIdentify G a b hab).incidence ℤ *ᵥ x = 0 :=
      LinearMap.mem_ker.mp hx
    have ho (v : V) (hva : v ≠ a) (hvb : v ≠ b) :
        (G.incidence ℤ *ᵥ x) v = 0 := by
      rw [← whitneyIdentify_balance_other G a b hab v hva hvb x]
      rw [hx0]
      rfl
    have hm := whitneyIdentify_balance_merged G a b hab x
    rw [hx0] at hm
    change 0 = _ at hm
    have hs := whitney_sum_balance_stable G S x hS
    rw [Finset.sum_eq_single a] at hs
    · apply LinearMap.mem_ker.mpr
      funext v
      change (G.incidence ℤ *ᵥ x) v = 0
      by_cases hva : v = a
      · simpa [hva] using hs
      · by_cases hvb : v = b
        · subst v
          omega
        · exact ho v hva hvb
    · intro v hv hva
      exact ho v hva (fun h => hb (h ▸ hv))
    · exact fun h => (h ha).elim
  · intro hx
    have hx0 : G.incidence ℤ *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    apply LinearMap.mem_ker.mpr
    funext v
    change ((whitneyIdentify G a b hab).incidence ℤ *ᵥ x) v = 0
    by_cases hva : v.val = a
    · have hv : v = ⟨a, hab⟩ := Subtype.ext hva
      rw [hv, whitneyIdentify_balance_merged, hx0]
      rfl
    · have hv : v = ⟨v.val, v.property⟩ := rfl
      rw [hv, whitneyIdentify_balance_other G a b hab v.val hva v.property x, hx0]
      rfl

end WhitneyIdentificationCycles

section WhitneyIdentificationInvariance

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype E] [Fintype V] in
theorem whitneyIdentify_forest_iff [Finite E] [Finite V] (G : Network V E)
    (a b : V) (hab : a ≠ b) (S : Finset V)
    (ha : a ∈ S) (hb : b ∉ S)
    (hS : ∀ e : E, G.tail e ∈ S ↔ G.head e ∈ S)
    (T : Finset E) :
    (whitneyIdentify G a b hab).IsEdgeForest T ↔ G.IsEdgeForest T := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite V
  rw [whitney_forest_iff_no_integral_cycle, whitney_forest_iff_no_integral_cycle]
  simp only [whitneyIdentify_cycle_iff G a b hab S ha hb hS]

omit [Fintype E] [Fintype V] in
theorem whitneyIdentify_circuit_iff [Finite E] [Finite V] (G : Network V E)
    (a b : V) (hab : a ≠ b) (S : Finset V)
    (ha : a ∈ S) (hb : b ∉ S)
    (hS : ∀ e : E, G.tail e ∈ S ↔ G.head e ∈ S)
    (C : Finset E) :
    IsCircuit (whitneyIdentify G a b hab) C ↔ IsCircuit G C := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite V
  exact whitney_circuit_of_forest_iff _ _
    (whitneyIdentify_forest_iff G a b hab S ha hb hS) C

end WhitneyIdentificationInvariance

section WhitneyDistinctComponents

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem whitney_component_stable [Finite V] (G : Network V E)
    (a b : V) (hab : ¬ G.Reaches a b) :
    ∃ S : Finset V, a ∈ S ∧ b ∉ S ∧
      (∀ e : E, G.tail e ∈ S ↔ G.head e ∈ S) := by
  classical
  let := Fintype.ofFinite V
  refine ⟨Finset.univ.filter (fun v => G.Reaches a v), ?_, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hab
  · intro e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact Relation.ReflTransGen.tail h (Or.inl ⟨e, rfl, rfl⟩)
    · intro h
      exact Relation.ReflTransGen.tail h (Or.inr ⟨e, rfl, rfl⟩)

omit [Fintype E] [Fintype V] in
/-- Whitney identification of vertices in distinct connected components preserves circuits. -/
theorem whitneyIdentify_distinctComponents_circuit [Finite E] [Finite V] (G : Network V E)
    (a b : V) (hne : a ≠ b) (hab : ¬ G.Reaches a b)
    (C : Finset E) :
    IsCircuit (whitneyIdentify G a b hne) C ↔ IsCircuit G C := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite V
  obtain ⟨S, ha, hb, hS⟩ := whitney_component_stable G a b hab
  exact whitneyIdentify_circuit_iff G a b hne S ha hb hS C

end WhitneyDistinctComponents
section WhitneySplitting

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype E] [Fintype V] in
theorem whitneySplit_circuit [Finite E] [Finite V] (a b : V) (hne : a ≠ b)
    (G : Network {v : V // v ≠ b} E) (H : Network V E)
    (h : whitneyIsSplit G H a hne) (C : Finset E) :
    IsCircuit H C ↔ IsCircuit G C := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite V
  obtain ⟨hc, hg⟩ := h
  rw [← hg]
  exact (whitneyIdentify_distinctComponents_circuit H a b hne hc C).symm

end WhitneySplitting
section WhitneySignedTransport

variable {E F : Type*}

/-- Keep the coefficients of the first piece and negate those of the second. -/
def whitneyFlip (x : E ⊕ F → ℤ) : E ⊕ F → ℤ :=
  signedEdgeEquiv (Sum.elim (fun _ => false) (fun _ => true)) x

theorem whitneyFlip_inl (x : E ⊕ F → ℤ) (e : E) :
    whitneyFlip x (Sum.inl e) = x (Sum.inl e) := rfl

theorem whitneyFlip_inr (x : E ⊕ F → ℤ) (f : F) :
    whitneyFlip x (Sum.inr f) = -x (Sum.inr f) := rfl

theorem whitneyFlip_involutive : Function.Involutive
    (whitneyFlip : (E ⊕ F → ℤ) → (E ⊕ F → ℤ)) := by
  exact signedEdgeEquiv_involutive _

theorem whitneyFlip_zero_iff (x : E ⊕ F → ℤ) (e : E ⊕ F) :
    whitneyFlip x e = 0 ↔ x e = 0 := by
  cases e <;> simp [whitneyFlip, signedEdgeEquiv_apply]

end WhitneySignedTransport
section WhitneyGlueBalance

variable {A B E F : Type*} [DecidableEq B] [Fintype E] [Fintype F]

theorem whitneyGlue_balance_formula (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (x : E ⊕ F → ℤ)
    (v : WhitneyGluedVertices (A := A) b₀ b₁) :
    ((whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ *ᵥ x) v =
      (∑ e : E, (whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ v (Sum.inl e) * x (Sum.inl e)) +
      (∑ f : F, (whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ v (Sum.inr f) * x (Sum.inr f)) := by
  classical
  change (∑ e : E ⊕ F, (whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ v e * x e) = _
  rw [Fintype.sum_sum_type]

theorem whitneyGlue_balance_left_other (P : Network A E) (Q : Network B F)
    (a₀ a₁ a : A) (b₀ b₁ : B) (hb : b₀ ≠ b₁)
    (h₀ : a ≠ a₀) (h₁ : a ≠ a₁) (x : E ⊕ F → ℤ) :
    ((whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ *ᵥ x) (Sum.inl a) =
      (P.incidence ℤ *ᵥ (fun e => x (Sum.inl e))) a := by
  classical
  rw [whitneyGlue_balance_formula]
  have hp (v : B) : whitneyGlueRight a₀ a₁ b₀ b₁ v ≠ Sum.inl a := by
    intro h
    rcases (whitneyGlueRight_inl_iff a₀ a₁ a b₀ b₁ v hb).mp h with h | h
    · exact h₀ h.2.symm
    · exact h₁ h.2.symm
  change _ = ∑ e : E, P.incidence ℤ a e * x (Sum.inl e)
  simp [Network.incidence, whitneyGlue, hp]

theorem whitneyGlue_balance_right_other (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (x : E ⊕ F → ℤ)
    (v : {z : B // z ≠ b₀ ∧ z ≠ b₁}) :
    ((whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ *ᵥ x) (Sum.inr v) =
      (Q.incidence ℤ *ᵥ (fun f => x (Sum.inr f))) v.val := by
  classical
  rw [whitneyGlue_balance_formula]
  change _ = ∑ f : F, Q.incidence ℤ v.val f * x (Sum.inr f)
  simp only [Network.incidence, Matrix.of_apply, whitneyGlue, Sum.elim_inl, Sum.elim_inr,
    Sum.inl_ne_inr, ite_false, sub_self, zero_mul, Finset.sum_const_zero, zero_add,
    whitneyGlueRight_inr_iff]
  apply Finset.sum_congr rfl
  intro f _
  by_cases ht : Q.tail f = v.val <;> by_cases hh : Q.head f = v.val <;> simp [ht, hh]

end WhitneyGlueBalance

section WhitneyContactBalance

variable {A B E F : Type*} [DecidableEq B] [Fintype E] [Fintype F]

theorem whitneyGlue_balance_contact₀ (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x : E ⊕ F → ℤ) :
    ((whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ *ᵥ x) (Sum.inl a₀) =
      (P.incidence ℤ *ᵥ (fun e => x (Sum.inl e))) a₀ +
      (Q.incidence ℤ *ᵥ (fun f => x (Sum.inr f))) b₀ := by
  classical
  rw [whitneyGlue_balance_formula]
  have hp (v : B) : whitneyGlueRight a₀ a₁ b₀ b₁ v = Sum.inl a₀ ↔ v = b₀ := by
    rw [whitneyGlueRight_inl_iff a₀ a₁ a₀ b₀ b₁ v hb]
    simp [Ne.symm ha]
  change _ = (∑ e : E, P.incidence ℤ a₀ e * x (Sum.inl e)) +
    (∑ f : F, Q.incidence ℤ b₀ f * x (Sum.inr f))
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp [Network.incidence, whitneyGlue]
  · apply Finset.sum_congr rfl
    intro f _
    by_cases ht : Q.tail f = b₀ <;> by_cases hh : Q.head f = b₀ <;>
      simp [Network.incidence, whitneyGlue, hp, ht, hh]

theorem whitneyGlue_balance_contact₁ (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x : E ⊕ F → ℤ) :
    ((whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ *ᵥ x) (Sum.inl a₁) =
      (P.incidence ℤ *ᵥ (fun e => x (Sum.inl e))) a₁ +
      (Q.incidence ℤ *ᵥ (fun f => x (Sum.inr f))) b₁ := by
  classical
  rw [whitneyGlue_balance_formula]
  have hp (v : B) : whitneyGlueRight a₀ a₁ b₀ b₁ v = Sum.inl a₁ ↔ v = b₁ := by
    rw [whitneyGlueRight_inl_iff a₀ a₁ a₁ b₀ b₁ v hb]
    simp [ha]
  change _ = (∑ e : E, P.incidence ℤ a₁ e * x (Sum.inl e)) +
    (∑ f : F, Q.incidence ℤ b₁ f * x (Sum.inr f))
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp [Network.incidence, whitneyGlue]
  · apply Finset.sum_congr rfl
    intro f _
    by_cases ht : Q.tail f = b₁ <;> by_cases hh : Q.head f = b₁ <;>
      simp [Network.incidence, whitneyGlue, hp, ht, hh]

end WhitneyContactBalance

section WhitneyGlueCycles

variable {A B E F : Type*} [DecidableEq B] [Fintype E] [Fintype F]

theorem whitneyGlue_cycle_iff (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x : E ⊕ F → ℤ) :
    x ∈ (whitneyGlue P Q a₀ a₁ b₀ b₁).intCycleLattice ↔
      (∀ a : A, a ≠ a₀ → a ≠ a₁ →
        (P.incidence ℤ *ᵥ (fun e => x (Sum.inl e))) a = 0) ∧
      (∀ b : B, b ≠ b₀ → b ≠ b₁ →
        (Q.incidence ℤ *ᵥ (fun f => x (Sum.inr f))) b = 0) ∧
      ((P.incidence ℤ *ᵥ (fun e => x (Sum.inl e))) a₀ +
        (Q.incidence ℤ *ᵥ (fun f => x (Sum.inr f))) b₀ = 0) ∧
      ((P.incidence ℤ *ᵥ (fun e => x (Sum.inl e))) a₁ +
        (Q.incidence ℤ *ᵥ (fun f => x (Sum.inr f))) b₁ = 0) := by
  classical
  constructor
  · intro hx
    have hz : (whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ *ᵥ x = 0 :=
      LinearMap.mem_ker.mp hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a h₀ h₁
      have hv := congrFun hz (Sum.inl a)
      rw [whitneyGlue_balance_left_other P Q a₀ a₁ a b₀ b₁ hb h₀ h₁ x] at hv
      exact hv
    · intro b h₀ h₁
      have hv := congrFun hz (Sum.inr ⟨b, h₀, h₁⟩)
      rw [whitneyGlue_balance_right_other] at hv
      exact hv
    · have hv := congrFun hz (Sum.inl a₀)
      rw [whitneyGlue_balance_contact₀ P Q a₀ a₁ b₀ b₁ ha hb x] at hv
      exact hv
    · have hv := congrFun hz (Sum.inl a₁)
      rw [whitneyGlue_balance_contact₁ P Q a₀ a₁ b₀ b₁ ha hb x] at hv
      exact hv
  · rintro ⟨hP, hQ, hc₀, hc₁⟩
    apply LinearMap.mem_ker.mpr
    change (whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ *ᵥ x = 0
    funext v
    change ((whitneyGlue P Q a₀ a₁ b₀ b₁).incidence ℤ *ᵥ x) v = 0
    cases v with
    | inl a =>
      by_cases h₀ : a = a₀
      · subst a
        rw [whitneyGlue_balance_contact₀ P Q a₀ a₁ b₀ b₁ ha hb x]
        exact hc₀
      · by_cases h₁ : a = a₁
        · subst a
          rw [whitneyGlue_balance_contact₁ P Q a₀ a₁ b₀ b₁ ha hb x]
          exact hc₁
        · rw [whitneyGlue_balance_left_other P Q a₀ a₁ a b₀ b₁ hb h₀ h₁ x]
          exact hP a h₀ h₁
    | inr b =>
      rw [whitneyGlue_balance_right_other]
      exact hQ b.val b.property.1 b.property.2

end WhitneyGlueCycles
section WhitneyTwistCycles

variable {A B E F : Type*} [DecidableEq B] [Fintype B] [Fintype E] [Fintype F]

omit [Fintype B] in
theorem whitneyFlip_cycle [Finite B] (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x : E ⊕ F → ℤ)
    (hx : x ∈ (whitneyGlue P Q a₀ a₁ b₀ b₁).intCycleLattice) :
    whitneyFlip x ∈ (whitneyGlue P Q a₁ a₀ b₀ b₁).intCycleLattice := by
  classical
  let := Fintype.ofFinite B
  obtain ⟨hP, hQ, hc₀, hc₁⟩ :=
    (whitneyGlue_cycle_iff P Q a₀ a₁ b₀ b₁ ha hb x).mp hx
  have hs := whitney_two_contact_balance Q (fun f => x (Sum.inr f)) b₀ b₁ hb hQ
  apply (whitneyGlue_cycle_iff P Q a₁ a₀ b₀ b₁ (Ne.symm ha) hb (whitneyFlip x)).mpr
  simp only [whitneyFlip_inl, whitneyFlip_inr]
  have hn : (fun f : F => -x (Sum.inr f)) = -(fun f : F => x (Sum.inr f)) := rfl
  simp only [hn, Matrix.mulVec_neg, Pi.neg_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a h₁ h₀
    exact hP a h₀ h₁
  · intro b h₀ h₁
    rw [hQ b h₀ h₁, neg_zero]
  · linarith only [hc₁, hs]
  · linarith only [hc₀, hs]

omit [Fintype B] in
theorem whitneyFlip_cycle_iff [Finite B] (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x : E ⊕ F → ℤ) :
    x ∈ (whitneyDirect P Q a₀ a₁ b₀ b₁).intCycleLattice ↔
      whitneyFlip x ∈ (whitneyCrossed P Q a₀ a₁ b₀ b₁).intCycleLattice := by
  let := Fintype.ofFinite B
  constructor
  · intro hx
    exact whitneyFlip_cycle P Q a₀ a₁ b₀ b₁ ha hb x hx
  · intro hx
    have hy := whitneyFlip_cycle P Q a₁ a₀ b₀ b₁ (Ne.symm ha) hb (whitneyFlip x) hx
    rw [whitneyFlip_involutive x] at hy
    exact hy

end WhitneyTwistCycles

section WhitneyTwistInvariance

variable {A B E F : Type*} [Fintype A] [Fintype B]
  [DecidableEq B] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

omit [Fintype A] [Fintype B] [Fintype E] [Fintype F] in
theorem whitneyTwist_forest_iff [Finite A] [Finite B] [Finite E] [Finite F] (P : Network A E) (Q :
    Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (S : Finset (E ⊕ F)) :
    (whitneyDirect P Q a₀ a₁ b₀ b₁).IsEdgeForest S ↔
      (whitneyCrossed P Q a₀ a₁ b₀ b₁).IsEdgeForest S := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let : Fintype {v : B // v ≠ b₀ ∧ v ≠ b₁} := Fintype.ofFinite _
  constructor
  · intro hS
    apply whitney_forest_of_cycle_transport
      (whitneyDirect P Q a₀ a₁ b₀ b₁)
      (whitneyCrossed P Q a₀ a₁ b₀ b₁) _ S hS
    intro x hx
    refine ⟨whitneyFlip x, ?_, whitneyFlip_zero_iff x⟩
    exact whitneyFlip_cycle P Q a₁ a₀ b₀ b₁ (Ne.symm ha) hb x hx
  · intro hS
    apply whitney_forest_of_cycle_transport
      (whitneyCrossed P Q a₀ a₁ b₀ b₁)
      (whitneyDirect P Q a₀ a₁ b₀ b₁) _ S hS
    intro x hx
    exact ⟨whitneyFlip x, whitneyFlip_cycle P Q a₀ a₁ b₀ b₁ ha hb x hx,
      whitneyFlip_zero_iff x⟩

omit [Fintype A] [Fintype B] [Fintype E] [Fintype F] in
/-- Whitney twisting preserves the historical circuits. -/
theorem whitneyTwist_circuit_iff [Finite A] [Finite B] [Finite E] [Finite F] (P : Network A E) (Q
    : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (C : Finset (E ⊕ F)) :
    IsCircuit (whitneyDirect P Q a₀ a₁ b₀ b₁) C ↔
      IsCircuit (whitneyCrossed P Q a₀ a₁ b₀ b₁) C := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let : Fintype {v : B // v ≠ b₀ ∧ v ≠ b₁} := Fintype.ofFinite _
  exact whitney_circuit_of_forest_iff
    (whitneyDirect P Q a₀ a₁ b₀ b₁)
    (whitneyCrossed P Q a₀ a₁ b₀ b₁)
    (whitneyTwist_forest_iff P Q a₀ a₁ b₀ b₁ ha hb) C

end WhitneyTwistInvariance

end Theorie.Reseaux
