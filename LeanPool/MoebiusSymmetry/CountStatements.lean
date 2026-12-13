/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.SharpStatements

/-!
# Frozen statements, milestone M2 (Theorem 4 of the note, `main`)

Frozen on 2026-12-11 (commit 6f88b3b), before any proof. The statements and the
definitions above the helpers are unchanged since; only proof bodies and the helper
lemmas in namespace `MoebiusSymmetry.Count` were added, the same day.
Rule 5 of `ONBOARDING_PROMPT.md`: a
frozen statement that turns out false is dropped and reported, never silently
edited.

What is cited, not formalized: the reduction of the note's proof to normal forms.
That is, Klein's classification of finite Möbius groups, the conjugation of an
element of order `N` to `z ↦ ζ z`, and the normality of `⟨z ↦ ζ z⟩` in `F`,
which together give that every element of `F` has one of the four forms
`z ↦ a z`, `a / z`, `a z̄`, `a / z̄`. Here this is the hypothesis `hforms`.

As in M1, the step "a map preserving the curve transforms `P` into a multiple
of itself" is a hypothesis (`hrot`, `hanti`), not a theorem.

* `theorem4_short` (Theorem 4(1), group-theoretic part): if the holomorphic part
  `H` has index at most `2` in the finite group `F` and is cyclic or dihedral with
  all element orders at most `N`, then `|F| ≤ 4N`.
* `theorem4_long` (Theorem 4(2)): for a finite set `F` of normal-form maps of the
  sphere, closed under composition, containing `z ↦ ζ z` with `ζ` primitive of
  order `N > n`, and whose rotations have order at most `N`: `N` is even,
  `N ≤ 2n - 2` and `|F| ≤ 2N ≤ 4n - 4`.
-/

@[expose] public section

namespace MoebiusSymmetry

open MvPolynomial
open CurveSymmetry (BPoly rotate Sphere sphereDilationPerm sphereInversionPerm)

/-- `z ↦ a z` on the sphere. -/
noncomputable def rotMap (a : ℂˣ) : Equiv.Perm Sphere :=
  sphereDilationPerm a a.ne_zero

/-- `z ↦ a / z` on the sphere. -/
noncomputable def invMap (a : ℂˣ) : Equiv.Perm Sphere :=
  sphereInversionPerm a a.ne_zero

/-- `z ↦ a z̄` on the sphere. -/
noncomputable def conjRotMap (a : ℂˣ) : Equiv.Perm Sphere :=
  rotMap a * sphereConjPerm

/-- `z ↦ a / z̄` on the sphere. -/
noncomputable def conjInvMap (a : ℂˣ) : Equiv.Perm Sphere :=
  invMap a * sphereConjPerm

/-- The four normal forms `a z`, `a / z`, `a z̄`, `a / z̄` with `a ≠ 0`. -/
def IsNormalForm (f : Equiv.Perm Sphere) : Prop :=
  ∃ a : ℂˣ, f = rotMap a ∨ f = invMap a ∨ f = conjRotMap a ∨ f = conjInvMap a

/-! ## Proof helpers (added after freezing) -/

namespace Count

open CurveSymmetry (sphereDilation sphereInversion sphereDilationPerm_apply
  sphereInversionPerm_apply)
open OnePoint

/-- `ā` as a unit. -/
noncomputable def starUnit (b : ℂˣ) : ℂˣ := Units.mk0 (star (b : ℂ)) (star_ne_zero.mpr b.ne_zero)

@[simp] lemma starUnit_val (b : ℂˣ) : ((starUnit b : ℂˣ) : ℂ) = star (b : ℂ) := rfl

lemma rotMap_apply (a : ℂˣ) (p : Sphere) : rotMap a p = sphereDilation a p :=
  sphereDilationPerm_apply _ _ p

lemma invMap_apply (a : ℂˣ) (p : Sphere) : invMap a p = sphereInversion a p :=
  sphereInversionPerm_apply _ _ p

lemma rotMap_mul (a b : ℂˣ) : rotMap a * rotMap b = rotMap (a * b) := by
  ext p
  cases p using OnePoint.rec <;>
    simp [Equiv.Perm.mul_apply, rotMap_apply, sphereDilation, mul_assoc]

lemma invMap_mul_invMap (a b : ℂˣ) : invMap a * invMap b = rotMap (a * b⁻¹) := by
  ext p
  cases p using OnePoint.rec with
  | infty => simp [Equiv.Perm.mul_apply, rotMap_apply, invMap_apply, sphereDilation,
      sphereInversion]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      simp [Equiv.Perm.mul_apply, rotMap_apply, invMap_apply, sphereDilation, sphereInversion]
    · have hb := b.ne_zero
      simp [Equiv.Perm.mul_apply, rotMap_apply, invMap_apply, sphereDilation, sphereInversion,
        hz, hb]
      field_simp

lemma conjInvMap_mul_conjInvMap (a b : ℂˣ) :
    conjInvMap a * conjInvMap b = rotMap (a * (starUnit b)⁻¹) := by
  ext p
  cases p using OnePoint.rec with
  | infty => simp [conjInvMap, Equiv.Perm.mul_apply, rotMap_apply, invMap_apply,
      sphereDilation, sphereInversion]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      simp [conjInvMap, Equiv.Perm.mul_apply, rotMap_apply, invMap_apply, sphereDilation,
        sphereInversion]
    · have hb := b.ne_zero
      simp [conjInvMap, Equiv.Perm.mul_apply, rotMap_apply, invMap_apply, sphereDilation,
        sphereInversion, hz, hb]
      field_simp

lemma conjInvMap_mul_invMap (a b : ℂˣ) :
    conjInvMap a * invMap b = conjRotMap (a * (starUnit b)⁻¹) := by
  ext p
  cases p using OnePoint.rec with
  | infty => simp [conjInvMap, conjRotMap, Equiv.Perm.mul_apply, rotMap_apply, invMap_apply,
      sphereDilation, sphereInversion]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      simp [conjInvMap, conjRotMap, Equiv.Perm.mul_apply, rotMap_apply, invMap_apply,
        sphereDilation, sphereInversion]
    · have hb := b.ne_zero
      simp [conjInvMap, conjRotMap, Equiv.Perm.mul_apply, rotMap_apply, invMap_apply,
        sphereDilation, sphereInversion, hz, hb]
      field_simp

lemma conjRotMap_sq (a : ℂˣ) : conjRotMap a * conjRotMap a = rotMap (a * starUnit a) := by
  ext p
  cases p using OnePoint.rec <;>
    simp [conjRotMap, Equiv.Perm.mul_apply, rotMap_apply, sphereDilation, mul_assoc]

lemma apply_one_rot (a : ℂˣ) : rotMap a ((1 : ℂ) : Sphere) = ((a : ℂ) : Sphere) := by
  simp [rotMap_apply, sphereDilation]

lemma rotMap_injective : Function.Injective rotMap := by
  intro a b h
  have := congrArg (fun f : Equiv.Perm Sphere => f ((1 : ℂ) : Sphere)) h
  simp only [apply_one_rot] at this
  exact Units.ext (OnePoint.coe_injective this)

lemma invMap_injective : Function.Injective invMap := by
  intro a b h
  have := congrArg (fun f : Equiv.Perm Sphere => f ((1 : ℂ) : Sphere)) h
  simp only [invMap_apply, sphereInversion, elim_some, one_ne_zero, ↓reduceIte, div_one,
    some_eq_iff] at this
  exact Units.ext this

lemma conjInvMap_injective : Function.Injective conjInvMap := by
  intro a b h
  have := congrArg (fun f : Equiv.Perm Sphere => f ((1 : ℂ) : Sphere)) h
  simp only [conjInvMap, Equiv.Perm.mul_apply, Sharp.sphereConjPerm_apply, RCLike.star_def,
    map_some, map_one, invMap_apply, sphereInversion, elim_some, one_ne_zero, ↓reduceIte,
    div_one, some_eq_iff] at this
  exact Units.ext this

/-- In a finite set closed under multiplication, every element has finite order and
all its powers lie in the set. -/
lemma pow_mem {S : Set ℂˣ} (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {a : ℂˣ} (ha : a ∈ S) (k : ℕ) :
    a ^ (k + 1) ∈ S := by
  induction k with
  | zero => simpa using ha
  | succ k ih => rw [pow_succ]; exact hmul _ ih _ ha

lemma isOfFinOrder_of_mem {S : Set ℂˣ} (hS : S.Finite) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    {a : ℂˣ} (ha : a ∈ S) : IsOfFinOrder a := by
  by_contra h
  have hi : Function.Injective (fun k : ℕ => a ^ (k + 1)) := by
    intro i j hij
    have := (injective_pow_iff_not_isOfFinOrder.mpr h) hij
    omega
  exact Set.infinite_of_injective_forall_mem hi (pow_mem hmul ha) hS

lemma one_mem_of_mem {S : Set ℂˣ} (hS : S.Finite) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    {a : ℂˣ} (ha : a ∈ S) : (1 : ℂˣ) ∈ S := by
  have hpos := (isOfFinOrder_of_mem hS hmul ha).orderOf_pos
  have h := pow_mem hmul ha (orderOf a - 1)
  rwa [Nat.sub_add_cancel hpos, pow_orderOf_eq_one] at h

lemma inv_mem_of_mem {S : Set ℂˣ} (hS : S.Finite) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    {a : ℂˣ} (ha : a ∈ S) : a⁻¹ ∈ S := by
  have hpos := (isOfFinOrder_of_mem hS hmul ha).orderOf_pos
  by_cases h1 : orderOf a = 1
  · rw [orderOf_eq_one_iff.mp h1, inv_one]; exact one_mem_of_mem hS hmul ha
  · have h := pow_mem hmul ha (orderOf a - 2)
    have he : orderOf a - 2 + 1 = orderOf a - 1 := by omega
    rw [he, ← inv_eq_of_mul_eq_one_right (show a * a ^ (orderOf a - 1) = 1 by
      rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one])] at h
    exact h

/-- A finite set closed under multiplication and containing an element is a subgroup. -/
def toSubgroup (S : Set ℂˣ) (hS : S.Finite) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hne : S.Nonempty) : Subgroup ℂˣ where
  carrier := S
  one_mem' := one_mem_of_mem hS hmul hne.some_mem
  mul_mem' := fun {a b} ha hb => hmul a ha b hb
  inv_mem' := fun ha => inv_mem_of_mem hS hmul ha

/-- A finite multiplicatively closed set of units whose elements have order at most `N`
has at most `N` elements. -/
lemma ncard_le_of_order_le {S : Set ℂˣ} (hS : S.Finite) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hne : S.Nonempty) {N : ℕ} (hN : ∀ a ∈ S, orderOf a ≤ N) : S.ncard ≤ N := by
  let G := toSubgroup S hS hmul hne
  have : Finite G := hS.to_subtype
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have h1 : orderOf (g : ℂˣ) ≤ N := hN g g.2
  rw [Subgroup.orderOf_coe, hg] at h1
  rw [← Nat.card_coe_set_eq]
  exact h1

end Count

/-- Theorem 4(1), group-theoretic part: `|H| ≤ 2N` and `|F| ≤ 2|H|`.
With `N ≤ n` this gives `|F| ≤ 4N ≤ 4n`. -/
theorem theorem4_short {F : Type*} [Group F] [_hF : Finite F] (H : Subgroup F)
    (hidx : H.index ≤ 2)
    (hH : IsCyclic H ∨ ∃ k : ℕ, Nonempty (H ≃* DihedralGroup k))
    {N : ℕ} (hN : ∀ h : H, orderOf h ≤ N) :
    Nat.card F ≤ 4 * N := by
  have hH2 : Nat.card H ≤ 2 * N := by
    rcases hH with hc | ⟨k, ⟨e⟩⟩
    · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
      have := hN g
      omega
    · have hcard : Nat.card H = 2 * k :=
        (Nat.card_congr e.toEquiv).trans DihedralGroup.nat_card
      have hk : k ≤ N := by
        have h1 := hN (e.symm (DihedralGroup.r 1))
        rwa [MulEquiv.orderOf_eq, DihedralGroup.orderOf_r_one] at h1
      omega
  have h := H.card_mul_index
  rw [← h]
  calc Nat.card H * H.index ≤ (2 * N) * 2 := Nat.mul_le_mul hH2 hidx
    _ = 4 * N := by ring

/-- Theorem 4(2). -/
theorem theorem4_long {n N : ℕ} {P : BPoly} (hP : Standing n P) (hNn : n < N)
    {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ N)
    (F : Set (Equiv.Perm Sphere)) (hfin : F.Finite)
    (hmul : ∀ f ∈ F, ∀ g ∈ F, f * g ∈ F)
    (hforms : ∀ f ∈ F, IsNormalForm f)
    (hζF : rotMap ζ ∈ F)
    (hmax : ∀ a : ℂˣ, rotMap a ∈ F → orderOf a ≤ N)
    (hrot : ∃ μ : ℂ, rotate (ζ : ℂ) P = C μ * P)
    (hanti : ∀ a : ℂˣ, conjRotMap a ∈ F → ∃ κ : ℂ, antiSwap (a : ℂ) P = C κ * P) :
    Even N ∧ N ≤ 2 * n - 2 ∧ F.ncard ≤ 2 * N ∧ 2 * N ≤ 4 * n - 4 := by
  obtain ⟨μ, hμ⟩ := hrot
  have hζ' : IsPrimitiveRoot (ζ : ℂ) N := IsPrimitiveRoot.coe_units_iff.mpr hζ
  obtain ⟨hev, hle, -⟩ := lemma2_long hP hζ' hμ hNn
  -- the three sets of parameters
  set R : Set ℂˣ := {a | rotMap a ∈ F} with hR
  set I : Set ℂˣ := {a | invMap a ∈ F} with hI
  set J : Set ℂˣ := {a | conjInvMap a ∈ F} with hJ
  have hRfin : R.Finite := hfin.preimage Count.rotMap_injective.injOn
  have hIfin : I.Finite := hfin.preimage Count.invMap_injective.injOn
  have hJfin : J.Finite := hfin.preimage Count.conjInvMap_injective.injOn
  have hRmul : ∀ a ∈ R, ∀ b ∈ R, a * b ∈ R := by
    intro a ha b hb
    change rotMap (a * b) ∈ F
    rw [← Count.rotMap_mul]; exact hmul _ ha _ hb
  have hRne : R.Nonempty := ⟨ζ, hζF⟩
  have hRcard : R.ncard ≤ N := Count.ncard_le_of_order_le hRfin hRmul hRne hmax
  -- no map `z ↦ a z̄`
  have hK : ∀ a : ℂˣ, conjRotMap a ∉ F := by
    intro a ha
    have hsq : a * Count.starUnit a ∈ R := by
      change rotMap _ ∈ F
      rw [← Count.conjRotMap_sq]; exact hmul _ ha _ ha
    have hfo := Count.isOfFinOrder_of_mem hRfin hRmul hsq
    obtain ⟨k, hk, hpow⟩ := hfo.exists_pow_eq_one
    have hnorm : ‖(a : ℂ)‖ = 1 := by
      have h1 := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) hpow
      simp only [Units.val_pow_eq_pow_val, Units.val_mul, Count.starUnit_val, norm_pow,
        norm_mul, norm_star, Units.val_one, norm_one] at h1
      have h2 : ‖(a : ℂ)‖ * ‖(a : ℂ)‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (by positivity) hk.ne').mp h1
      nlinarith [norm_nonneg (a : ℂ)]
    obtain ⟨κ, hκ⟩ := hanti a ha
    exact lemma3_norefl hP hζ' hμ hNn hnorm κ hκ
  -- `I` or `J` is empty
  have hIJ : I = ∅ ∨ J = ∅ := by
    rcases I.eq_empty_or_nonempty with h | ⟨b, hb⟩
    · exact Or.inl h
    rcases J.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact Or.inr h
    exfalso
    apply hK (a * (Count.starUnit b)⁻¹)
    rw [← Count.conjInvMap_mul_invMap]; exact hmul _ ha _ hb
  have hIcard : I.ncard ≤ R.ncard := by
    rcases I.eq_empty_or_nonempty with h | ⟨b0, hb0⟩
    · rw [h, Set.ncard_empty]; exact Nat.zero_le _
    · refine Set.ncard_le_ncard_of_injOn (fun b => b * b0⁻¹) ?_ ?_ hRfin
      · intro b hb
        change rotMap _ ∈ F
        rw [← Count.invMap_mul_invMap]; exact hmul _ hb _ hb0
      · intro x _ y _ hxy; simpa using hxy
  have hJcard : J.ncard ≤ R.ncard := by
    rcases J.eq_empty_or_nonempty with h | ⟨a0, ha0⟩
    · rw [h, Set.ncard_empty]; exact Nat.zero_le _
    · refine Set.ncard_le_ncard_of_injOn (fun a => a * (Count.starUnit a0)⁻¹) ?_ ?_ hRfin
      · intro a ha
        change rotMap _ ∈ F
        rw [← Count.conjInvMap_mul_conjInvMap]; exact hmul _ ha _ ha0
      · intro x _ y _ hxy; simpa using hxy
  -- `F` is covered by the three images
  have hcover : F ⊆ rotMap '' R ∪ invMap '' I ∪ conjInvMap '' J := by
    intro f hf
    obtain ⟨a, h | h | h | h⟩ := hforms f hf <;> subst h
    · exact Or.inl (Or.inl ⟨a, hf, rfl⟩)
    · exact Or.inl (Or.inr ⟨a, hf, rfl⟩)
    · exact absurd hf (hK a)
    · exact Or.inr ⟨a, hf, rfl⟩
  have hFcard : F.ncard ≤ 2 * N := by
    have hU : (rotMap '' R ∪ invMap '' I ∪ conjInvMap '' J).Finite :=
      ((hRfin.image _).union (hIfin.image _)).union (hJfin.image _)
    have h1 := Set.ncard_le_ncard hcover hU
    have h2 := Set.ncard_union_le (rotMap '' R ∪ invMap '' I) (conjInvMap '' J)
    have h3 := Set.ncard_union_le (rotMap '' R) (invMap '' I)
    have h4 := Set.ncard_image_le (f := rotMap) hRfin
    have h5 := Set.ncard_image_le (f := invMap) hIfin
    have h6 := Set.ncard_image_le (f := conjInvMap) hJfin
    rcases hIJ with h | h
    · have h0 : I.ncard = 0 := by rw [h, Set.ncard_empty]
      omega
    · have h0 : J.ncard = 0 := by rw [h, Set.ncard_empty]
      omega
  exact ⟨hev, hle, hFcard, by omega⟩

end MoebiusSymmetry
