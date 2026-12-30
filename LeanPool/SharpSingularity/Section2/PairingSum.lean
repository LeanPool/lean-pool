/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Pairing.Pattern
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The Cauchy bound for pairing sums (the estimate behind formula (8))

For a labelling `lab : S → Γ` of a finite set with `2m` elements, label counts `c_a`, and
`φ : Γ → Γ → ℂ`, put `W(a, b) = φ(a, b) φ(b, a)`. Then

  `∑_{σ pairing of S} ∏_s φ(lab s, lab (σ s)) = (∏ c_a! / (m! 2^m)) [z^c] (∑ W(a,b) z_a z_b)^m`,

and the Cauchy estimate on the torus of radii `ρ` bounds the coefficient by
`max_{|ζ| = 1} |∑ W(a,b) ρ_a ρ_b ζ_a ζ_b|^m / ∏ ρ_a^{c_a}`.

The proof enumerates `S` by `Fin m × Bool`: every enumeration `e` induces the pairing
`e ∘ swap ∘ e⁻¹`, each pairing arising from exactly `2^m m!` enumerations; grouping the
enumerations instead by the label word `lab ∘ e`, each word with counts `c` arises exactly
`∏ c_a!` times. The coefficient is extracted by averaging over a grid of roots of unity.
-/

@[expose] public section


namespace SharpSingularity

open Finset

namespace PairingSum

/-- The swap `(i, b) ↦ (i, !b)` on `Fin m × Bool`. -/
def swT (m : ℕ) : Equiv.Perm (Fin m × Bool) where
  toFun t := (t.1, !t.2)
  invFun t := (t.1, !t.2)
  left_inv t := by simp
  right_inv t := by simp

@[simp] theorem swT_apply (m : ℕ) (t : Fin m × Bool) : swT m t = (t.1, !t.2) := rfl

variable {S Γ : Type*} [Fintype S] [DecidableEq S] [Fintype Γ] [DecidableEq Γ] {m : ℕ}

theorem mem_allPairings_iff {σ : Equiv.Perm S} : σ ∈ allPairings S ↔ IsFPFInv σ := by
  unfold allPairings; simp

theorem card_allPairings_eq : (allPairings S).card = pairCount (Fintype.card S) := by
  classical
  rw [← card_fpfInv (Fintype.card S) S rfl]
  unfold allPairings
  rw [← Fintype.card_subtype]

/-! ### Enumerations and pairings -/

/-- The pairing induced by an enumeration of `S` by `Fin m × Bool`. -/
def inducedPerm (e : Fin m × Bool ≃ S) : Equiv.Perm S := e.symm.trans ((swT m).trans e)

omit [DecidableEq S] [Fintype S] in
theorem inducedPerm_apply (e : Fin m × Bool ≃ S) (t : Fin m × Bool) :
    inducedPerm e (e t) = e (swT m t) := by
  classical
  simp [inducedPerm]

omit [DecidableEq S] [Fintype S] in
theorem inducedPerm_isFPFInv (e : Fin m × Bool ≃ S) : IsFPFInv (inducedPerm e) := by
  classical
  intro s
  obtain ⟨t, rfl⟩ := e.surjective s
  rw [inducedPerm_apply, inducedPerm_apply]
  refine ⟨by simp, fun h => ?_⟩
  have := e.injective h
  simp [Prod.ext_iff] at this

omit [DecidableEq S] [Fintype S] in
theorem eq_of_compat {e : Fin m × Bool ≃ S} {σ : Equiv.Perm S}
    (h : ∀ t, e (swT m t) = σ (e t)) : inducedPerm e = σ := by
  classical
  ext s
  obtain ⟨t, rfl⟩ := e.surjective s
  rw [inducedPerm_apply, h]

omit [DecidableEq S] [Fintype S] in
theorem compat_of_eq {e : Fin m × Bool ≃ S} {σ : Equiv.Perm S} (h : inducedPerm e = σ)
    (t : Fin m × Bool) : e (swT m t) = σ (e t) := by
  classical
  rw [← h, inducedPerm_apply]

omit [DecidableEq S] in
/-- Every pairing of a `2m`-set is induced by some enumeration. -/
theorem exists_compat (hS : Fintype.card S = 2 * m) {σ : Equiv.Perm S} (hσ : IsFPFInv σ) :
    ∃ e : Fin m × Bool ≃ S, inducedPerm e = σ := by
  classical
  set o : S → ℕ := fun s => (Fintype.equivFin S s : ℕ) with ho
  have oinj : Function.Injective o := fun a b h => (Fintype.equivFin S).injective (Fin.ext h)
  set R : Finset S := univ.filter fun s => o s < o (σ s) with hRdef
  have hR : ∀ s, s ∈ R ↔ o s < o (σ s) := fun s => by simp [hRdef]
  have hmem : ∀ s, σ s ∈ R ↔ s ∉ R := by
    intro s
    rw [hR, hR, (hσ s).1, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (fun h' => (hσ s).2 (oinj h'))⟩
  have hcard : R.card = m := by
    have hmap : R.map σ.toEmbedding = Rᶜ := by
      ext x
      simp only [mem_map, mem_compl, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have := (hmem (σ s)).mp
        rw [(hσ s).1] at this
        exact this hs
      · intro hx
        exact ⟨σ x, (hmem x).mpr hx, (hσ x).1⟩
    have := card_compl R
    rw [← hmap, card_map, hS] at this
    omega
  let r : Fin m ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let f : Fin m × Bool → S := fun t => if t.2 then σ (r t.1) else r t.1
  have hf : Function.Injective f := by
    rintro ⟨i, bi⟩ ⟨j, bj⟩ h
    rcases bi with _ | _ <;> rcases bj with _ | _
    · have h' : (r i : S) = r j := h
      rw [r.injective (Subtype.ext h')]
    · have h' : (r i : S) = σ (r j) := h
      exact absurd (h' ▸ (r i).property) (fun hh => (hmem _).mp hh (r j).property)
    · have h' : σ (r i) = (r j : S) := h
      exact absurd (h' ▸ (r j).property) (fun hh => (hmem _).mp hh (r i).property)
    · have h' : σ (r i) = σ (r j) := h
      rw [r.injective (Subtype.ext (σ.injective h'))]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hS, mul_comm]⟩
  refine ⟨Equiv.ofBijective f hbij, eq_of_compat fun t => ?_⟩
  rcases t with ⟨i, _ | _⟩
  · change f (i, true) = σ (f (i, false))
    rfl
  · change f (i, false) = σ (f (i, true))
    exact ((hσ _).1).symm

/-- Permutations of `Fin m × Bool` commuting with the swap. -/
abbrev Cent (m : ℕ) := {τ : Equiv.Perm (Fin m × Bool) // ∀ t, τ (swT m t) = swT m (τ t)}

omit [DecidableEq S] [Fintype S] in
theorem card_fiber_eq_cent {σ : Equiv.Perm S} {e0 : Fin m × Bool ≃ S}
    (he0 : inducedPerm e0 = σ) :
    Nat.card {e : Fin m × Bool ≃ S // inducedPerm e = σ} = Nat.card (Cent m) := by
  classical
  have key : ∀ x : S, e0.symm (σ x) = swT m (e0.symm x) := by
    intro x
    have := compat_of_eq he0 (e0.symm x)
    rw [Equiv.apply_symm_apply] at this
    rw [← this, Equiv.symm_apply_apply]
  refine Nat.card_congr
    { toFun := fun e => ⟨e.val.trans e0.symm, fun t => ?_⟩
      invFun := fun τ => ⟨τ.val.trans e0, eq_of_compat fun t => ?_⟩
      left_inv := fun e => Subtype.ext (Equiv.ext fun t => by simp)
      right_inv := fun τ => Subtype.ext (Equiv.ext fun t => by simp) }
  · simp only [Equiv.trans_apply]
    rw [compat_of_eq e.property, key]
  · simp only [Equiv.trans_apply]
    rw [τ.property, compat_of_eq he0]

theorem factorial_two_mul_eq (m : ℕ) :
    (2 * m).factorial = (2 * m - 1).doubleFactorial * (2 ^ m * m.factorial) := by
  rcases m with _ | m
  · simp
  · have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [h1, Nat.factorial_eq_mul_doubleFactorial, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
      Nat.doubleFactorial_two_mul, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring

theorem card_cent (m : ℕ) : Nat.card (Cent m) = 2 ^ m * m.factorial := by
  classical
  have hT : Fintype.card (Fin m × Bool) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m × Bool ≃ Fin m × Bool)))
    (t := allPairings (Fin m × Bool)) (f := inducedPerm)
    (fun e _ => mem_allPairings_iff.mpr (inducedPerm_isFPFInv e))
  have hfib : ∀ σ ∈ allPairings (Fin m × Bool),
      (univ.filter fun e : Fin m × Bool ≃ Fin m × Bool => inducedPerm e = σ).card =
        Nat.card (Cent m) := by
    intro σ hσ
    obtain ⟨e0, he0⟩ := exists_compat hT (mem_allPairings_iff.mp hσ)
    rw [← card_fiber_eq_cent he0, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_univ,
    Fintype.card_equiv (Equiv.refl _), hT, card_allPairings_eq, hT, factorial_two_mul_eq,
    pairCount, ite_eq_left (even_two_mul m)] at hsum
  exact (Nat.eq_of_mul_eq_mul_left (Nat.doubleFactorial_pos _) hsum).symm

omit [DecidableEq Γ] [Fintype Γ] in
/-- **Grouping enumerations by pairing.** -/
theorem sum_equiv_eq (φ : Γ → Γ → ℂ) (lab : S → Γ) (hS : Fintype.card S = 2 * m) :
    ∑ e : Fin m × Bool ≃ S, ∏ t, φ (lab (e t)) (lab (e (swT m t))) =
      ((2 ^ m * m.factorial : ℕ) : ℂ) * ∑ σ ∈ allPairings S, ∏ s, φ (lab s) (lab (σ s)) := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := allPairings S) (g := inducedPerm)
    (fun e _ => mem_allPairings_iff.mpr (inducedPerm_isFPFInv e)), mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have hval : ∀ e ∈ univ.filter (fun e : Fin m × Bool ≃ S => inducedPerm e = σ),
      ∏ t, φ (lab (e t)) (lab (e (swT m t))) = ∏ s, φ (lab s) (lab (σ s)) := by
    intro e he
    have he' := (mem_filter.mp he).2
    rw [← Equiv.prod_comp e (fun s => φ (lab s) (lab (σ s)))]
    exact prod_congr rfl fun t _ => by rw [compat_of_eq he' t]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  congr 1
  obtain ⟨e0, he0⟩ := exists_compat hS (mem_allPairings_iff.mp hσ)
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_fiber_eq_cent he0, card_cent]

/-! ### Enumerations and label words -/

omit [DecidableEq S] in
theorem card_fiber_lab {T : Type*} [Fintype T] (lab : S → Γ) (F : T → Γ) :
    Nat.card {e : T ≃ S // ∀ t, lab (e t) = F t} =
      if ∀ a, (univ.filter fun t => F t = a).card = (univ.filter fun s => lab s = a).card
      then ∏ a, ((univ.filter fun s => lab s = a).card).factorial else 0 := by
  classical
  split_ifs with h
  · have hfib : ∀ a, Fintype.card {t // F t = a} = Fintype.card {s // lab s = a} := fun a => by
      rw [Fintype.card_subtype, Fintype.card_subtype, h a]
    let e0 : T ≃ S := Equiv.ofFiberEquiv (fun a => Fintype.equivOfCardEq (hfib a))
    have he0 : ∀ t, lab (e0 t) = F t := Equiv.ofFiberEquiv_map _
    have he0' : ∀ x, F (e0.symm x) = lab x := fun x => by rw [← he0, Equiv.apply_symm_apply]
    have eq : {e : T ≃ S // ∀ t, lab (e t) = F t} ≃ {τ : Equiv.Perm T // F ∘ τ = F} :=
      { toFun := fun e => ⟨e.val.trans e0.symm, funext fun t => by
          simp only [Function.comp, Equiv.trans_apply, he0', e.property t]⟩
        invFun := fun τ => ⟨τ.val.trans e0, fun t => by
          simp only [Equiv.trans_apply, he0]; exact congrFun τ.property t⟩
        left_inv := fun e => Subtype.ext (Equiv.ext fun t => by simp)
        right_inv := fun τ => Subtype.ext (Equiv.ext fun t => by simp) }
    rw [Nat.card_congr eq, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card]
    refine prod_congr rfl fun a _ => ?_
    rw [Fintype.card_subtype, h a]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨e, he⟩ => h fun a => ?_⟩
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv fun t => by rw [he t])

/-- **Grouping enumerations by label word.** -/
theorem sum_equiv_eq_label {T : Type*} [Fintype T] [DecidableEq T] (lab : S → Γ)
    (P : (T → Γ) → ℂ) :
    ∑ e : T ≃ S, P (fun t => lab (e t)) =
      ((∏ a, ((univ.filter fun s => lab s = a).card).factorial : ℕ) : ℂ) *
        ∑ F ∈ univ.filter (fun F : T → Γ => ∀ a, (univ.filter fun t => F t = a).card =
          (univ.filter fun s => lab s = a).card), P F := by
  classical
  rw [← sum_fiberwise univ (fun e : T ≃ S => fun t => lab (e t)), mul_sum, sum_filter]
  refine sum_congr rfl fun F _ => ?_
  rw [sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2]), sum_const, nsmul_eq_mul]
  have hc : (univ.filter fun e : T ≃ S => (fun t => lab (e t)) = F).card =
      Nat.card {e : T ≃ S // ∀ t, lab (e t) = F t} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  rw [hc, card_fiber_lab]
  split_ifs <;> simp

/-! ### Coefficient extraction on a grid of roots of unity -/

theorem norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem prod_comp_fiber {T : Type*} [Fintype T] (F : T → Γ) (g : Γ → ℂ) :
    ∏ t, g (F t) = ∏ a, g a ^ (univ.filter fun t => F t = a).card := by
  rw [← prod_fiberwise univ F (fun t => g (F t))]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]), prod_const]

omit [DecidableEq Γ] in
theorem pow_sum_eq (h : Γ → Γ → ℂ) (m : ℕ) :
    (∑ a, ∑ b, h a b * h b a) ^ m = ∑ F : Fin m × Bool → Γ, ∏ t, h (F t) (F (swT m t)) := by
  classical
  have h1 : ∑ a, ∑ b, h a b * h b a = ∑ g : Bool → Γ, ∏ β, h (g β) (g (!β)) := by
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Equiv.boolArrowEquivProd Γ) _ _ (fun g => ?_)).symm
    simp [Equiv.boolArrowEquivProd, mul_comm]
  rw [h1, ← Fin.prod_const, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.curry (Fin m) Bool Γ).symm _ _ (fun G => ?_)
  rw [Fintype.prod_prod_type]
  rfl

/-- The torus polynomial `∑ W(a,b) ρ_a ρ_b ζ_a ζ_b` at the grid point `ζ = e_N(k)`. -/
noncomputable def Qk (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) {N : ℕ} [NeZero N] (k : Γ → ZMod N) : ℂ :=
  ∑ a, ∑ b, φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ZMod.stdAddChar (k a) *
    ZMod.stdAddChar (k b)

theorem grid_avg (m : ℕ) (n c : Γ → ℕ) (hn : ∀ a, n a ≤ 2 * m) (hc : ∀ a, c a ≤ 2 * m) :
    (((2 * m + 1 : ℕ) : ℂ) ^ Fintype.card Γ)⁻¹ *
      ∑ k : Γ → ZMod (2 * m + 1), (∏ a, (ZMod.stdAddChar (k a) : ℂ) ^ n a) *
        ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ) =
      if ∀ a, n a = c a then 1 else 0 := by
  classical
  have hK : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ k : Γ → ZMod (2 * m + 1), (∏ a, (ZMod.stdAddChar (k a) : ℂ) ^ n a) *
      ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ) =
      ∏ a, (ZMod.stdAddChar (k a * ((n a : ZMod (2 * m + 1)) - (c a : ZMod (2 * m + 1)))) : ℂ) := by
    intro k
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    congr 1
    ring
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (a : Γ) (x : ZMod (2 * m + 1)) =>
    (ZMod.stdAddChar (x * ((n a : ZMod (2 * m + 1)) - (c a : ZMod (2 * m + 1)))) : ℂ))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [prod_ite_zero]
  have hiff : (∀ a ∈ (univ : Finset Γ), ((n a : ZMod (2 * m + 1)) - (c a : ZMod (2 * m + 1)) = 0)) ↔
      ∀ a, n a = c a := by
    simp only [mem_univ, true_implies, sub_eq_zero]
    refine forall_congr' fun a => ?_
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by have := hn a; omega),
      Nat.mod_eq_of_lt (by have := hc a; omega)]
  by_cases h : ∀ a, n a = c a
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, prod_const, card_univ]
    exact inv_mul_cancel₀ (pow_ne_zero _ hK)
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, mul_zero]

omit [Fintype Γ] in
theorem card_filter_le_two_mul (F : Fin m × Bool → Γ) (a : Γ) :
    (univ.filter fun t => F t = a).card ≤ 2 * m := by
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- **Coefficient extraction.** -/
theorem grid_identity (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) (c : Γ → ℕ) (hc : ∀ a, c a ≤ 2 * m) :
    (((2 * m + 1 : ℕ) : ℂ) ^ Fintype.card Γ)⁻¹ *
      ∑ k : Γ → ZMod (2 * m + 1), Qk φ ρ k ^ m *
        ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ) =
      (∏ a, (ρ a : ℂ) ^ c a) *
        ∑ F ∈ univ.filter (fun F : Fin m × Bool → Γ =>
          ∀ a, (univ.filter fun t => F t = a).card = c a), ∏ t, φ (F t) (F (swT m t)) := by
  classical
  have hQ : ∀ k : Γ → ZMod (2 * m + 1), Qk φ ρ k ^ m *
      ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ) =
      ∑ F : Fin m × Bool → Γ, ((∏ t, φ (F t) (F (swT m t))) *
        ∏ a, (ρ a : ℂ) ^ (univ.filter fun t => F t = a).card) *
        ((∏ a, (ZMod.stdAddChar (k a) : ℂ) ^ (univ.filter fun t => F t = a).card) *
          ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ)) := by
    intro k
    have hq : Qk φ ρ k = ∑ a, ∑ b,
        (φ a b * (ρ a : ℂ) * ZMod.stdAddChar (k a)) *
          (φ b a * (ρ b : ℂ) * ZMod.stdAddChar (k b)) := by
      unfold Qk
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      push_cast
      ring
    rw [hq, pow_sum_eq (fun a b => φ a b * (ρ a : ℂ) * ZMod.stdAddChar (k a)), sum_mul]
    refine sum_congr rfl fun F _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_comp_fiber F (fun a => (ρ a : ℂ)),
      prod_comp_fiber F (fun a => (ZMod.stdAddChar (k a) : ℂ))]
    ring
  rw [sum_congr rfl fun k _ => hQ k, sum_comm, mul_sum]
  have per : ∀ F : Fin m × Bool → Γ, (((2 * m + 1 : ℕ) : ℂ) ^ Fintype.card Γ)⁻¹ *
      ∑ k : Γ → ZMod (2 * m + 1), ((∏ t, φ (F t) (F (swT m t))) *
        ∏ a, (ρ a : ℂ) ^ (univ.filter fun t => F t = a).card) *
        ((∏ a, (ZMod.stdAddChar (k a) : ℂ) ^ (univ.filter fun t => F t = a).card) *
          ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ)) =
      if ∀ a, (univ.filter fun t => F t = a).card = c a then
        (∏ t, φ (F t) (F (swT m t))) * ∏ a, (ρ a : ℂ) ^ c a else 0 := by
    intro F
    rw [← mul_sum, mul_left_comm, grid_avg m (fun a => (univ.filter fun t => F t = a).card) c
      (fun a => card_filter_le_two_mul F a) hc]
    split_ifs with h
    · rw [mul_one]
      congr 1
      exact prod_congr rfl fun a _ => by rw [h a]
    · rw [mul_zero]
  rw [sum_congr rfl fun F _ => per F, ← sum_filter, mul_sum]
  exact sum_congr rfl fun F _ => mul_comm _ _

theorem norm_grid_le (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) (c : Γ → ℕ) (B : ℝ)
    (hB : ∀ ζ : Γ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a, ∑ b, φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b‖ ≤ B) :
    ‖(((2 * m + 1 : ℕ) : ℂ) ^ Fintype.card Γ)⁻¹ *
      ∑ k : Γ → ZMod (2 * m + 1), Qk φ ρ k ^ m *
        ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ)‖ ≤ B ^ m := by
  classical
  have hK : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hterm : ∀ k : Γ → ZMod (2 * m + 1), ‖Qk φ ρ k ^ m *
      ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ)‖ ≤ B ^ m := by
    intro k
    rw [norm_mul, norm_prod, norm_pow]
    simp only [norm_stdAddChar, prod_const_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hB (fun a => ZMod.stdAddChar (k a)) (fun a => norm_stdAddChar _)) m
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc (((2 * m + 1 : ℕ) : ℝ) ^ Fintype.card Γ)⁻¹ * ‖∑ k : Γ → ZMod (2 * m + 1), Qk φ ρ k ^ m *
        ∏ a, (ZMod.stdAddChar (-(k a * (c a : ZMod (2 * m + 1)))) : ℂ)‖
      ≤ (((2 * m + 1 : ℕ) : ℝ) ^ Fintype.card Γ)⁻¹ *
          ∑ _k : Γ → ZMod (2 * m + 1), B ^ m := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum fun k _ => hterm k)
    _ = B ^ m := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
        push_cast
        field_simp

end PairingSum

open PairingSum in
/-- **The Cauchy bound for pairing sums.** -/
theorem norm_pairingSum_le {S Γ : Type*} [Fintype S] [DecidableEq S] [Fintype Γ] [DecidableEq Γ]
    (lab : S → Γ) (φ : Γ → Γ → ℂ) (ρ : Γ → ℝ) (_hρ : ∀ a, 0 ≤ ρ a)
    (hρpos : ∀ s, 0 < ρ (lab s)) (B : ℝ)
    (hB : ∀ ζ : Γ → ℂ, (∀ a, ‖ζ a‖ = 1) →
      ‖∑ a, ∑ b, φ a b * φ b a * ((ρ a * ρ b : ℝ) : ℂ) * ζ a * ζ b‖ ≤ B) :
    ‖∑ σ ∈ allPairings S, ∏ s, φ (lab s) (lab (σ s))‖ ≤
      (∏ a, ((univ.filter fun s => lab s = a).card.factorial : ℝ)) /
        ((Fintype.card S / 2).factorial * 2 ^ (Fintype.card S / 2) : ℝ) *
        B ^ (Fintype.card S / 2) / ∏ a, ρ a ^ (univ.filter fun s => lab s = a).card := by
  classical
  set c : Γ → ℕ := fun a => (univ.filter fun s => lab s = a).card with hcdef
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB (fun _ => 1) (fun _ => norm_one))
  have hPpos : 0 < ∏ a, ρ a ^ c a := prod_pos fun a _ => by
    by_cases h : c a = 0
    · simp [h]
    · obtain ⟨s, hs⟩ := card_ne_zero.mp h
      have hs' := (mem_filter.mp hs).2
      exact pow_pos (hs' ▸ hρpos s) _
  have hfact : (0 : ℝ) ≤ ∏ a, ((c a).factorial : ℝ) := prod_nonneg fun a _ => by positivity
  rcases Nat.even_or_odd (Fintype.card S) with ⟨m, hm⟩ | hodd
  · have hS : Fintype.card S = 2 * m := by omega
    have hdiv : Fintype.card S / 2 = m := by omega
    rw [hdiv]
    set X := ∑ σ ∈ allPairings S, ∏ s, φ (lab s) (lab (σ s))
    set Y := ∑ F ∈ univ.filter (fun F : Fin m × Bool → Γ =>
      ∀ a, (univ.filter fun t => F t = a).card = c a), ∏ t, φ (F t) (F (swT m t))
    have hA := sum_equiv_eq φ lab hS
    have hL := sum_equiv_eq_label (T := Fin m × Bool) lab
      (fun F => ∏ t, φ (F t) (F (swT m t)))
    have hXY : ((2 ^ m * m.factorial : ℕ) : ℂ) * X = ((∏ a, (c a).factorial : ℕ) : ℂ) * Y :=
      hA.symm.trans hL
    have hc : ∀ a, c a ≤ 2 * m := fun a => (card_filter_le _ _).trans (by rw [card_univ, hS])
    have hC := grid_identity (m := m) φ ρ c hc
    have hN := norm_grid_le (m := m) φ ρ c B hB
    rw [hC] at hN
    have hY : ‖Y‖ ≤ B ^ m / ∏ a, ρ a ^ c a := by
      rw [le_div_iff₀ hPpos, mul_comm]
      have hcast : (∏ a, (ρ a : ℂ) ^ c a) = ((∏ a, ρ a ^ c a : ℝ) : ℂ) := by push_cast; rfl
      rw [norm_mul, hcast, Complex.norm_real, Real.norm_of_nonneg hPpos.le] at hN
      exact hN
    have hpos2 : (0 : ℝ) < ((2 ^ m * m.factorial : ℕ) : ℝ) := by positivity
    have hXn : ‖X‖ = (∏ a, ((c a).factorial : ℝ)) * ‖Y‖ / ((2 ^ m * m.factorial : ℕ) : ℝ) := by
      rw [eq_div_iff hpos2.ne']
      have := congrArg norm hXY
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at this
      push_cast at this ⊢
      linarith
    rw [hXn]
    push_cast
    calc (∏ a, ((c a).factorial : ℝ)) * ‖Y‖ / (2 ^ m * (m.factorial : ℝ))
        ≤ (∏ a, ((c a).factorial : ℝ)) * (B ^ m / ∏ a, ρ a ^ c a) / (2 ^ m * (m.factorial : ℝ))
          := by
          gcongr
      _ = (∏ a, ((c a).factorial : ℝ)) / ((m.factorial : ℝ) * 2 ^ m) * B ^ m /
            ∏ a, ρ a ^ c a := by ring
  · have hempty : allPairings S = ∅ := by
      apply card_eq_zero.mp
      rw [card_allPairings_eq, pairCount, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    rw [hempty, sum_empty, norm_zero]
    exact div_nonneg (mul_nonneg (div_nonneg hfact (by positivity)) (pow_nonneg hB0 _)) hPpos.le

end SharpSingularity
