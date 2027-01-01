/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import LeanPool.Shannon1949.Pure

/-!
# The product of two pure ciphers

**Theorem 2** (p. 674) says: "The product of two pure ciphers which commute is pure." This is false.

`theorem2_counterexample`: on three letters, let `T` have two equally likely keys, one that swaps
the outer letters and one that rotates the three. `T` is pure, and commutes with itself. But
`T T` has four different transformations, equally likely, and is not pure: they would have to be a
coset of a subgroup of the six permutations, and four does not divide six.

The paper's proof goes from `T_i R_j R_l⁻¹ T_k⁻¹ T_m R_n` to `R_u R_v⁻¹ R_w T_r T_s⁻¹ T_l`, with "if
`T` and `R` commute" as the reason. That also moves transformations of `T` past inverses of
transformations of `R`, and `T R = R T` says nothing about those. With this second condition the
theorem holds, by the paper's argument:

* `theorem2`: if `T` commutes with `R` and with `R⁻¹`, their product is pure.
* `theorem2_of_id_mem`: in particular, if `T` and `R` commute and one key of `R` does nothing. This
  is the usual case, where the transformations of `R` form a group.

The paper's proof does not mention that the keys of the product must be equally likely. They always
are, whether the systems commute or not: `Coset.conv_uniform`.
-/

@[expose] public section

namespace Shannon1949

open Function

/-! ### In a group -/

namespace Coset

variable {G : Type*} [Group G]

/-- A pure cipher, seen as probabilities on a group: the support is a coset of a subgroup, in the
form `a b⁻¹ c ∈ S`, and all its elements are equally likely. -/
structure IsPure (p : PMF G) : Prop where
  closed : ∀ a ∈ p.support, ∀ b ∈ p.support, ∀ c ∈ p.support, a * b⁻¹ * c ∈ p.support
  uniform : ∀ a ∈ p.support, ∀ b ∈ p.support, p a = p b

/-- The law of the product `x y` of independent `x` and `y`. -/
noncomputable def conv (p q : PMF G) : PMF G := p.bind fun x => q.map fun y => x * y

theorem mem_support_conv {p q : PMF G} {z : G} :
    z ∈ (conv p q).support ↔ ∃ x ∈ p.support, ∃ y ∈ q.support, x * y = z := by
  simp only [conv, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]

theorem IsPure.apply_eq {p : PMF G} (hp : IsPure p) {a b : G} (ha : a ∈ p.support)
    (hb : b ∈ p.support) (x : G) : p (a * b⁻¹ * x) = p x := by
  by_cases hx : x ∈ p.support
  · exact hp.uniform _ (hp.closed a ha b hb x hx) _ hx
  · have : a * b⁻¹ * x ∉ p.support := fun h => hx (by
      have := hp.closed b hb a ha _ h
      rwa [show b * a⁻¹ * (a * b⁻¹ * x) = x by group] at this)
    rw [(PMF.apply_eq_zero_iff p x).2 hx, (PMF.apply_eq_zero_iff p _).2 this]

theorem IsPure.apply_eq' {p : PMF G} (hp : IsPure p) {a b : G} (ha : a ∈ p.support)
    (hb : b ∈ p.support) (x : G) : p (x * (b⁻¹ * a)) = p x := by
  by_cases hx : x ∈ p.support
  · exact hp.uniform _ (by simpa [mul_assoc] using hp.closed x hx b hb a ha) _ hx
  · have : x * (b⁻¹ * a) ∉ p.support := fun h => hx (by
      have := hp.closed _ h a ha b hb
      rwa [show x * (b⁻¹ * a) * a⁻¹ * b = x by group] at this)
    rw [(PMF.apply_eq_zero_iff p x).2 hx, (PMF.apply_eq_zero_iff p _).2 this]

theorem conv_apply (p q : PMF G) (z : G) : conv p q z = ∑' x, p x * q (x⁻¹ * z) := by
  classical
  rw [conv, PMF.bind_apply]
  refine tsum_congr fun x => ?_
  rw [PMF.map_apply, tsum_eq_single (x⁻¹ * z)]
  · simp
  · intro y hy
    rw [ite_eq_right_iff]
    rintro rfl
    simp at hy

/-- The products are equally likely, whether the systems commute or not. -/
theorem conv_uniform {p q : PMF G} (hp : IsPure p) (hq : IsPure q) :
    ∀ z ∈ (conv p q).support, ∀ z' ∈ (conv p q).support, conv p q z = conv p q z' := by
  intro z hz z' hz'
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_conv.1 hz
  obtain ⟨x', hx', y', hy', rfl⟩ := mem_support_conv.1 hz'
  rw [conv_apply, conv_apply, ← (Equiv.mulLeft (x' * x⁻¹)).tsum_eq
    fun w => p w * q (w⁻¹ * (x' * y'))]
  refine tsum_congr fun w => ?_
  simp only [Equiv.coe_mulLeft]
  rw [hp.apply_eq hx' hx, ← hq.apply_eq' hy' hy (w⁻¹ * (x * y))]
  congr 2
  group

/-- The corrected Theorem 2, in a group. -/
theorem conv_isPure {p q : PMF G} (hp : IsPure p) (hq : IsPure q)
    (h₁ : ∀ x ∈ p.support, ∀ y ∈ q.support, ∃ y' ∈ q.support, ∃ x' ∈ p.support, x * y = y' * x')
    (h₁' : ∀ x ∈ p.support, ∀ y ∈ q.support, ∃ x' ∈ p.support, ∃ y' ∈ q.support, y * x = x' * y')
    (h₂ : ∀ x ∈ p.support, ∀ y ∈ q.support,
      ∃ y' ∈ q.support, ∃ x' ∈ p.support, x * y⁻¹ = y'⁻¹ * x') :
    IsPure (conv p q) := by
  refine ⟨fun a ha b hb c hc => ?_, conv_uniform hp hq⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_conv.1 ha
  obtain ⟨x', hx', y', hy', rfl⟩ := mem_support_conv.1 hb
  obtain ⟨x'', hx'', y'', hy'', rfl⟩ := mem_support_conv.1 hc
  obtain ⟨y₁, hy₁, x₁, hx₁, e₁⟩ := h₁ x hx y hy
  obtain ⟨y₂, hy₂, x₂, hx₂, e₂⟩ := h₂ x₁ hx₁ y' hy'
  obtain ⟨y₃, hy₃, x₃, hx₃, e₃⟩ := h₁ _ (hp.closed x₂ hx₂ x' hx' x'' hx'') y'' hy''
  obtain ⟨x₄, hx₄, y₄, hy₄, e₄⟩ := h₁' x₃ hx₃ _ (hq.closed y₁ hy₁ y₂ hy₂ y₃ hy₃)
  refine mem_support_conv.2 ⟨x₄, hx₄, y₄, hy₄, ?_⟩
  calc x₄ * y₄ = y₁ * y₂⁻¹ * (y₃ * x₃) := by rw [← e₄]; group
    _ = y₁ * (y₂⁻¹ * x₂) * x'⁻¹ * x'' * y'' := by rw [← e₃]; group
    _ = (y₁ * x₁) * y'⁻¹ * x'⁻¹ * x'' * y'' := by rw [← e₂]; group
    _ = x * y * (x' * y')⁻¹ * (x'' * y'') := by rw [← e₁]; group

end Coset

/-! ### For secrecy systems -/

namespace SecrecySystem

variable {M K K' : Type*} [Finite M]

/-- The law of an endomorphic system, as probabilities of permutations of the messages. -/
noncomputable def permLaw (T : SecrecySystem M K M) : PMF (Equiv.Perm M) :=
  T.law.map (Equiv.embeddingEquivOfFinite M)

theorem mem_permLaw {T : SecrecySystem M K M} {g : Equiv.Perm M} :
    g ∈ T.permLaw.support ↔ g.toEmbedding ∈ T.trans := by
  rw [permLaw, PMF.support_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (a.toEmbedding_equivOfFiniteSelfEmbedding).symm ▸ ha
  · exact fun h => ⟨_, h, (Equiv.embeddingEquivOfFinite M).apply_symm_apply g⟩

theorem permLaw_apply (T : SecrecySystem M K M) (g : Equiv.Perm M) :
    T.permLaw g = T.law g.toEmbedding := by
  classical
  rw [permLaw, PMF.map_apply, tsum_eq_single g.toEmbedding]
  · exact ite_eq_left ((Equiv.embeddingEquivOfFinite M).apply_symm_apply g).symm
  · intro a ha
    rw [ite_eq_right_iff]
    rintro rfl
    exact absurd ((Equiv.embeddingEquivOfFinite M).symm_apply_apply a).symm ha

theorem isPure_iff_permLaw {T : SecrecySystem M K M} : T.IsPure ↔ Coset.IsPure T.permLaw := by
  have surj : ∀ a : M ↪ M, ∃ g : Equiv.Perm M, g.toEmbedding = a := fun a =>
    ⟨_, a.toEmbedding_equivOfFiniteSelfEmbedding⟩
  constructor
  · intro h
    refine ⟨fun a ha b hb c hc => ?_, fun a ha b hb => ?_⟩
    · rw [mem_permLaw] at *
      obtain ⟨d, hd, hd'⟩ := h.closed _ ha _ hb _ hc
      convert hd
      ext m
      obtain ⟨m', hm', hdm⟩ := hd' m
      rw [hdm]
      change a (b⁻¹ (c m)) = a m'
      rw [show c m = b m' from hm'.symm]
      exact congrArg a (b.symm_apply_apply m')
    · rw [permLaw_apply, permLaw_apply]
      exact h.uniform _ (mem_permLaw.1 ha) _ (mem_permLaw.1 hb)
  · intro h
    refine ⟨fun a ha b hb c hc => ?_, fun a ha b hb => ?_⟩
    · obtain ⟨a, rfl⟩ := surj a
      obtain ⟨b, rfl⟩ := surj b
      obtain ⟨c, rfl⟩ := surj c
      exact ⟨_, mem_permLaw.1 (h.closed a (mem_permLaw.2 ha) b (mem_permLaw.2 hb) c
        (mem_permLaw.2 hc)), fun m => ⟨b⁻¹ (c m), b.apply_symm_apply _, rfl⟩⟩
    · obtain ⟨a, rfl⟩ := surj a
      obtain ⟨b, rfl⟩ := surj b
      rw [← permLaw_apply, ← permLaw_apply]
      exact h.uniform _ (mem_permLaw.2 ha) _ (mem_permLaw.2 hb)

theorem comp_permLaw (T : SecrecySystem M K' M) (R : SecrecySystem M K M) :
    (T.comp R).permLaw = Coset.conv T.permLaw R.permLaw := by
  rw [permLaw, comp_law, PMF.map_bind, Coset.conv, permLaw, PMF.bind_map]
  congr 1
  funext t
  rw [permLaw, comp_apply, PMF.map_comp, PMF.map_comp]
  congr 1
  funext r
  ext m
  rfl

theorem mem_permLaw_inv {T : SecrecySystem M K M} {g : Equiv.Perm M} :
    g ∈ T.inv.permLaw.support ↔ g⁻¹ ∈ T.permLaw.support := by
  have hk : ∀ k, T.inv.enc k = g.toEmbedding ↔ T.enc k = (g⁻¹).toEmbedding := fun k => by
    have : T.inv.enc k = ((T.enc k).equivOfFiniteSelfEmbedding⁻¹).toEmbedding := rfl
    rw [this, ← (Equiv.embeddingEquivOfFinite M).injective.eq_iff,
      ← (Equiv.embeddingEquivOfFinite M).injective.eq_iff (a := T.enc k)]
    erw [(Equiv.embeddingEquivOfFinite M).apply_symm_apply,
      (Equiv.embeddingEquivOfFinite M).apply_symm_apply,
      (Equiv.embeddingEquivOfFinite M).apply_symm_apply]
    exact inv_eq_iff_eq_inv
  rw [mem_permLaw, mem_permLaw, mem_trans, mem_trans]
  exact exists_congr fun k => and_congr Iff.rfl (hk k)

theorem exists_swap {T : SecrecySystem M K' M} {R : SecrecySystem M K M}
    (h : (T.comp R).law = (R.comp T).law) {x y : Equiv.Perm M} (hx : x ∈ T.permLaw.support)
    (hy : y ∈ R.permLaw.support) :
    ∃ y' ∈ R.permLaw.support, ∃ x' ∈ T.permLaw.support, x * y = y' * x' := by
  have hc : Coset.conv T.permLaw R.permLaw = Coset.conv R.permLaw T.permLaw := by
    rw [← comp_permLaw, ← comp_permLaw, permLaw, h, permLaw]
  have : x * y ∈ (Coset.conv T.permLaw R.permLaw).support :=
    Coset.mem_support_conv.2 ⟨x, hx, y, hy, rfl⟩
  obtain ⟨y', hy', x', hx', e⟩ := Coset.mem_support_conv.1 (hc ▸ this)
  exact ⟨y', hy', x', hx', e.symm⟩

/-- **Theorem 2, corrected** (p. 674). If two pure ciphers `T` and `R` commute, and `T` and `R⁻¹`
commute too, then the product `T R` is pure. The second condition is missing in the paper, and
cannot be left out: see `theorem2_counterexample`. -/
theorem theorem2 {T : SecrecySystem M K' M} {R : SecrecySystem M K M} (hT : T.IsPure)
    (hR : R.IsPure) (h : (T.comp R).law = (R.comp T).law)
    (h' : (T.comp R.inv).law = (R.inv.comp T).law) : (T.comp R).IsPure := by
  rw [isPure_iff_permLaw, comp_permLaw]
  refine Coset.conv_isPure (isPure_iff_permLaw.1 hT) (isPure_iff_permLaw.1 hR)
    (fun x hx y hy => exists_swap h hx hy) (fun x hx y hy => exists_swap h.symm hy hx)
    (fun x hx y hy => ?_)
  obtain ⟨y', hy', x', hx', e⟩ := exists_swap h' hx (mem_permLaw_inv.2 (by rwa [inv_inv]))
  exact ⟨y'⁻¹, mem_permLaw_inv.1 hy', x', hx', by rw [inv_inv, e]⟩

/-- Theorem 2 holds as the paper states it when some key of `R` leaves every message as it is. -/
theorem theorem2_of_id_mem {T : SecrecySystem M K' M} {R : SecrecySystem M K M} (hT : T.IsPure)
    (hR : R.IsPure) (h : (T.comp R).law = (R.comp T).law)
    (hid : Embedding.refl M ∈ R.trans) : (T.comp R).IsPure := by
  have hR' := isPure_iff_permLaw.1 hR
  have h1 : (1 : Equiv.Perm M) ∈ R.permLaw.support := mem_permLaw.2 hid
  have hinv : ∀ y ∈ R.permLaw.support, y⁻¹ ∈ R.permLaw.support := fun y hy => by
    simpa using hR'.closed 1 h1 y hy 1 h1
  rw [isPure_iff_permLaw, comp_permLaw]
  refine Coset.conv_isPure (isPure_iff_permLaw.1 hT) hR'
    (fun x hx y hy => exists_swap h hx hy) (fun x hx y hy => exists_swap h.symm hy hx)
    (fun x hx y hy => ?_)
  obtain ⟨y', hy', x', hx', e⟩ := exists_swap h hx (hinv y hy)
  exact ⟨y'⁻¹, hinv y' hy', x', hx', by rw [inv_inv, e]⟩

end SecrecySystem

/-! ### The counterexample -/

namespace Counterexample

/-- The two transformations: `0` swaps the outer letters, `1` rotates the three letters. -/
def perm : Fin 2 → Equiv.Perm (Fin 3)
  | 0 => Equiv.swap 0 2
  | 1 => Equiv.swap 0 2 * Equiv.swap 0 1

/-- A cipher on three letters with two equally likely keys. -/
noncomputable def cipher : SecrecySystem (Fin 3) (Fin 2) (Fin 3) where
  enc k := (perm k).toEmbedding
  key := PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel])

theorem mem_cipher {g : Equiv.Perm (Fin 3)} : g ∈ cipher.permLaw.support ↔ ∃ k, perm k = g := by
  rw [SecrecySystem.mem_permLaw, SecrecySystem.mem_trans]
  simp [cipher, (Equiv.toEmbedding_injective).eq_iff]

theorem cipher_isPure : cipher.IsPure := by
  rw [SecrecySystem.isPure_iff_permLaw]
  refine ⟨fun a ha b hb c hc => ?_, fun a ha b hb => ?_⟩
  · rw [mem_cipher] at *
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    obtain ⟨k, rfl⟩ := hc
    revert i j k
    decide
  · have key : ∀ k, cipher.permLaw (perm k) = 2⁻¹ := fun k => by
      rw [SecrecySystem.permLaw_apply, SecrecySystem.law, PMF.map_apply, tsum_eq_single k]
      · simp [cipher]
      · intro j hj
        have hne : ∀ j k, perm k = perm j → j = k := by decide
        split_ifs with h
        · exact absurd (hne j k (Equiv.toEmbedding_injective h)) hj
        · rfl
    obtain ⟨i, rfl⟩ := mem_cipher.1 ha
    obtain ⟨j, rfl⟩ := mem_cipher.1 hb
    rw [key, key]

theorem mem_square {g : Equiv.Perm (Fin 3)} :
    g ∈ (cipher.comp cipher).permLaw.support ↔ ∃ i j, perm i * perm j = g := by
  simp only [SecrecySystem.comp_permLaw, Coset.mem_support_conv, mem_cipher, exists_exists_eq_and]

end Counterexample

open Counterexample in
/-- **Theorem 2 is false as stated**: `cipher` is pure and commutes with itself, but its product
with itself is not pure. -/
theorem theorem2_counterexample :
    cipher.IsPure ∧ (cipher.comp cipher).law = (cipher.comp cipher).law ∧
      ¬ (cipher.comp cipher).IsPure := by
  refine ⟨cipher_isPure, rfl, fun h => ?_⟩
  have := (SecrecySystem.isPure_iff_permLaw.1 h).closed (perm 0 * perm 1) (mem_square.2 ⟨0, 1, rfl⟩)
    (perm 0 * perm 0) (mem_square.2 ⟨0, 0, rfl⟩) (perm 1 * perm 0) (mem_square.2 ⟨1, 0, rfl⟩)
  rw [mem_square] at this
  revert this
  decide

open Counterexample in
/-- The product has four different transformations, so the counterexample does not come from keys
that coincide. -/
theorem ncard_square : (cipher.comp cipher).permLaw.support.ncard = 4 := by
  have : (cipher.comp cipher).permLaw.support =
      ((Finset.univ : Finset (Fin 2 × Fin 2)).image fun p => perm p.1 * perm p.2 :) := by
    ext g
    rw [mem_square]
    simp
  rw [this, Set.ncard_coe_finset]
  decide

end Shannon1949
