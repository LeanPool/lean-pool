/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.MoebiusSymmetry.MainTransport
public import LeanPool.MoebiusSymmetry.MainNormal

/-!
# The bound of the main theorem

Helper lemmas for `MainTheorem.lean`, ending with the two parts of the bound.

* `card_le_four_mul`: `|F| ≤ 4N`, through `theorem4_short`.
* `long_case`: for `N > n`, `N` is even, `N ≤ 2n - 2` and `|F| ≤ 2N`, through `theorem4_long`.
  An element of order `N` is conjugated to `z ↦ ζ z`; the curve is transported along; and since the
  cyclic group it generates is normal in `F`, every element of `F` is in normal form.
-/

@[expose] public section

namespace MoebiusSymmetry.Main

open MvPolynomial OnePoint

/-- In a finite cyclic or dihedral group, let `h` have the greatest order, at least `3`. Then every
element of the same order is a power of `h`. -/
theorem mem_zpowers_of_orderOf_eq {G : Type*} [Group G] [Finite G]
    (hG : IsCyclic G ∨ ∃ k : ℕ, Nonempty (G ≃* DihedralGroup k)) {h g : G}
    (hmax : ∀ x : G, orderOf x ≤ orderOf h) (h3 : 3 ≤ orderOf h) (e : orderOf g = orderOf h) :
    g ∈ Subgroup.zpowers h := by
  rcases hG with hc | ⟨k, ⟨φ⟩⟩
  · obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    have h1 : Subgroup.zpowers h = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by
      rw [Subgroup.card_top, Nat.card_zpowers, ← hx]; exact hmax x)
    rw [h1]; exact Subgroup.mem_top g
  · have : Finite (DihedralGroup k) := Finite.of_equiv G φ.toEquiv
    -- an element of order at least `3` is a power of the rotation `r 1`
    have hr : ∀ x : G, 3 ≤ orderOf x → x ∈ Subgroup.zpowers (φ.symm (DihedralGroup.r 1)) := by
      intro x hx
      rw [← φ.orderOf_eq x] at hx
      rcases hφ : φ x with i | i
      · refine ⟨(i.cast : ℤ), ?_⟩
        apply φ.injective
        simp only [map_zpow, MulEquiv.apply_symm_apply, DihedralGroup.r_one_zpow, hφ,
          ZMod.intCast_zmod_cast]
      · rw [hφ, DihedralGroup.orderOf_sr] at hx
        omega
    have h1 : Subgroup.zpowers h = Subgroup.zpowers (φ.symm (DihedralGroup.r 1)) :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hr h h3)) (by
        rw [Nat.card_zpowers, Nat.card_zpowers]; exact hmax _)
    rw [h1]; exact hr g (e ▸ h3)

theorem mem_holomorphicPart {F : Subgroup (Equiv.Perm (OnePoint ℂ))}
    {f : Equiv.Perm (OnePoint ℂ)} : f ∈ holomorphicPart F ↔ f ∈ F ∧ ∃ g, f = mobius g := by
  refine Subgroup.mem_inf.trans (and_congr_right fun _ => ?_)
  exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩

theorem IsSymmetry.mobius_or_antiMobius {n : ℕ} {P : MvPolynomial (Fin 2) ℂ}
    {f : Equiv.Perm (OnePoint ℂ)} (hf : IsSymmetry n P f) :
    (∃ g, f = mobius g) ∨ ∃ g, f = antiMobius g := by
  rcases hf with ⟨g, hg, -⟩ | ⟨g, hg, -⟩
  · exact Or.inl ⟨g, hg⟩
  · exact Or.inr ⟨g, hg⟩

/-- The holomorphic part has index at most `2`. -/
theorem index_holomorphicPart_le {F : Subgroup (Equiv.Perm (OnePoint ℂ))}
    (hF : ∀ f ∈ F, (∃ g, f = mobius g) ∨ ∃ g, f = antiMobius g) :
    ((holomorphicPart F).subgroupOf F).index ≤ 2 := by
  by_cases h : ∃ a : F, a ∉ (holomorphicPart F).subgroupOf F
  · obtain ⟨a, ha⟩ := h
    refine (Subgroup.index_eq_two_iff.mpr ⟨a, fun b => ?_⟩).le
    by_cases hb : b ∈ (holomorphicPart F).subgroupOf F
    · exact Or.inr ⟨hb, fun hba => ha ((Subgroup.mul_mem_cancel_left _ hb).mp hba)⟩
    · refine Or.inl ⟨?_, hb⟩
      have anti : ∀ c : F, c ∉ (holomorphicPart F).subgroupOf F → ∃ g, (c : _) = antiMobius g :=
        fun c hc => (hF c c.property).resolve_left fun hg =>
          hc (Subgroup.mem_subgroupOf.mpr (mem_holomorphicPart.mpr ⟨c.property, hg⟩))
      obtain ⟨g, hg⟩ := anti a ha
      obtain ⟨g', hg'⟩ := anti b hb
      refine Subgroup.mem_subgroupOf.mpr (mem_holomorphicPart.mpr ⟨(b * a).property, g' * bar g,
          ?_⟩)
      rw [Subgroup.coe_mul, hg, hg', antiMobius_mul_antiMobius]
  · push Not at h
    rw [(Subgroup.eq_top_iff' _).mpr h, Subgroup.index_top]
    exact one_le_two

/-- Theorem 4(1): `|F| ≤ 4N`. -/
theorem card_le_four_mul {F : Subgroup (Equiv.Perm (OnePoint ℂ))}
    (hF : ∀ f ∈ F, (∃ g, f = mobius g) ∨ ∃ g, f = antiMobius g)
    (hH : IsCyclic (holomorphicPart F) ∨
      ∃ k : ℕ, Nonempty (holomorphicPart F ≃* DihedralGroup k))
    {N : ℕ} (hN : ∀ h ∈ holomorphicPart F, orderOf h ≤ N) : Nat.card F ≤ 4 * N := by
  have e : (holomorphicPart F).subgroupOf F ≃* holomorphicPart F :=
    Subgroup.subgroupOfEquivOfLe inf_le_left
  refine theorem4_short ((holomorphicPart F).subgroupOf F) (index_holomorphicPart_le hF) ?_ ?_
  · rcases hH with hc | ⟨k, ⟨φ⟩⟩
    · exact Or.inl (e.isCyclic.mpr hc)
    · exact Or.inr ⟨k, ⟨e.trans φ⟩⟩
  · intro h
    rw [← e.orderOf_eq h, ← Subgroup.orderOf_coe]
    exact hN _ (e h).property

/-- Theorem 4(2). -/
theorem long_case {n N : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : IsRealCurve n P)
    {F : Subgroup (Equiv.Perm (OnePoint ℂ))} [Finite F] (hF : ∀ f ∈ F, IsSymmetry n P f)
    (hH : IsCyclic (holomorphicPart F) ∨
      ∃ k : ℕ, Nonempty (holomorphicPart F ≃* DihedralGroup k))
    (hN : ∀ h ∈ holomorphicPart F, orderOf h ≤ N) {h : Equiv.Perm (OnePoint ℂ)}
    (hh : h ∈ holomorphicPart F) (ho : orderOf h = N) (hnN : n < N) :
    Even N ∧ N + 2 ≤ 2 * n ∧ Nat.card F ≤ 2 * N := by
  have hn := hP.two_le
  have : Finite (holomorphicPart F) :=
    Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : holomorphicPart F ≤ F))
  obtain ⟨hhF, g, rfl⟩ := mem_holomorphicPart.mp hh
  have hfo : IsOfFinOrder (mobius g) := orderOf_pos_iff.mp (by omega)
  obtain ⟨k, ζ, hζ⟩ := exists_diagonal hfo
  -- conjugation by `mobius k`
  let c : Equiv.Perm (OnePoint ℂ) ≃* Equiv.Perm (OnePoint ℂ) := MulAut.conj (mobius k⁻¹)
  have hc : ∀ f, c f = mobius k⁻¹ * f * mobius k := fun f => by
    rw [MulAut.conj_apply, mobius_inv, inv_inv]
  have hcg : c (mobius g) = rotMap ζ := by rw [hc, hζ]
  have hoζ : orderOf ζ = N := by rw [← orderOf_rotMap, ← hcg, MulEquiv.orderOf_eq, ho]
  have hprim : IsPrimitiveRoot ζ N := hoζ ▸ IsPrimitiveRoot.orderOf ζ
  have hnorm : ‖(ζ : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := N)
      (by rw [← Units.val_pow_eq_pow_val, hprim.pow_eq_one, Units.val_one]) (by omega)
  have hQ := hP.pullback k
  have hsym : ∀ f ∈ F, IsSymmetry n (pullback n k P) (c f) := fun f hf => by
    rw [hc]; exact (hF f hf).conjugate hP.biDeg k
  -- `⟨h⟩` is normal in `F`, so the conjugated maps are in normal form
  have hforms : ∀ f ∈ F, IsNormalForm (c f) := by
    intro f hf
    have hmem : f * mobius g * f⁻¹ ∈ holomorphicPart F := by
      refine mem_holomorphicPart.mpr ⟨F.mul_mem (F.mul_mem hf hhF) (F.inv_mem hf), ?_⟩
      rcases (hF f hf).mobius_or_antiMobius with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨l * g * l⁻¹, by rw [mobius_mul, mobius_mul, mobius_inv]⟩
      · refine ⟨l * bar g * l⁻¹, ?_⟩
        rw [mul_inv_eq_iff_eq_mul, antiMobius_mul_mobius, mobius_mul_antiMobius,
          inv_mul_cancel_right]
    have hord : orderOf (f * mobius g * f⁻¹) = orderOf (mobius g) :=
      (MulAut.conj f).orderOf_eq (mobius g)
    have hz : (⟨_, hmem⟩ : holomorphicPart F) ∈ Subgroup.zpowers ⟨mobius g, hh⟩ := by
      refine mem_zpowers_of_orderOf_eq hH (fun x => ?_) ?_ ?_
      · rw [Subgroup.orderOf_mk (mobius g) hh, ho, ← Subgroup.orderOf_coe]; exact hN _ x.property
      · rw [Subgroup.orderOf_mk, ho]; omega
      · rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, hord]
    obtain ⟨m, hm⟩ := hz
    have hm' : mobius g ^ m = f * mobius g * f⁻¹ := congrArg Subtype.val hm
    have hrot : rotMap (ζ ^ m) = c f * rotMap ζ * (c f)⁻¹ := by
      rw [← hcg, ← map_inv, ← map_mul, ← map_mul, ← hm', map_zpow, hcg]
      exact map_zpow rotHom ζ m
    refine isNormalForm_of_conj (hsym f hf).mobius_or_antiMobius (b := ζ) (c := ζ ^ m) ?_ ?_
    · intro h1
      have h2 : orderOf (rotMap (ζ ^ m)) = N := by
        rw [hrot]
        exact ((MulAut.conj (c f)).orderOf_eq (rotMap ζ)).trans ((orderOf_rotMap ζ).trans hoζ)
      rw [h1, orderOf_rotMap, orderOf_one] at h2
      omega
    · rw [hrot, inv_mul_cancel_right]
  have hfin : (c '' (F : Set (Equiv.Perm (OnePoint ℂ)))).Finite :=
    (Set.toFinite (F : Set (Equiv.Perm (OnePoint ℂ)))).image _
  obtain ⟨hev, hle, hcard, -⟩ := theorem4_long hQ.standing hnN hprim
    (c '' (F : Set (Equiv.Perm (OnePoint ℂ)))) hfin
    (by
      rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩
      exact ⟨f * f', F.mul_mem hf hf', map_mul c f f'⟩)
    (by rintro _ ⟨f, hf, rfl⟩; exact hforms f hf)
    ⟨_, hhF, hcg⟩
    (by
      rintro a ⟨f, hf, hfa⟩
      rw [← orderOf_rotMap, ← hfa, MulEquiv.orderOf_eq]
      refine hN f (mem_holomorphicPart.mpr ⟨hf, ?_⟩)
      refine (hF f hf).mobius_or_antiMobius.resolve_right ?_
      rintro ⟨l, rfl⟩
      rw [hc, mobius_mul_antiMobius, antiMobius_mul_mobius] at hfa
      exact mobius_ne_antiMobius (CurveSymmetry.dilationMatrix a a.ne_zero) _ hfa.symm)
    ((hcg ▸ hsym _ hhF : IsSymmetry n _ (rotMap ζ)).rotate_eq hQ.biDeg hnorm)
    (by
      rintro a ⟨f, hf, hfa⟩
      exact (hfa ▸ hsym f hf : IsSymmetry n _ (conjRotMap a)).antiSwap_eq hQ.biDeg)
  rw [Set.ncard_image_of_injective _ c.injective] at hcard
  exact ⟨hev, by omega, hcard⟩

/-- The bound, with both parts of Theorem 4. -/
theorem bound {n : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hP : IsRealCurve n P)
    (F : Subgroup (Equiv.Perm (OnePoint ℂ))) (hfin : Finite F) (hF : ∀ f ∈ F, IsSymmetry n P f)
    (hH : IsCyclic (holomorphicPart F) ∨
      ∃ k : ℕ, Nonempty (holomorphicPart F ≃* DihedralGroup k)) :
    Nat.card F ≤ 4 * n ∧
      ∀ N : ℕ, IsGreatest {m | ∃ h ∈ holomorphicPart F, orderOf h = m} N →
        (N ≤ n → Nat.card F ≤ 4 * N) ∧
        (n < N → Even N ∧ N + 2 ≤ 2 * n ∧ Nat.card F ≤ 2 * N) := by
  have key : ∀ N : ℕ, IsGreatest {m | ∃ h ∈ holomorphicPart F, orderOf h = m} N →
      (N ≤ n → Nat.card F ≤ 4 * N) ∧
      (n < N → Even N ∧ N + 2 ≤ 2 * n ∧ Nat.card F ≤ 2 * N) := by
    rintro N ⟨⟨h, hh, ho⟩, hub⟩
    have hN : ∀ x ∈ holomorphicPart F, orderOf x ≤ N := fun x hx => hub ⟨x, hx, rfl⟩
    exact ⟨fun _ => card_le_four_mul (fun f hf => (hF f hf).mobius_or_antiMobius) hH hN,
      long_case hP hF hH hN hh ho⟩
  refine ⟨?_, key⟩
  have : Finite (holomorphicPart F) :=
    Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_left : holomorphicPart F ≤ F))
  obtain ⟨x, hx⟩ := Finite.exists_max fun x : holomorphicPart F => orderOf x
  have hg : IsGreatest {m | ∃ h ∈ holomorphicPart F, orderOf h = m} (orderOf x) := by
    refine ⟨⟨x, x.property, Subgroup.orderOf_coe x⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← Subgroup.orderOf_mk y hy]
    exact hx ⟨y, hy⟩
  obtain ⟨h1, h2⟩ := key _ hg
  rcases Nat.lt_or_ge n (orderOf x) with h | h
  · obtain ⟨-, h3, h4⟩ := h2 h
    omega
  · have := h1 h
    omega

end MoebiusSymmetry.Main
