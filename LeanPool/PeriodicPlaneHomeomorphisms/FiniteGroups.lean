/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import LeanPool.PeriodicPlaneHomeomorphisms.FixedPoint

/-!
# Finite groups of homeomorphisms of the plane

Let `Γ` be a finite group which acts faithfully by homeomorphisms on a space `D` homeomorphic to
the plane, and `Γ⁺ = orientationPreserving Γ φ` the subgroup of the operations which preserve the
orientation.

* `isCyclic_orientationPreserving`: `Γ⁺` is cyclic.
* `existsUnique_smul_eq`: if `Γ⁺ ≠ 1`, then `Γ` has exactly one common fixed point.
* `nonempty_mulEquiv_dihedralGroup`: if `Γ⁺ ≠ Γ`, then `Γ` is a dihedral group, of order twice the
  order of `Γ⁺`.
* `isCyclic_or_dihedral`: `Γ` is cyclic or dihedral.
* `mul_self_of_degree_eq_neg_one`: a homeomorphism of finite order of `ℂ` which reverses the
  orientation is an involution.

Each element of `Γ⁺` other than `1` has exactly one fixed point (`existsUnique_fixed`), and by a
count of orbits (`existsUnique_common_fixed`) this point is the same for all of them. The mean of
the logarithms of the elements of `Γ⁺` around this point then gives an injective character of `Γ⁺`.

By a theorem of B. de Kerékjártó the action is even conjugate to a linear one. That theorem is
**not** proved here. Nor is it proved that a homeomorphism of order `2` which reverses the
orientation has a fixed point.
-/

@[expose] public noncomputable section

namespace LeanPool.PeriodicPlaneHomeomorphisms

open Complex Set Filter Topology MulAction
open scoped Real ComplexConjugate

/-! ### A count of orbits -/

/-- If each element other than `1` of a finite group `Γ ≠ 1` has exactly one fixed point, then `Γ`
has exactly one fixed point. -/
theorem existsUnique_common_fixed {Γ X : Type*} [Group Γ] [Finite Γ] [Nontrivial Γ] [MulAction Γ X]
    (h : ∀ g : Γ, g ≠ 1 → ∃! x : X, g • x = x) : ∃! x : X, ∀ g : Γ, g • x = x := by
  classical
  obtain ⟨g₁, hg₁⟩ := exists_ne (1 : Γ)
  have huniq : ∀ x y : X, (∀ g : Γ, g • x = x) → (∀ g : Γ, g • y = y) → x = y :=
    fun x y hx hy => (h g₁ hg₁).unique (hx g₁) (hy g₁)
  have := Fintype.ofFinite Γ
  -- the points with a stabiliser other than `1`
  let Y : SubMulAction Γ X := {
    carrier := {x | ∃ g : Γ, g ≠ 1 ∧ g • x = x}
    smul_mem' := by
      rintro c x ⟨g, hg, hx⟩
      refine ⟨c * g * c⁻¹, fun h1 => hg ?_, ?_⟩
      · rwa [mul_inv_eq_one, mul_eq_left] at h1
      · rw [mul_smul, inv_smul_smul, mul_smul, hx] }
  have h' := h
  have hYf : Finite Y := by
    choose x hx _ using h
    refine Finite.of_surjective (fun g : {g : Γ // g ≠ 1} => (⟨x g g.property, g, g.property,
      hx g g.property⟩ : Y)) ?_
    rintro ⟨y, g, hg, hy⟩
    exact ⟨⟨g, hg⟩, Subtype.ext ((h' g hg).unique (hx g hg) hy)⟩
  have := Fintype.ofFinite Y
  let Ω := Quotient (orbitRel Γ Y)
  have : Fintype Ω := Fintype.ofFinite Ω
  -- Burnside's count
  have h1 : Fintype.card Y + (Fintype.card Γ - 1) = Fintype.card Ω * Fintype.card Γ := by
    rw [← sum_card_fixedBy_eq_card_orbits_mul_card_group Γ Y,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Γ))]
    congr 1
    · exact Fintype.card_congr
        ⟨fun y => ⟨y, one_smul _ _⟩, fun y => y, fun _ => rfl, fun _ => rfl⟩
    · rw [Finset.sum_congr rfl fun g hg => ?_, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul, mul_one]
      have hg' := Finset.ne_of_mem_erase hg
      obtain ⟨x, hx, hx'⟩ := h g hg'
      refine Fintype.card_eq_one_iff.2 ⟨⟨⟨x, g, hg', hx⟩, Subtype.ext hx⟩, fun y => ?_⟩
      exact Subtype.ext (Subtype.ext (hx' _ (congrArg Subtype.val y.property)))
  have h2 : 2 * Fintype.card Y ≤ Fintype.card Ω * Fintype.card Γ := by
    rw [Fintype.card_congr (selfEquivSigmaOrbits Γ Y), Fintype.card_sigma, Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul Finset.univ _ (Fintype.card Γ) fun ω _ => ?_).trans_eq
      (by rw [Finset.card_univ, smul_eq_mul])
    rw [← card_orbit_mul_card_stabilizer_eq_card_group Γ ω.out, mul_comm]
    refine Nat.mul_le_mul_left _ (Fintype.one_lt_card_iff.2 ?_)
    obtain ⟨g, hg, hx⟩ := ω.out.property
    exact ⟨⟨g, Subtype.ext hx⟩, 1, fun h3 => hg (congrArg Subtype.val h3)⟩
  have h3 : 1 < Fintype.card Γ := Fintype.one_lt_card
  have h4 : 0 < Fintype.card Ω := by
    obtain ⟨x, hx, -⟩ := h g₁ hg₁
    exact Fintype.card_pos_iff.2 ⟨Quotient.mk _ ⟨x, g₁, hg₁, hx⟩⟩
  have h5 : Fintype.card Ω = 1 := by
    by_contra h6
    have h7 : 2 * Fintype.card Γ ≤ Fintype.card Ω * Fintype.card Γ :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h6 : Fintype.card Y = 1 := by rw [h5] at h1; omega
  obtain ⟨y, hy⟩ := Fintype.card_eq_one_iff.1 h6
  have h7 : ∀ g : Γ, g • (y : X) = y := fun g => congrArg Subtype.val (hy (g • y))
  exact ⟨y, h7, fun x hx => huniq _ _ hx h7⟩

/-! ### The turns around a fixed point -/

section Turns

variable {Γ : Type*} [Group Γ] {a : ℂ} (G : Γ →* (ℂ ≃ₜ ℂ))

theorem map_mul_apply (γ δ : Γ) (w : ℂ) : G (γ * δ) w = G γ (G δ w) := by
  rw [map_mul]
  rfl

theorem iterate_card (γ : Γ) (w : ℂ) : (G γ)^[Nat.card Γ] w = w := by
  rw [← coe_pow, ← map_pow, pow_card_eq_one', map_one]
  rfl

variable {G} [Finite Γ]

/-- A finite group of orientation preserving homeomorphisms of `ℂ` with a common fixed point is
cyclic. -/
theorem isCyclic_of_fixed (hG : Function.Injective G) (hd : ∀ γ, degree (G γ) = 1)
    (ha : ∀ γ, G γ a = a) : IsCyclic Γ := by
  have := Fintype.ofFinite Γ
  have hN : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : IsPreconnected ({a}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) a).isPreconnected
  have hna : ∀ γ, ∀ w ≠ a, G γ w ≠ a := fun γ w hw h => hw ((G γ).injective (h.trans (ha γ).symm))
  have h1 := fun γ => exists_mul_exp (hd γ) a
  choose l hl hl' using h1
  simp only [ha] at hl'
  let s (w : ℂ) : ℂ := (Fintype.card Γ : ℂ)⁻¹ * ∑ g, l g w
  have hs : ContinuousOn s {a}ᶜ :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun g _ => hl g)
  -- the cocycle
  let c (g γ : Γ) (w : ℂ) : ℂ := l g (G γ w) - l (g * γ) w + l γ w
  have hcc : ∀ g γ, ∀ v ≠ a, ∀ w ≠ a, c g γ v = c g γ w := fun g γ v hv w hw => by
    have hcg : ContinuousOn (c g γ) {a}ᶜ := (((hl g).comp (G γ).continuous.continuousOn
      fun z hz => hna γ z hz).sub (hl _)).add (hl γ)
    refine eq_of_exp_eq_const hc (c := 1) hcg (fun z hz => ?_) hv hw
    change exp (l g (G γ z) - l (g * γ) z + l γ z) = 1
    have h2 := hl' (g * γ) z hz
    rw [map_mul_apply, hl' g _ (hna γ z hz), hl' γ z hz, mul_assoc] at h2
    have h3 := mul_left_cancel₀ (sub_ne_zero.2 hz) h2
    rw [exp_add, exp_sub, div_mul_eq_mul_div, div_eq_one_iff_eq (exp_ne_zero _), ← h3, mul_comm]
  let κ (γ : Γ) (w : ℂ) : ℂ := l γ w + s (G γ w) - s w
  have hκ : ∀ γ w, κ γ w = (Fintype.card Γ : ℂ)⁻¹ * ∑ g, c g γ w := fun γ w => by
    have h2 : ∑ g, l (g * γ) w = ∑ g, l g w :=
      Equiv.sum_comp (Equiv.mulRight γ) fun g => l g w
    simp only [κ, s, c, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hκc : ∀ γ, ∀ v ≠ a, ∀ w ≠ a, κ γ v = κ γ w := fun γ v hv w hw => by
    rw [hκ, hκ, Finset.sum_congr rfl fun g _ => hcc g γ v hv w hw]
  -- the character
  have hb : a + 1 ≠ a := by simp
  let χ (γ : Γ) : ℂ := exp (κ γ (a + 1))
  let h (w : ℂ) : ℂ := (w - a) * exp (s w)
  have hh : ∀ w ≠ a, h w ≠ 0 := fun w hw => mul_ne_zero (sub_ne_zero.2 hw) (exp_ne_zero _)
  have hχ : ∀ γ, ∀ w ≠ a, h (G γ w) = χ γ * h w := fun γ w hw => by
    simp only [χ, h]
    rw [hκc γ _ hb w hw, hl' γ w hw]
    simp only [κ]
    rw [exp_sub, exp_add]
    field_simp [exp_ne_zero]
  let X : Γ →* ℂ := {
    toFun := χ
    map_one' := by
      have h2 := hχ 1 _ hb
      rw [map_one] at h2
      exact (mul_eq_right₀ (hh _ hb)).1 h2.symm
    map_mul' γ δ := by
      have h2 := hχ (γ * δ) _ hb
      rw [map_mul_apply, hχ γ _ (hna δ _ hb), hχ δ _ hb, ← mul_assoc] at h2
      exact (mul_right_cancel₀ (hh _ hb) h2).symm }
  refine isCyclic_of_injective_ringHom X ((injective_iff_map_eq_one X).2 fun γ hγ => hG ?_)
  -- the kernel
  have h3 : ∀ w ≠ a, G γ w - a = (w - a) * exp (s w - s (G γ w)) := fun w hw => by
    have h4 : exp (κ γ w) = 1 := by rw [← hκc γ _ hb w hw]; exact hγ
    rw [hl' γ w hw]
    congr 1
    rw [show l γ w = κ γ w + (s w - s (G γ w)) by simp only [κ]; ring, exp_add, h4, one_mul]
  rw [map_one]
  refine Homeomorph.ext (eq_id_of_orbitSum (Nat.card_pos (α := Γ)) (iterate_card G γ) (hd γ) (ha γ)
    (hs.sub (hs.comp (G γ).continuous.continuousOn fun z hz => hna γ z hz)) h3 fun w _ => ?_)
  have h4 := Finset.sum_range_sub (fun k => s ((G γ)^[k] w)) (Nat.card Γ)
  rw [iterate_card G] at h4
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id, sub_self] at h4
  rw [orbitSum, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← h4]
  exact Finset.sum_congr rfl fun k _ => neg_sub _ _

end Turns

/-! ### Homeomorphisms which reverse the orientation -/

/-- An orientation reversing homeomorphism of finite order of `ℂ` with a fixed point is an
involution. The hypothesis on the fixed point is not needed: `mul_self_of_degree_eq_neg_one`. -/
theorem apply_apply_of_fixed {g : ℂ ≃ₜ ℂ} (h : degree g = -1) {m : ℕ} (hm : 0 < m)
    (hg : ∀ z, g^[m] z = z) {a : ℂ} (ha : g a = a) (z : ℂ) : g (g z) = z := by
  obtain ⟨μ₀, hμ₀, hμ₀'⟩ := exists_zpow_mul_exp g a
  rw [ha, h, Units.val_neg, Units.val_one] at hμ₀'
  have hna : ∀ w ≠ a, g w ≠ a := fun w hw h1 => hw (g.injective (h1.trans ha.symm))
  -- `g w - a` is `conj (w - a)` times an exponential
  let μ (w : ℂ) : ℂ := μ₀ w - 2 * (Real.log ‖w - a‖ : ℝ)
  have hμ : ContinuousOn μ {a}ᶜ := by
    refine hμ₀.sub (continuousOn_const.mul (continuous_ofReal.comp_continuousOn ?_))
    exact ContinuousOn.log (by fun_prop) fun w hw => norm_ne_zero_iff.2 (sub_ne_zero.2 hw)
  have hμ' : ∀ w ≠ a, g w - a = conj (w - a) * exp (μ w) := fun w hw => by
    have h1 := sub_ne_zero.2 hw
    have h2 : exp (2 * (Real.log ‖w - a‖ : ℝ)) = conj (w - a) * (w - a) := by
      rw [two_mul, exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 h1), conj_mul']
      ring
    rw [hμ₀' w hw, exp_sub, h2, zpow_neg_one]
    have h3 : conj (w - a) ≠ 0 := (map_ne_zero _).2 h1
    field_simp
  let G : ℂ ≃ₜ ℂ := g * g
  have hGd : degree G = 1 := by rw [map_mul, h]; decide
  have hG : ∀ w, G w = g (g w) := fun _ => rfl
  have hGk : ∀ (k : ℕ) (w : ℂ), G^[k] w = g^[2 * k] w := fun k w => by
    rw [Function.iterate_mul]; rfl
  let l (w : ℂ) : ℂ := conj (μ w) + μ (g w)
  have hl : ContinuousOn l {a}ᶜ :=
    (continuous_conj.comp_continuousOn hμ).add (hμ.comp g.continuous.continuousOn hna)
  have hl' : ∀ w ≠ a, G w - a = (w - a) * exp (l w) := fun w hw => by
    rw [hG, hμ' _ (hna w hw), hμ' w hw, map_mul, conj_conj, ← exp_conj, exp_add, mul_assoc]
  have hGa : G a = a := by rw [hG, ha, ha]
  have hGm : ∀ w, G^[m] w = w := fun w => by
    rw [hGk, mul_comm, Function.iterate_mul, Function.iterate_fixed (hg w)]
  -- the sum of `l` on an orbit is a constant, equal to its conjugate
  have h1 : ∀ w ≠ a, exp (orbitSum G l m w) = 1 := fun w hw => by
    have h2 := iterate_eq hGa hl' m hw
    rw [hGm] at h2
    exact (mul_eq_left₀ (sub_ne_zero.2 hw)).1 h2.symm
  refine eq_id_of_orbitSum hm hGm hGd hGa hl hl' (fun w hw => ?_) z
  have hc : IsPreconnected ({a}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) a).isPreconnected
  have h2 : orbitSum G l m (g w) = orbitSum G l m w :=
    eq_of_exp_eq_const hc (continuousOn_orbitSum hGa hl m) h1 (hna w hw) hw
  have h3 : orbitSum G l m (g w) = conj (orbitSum G l m w) := by
    let M (w : ℂ) : ℂ := ∑ k ∈ Finset.range m, μ (G^[k] w)
    have h4 : ∀ w, orbitSum G l m w = conj (M w) + M (g w) := fun w => by
      simp only [orbitSum, l, M, Finset.sum_add_distrib, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hGk, hGk, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' (⇑g)]
    have h5 : M (g (g w)) = M w := by
      have h6 := Finset.sum_range_succ (fun k => μ (G^[k] w)) m
      rw [Finset.sum_range_succ', hGm] at h6
      exact add_right_cancel h6
    rw [h4, h4, h5, map_add, conj_conj, add_comm]
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 w hw)
  have h4 : orbitSum G l m w = conj (orbitSum G l m w) := h2.symm.trans h3
  rw [hn] at h4 ⊢
  have h5 : (n : ℂ) * (2 * π * I) = -(n * (2 * π * I)) := by
    simpa [Complex.conj_ofNat] using h4
  exact self_eq_neg.1 h5

/-- **A homeomorphism of finite order of `ℂ` which reverses the orientation is an involution.** -/
theorem mul_self_of_degree_eq_neg_one {g : ℂ ≃ₜ ℂ} (hg : IsOfFinOrder g) (h : degree g = -1) :
    g * g = 1 := by
  by_contra h1
  have hd : degree (g * g) = 1 := by rw [map_mul, h]; decide
  obtain ⟨a, ha, ha'⟩ := existsUnique_fixed (by simpa [pow_two] using hg.pow (n := 2)) hd h1
  obtain ⟨m, hm, hgm⟩ := exists_iterate_eq hg
  exact h1 (Homeomorph.ext (apply_apply_of_fixed h hm hgm (ha' (g a) (congrArg g ha))))

/-! ### The groups of homeomorphisms of `ℂ` -/

section Groups

variable {Γ : Type*} [Group Γ] [Finite Γ] {G : Γ →* (ℂ ≃ₜ ℂ)}

theorem isOfFinOrder_map (G : Γ →* (ℂ ≃ₜ ℂ)) (γ : Γ) : IsOfFinOrder (G γ) :=
  G.isOfFinOrder (isOfFinOrder_of_finite γ)

/-- If a finite group `Γ` of homeomorphisms of `ℂ` has an element other than `1` which preserves
the orientation, then `Γ` has exactly one fixed point. -/
theorem existsUnique_fixed_of_ker_ne_bot (hG : Function.Injective G)
    (h : (degree.comp G).ker ≠ ⊥) : ∃! x : ℂ, ∀ γ, G γ x = x := by
  let K := (degree.comp G).ker
  have : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).2 h
  let _ : MulAction K ℂ := MulAction.compHom ℂ (G.comp K.subtype)
  obtain ⟨x, hx, hx'⟩ := existsUnique_common_fixed (Γ := K) (X := ℂ) fun γ hγ =>
    existsUnique_fixed (isOfFinOrder_map G γ) γ.property fun h1 =>
      hγ (Subtype.ext (hG (h1.trans (map_one G).symm)))
  refine ⟨x, fun γ => hx' (G γ x) fun k => ?_, fun y hy => hx' y fun k => hy k⟩
  have h1 : G (γ⁻¹ * k * γ) x = x := hx ⟨γ⁻¹ * k * γ, by
    simpa using (inferInstance : K.Normal).conj_mem k k.property γ⁻¹⟩
  change G k (G γ x) = G γ x
  rw [← map_mul_apply, show (k : Γ) * γ = γ * (γ⁻¹ * k * γ) by group, map_mul_apply, h1]

/-- The orientation preserving elements of a finite group of homeomorphisms of `ℂ` are a cyclic
group. -/
theorem isCyclic_ker (hG : Function.Injective G) : IsCyclic (degree.comp G).ker := by
  by_cases h : (degree.comp G).ker = ⊥
  · rw [h]
    infer_instance
  obtain ⟨x, hx, -⟩ := existsUnique_fixed_of_ker_ne_bot hG h
  exact isCyclic_of_fixed (G := G.comp (degree.comp G).ker.subtype)
    (hG.comp Subtype.val_injective) (fun γ => γ.property) (a := x) fun γ => hx γ

/-- A finite group of homeomorphisms of `ℂ` with an element which reverses the orientation is a
dihedral group. -/
theorem nonempty_mulEquiv_dihedralGroup_of_ker_ne_top (hG : Function.Injective G)
    (h : (degree.comp G).ker ≠ ⊤) :
    Nonempty (Γ ≃* DihedralGroup (Nat.card (degree.comp G).ker)) := by
  set K := (degree.comp G).ker with hK
  have hKm : ∀ γ, γ ∈ K ↔ degree (G γ) = 1 := fun γ => Iff.rfl
  have hd : ∀ γ ∉ K, degree (G γ) = -1 := fun γ hγ =>
    (Int.units_eq_one_or (degree (G γ))).resolve_left hγ
  have h2 : ∀ γ ∉ K, γ * γ = 1 := fun γ hγ => hG (by
    rw [map_mul, map_one, mul_self_of_degree_eq_neg_one (isOfFinOrder_map G γ) (hd γ hγ)])
  obtain ⟨r, hr⟩ : ∃ r, r ∉ K := by
    by_contra! h1
    exact h (eq_top_iff.2 fun γ _ => h1 γ)
  obtain ⟨c, hc⟩ := (isCyclic_ker hG).exists_generator
  have hrc : r * c ∉ K := fun h1 => hr ((Subgroup.mul_mem_cancel_right K c.property).1 h1)
  have hmul : r * (r * c) = c := by rw [← mul_assoc, h2 r hr, one_mul]
  refine (TauCeti.nonempty_dihedralGroup_mulEquiv (h2 r hr) (h2 _ hrc)
    (fun h1 => hr (h1 ▸ one_mem K)) (fun h1 => hrc (h1 ▸ one_mem K)) ?_ ?_).map MulEquiv.symm
  · rw [hmul, Subgroup.orderOf_coe]
    exact orderOf_eq_card_of_forall_mem_zpowers hc
  set L := Subgroup.closure ({r, r * (c : Γ)} : Set Γ)
  have hrL : r ∈ L := Subgroup.subset_closure (mem_insert _ _)
  have hcL : (c : Γ) ∈ L :=
    hmul ▸ mul_mem hrL (Subgroup.subset_closure (mem_insert_of_mem _ (mem_singleton _)))
  have hKL : ∀ γ ∈ K, γ ∈ L := fun γ hγ => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hc ⟨γ, hγ⟩)
    exact (show (c : Γ) ^ k = γ from congrArg Subtype.val hk) ▸ zpow_mem hcL k
  refine eq_top_iff.2 fun γ _ => ?_
  by_cases hγ : γ ∈ K
  · exact hKL γ hγ
  refine (Subgroup.mul_mem_cancel_left L hrL).1 (hKL _ ((hKm _).2 ?_))
  rw [map_mul, map_mul, hd r hr, hd γ hγ]
  decide

end Groups

/-! ### Actions on a space homeomorphic to the plane -/

section Actions

variable {D : Type*} [TopologicalSpace D] (φ : D ≃ₜ ℂ)

/-- The isomorphism between the homeomorphisms of `D` and those of `ℂ` given by a homeomorphism
of `D` onto `ℂ`. -/
def homeomorphCongr : (D ≃ₜ D) ≃* (ℂ ≃ₜ ℂ) where
  toFun k := (φ.symm.trans k).trans φ
  invFun k := (φ.trans k).trans φ.symm
  left_inv k := by ext; simp
  right_inv k := by ext; simp
  map_mul' k k' := by
    ext w
    change φ (k (k' (φ.symm w))) = φ (k (φ.symm (φ (k' (φ.symm w)))))
    rw [φ.symm_apply_apply]

/-- The degree of a homeomorphism of `D` does not depend on the homeomorphism of `D` onto `ℂ`. -/
theorem degree_homeomorphCongr (φ ψ : D ≃ₜ ℂ) (k : D ≃ₜ D) :
    degree (homeomorphCongr φ k) = degree (homeomorphCongr ψ k) := by
  let c : ℂ ≃ₜ ℂ := φ.symm.trans ψ
  have h : homeomorphCongr ψ k = c * homeomorphCongr φ k * c⁻¹ := by
    ext w
    change ψ (k (ψ.symm w)) = ψ (φ.symm (φ (k (φ.symm (φ (ψ.symm w))))))
    rw [φ.symm_apply_apply, φ.symm_apply_apply]
  rw [h, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

variable (Γ : Type*) [Group Γ] [MulAction Γ D] [ContinuousConstSMul Γ D]

/-- An action by homeomorphisms on `D`, carried to `ℂ`. -/
def toHomeomorphPlane : Γ →* (ℂ ≃ₜ ℂ) :=
  (homeomorphCongr φ).toMonoidHom.comp
    { toFun := Homeomorph.smul
      map_one' := by ext; simp
      map_mul' := fun γ δ => by ext x; exact mul_smul γ δ x }

variable {Γ} in
theorem toHomeomorphPlane_apply (γ : Γ) (x : D) : toHomeomorphPlane φ Γ γ (φ x) = φ (γ • x) := by
  change φ (γ • φ.symm (φ x)) = _
  rw [φ.symm_apply_apply]

theorem toHomeomorphPlane_injective [FaithfulSMul Γ D] :
    Function.Injective (toHomeomorphPlane φ Γ) := fun γ δ h =>
  eq_of_smul_eq_smul (α := D) fun x => φ.injective (by
    rw [← toHomeomorphPlane_apply, h, toHomeomorphPlane_apply])

/-- The subgroup of the operations of `Γ` on `D` which preserve the orientation. It does not
depend on the homeomorphism `φ` of `D` onto `ℂ`: `orientationPreserving_eq`. -/
def orientationPreserving : Subgroup Γ := (degree.comp (toHomeomorphPlane φ Γ)).ker

theorem mem_orientationPreserving {γ : Γ} :
    γ ∈ orientationPreserving φ Γ ↔ degree (toHomeomorphPlane φ Γ γ) = 1 :=
  Iff.rfl

theorem orientationPreserving_eq (φ ψ : D ≃ₜ ℂ) :
    orientationPreserving φ Γ = orientationPreserving ψ Γ :=
  Subgroup.ext fun γ => by
    rw [mem_orientationPreserving, mem_orientationPreserving]
    exact (degree_homeomorphCongr φ ψ (Homeomorph.smul γ)).congr_left

variable [Finite Γ] [FaithfulSMul Γ D]

/-- If a finite group acts faithfully by homeomorphisms on a space homeomorphic to the plane, the
operations which preserve the orientation are a cyclic group. -/
theorem isCyclic_orientationPreserving : IsCyclic (orientationPreserving φ Γ) :=
  isCyclic_ker (toHomeomorphPlane_injective φ Γ)

/-- **Common fixed point.** If a finite group `Γ` acts faithfully by homeomorphisms on a space
homeomorphic to the plane, and if an element other than `1` preserves the orientation, then `Γ` has
exactly one fixed point. -/
theorem existsUnique_smul_eq (h : orientationPreserving φ Γ ≠ ⊥) :
    ∃! x : D, ∀ γ : Γ, γ • x = x := by
  obtain ⟨w, hw, hw'⟩ := existsUnique_fixed_of_ker_ne_bot (toHomeomorphPlane_injective φ Γ) h
  refine ⟨φ.symm w, fun γ => φ.injective ?_, fun y hy => φ.injective ?_⟩
  · rw [← toHomeomorphPlane_apply, φ.apply_symm_apply, hw]
  · rw [φ.apply_symm_apply]
    exact hw' _ fun γ => by rw [toHomeomorphPlane_apply, hy]

/-- If a finite group `Γ` acts faithfully by homeomorphisms on a space homeomorphic to the plane,
and if an element reverses the orientation, then `Γ` is a dihedral group. -/
theorem nonempty_mulEquiv_dihedralGroup (h : orientationPreserving φ Γ ≠ ⊤) :
    Nonempty (Γ ≃* DihedralGroup (Nat.card (orientationPreserving φ Γ))) :=
  nonempty_mulEquiv_dihedralGroup_of_ker_ne_top (toHomeomorphPlane_injective φ Γ) h

include φ in
/-- **A finite group which acts faithfully by homeomorphisms on a space homeomorphic to the plane
is cyclic or dihedral.** -/
theorem isCyclic_or_dihedral :
    IsCyclic Γ ∨ ∃ n, 0 < n ∧ Nonempty (Γ ≃* DihedralGroup n) := by
  by_cases h : orientationPreserving φ Γ = ⊤
  · have h1 := isCyclic_orientationPreserving φ Γ
    rw [h] at h1
    exact Or.inl (Subgroup.topEquiv.isCyclic.1 h1)
  · exact Or.inr ⟨_, Nat.card_pos, nonempty_mulEquiv_dihedralGroup φ Γ h⟩

end Actions

end LeanPool.PeriodicPlaneHomeomorphisms
