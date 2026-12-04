/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P79.Def
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import LeanPool.Dart.Proofs.Localization.GoldieQuotient

/-! # Bounded two-sided chain domains are FPF

Let `R` be a domain whose principal left ideals and principal right ideals both form chains, and
which is **left bounded** in the weak sense that every nonzero principal left ideal `R a` contains
`t R` for some `t ≠ 0`.  Then `R` is left FPF (`PROP_000079`).

* Left chain ⟹ left Ore; `D = R⁰⁻¹R` is a division ring, and right chain makes `R` a total
  subring: every `q ∈ D` has `q ∈ R` or `q⁻¹ ∈ R`.
* A f.g. faithful `M` has a generator `g₀` with zero annihilator (otherwise boundedness produces
  `t ≠ 0` with `t R` killing all generators, hence `M`).
* Presenting `M = Rᵏ/N`, the `D`-span of `N` misses `e₀` (clearing denominators would make `g₀`
  torsion), so a `D`-linear `λ : Dᵏ → D` kills `N` and not `e₀`.  Its values `λ(eⱼ)` are all
  left `R`-multiples of one nonzero `λ(e_{j₀})` (totality), and `λ · λ(e_{j₀})⁻¹` restricted to
  `Rᵏ` descends to `M → R` with `g_{j₀} ↦ 1`.

This is the argument for `RING_000153`, with the structure theory of
torsion-free modules replaced by linear algebra over `D`. -/

@[expose] public section

universe u

namespace DartLean



namespace ChainDomainFPF

open OreLocalization nonZeroDivisors

variable {R : Type u} [Ring R] [IsDomain R]

theorem exists_ore (hL : ∀ a b : R, (∃ c, c * b = a) ∨ (∃ c, c * a = b)) (r : R) (s : R⁰) :
    ∃ (u : R⁰) (v : R), v * (s : R) = (u : R) * r := by
  rcases hL r s with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨1, c, by rw [hc, OneMemClass.coe_one, one_mul]⟩
  · by_cases hr : r = 0
    · exact ⟨1, 0, by rw [hr, zero_mul, mul_zero]⟩
    · have hc0 : c ≠ 0 := by
        rintro rfl
        exact nonZeroDivisors.ne_zero s.property (by rw [← hc, zero_mul])
      exact ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩, 1, by rw [one_mul, ← hc]⟩

/-- The left Ore structure of a left chain domain. -/
@[instance_reducible] noncomputable def oreSet
    (hL : ∀ a b : R, (∃ c, c * b = a) ∨ (∃ c, c * a = b)) : OreSet R⁰ where
  ore_right_cancel r₁ r₂ s hs := by
    refine ⟨1, ?_⟩
    have hzero : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hs, sub_self]
    have hr : r₁ = r₂ := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ hzero)
    rw [hr]
  oreNum r s := (exists_ore hL r s).choose_spec.choose
  oreDenom r s := (exists_ore hL r s).choose
  ore_eq r s := (exists_ore hL r s).choose_spec.choose_spec.symm

section Ore

variable [OreSet R⁰]

omit [IsDomain R] in
theorem ι_ne_zero {r : R} (hr : r ≠ 0) : DartLean.GoldieQuotient.ι r ≠ 0 := fun h =>
  hr (DartLean.GoldieQuotient.ι_injective (by rw [h, map_zero]))

/-- Every element of `D` is a left fraction: `s q = r`. -/
theorem exists_mul_eq (q : R[R⁰⁻¹]) : ∃ (r : R) (s : R), s ≠ 0 ∧ DartLean.GoldieQuotient.ι s * q =
    DartLean.GoldieQuotient.ι r := by
  induction q with
  | _ r s =>
    exact ⟨r, s, nonZeroDivisors.ne_zero s.property, OreLocalization.mul_cancel⟩

/-- **Totality**: every `q ∈ D` lies in `R` or has its inverse in `R`. -/
theorem total (hR : ∀ a b : R, (∃ c, b * c = a) ∨ (∃ c, a * c = b)) (q : R[R⁰⁻¹]) :
    (∃ r, q = DartLean.GoldieQuotient.ι r) ∨ (∃ r, DartLean.GoldieQuotient.ι r * q = 1) := by
  obtain ⟨r, s, hs, hq⟩ := exists_mul_eq q
  rcases hR r s with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine Or.inl ⟨c, mul_left_cancel₀ (ι_ne_zero hs) ?_⟩
    rw [hq, ← hc, map_mul]
  · have hr : r ≠ 0 := by
      rintro rfl
      exact hs (by rw [← hc, zero_mul])
    refine Or.inr ⟨c, mul_left_cancel₀ (ι_ne_zero hr) ?_⟩
    rw [← mul_assoc, ← map_mul, hc, hq, mul_one]

/-- Any two elements of `D` are left `R`-comparable. -/
theorem comparable (hR : ∀ a b : R, (∃ c, b * c = a) ∨ (∃ c, a * c = b)) (p q : R[R⁰⁻¹]) :
    (∃ a, p = DartLean.GoldieQuotient.ι a * q) ∨ (∃ a, q = DartLean.GoldieQuotient.ι a * p) := by
  by_cases hq : q = 0
  · exact Or.inr ⟨0, by rw [hq, map_zero, zero_mul]⟩
  rcases total hR (p * q⁻¹) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨r, by rw [← hr, mul_assoc, inv_mul_cancel₀ hq, mul_one]⟩
  · refine Or.inr ⟨r, ?_⟩
    have : DartLean.GoldieQuotient.ι r * p * q⁻¹ = 1 := by rw [mul_assoc, hr]
    calc q = DartLean.GoldieQuotient.ι r * p * q⁻¹ * q := by rw [this, one_mul]
      _ = DartLean.GoldieQuotient.ι r * p := by rw [mul_assoc, inv_mul_cancel₀ hq, mul_one]

end Ore

/-- **A faithful f.g. module over a bounded domain has a generator with zero annihilator.** -/
theorem exists_torsionFree_generator
    (hbdd : ∀ a : R, a ≠ 0 → ∃ t : R, t ≠ 0 ∧ ∀ r : R, ∃ c : R, t * r = c * a)
    {M : Type*} [AddCommGroup M] [Module R M] [FaithfulSMul R M] {k : ℕ} (g : Fin k → M)
    (hg : Submodule.span R (Set.range g) = ⊤) :
    ∃ i, ∀ a : R, a • g i = 0 → a = 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ s : Finset (Fin k), ∃ t : R, t ≠ 0 ∧ ∀ i ∈ s, ∀ r : R, (t * r) • g i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i s hi ih =>
      obtain ⟨t, ht, hts⟩ := ih
      obtain ⟨a, hai, ha⟩ := hcon i
      obtain ⟨tᵢ, htᵢ, htᵢa⟩ := hbdd a ha
      refine ⟨tᵢ * t, mul_ne_zero htᵢ ht, fun j hj r => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · obtain ⟨c, hc⟩ := htᵢa (t * r)
        rw [mul_assoc, hc, mul_smul, hai, smul_zero]
      · rw [mul_assoc, mul_smul, hts j hj r, smul_zero]
  obtain ⟨t, ht, hts⟩ := key Finset.univ
  have hall : ∀ m ∈ Submodule.span R (Set.range g), ∀ r : R, (t * r) • m = 0 := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hts i (Finset.mem_univ i)
    | zero => intro r; rw [smul_zero]
    | add x y _ _ hx hy => intro r; rw [smul_add, hx r, hy r, add_zero]
    | smul a x _ hx => intro r; rw [← mul_smul, mul_assoc, hx]
  refine ht (FaithfulSMul.eq_of_smul_eq_smul (M := R) (α := M) fun m => ?_)
  rw [zero_smul, ← mul_one t]
  exact hall m (hg ▸ Submodule.mem_top) 1

open scoped Classical in
/-- **A bounded two-sided chain domain is left FPF.** -/
theorem P79_left (hL : ∀ a b : R, (∃ c, c * b = a) ∨ (∃ c, c * a = b))
    (hR : ∀ a b : R, (∃ c, b * c = a) ∨ (∃ c, a * c = b))
    (hbdd : ∀ a : R, a ≠ 0 → ∃ t : R, t ≠ 0 ∧ ∀ r : R, ∃ c : R, t * r = c * a) :
    P79.left R := by
  let _ : OreSet R⁰ := oreSet hL
  intro M _ _ hfin hfaith
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨i₀, hi₀⟩ := exists_torsionFree_generator hbdd g hg
  set lc : (Fin k → R) →ₗ[R] M := Fintype.linearCombination R g with hlcdef
  have hlc : ∀ c, lc c = ∑ i, c i • g i := fun c => Fintype.linearCombination_apply R g c
  set W : Submodule R[R⁰⁻¹] (Fin k → R[R⁰⁻¹]) :=
    Submodule.span R[R⁰⁻¹] (Set.range fun c : LinearMap.ker lc => fun i =>
      DartLean.GoldieQuotient.ι (c.val i))
  have hP : ∀ w ∈ W, ∃ a : R, a ≠ 0 ∧ ∃ c ∈ LinearMap.ker lc, ∀ i, DartLean.GoldieQuotient.ι a * w
    i = DartLean.GoldieQuotient.ι (c i) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact ⟨1, one_ne_zero, c.val, c.property, fun i => by rw [map_one, one_mul]⟩
    | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, fun i => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a₁, ha₁, c₁, hc₁, h₁⟩ := hx
      obtain ⟨a₂, ha₂, c₂, hc₂, h₂⟩ := hy
      obtain ⟨u, v, huv, hne⟩ : ∃ u v : R, u * a₁ = v * a₂ ∧ u * a₁ ≠ 0 := by
        rcases hL a₁ a₂ with ⟨c, hc⟩ | ⟨c, hc⟩
        · exact ⟨1, c, by rw [one_mul, hc], by rwa [one_mul]⟩
        · exact ⟨c, 1, by rw [one_mul, hc], by rwa [hc]⟩
      refine ⟨u * a₁, hne, u • c₁ + v • c₂,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hc₁) (Submodule.smul_mem _ _ hc₂),
        fun i => ?_⟩
      rw [Pi.add_apply, mul_add]
      nth_rewrite 2 [huv]
      rw [map_mul, map_mul, mul_assoc, mul_assoc, h₁, h₂]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    | smul d x _ hx =>
      obtain ⟨a, ha, c, hc, h⟩ := hx
      have hda : d = d * (DartLean.GoldieQuotient.ι a)⁻¹ * DartLean.GoldieQuotient.ι a := by
        rw [mul_assoc, inv_mul_cancel₀ (ι_ne_zero ha), mul_one]
      rcases total hR (d * (DartLean.GoldieQuotient.ι a)⁻¹) with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨1, one_ne_zero, r • c, Submodule.smul_mem _ _ hc, fun i => ?_⟩
        rw [map_one, one_mul, Pi.smul_apply, smul_eq_mul, hda, hr, mul_assoc, h i,
          Pi.smul_apply, smul_eq_mul, map_mul]
      · have hr0 : r ≠ 0 := by
          rintro rfl
          rw [map_zero, zero_mul] at hr
          exact zero_ne_one hr
        refine ⟨r, hr0, c, hc, fun i => ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, ← h i, hda, ← mul_assoc, ← mul_assoc, hr, one_mul]
  have hnot : (Pi.single i₀ (1 : R[R⁰⁻¹]) : Fin k → R[R⁰⁻¹]) ∉ W := by
    intro hmem
    obtain ⟨a, ha, c, hc, h⟩ := hP _ hmem
    have hci : ∀ i, c i = if i = i₀ then a else 0 := by
      intro i
      apply DartLean.GoldieQuotient.ι_injective
      rw [← h i]
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    have hlcc : lc c = a • g i₀ := by
      rw [hlc]
      simp [hci]
    rw [LinearMap.mem_ker, hlcc] at hc
    exact ha (hi₀ a hc)
  obtain ⟨f, hf0, hWf⟩ := Submodule.exists_le_ker_of_notMem hnot
  set cv : Fin k → R[R⁰⁻¹] := fun j => f (Pi.single j 1) with hcv
  have hfv : ∀ v : Fin k → R[R⁰⁻¹], f v = ∑ j, v j * cv j := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, cv]
  have hmax : ∀ s : Finset (Fin k), ∃ j₀, ∀ j ∈ s, ∃ a : R, cv j = DartLean.GoldieQuotient.ι a *
    cv j₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨i₀, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j s hj ih =>
      obtain ⟨j₀, hj₀⟩ := ih
      rcases comparable hR (cv j) (cv j₀) with ⟨a, ha⟩ | ⟨a, ha⟩
      · refine ⟨j₀, fun j' hj' => ?_⟩
        rcases Finset.mem_insert.mp hj' with rfl | hj'
        · exact ⟨a, ha⟩
        · exact hj₀ j' hj'
      · refine ⟨j, fun j' hj' => ?_⟩
        rcases Finset.mem_insert.mp hj' with rfl | hj'
        · exact ⟨1, by rw [map_one, one_mul]⟩
        · obtain ⟨b, hb⟩ := hj₀ j' hj'
          exact ⟨b * a, by rw [hb, ha, map_mul, mul_assoc]⟩
  obtain ⟨j₀, hj₀⟩ := hmax Finset.univ
  choose a ha using fun j => hj₀ j (Finset.mem_univ j)
  have hcj₀ : cv j₀ ≠ 0 := by
    intro h0
    apply hf0
    change cv i₀ = 0
    rw [ha i₀, h0, mul_zero]
  have haj₀ : a j₀ = 1 := by
    apply DartLean.GoldieQuotient.ι_injective
    rw [map_one]
    refine mul_right_cancel₀ hcj₀ ?_
    rw [← ha j₀, one_mul]
  set Ψ : (Fin k → R) →ₗ[R] R := Fintype.linearCombination R a
  have hker : LinearMap.ker lc ≤ LinearMap.ker Ψ := by
    intro c hc
    have hW : (fun i => DartLean.GoldieQuotient.ι (c i)) ∈ W := Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
    have h0 : f (fun i => DartLean.GoldieQuotient.ι (c i)) = 0 := hWf hW
    rw [hfv] at h0
    have hsum : ∑ j, DartLean.GoldieQuotient.ι (c j) * cv j = DartLean.GoldieQuotient.ι (∑ j, c j
      * a j) * cv j₀ := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ha j, map_mul, mul_assoc]
    rw [hsum] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_right hcj₀
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    apply DartLean.GoldieQuotient.ι_injective
    rw [map_zero, ← h1]
    simp only [smul_eq_mul]
  have hsurj : Function.Surjective lc := by
    rw [← LinearMap.range_eq_top, hlcdef, Fintype.range_linearCombination]
    exact hg
  set Λ : M →ₗ[R] R := (LinearMap.ker lc).liftQ Ψ hker ∘ₗ
    (lc.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hΛ : Λ (g j₀) = 1 := by
    have hgj : g j₀ = lc (Pi.single j₀ 1) := by
      rw [hlc, Finset.sum_eq_single j₀]
      · rw [Pi.single_eq_same, one_smul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [Λ, LinearMap.comp_apply, hgj, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single j₀]
    · rw [Pi.single_eq_same, smul_eq_mul, one_mul, haj₀]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨1, Λ ∘ₗ LinearMap.proj 0, fun r => ⟨fun _ => r • g j₀, ?_⟩⟩
  simp [hΛ]

end ChainDomainFPF

end DartLean
