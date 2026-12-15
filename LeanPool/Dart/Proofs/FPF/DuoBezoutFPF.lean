/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.FPF.ChainDomainFPF
public import LeanPool.Dart.RingProperties.P84.Def
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Bounded Bezout Ore domains are FPF; duo ⟹ Bezout transfer

Let `R` be a domain that is left Bezout, left and right Ore, and **left bounded** in the
elementwise sense that every `R a` (`a ≠ 0`) contains `t R` for some `t ≠ 0`.  Then `R` is left
FPF (`PROP_000079`, left-handed): `P79_left_of_bounded`.  This is the left-handed "if" half of
Faith–Page, *FPF Ring Theory*, Theorem 4.7 (a right bounded ring, Goldie on both sides, in which
every nonzero f.g. right ideal is a generator, is right FPF), specialized to Bezout domains.

* A f.g. faithful `M` has a generator with zero annihilator
  (`ChainDomainFPF.exists_torsionFree_generator`, which only uses boundedness).
* Presenting `M = Rᵏ/N`, the `D`-span of `N` (`D = R⁰⁻¹R`, left Ore) misses that generator, so a
  `D`-linear `f : Dᵏ → D` kills `N` but not it.  Right Ore gives a common right denominator `d`
  of the values `f(eⱼ)`, so `f · d` restricts to a nonzero `R`-linear `Λ : M → R`.
* The image of `Λ` is a nonzero f.g. left ideal, principal `R b` (left Bezout), and
  `m ↦ Λ(m) b⁻¹` is a surjection `M ↠ R`.

Also: elementwise forms of left/right duo (`P84`), left Bezout from a chain of left ideals,
the boundedness of a left chain domain that is right duo, and the transfer
"left Bezout ∧ right duo ⟹ right Bezout" (`isBezout_op_of_rightDuo`). -/

@[expose] public section

universe u

namespace DartLean



namespace DuoBezoutFPF

open OreLocalization nonZeroDivisors ChainDomainFPF MulOpposite

variable {R : Type u} [Ring R]

/-- Right duo, elementwise: `R a ⊆ a R`. -/
theorem rightDuo_elem (h : P84.right R) (a r : R) : ∃ c, r * a = a * c := by
  have := h (Ideal.span {op a})
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
    (Ideal.mul_mem_right (op r) _ (Ideal.mem_span_singleton_self (op a)))
  exact ⟨c.unop, by simpa using congrArg unop hc.symm⟩

/-- **Left Bezout ∧ right duo ⟹ right Bezout.** If `Σ R xᵢ = R d`, then `R d ⊆ d R` and
`R xᵢ ⊆ xᵢ R` give `Σ xᵢ R = d R`. -/
theorem isBezout_op_of_rightDuo [IsBezout R] (hD : ∀ a r : R, ∃ c, r * a = a * c) :
    IsBezout Rᵐᵒᵖ where
  isPrincipal_of_FG I hI := by
    classical
    obtain ⟨s, rfl⟩ := hI
    obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span (unop '' (s : Set Rᵐᵒᵖ)))
      ⟨s.image unop, by rw [Finset.coe_image]⟩).principal
    refine ⟨⟨op d, le_antisymm ?_ ?_⟩⟩
    · rw [Submodule.span_le]
      intro x hx
      have hxJ : unop x ∈ Ideal.span (unop '' (s : Set Rᵐᵒᵖ)) :=
        Ideal.subset_span ⟨x, hx, rfl⟩
      rw [hd] at hxJ
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hxJ
      obtain ⟨c', hc'⟩ := hD d c
      refine Ideal.mem_span_singleton'.mpr ⟨op c', ?_⟩
      apply unop_injective
      simp [← hc, hc']
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have hdJ : d ∈ Ideal.span (unop '' (s : Set Rᵐᵒᵖ)) := by
        rw [hd]; exact Submodule.mem_span_singleton_self d
      clear hd
      change op d ∈ Submodule.span Rᵐᵒᵖ (s : Set Rᵐᵒᵖ)
      induction hdJ using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        exact Submodule.subset_span hx
      | zero => simp
      | add y z _ _ hy hz => rw [op_add]; exact Submodule.add_mem _ hy hz
      | smul a y _ hy =>
        obtain ⟨c, hc⟩ := hD y a
        rw [smul_eq_mul, hc, op_mul]
        exact Submodule.smul_mem _ (op c) hy

/-- A chain of left ideals makes every f.g. left ideal principal. -/
theorem isBezout_of_chain (hC : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) : IsBezout R where
  isPrincipal_of_FG I hI := by
    refine Submodule.fg_induction (motive := fun J _ => J.IsPrincipal) (fun x => ⟨⟨x, rfl⟩⟩)
      (fun J₁ J₂ _ _ h₁ h₂ => ?_) I hI
    rcases hC J₁ J₂ with h | h
    · rwa [sup_eq_right.mpr h]
    · rwa [sup_eq_left.mpr h]

/-- A chain of left ideals compares principal left ideals. -/
theorem leftChain_elem (hC : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) (a b : R) :
    (∃ c, c * b = a) ∨ (∃ c, c * a = b) := by
  rcases hC (Ideal.span {a}) (Ideal.span {b}) with h | h
  · exact Or.inl (Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self a)))
  · exact Or.inr (Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self b)))

variable [IsDomain R]

/-- Right Ore (as Mathlib's `OreSet` on `Rᵐᵒᵖ`), elementwise: `r R ∩ s R ≠ 0` for `s ≠ 0`. -/
theorem rightOre_elem (h : Nonempty (OreSet (Rᵐᵒᵖ)⁰)) (r s : R) (hs : s ≠ 0) :
    ∃ e r' : R, e ≠ 0 ∧ r * e = s * r' := by
  obtain ⟨inst⟩ := h
  have hs' : op s ∈ (Rᵐᵒᵖ)⁰ := mem_nonZeroDivisors_of_ne_zero (by simpa using hs)
  have he := ore_eq (op r) ⟨op s, hs'⟩
  refine ⟨(oreDenom (op r) ⟨op s, hs'⟩ : Rᵐᵒᵖ).unop, (oreNum (op r) ⟨op s, hs'⟩).unop, ?_, ?_⟩
  · have := nonZeroDivisors.ne_zero (oreDenom (op r) ⟨op s, hs'⟩).property
    simp [this]
  · simpa using congrArg unop he

/-- **A left chain domain that is right duo is left bounded**: `a² R ⊆ R a`.  The right ideal
`a² R` is a left ideal (right duo), so it is comparable with `R a`; `R a ⊆ a² R` makes `a` a
unit. -/
theorem bdd_of_chain_rightDuo (hC : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I)
    (hD : ∀ a r : R, ∃ c, r * a = a * c) (a : R) (ha : a ≠ 0) :
    ∃ t : R, t ≠ 0 ∧ ∀ r : R, ∃ c : R, t * r = c * a := by
  let I : Ideal R :=
    { carrier := {x | ∃ y, x = a * a * y}
      add_mem' := by
        rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
        exact ⟨y₁ + y₂, by rw [mul_add]⟩
      zero_mem' := ⟨0, by rw [mul_zero]⟩
      smul_mem' := by
        rintro c _ ⟨y, rfl⟩
        obtain ⟨c', hc'⟩ := hD (a * a) c
        exact ⟨c' * y, by rw [smul_eq_mul, ← mul_assoc, hc', mul_assoc]⟩ }
  refine ⟨a * a, mul_ne_zero ha ha, fun r => ?_⟩
  rcases hC I (Ideal.span {a}) with h | h
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h ⟨r, rfl⟩)
    exact ⟨c, hc.symm⟩
  · obtain ⟨y, hy⟩ : a ∈ I := h (Ideal.mem_span_singleton_self a)
    have hay : a * y = 1 := mul_left_cancel₀ ha (by rw [mul_one, ← mul_assoc, ← hy])
    have hya : y * a = 1 := mul_left_cancel₀ ha (by rw [mul_one, ← mul_assoc, hay, one_mul])
    exact ⟨a * a * r * y, by rw [mul_assoc (a * a * r), hya, mul_one]⟩

open scoped Classical in
/-- **A left bounded, left Bezout, two-sided Ore domain is left FPF** (left-handed
Faith–Page 4.7 for Bezout domains). -/
theorem P79_left_of_bounded [IsBezout R] [OreSet R⁰]
    (hRO : ∀ r s : R, s ≠ 0 → ∃ e r' : R, e ≠ 0 ∧ r * e = s * r')
    (hbdd : ∀ a : R, a ≠ 0 → ∃ t : R, t ≠ 0 ∧ ∀ r : R, ∃ c : R, t * r = c * a) :
    P79.left R := by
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
        let s₂ : R⁰ := ⟨a₂, mem_nonZeroDivisors_of_ne_zero ha₂⟩
        exact ⟨(oreDenom a₁ s₂ : R), oreNum a₁ s₂, ore_eq a₁ s₂,
          mul_ne_zero (nonZeroDivisors.ne_zero (oreDenom a₁ s₂).property) ha₁⟩
      refine ⟨u * a₁, hne, u • c₁ + v • c₂,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hc₁) (Submodule.smul_mem _ _ hc₂),
        fun i => ?_⟩
      rw [Pi.add_apply, mul_add]
      nth_rewrite 2 [huv]
      rw [map_mul, map_mul, mul_assoc, mul_assoc, h₁, h₂]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    | smul d x _ hx =>
      obtain ⟨a, ha, c, hc, h⟩ := hx
      obtain ⟨r, s, hs, hsd⟩ := exists_mul_eq (d * (DartLean.GoldieQuotient.ι a)⁻¹)
      refine ⟨s, hs, r • c, Submodule.smul_mem _ _ hc, fun i => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      calc DartLean.GoldieQuotient.ι s * (d * x i) = DartLean.GoldieQuotient.ι s * (d *
        (DartLean.GoldieQuotient.ι a)⁻¹) * (DartLean.GoldieQuotient.ι a * x i) := by
            rw [mul_assoc (DartLean.GoldieQuotient.ι s), mul_assoc d, ← mul_assoc
              (DartLean.GoldieQuotient.ι a)⁻¹,
              inv_mul_cancel₀ (ι_ne_zero ha), one_mul]
        _ = DartLean.GoldieQuotient.ι r * DartLean.GoldieQuotient.ι (c i) := by rw [hsd, h i]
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
  -- a common right denominator (right Ore)
  have hden : ∀ t : Finset (Fin k), ∃ d : R, d ≠ 0 ∧ ∀ j ∈ t, ∃ a : R, cv j *
    DartLean.GoldieQuotient.ι d = DartLean.GoldieQuotient.ι a := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j t hj ih =>
      obtain ⟨d, hd0, hd⟩ := ih
      obtain ⟨r, s, hs, hsc⟩ := exists_mul_eq (cv j * DartLean.GoldieQuotient.ι d)
      obtain ⟨e, r', he, hre⟩ := hRO r s hs
      refine ⟨d * e, mul_ne_zero hd0 he, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with hjj | hj'
      · rw [hjj]
        refine ⟨r', mul_left_cancel₀ (ι_ne_zero hs) ?_⟩
        calc DartLean.GoldieQuotient.ι s * (cv j * DartLean.GoldieQuotient.ι (d * e)) =
          DartLean.GoldieQuotient.ι s * (cv j * DartLean.GoldieQuotient.ι d) *
          DartLean.GoldieQuotient.ι e := by
              rw [map_mul]; simp only [mul_assoc]
          _ = DartLean.GoldieQuotient.ι s * DartLean.GoldieQuotient.ι r' := by rw [hsc, ← map_mul,
            hre, map_mul]
      · obtain ⟨a, ha⟩ := hd j' hj'
        exact ⟨a * e, by rw [map_mul DartLean.GoldieQuotient.ι d e, ← mul_assoc, ha, ← map_mul]⟩
  obtain ⟨d, hd0, hd⟩ := hden Finset.univ
  choose a ha using fun j => hd j (Finset.mem_univ j)
  have ha₀ : a i₀ ≠ 0 := by
    intro h0
    apply hf0
    change cv i₀ = 0
    have := ha i₀
    rw [h0, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (ι_ne_zero hd0)
  set Ψ : (Fin k → R) →ₗ[R] R := Fintype.linearCombination R a
  have hker : LinearMap.ker lc ≤ LinearMap.ker Ψ := by
    intro c hc
    have hW : (fun i => DartLean.GoldieQuotient.ι (c i)) ∈ W := Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
    have h0 : f (fun i => DartLean.GoldieQuotient.ι (c i)) = 0 := hWf hW
    rw [hfv] at h0
    have h1 : (∑ j, DartLean.GoldieQuotient.ι (c j) * cv j) * DartLean.GoldieQuotient.ι d =
      DartLean.GoldieQuotient.ι (∑ j, c j * a j) := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ha j, map_mul]
    rw [h0, zero_mul] at h1
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    apply DartLean.GoldieQuotient.ι_injective
    rw [map_zero, h1]
    simp only [smul_eq_mul]
  have hsurj : Function.Surjective lc := by
    rw [← LinearMap.range_eq_top, hlcdef, Fintype.range_linearCombination]
    exact hg
  set Λ : M →ₗ[R] R := (LinearMap.ker lc).liftQ Ψ hker ∘ₗ
    (lc.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hΛ : Λ (g i₀) = a i₀ := by
    have hgj : g i₀ = lc (Pi.single i₀ 1) := by
      rw [hlc, Finset.sum_eq_single i₀]
      · rw [Pi.single_eq_same, one_smul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [Λ, LinearMap.comp_apply, hgj, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single i₀]
    · rw [Pi.single_eq_same, smul_eq_mul, one_mul]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the image of `Λ` is a nonzero f.g., hence principal, left ideal `R b`
  have hfg : (LinearMap.range Λ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map Λ
  obtain ⟨b, hb⟩ := (IsBezout.isPrincipal_of_FG (LinearMap.range Λ) hfg).principal
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : a i₀ ∈ LinearMap.range Λ := ⟨g i₀, hΛ⟩
    rw [hb, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at this
    exact ha₀ this
  set τ : R →ₗ[R] R := LinearMap.toSpanSingleton R R b
  have hτ : Function.Injective τ := fun x y hxy => by
    have : x * b = y * b := hxy
    exact mul_right_cancel₀ hb0 this
  have hrange : LinearMap.range Λ = LinearMap.range τ := by
    rw [hb, LinearMap.span_singleton_eq_range]
  let e : R ≃ₗ[R] LinearMap.range τ := LinearEquiv.ofInjective τ hτ
  let Λ' : M →ₗ[R] R := e.symm.toLinearMap ∘ₗ
    Λ.codRestrict (LinearMap.range τ) (fun m => by
      rw [← hrange]; exact LinearMap.mem_range_self Λ m)
  have hΛ' : Function.Surjective Λ' := by
    intro r
    obtain ⟨m, hm⟩ : (e r : R) ∈ LinearMap.range Λ := by rw [hrange]; exact (e r).property
    refine ⟨m, ?_⟩
    change e.symm ⟨Λ m, _⟩ = r
    rw [e.symm_apply_eq]
    exact Subtype.ext hm
  refine ⟨1, Λ' ∘ₗ LinearMap.proj 0, fun r => ?_⟩
  obtain ⟨m, hm⟩ := hΛ' r
  exact ⟨fun _ => m, by simp [hm]⟩

end DuoBezoutFPF

end DartLean
