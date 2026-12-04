/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P67.Def
public import LeanPool.Dart.RingProperties.P84.Def
public import LeanPool.Dart.Proofs.RingProperties.P96.Def
public import LeanPool.Dart.Proofs.RingProperties.P104.Def
public import LeanPool.Dart.Proofs.Distributive.Distributive
public import LeanPool.Dart.Proofs.RingTheorems.T469

/-! # Distributive, quasi-duo, Bezout and duo rings (Tuganbaev, *Semidistributive Modules and
    Rings*)

Left-handed helper lemmas.

* `P96_left_of_P104_left`: a left distributive ring is left quasi-duo (Tuganbaev 3.46(4)/3.47:
  distributive modules are quasi-invariant).  If `M` is a maximal left ideal, `x ∈ M` and
  `x r ∉ M`, then `z ↦ (z + M, z r + M)` maps `R` onto `(R/M)²`, whose submodule lattice is not
  distributive (the two axes and the diagonal).
* `P96_left_of_P67_left_of_P96_right`: left Bezout + right quasi-duo ⟹ left quasi-duo
  (Tuganbaev 3.48(2)).
* `P104_left_of_P84_left_of_P104_right`: left duo + right distributive ⟹ left distributive
  (Tuganbaev 7.53(4), proof): under left duo the left ideals are two-sided, and two-sided ideals
  have the same meets and joins in both one-sided lattices. -/

@[expose] public section

universe u

namespace DartLean

namespace DistributiveQuasiDuo

open MulOpposite

variable {R : Type u} [Ring R]

/-- If the submodule lattice of `M × M` is distributive then `M = 0`: the axes `M × 0`, `0 × M`
and the diagonal form a diamond. -/
theorem eq_zero_of_distrib_prod {M : Type*} [AddCommGroup M] [Module R M]
    (hd : ∀ A B C : Submodule R (M × M), A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)) (n : M) : n = 0 := by
  set A : Submodule R (M × M) := LinearMap.ker (LinearMap.snd R M M) with hA
  set B : Submodule R (M × M) := LinearMap.ker (LinearMap.fst R M M) with hB
  set C : Submodule R (M × M) := LinearMap.range (LinearMap.prod LinearMap.id LinearMap.id)
    with hC
  have h1 : ((n, 0) : M × M) ∈ A ⊓ (B ⊔ C) := by
    refine ⟨by simp [hA], ?_⟩
    have : ((n, 0) : M × M) = (0, -n) + (n, n) := by ext <;> simp
    rw [this]
    exact Submodule.add_mem_sup (by simp [hB]) ⟨n, rfl⟩
  have hAB : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp_all
  have hAC : A ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ ⟨hx, z, hz⟩
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [hA, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.snd_apply] at hx
    simp only [LinearMap.prod_apply, LinearMap.id_coe] at h1 h2
    simp_all
  rw [hd, hAB, hAC, sup_bot_eq] at h1
  simpa using h1

/-- **A left distributive ring is left quasi-duo** (Tuganbaev 3.46(4)/3.47). -/
theorem P96_left_of_P104_left (hd : P104.left R) : P96.left R := by
  intro M hM x hx r
  by_contra hxr
  have hgen : ∀ w : R, ∃ a : R, w - a * (x * r) ∈ M := by
    intro w
    have htop : M ⊔ Ideal.span {x * r} = ⊤ :=
      hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
        hxr (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have hw : w ∈ M ⊔ Ideal.span {x * r} := htop ▸ Submodule.mem_top
    obtain ⟨m, hm, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨a, by simpa using hm⟩
  let f : R →ₗ[R] (R ⧸ M) × (R ⧸ M) := LinearMap.prod M.mkQ (M.mkQ ∘ₗ LinearMap.mulRight R r)
  have hf : Function.Surjective f := by
    rintro ⟨u, v⟩
    obtain ⟨u, rfl⟩ := M.mkQ_surjective u
    obtain ⟨v, rfl⟩ := M.mkQ_surjective v
    obtain ⟨a, ha⟩ := hgen (v - u * r)
    refine ⟨u + a * x, Prod.ext ?_ ?_⟩
    · change M.mkQ (u + a * x) = M.mkQ u
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      simpa using M.mul_mem_left a hx
    · change M.mkQ ((u + a * x) * r) = M.mkQ v
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have : (u + a * x) * r - v = -(v - u * r - a * (x * r)) := by noncomm_ring
      rw [this]
      exact M.neg_mem ha
  have hd' := distrib_of_surjective f hf hd
  refine hxr ?_
  have := eq_zero_of_distrib_prod hd' (Submodule.Quotient.mk (p := M) (x * r))
  rwa [Submodule.Quotient.mk_eq_zero] at this

/-- Right quasi-duo rings are Dedekind finite (`T469` on `Rᵐᵒᵖ`). -/
theorem mul_eq_one_comm_of_P96_right (hq : P96.right R) {m u : R} (h : m * u = 1) :
    u * m = 1 := by
  have := T469_of_left (R := Rᵐᵒᵖ) hq
  have h2 : op u * op m = 1 := by rw [← op_mul, h, op_one]
  have h3 : op m * op u = 1 := mul_eq_one_comm.mp h2
  simpa using congrArg unop h3

/-- **Tuganbaev, Proposition 3.48(2)** (left-handed): a left Bezout, right quasi-duo ring is left
quasi-duo.

Let `M` be a maximal left ideal, `x ∈ M`, `x r ∉ M`; then `1 = m + a x r` with `m ∈ M`.  Bezout:
`Rm + Rx = Rc` with `c ∈ M`, so `1 = b c + a d c r ∈ R c R`.  `c` has no right inverse (else, by
Dedekind finiteness, `1 ∈ Rc ⊆ M`), so `cR` lies in a maximal right ideal `B`, which is two-sided
by right quasi-duo; hence `1 ∈ B`. -/
theorem P96_left_of_P67_left_of_P96_right (hb : P67.left R) (hq : P96.right R) :
    P96.left R := by
  intro M hM x hx r
  by_contra hxr
  obtain ⟨m, hm, a, ha⟩ : ∃ m ∈ M, ∃ a : R, m + a * (x * r) = 1 := by
    have htop : M ⊔ Ideal.span {x * r} = ⊤ :=
      hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
        hxr (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have h1 : (1 : R) ∈ M ⊔ Ideal.span {x * r} := htop ▸ Submodule.mem_top
    obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨m, hm, a, hmy⟩
  have hb' : IsBezout R := hb
  obtain ⟨c, hc⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {m, x})
    (Submodule.fg_span (Set.toFinite _))).principal
  have hcM : c ∈ M := by
    have hle : Ideal.span {m, x} ≤ M := Ideal.span_le.mpr (by
      rintro z (rfl | rfl)
      · exact hm
      · exact hx)
    exact hle (hc ▸ Submodule.mem_span_singleton_self c)
  obtain ⟨b, hbm⟩ : ∃ b, b * c = m := by
    have : m ∈ Ideal.span {m, x} := Ideal.subset_span (by simp)
    rw [hc] at this
    exact Ideal.mem_span_singleton'.mp this
  obtain ⟨d, hdx⟩ : ∃ d, d * c = x := by
    have : x ∈ Ideal.span {m, x} := Ideal.subset_span (by simp)
    rw [hc] at this
    exact Ideal.mem_span_singleton'.mp this
  have hne : Ideal.span {op c} ≠ ⊤ := by
    intro htop
    have h1 : (1 : Rᵐᵒᵖ) ∈ Ideal.span {op c} := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
    have hcu : c * unop u = 1 := by simpa using congrArg unop hu
    have h2 := mul_eq_one_comm_of_P96_right hq hcu
    exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr (h2 ▸ M.mul_mem_left _ hcM))
  obtain ⟨B, hB, hcB⟩ := Ideal.exists_le_maximal _ hne
  have hcB' : op c ∈ B := hcB (Ideal.mem_span_singleton_self _)
  have key : ∀ s t : R, op (s * c * t) ∈ B := by
    intro s t
    have h1 : op (c * t) ∈ B := by simpa using B.mul_mem_left (op t) hcB'
    simpa [mul_assoc] using hq B hB _ h1 (op s)
  have h1 : (1 : R) = b * c * 1 + (a * d) * c * r := by
    calc (1 : R) = m + a * (x * r) := ha.symm
      _ = _ := by rw [← hbm, ← hdx]; noncomm_ring
  have : (1 : Rᵐᵒᵖ) ∈ B := by
    rw [← op_one, h1, op_add]
    exact B.add_mem (key _ _) (key _ _)
  exact hB.ne_top ((Ideal.eq_top_iff_one _).mpr this)

/-- Under left duo, a left ideal of `R` viewed as a right ideal (a left ideal of `Rᵐᵒᵖ`). -/
def opIdeal (hduo : P84.left R) (I : Ideal R) : Ideal Rᵐᵒᵖ where
  carrier := {z | unop z ∈ I}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by simpa using I.add_mem hp hq
  smul_mem' c z hz := by
    have := hduo I
    simpa using I.mul_mem_right (unop c) hz

theorem mem_opIdeal (hduo : P84.left R) {I : Ideal R} {z : Rᵐᵒᵖ} :
    z ∈ opIdeal hduo I ↔ unop z ∈ I := Iff.rfl

theorem opIdeal_injective (hduo : P84.left R) : Function.Injective (opIdeal hduo) := by
  intro I J h
  ext z
  have := SetLike.ext_iff.mp h (op z)
  simpa [mem_opIdeal] using this

theorem opIdeal_inf (hduo : P84.left R) (I J : Ideal R) :
    opIdeal hduo (I ⊓ J) = opIdeal hduo I ⊓ opIdeal hduo J := by
  ext z
  simp [mem_opIdeal]

theorem opIdeal_sup (hduo : P84.left R) (I J : Ideal R) :
    opIdeal hduo (I ⊔ J) = opIdeal hduo I ⊔ opIdeal hduo J := by
  ext z
  rw [mem_opIdeal, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, w, hw, hyw⟩
    exact ⟨op y, hy, op w, hw, by rw [← op_add, hyw, op_unop]⟩
  · rintro ⟨y, hy, w, hw, hyw⟩
    exact ⟨unop y, hy, unop w, hw, by rw [← unop_add, hyw]⟩

/-- **Left duo + right distributive ⟹ left distributive** (Tuganbaev 7.53(4), proof). -/
theorem P104_left_of_P84_left_of_P104_right (hduo : P84.left R) (hd : P104.right R) :
    P104.left R := by
  intro I J K
  apply opIdeal_injective hduo
  rw [opIdeal_inf, opIdeal_sup, opIdeal_sup, opIdeal_inf, opIdeal_inf]
  exact hd _ _ _

end DistributiveQuasiDuo

end DartLean
