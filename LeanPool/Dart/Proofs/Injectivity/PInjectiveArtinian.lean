/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.NakayamaPermutation
public import LeanPool.Dart.Proofs.Injectivity.PInjectiveSingular

/-! # Rutter's theorem: a left P-injective ring with ACC on left annihilators is right Artinian

This is Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003), **Proposition 5.15**, p. 100
("every right P-injective ring with ACC on right annihilators is left artinian", due to Rutter),
mirrored to this repo's left-handed convention.  It is DART's `LOG_000417`.

## Deviation from the book

N&Y prove 5.15 by upgrading `R` to a **right min-PF** ring and quoting **Theorem 3.35**, which in
turn rests on **Lemma 3.30** and **Theorem 3.24(3)** — and 3.24(3) is "by Corollary 3.13", which
sits on Theorem 3.12 (right minfull rings), the Kasch property, basic idempotents and the
Nakayama permutation.  That is a chapter of material whose only purpose is to produce the two
facts `Sr = Sl` and "`Sr = Sl` is finite dimensional on the appropriate side".

None of it is needed.  The proof below is self-contained and needs neither socle equality nor the
Kasch condition:

1. **The socle layer.**  For a left P-injective ring and **any maximal left ideal** `T`, the right
   annihilator `r(T)` is zero or a *simple* right ideal (`eq_bot_or_isAtom_rightAnnihilator`).
   The proof is three lines of element chasing: a nonzero `b ∈ r(T)` has `l(b) = T` by
   maximality, so `r(T) = r(l(b)) = bR` by P-injectivity, and this holds for *every* nonzero `b`.
   (This is N&Y Theorem 2.29 (1) ⟹ (3) mirrored, but proved elementwise, so the module-dual
   `M ↦ M*` apparatus of §2.5 is never introduced.)

   Applied to `T = topKernel R eᵢ` along a complete orthogonal family of idempotents of the
   semiprimary ring `R`, and using `eᵢ · r(J) = r(topKernel R eᵢ)`, the map `y ↦ (eᵢ y)ᵢ` embeds
   `r(J)` into a *finite* product of simple-or-zero right ideals.  So **`r(J)` is an Artinian
   right module** (`isArtinian_rightAnnihilator_jacobson_of_pInjective`).

2. **The filtration.**  This replaces N&Y's Lemma 3.30 (an induction on the nilpotency index of
   `J`, quotienting by `l(J) = Sr = Sl = r(J)` and comparing the two socles of the quotient).
   Instead run the annihilator filtration `Aᵢ = r(Jⁱ)` of `R` itself:
   `A₀ = ⊥`, `A_N = ⊤` when `J^N = 0`, and each layer embeds in a finite power of `r(J)` —
   because the ACC on left annihilators supplies a **finite** `F ⊆ Jⁱ` with `r(F) = r(Jⁱ)`
   (`exists_finset_rightAnnihilator_eq`), and then `y ↦ (b·y)_{b ∈ F}` maps `A_{i+1}` into
   `r(J)^F` with kernel exactly `Aᵢ`.  Artinianness propagates up the filtration
   (`isArtinian_of_isArtinian_rightAnnihilator_jacobson`).

Semiprimarity itself is Bass's Theorem P: left P-injectivity plus the ACC on left annihilators
give the DCC on principal right ideals (`isDCCPrincipalRight_of_pInjective`) and the nilpotence of
`J` (`isNilpotent_jacobson_of_pInjective`), and `IsDCCPrincipalRight.isSemiprimaryRing` in
`DartLean/Slop/ChainConditions/BassTheoremP.lean` assembles them.

**P-injectivity is used twice**, in step 1 and (through `IsDCCPrincipalRight`) in step 2, and it
genuinely must be: `R = [[F, V], [0, F]]` with `dim_F V = ∞` is semiprimary, satisfies
`IsDCCPrincipalRight` and the ACC on left annihilators, and is *not* right Artinian.  See
`DartLean/Slop/RingTheorems/T417.lean`.
-/

@[expose] public section

namespace DartLean

universe u



variable {R : Type u} [Ring R]

/-! ### Right ideals as `Rᵐᵒᵖ`-submodules of `R` -/

variable (R) in
/-- `R` as a **right** module over itself — that is, as a left module over `Rᵐᵒᵖ` — is `Rᵐᵒᵖ` as a
left module over itself.  This is the bridge from `Submodule Rᵐᵒᵖ R` (how `rightAnnihilator`
bundles a right ideal of `R`) to `IsArtinianRing Rᵐᵒᵖ`. -/
def opSelfEquiv : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun := MulOpposite.op
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := MulOpposite.unop
  left_inv _ := rfl
  right_inv _ := rfl

/-- The DCC on right ideals of `R`, phrased as `IsArtinian Rᵐᵒᵖ R`, is `IsArtinianRing Rᵐᵒᵖ`. -/
theorem isArtinianRing_op_of_isArtinian (h : IsArtinian Rᵐᵒᵖ R) : IsArtinianRing Rᵐᵒᵖ :=
  isArtinian_of_linearEquiv (opSelfEquiv R)

/-! ### The annihilator Galois connection -/

/-- `r(l(r(X))) = r(X)`: the right annihilator is a closure operator's fixed point. -/
theorem rightAnnihilator_leftAnnihilator_rightAnnihilator (X : Set R) :
    rightAnnihilator
        ((leftAnnihilator ((rightAnnihilator X : Submodule Rᵐᵒᵖ R) : Set R) : Ideal R) : Set R)
      = rightAnnihilator X :=
  le_antisymm (rightAnnihilator_antitone (subset_leftAnnihilator_rightAnnihilator X))
    (fun _y hy _x hx => hx _ hy)

/-! ### The ACC produces a finite defining set for every right annihilator -/

/-- **The ACC on left annihilators makes every right annihilator the annihilator of a *finite*
set.**  This is the one place the chain condition enters the filtration argument, and it is what
makes each layer of the filtration embed in a *finite* power of the socle.

The proof takes a maximal element of `{l(r(F)) | F ⊆ X finite}` in the poset of left annihilators
(co-well-founded by `wellFoundedGT_leftAnnihilatorPoset`); adjoining any `b ∈ X` to the witness
cannot enlarge `l(r(F))`, hence cannot shrink `r(F)`, so `r(F) ⊆ r(b)`. -/
theorem exists_finset_rightAnnihilator_eq (hacc : P89.left R) (X : Set R) :
    ∃ F : Finset R, ↑F ⊆ X ∧ rightAnnihilator (F : Set R) = rightAnnihilator X := by
  classical
  have hwf : WellFoundedGT (LeftAnnihilatorPoset R) := wellFoundedGT_leftAnnihilatorPoset hacc
  let cl : Finset R → LeftAnnihilatorPoset R := fun F =>
    ⟨leftAnnihilator ((rightAnnihilator (F : Set R) : Submodule Rᵐᵒᵖ R) : Set R), _, rfl⟩
  have hclmono : ∀ {F G : Finset R}, F ⊆ G → cl F ≤ cl G := by
    intro F G hFG
    exact leftAnnihilator_antitone
      (SetLike.coe_subset_coe.mpr (rightAnnihilator_antitone (by exact_mod_cast hFG)))
  obtain ⟨p, hpS, hpmax⟩ :=
    hwf.has_min {p : LeftAnnihilatorPoset R | ∃ F : Finset R, ↑F ⊆ X ∧ p = cl F}
      ⟨cl ∅, ∅, by simp, rfl⟩
  obtain ⟨F₀, hF₀sub, rfl⟩ := hpS
  refine ⟨F₀, hF₀sub, le_antisymm ?_ (rightAnnihilator_antitone hF₀sub)⟩
  intro y hy b hb
  have hsub : F₀ ⊆ insert b F₀ := Finset.subset_insert b F₀
  have hmem : cl (insert b F₀) ∈ {p : LeftAnnihilatorPoset R | ∃ F : Finset R, ↑F ⊆ X ∧ p = cl F} :=
    ⟨insert b F₀, by
      rw [Finset.coe_insert]
      exact Set.insert_subset hb hF₀sub, rfl⟩
  have hle : cl F₀ ≤ cl (insert b F₀) := hclmono hsub
  have heq : cl F₀ = cl (insert b F₀) := hle.lt_or_eq.resolve_left (hpmax _ hmem)
  have hreq : rightAnnihilator ((insert b F₀ : Finset R) : Set R)
      = rightAnnihilator ((F₀ : Finset R) : Set R) := by
    rw [← rightAnnihilator_leftAnnihilator_rightAnnihilator ((insert b F₀ : Finset R) : Set R),
      ← rightAnnihilator_leftAnnihilator_rightAnnihilator ((F₀ : Finset R) : Set R)]
    exact congrArg (fun I : Ideal R => rightAnnihilator (I : Set R))
      (congrArg Subtype.val heq.symm)
  have : y ∈ rightAnnihilator ((insert b F₀ : Finset R) : Set R) := by rw [hreq]; exact hy
  exact this b (by simp)

/-! ### The socle layer: `r(T)` for a maximal left ideal `T` -/

/-- **N&Y Theorem 2.29 (1) ⟹ (3), mirrored and proved elementwise.**  In a *left* P-injective
ring the right annihilator of a **maximal left ideal** is zero or a simple right ideal.

If `0 ≠ b ∈ r(T)` then `T ≤ l(b) ≠ ⊤`, so `l(b) = T` by maximality of `T`; left P-injectivity
(`P95_iff`, i.e. `r(l(b)) = bR`) then gives `r(T) = r(l(b)) = bR`.  Since this holds for *every*
nonzero `b ∈ r(T)`, no nonzero proper `Rᵐᵒᵖ`-submodule can exist. -/
theorem eq_bot_or_isAtom_rightAnnihilator (hpi : P95.left R) {T : Ideal R} (hT : T.IsMaximal) :
    rightAnnihilator ((T : Ideal R) : Set R) = ⊥ ∨
      IsAtom (rightAnnihilator ((T : Ideal R) : Set R)) := by
  by_cases hbot : rightAnnihilator ((T : Ideal R) : Set R) = ⊥
  · exact Or.inl hbot
  refine Or.inr ⟨hbot, fun N hN => ?_⟩
  by_contra hNbot
  obtain ⟨b, hbN, hb0⟩ := Submodule.ne_bot_iff N |>.mp hNbot
  have hbT : b ∈ rightAnnihilator ((T : Ideal R) : Set R) := hN.le hbN
  have hlb : T ≤ leftAnnihilator ({b} : Set R) := fun x hx =>
    mem_leftAnnihilator_singleton.mpr (hbT x hx)
  have hlbne : leftAnnihilator ({b} : Set R) ≠ ⊤ := by
    intro h
    refine hb0 ?_
    have h1 : (1 : R) ∈ leftAnnihilator ({b} : Set R) := by rw [h]; trivial
    simpa using mem_leftAnnihilator_singleton.mp h1
  have hTeq : T = leftAnnihilator ({b} : Set R) := hT.eq_of_le hlbne hlb
  refine absurd (le_antisymm hN.le fun c hc => ?_) hN.ne
  obtain ⟨d, hd⟩ := (P95_iff R).mp hpi b c fun x hx => by
    have hxT : x ∈ T := by rw [hTeq]; exact mem_leftAnnihilator_singleton.mpr hx
    exact hc x hxT
  have : (MulOpposite.op d) • b ∈ N := N.smul_mem _ hbN
  rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← hd] at this

/-! ### `r(J)` is an Artinian right module -/

/-- **The socle of a semiprimary left P-injective ring is an Artinian right module.**

`R` semiperfect gives `1 = ∑ eᵢ` with each `topKernel R eᵢ = J + R(1 - eᵢ)` a maximal left ideal;
`y ↦ (eᵢ y)ᵢ` is then an injection of right modules `r(J) ↪ ∏ᵢ r(topKernel R eᵢ)`, and each factor
is zero or simple by `eq_bot_or_isAtom_rightAnnihilator`.

This is the mirror of N&Y Theorem 3.7(1) ("`Sr` is semisimple and Artinian as a left `R`-module"),
obtained without Theorem 3.2, without the Kasch condition and without `Sr = Sl`. -/
theorem isArtinian_rightAnnihilator_jacobson_of_pInjective [IsSemiprimaryRing R]
    (hpi : P95.left R) :
    IsArtinian Rᵐᵒᵖ ↥(rightAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) := by
  classical
  obtain ⟨n, e, he, hmax⟩ :=
    DartLean.exists_completeOrthogonalIdempotents_isMaximal_topKernel R
  have hMart : ∀ i, IsArtinian Rᵐᵒᵖ
      ↥(rightAnnihilator ((topKernel R (e i) : Ideal R) : Set R)) := by
    intro i
    rcases eq_bot_or_isAtom_rightAnnihilator hpi (hmax i) with h | h
    · rw [h]; infer_instance
    · have : IsSimpleModule Rᵐᵒᵖ ↥(rightAnnihilator ((topKernel R (e i) : Ideal R) : Set R)) :=
        isSimpleModule_iff_isAtom.mpr h
      infer_instance
  have hmem : ∀ y : R, y ∈ rightAnnihilator ((Ring.jacobson R : Ideal R) : Set R) →
      ∀ i, e i * y ∈ rightAnnihilator ((topKernel R (e i) : Ideal R) : Set R) := by
    intro y hy i x hx
    rw [← mul_assoc]
    exact hy _ (mem_topKernel.mp hx)
  let f : ↥(rightAnnihilator ((Ring.jacobson R : Ideal R) : Set R)) →ₗ[Rᵐᵒᵖ]
      (∀ i : Fin n, ↥(rightAnnihilator ((topKernel R (e i) : Ideal R) : Set R))) :=
    { toFun := fun y i => ⟨e i * (y : R), hmem (y : R) y.property i⟩
      map_add' := fun y z => by ext i; simp [mul_add]
      map_smul' := fun a y => by
        ext i
        simp only [MulOpposite.smul_eq_mul_unop, RingHom.id_apply, Pi.smul_apply,
          Submodule.coe_smul_of_tower]
        simp [mul_assoc] }
  refine isArtinian_of_injective f ?_
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hcoord : ∀ i, e i * (y : R) = 0 := fun i => congrArg Subtype.val (congrFun hy i)
  refine Subtype.ext ?_
  calc (y : R) = (∑ i, e i) * (y : R) := by rw [he.complete, one_mul]
    _ = ∑ i, e i * (y : R) := Finset.sum_mul _ _ _
    _ = 0 := by simp [hcoord]

/-! ### The annihilator filtration -/

/-- `I · Iⁱ ≤ Iⁱ⁺¹` for a **two-sided** ideal.  Mathlib's `Submodule.pow_succ` associates powers
the other way (`Iⁿ⁺¹ = Iⁿ · I`) and its `Submodule.pow_succ'` needs `n ≠ 0`, because for a merely
*left* ideal `I · I⁰ = I · ⊤` is not `I`.  Two-sidedness fixes the base case, and the step is
associativity. -/
theorem mul_pow_le_pow_succ (I : Ideal R) [I.IsTwoSided] (i : ℕ) : I * I ^ i ≤ I ^ (i + 1) := by
  induction i with
  | zero =>
    rw [Submodule.pow_zero, Submodule.pow_one]
    exact Submodule.mul_le.mpr fun x hx y _ => Ideal.mul_mem_right y I hx
  | succ i ih =>
    have h1 : I * I ^ (i + 1) = (I * I ^ i) * I := by
      rw [Submodule.pow_succ, ← Ideal.mul_assoc]
    rw [h1]
    calc (I * I ^ i) * I ≤ I ^ (i + 1) * I :=
          Submodule.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (ih hx) hy
      _ = I ^ (i + 1 + 1) := (Submodule.pow_succ I).symm

/-- **The filtration step.**  If `J` is nilpotent and `r(J)` is an Artinian right module, then so
is `R` itself — given the ACC on left annihilators.

This is the replacement for N&Y Lemma 3.30.  The filtration is `Aᵢ = r(Jⁱ)`, which runs from
`A₀ = ⊥` to `A_N = ⊤`; picking a finite `F ⊆ Jⁱ` with `r(F) = r(Jⁱ)`
(`exists_finset_rightAnnihilator_eq`) makes `y ↦ (b·y)_{b ∈ F}` a right-linear map
`A_{i+1} → r(J)^F` whose kernel is exactly `Aᵢ`, since `J·b·y ⊆ J^{i+1}·y = 0`. -/
theorem isArtinian_of_isArtinian_rightAnnihilator_jacobson (hacc : P89.left R) {N : ℕ}
    (hN : (Ring.jacobson R) ^ N = ⊥)
    (hsoc : IsArtinian Rᵐᵒᵖ ↥(rightAnnihilator ((Ring.jacobson R : Ideal R) : Set R))) :
    IsArtinian Rᵐᵒᵖ R := by
  classical
  set J : Ideal R := Ring.jacobson R with hJdef
  set A : ℕ → Submodule Rᵐᵒᵖ R := fun i => rightAnnihilator ((J ^ i : Ideal R) : Set R) with hAdef
  have hmono : ∀ i, A i ≤ A (i + 1) := by
    intro i
    refine rightAnnihilator_antitone (SetLike.coe_subset_coe.mpr ?_)
    rw [Submodule.pow_succ]
    exact Ideal.mul_le_left
  have hA0 : A 0 = ⊥ := by
    refine le_bot_iff.mp fun y hy => ?_
    have h1 : (1 : R) ∈ (J ^ 0 : Ideal R) := by
      rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial
    simpa using hy 1 h1
  have hAN : A N = ⊤ := by
    refine eq_top_iff.mpr fun y _ x hx => ?_
    rw [hN] at hx
    simp only [Submodule.bot_coe, Set.mem_singleton_iff] at hx
    rw [hx, zero_mul]
  have hA1 : A 1 = rightAnnihilator ((J : Ideal R) : Set R) := by
    rw [hAdef]; simp [Submodule.pow_one]
  have hsoc1 : IsArtinian Rᵐᵒᵖ ↥(A 1) := by rw [hA1]; exact hsoc
  have key : ∀ i, IsArtinian Rᵐᵒᵖ ↥(A i) := by
    intro i
    induction i with
    | zero => rw [hA0]; infer_instance
    | succ i ih =>
      obtain ⟨F, hFsub, hFeq⟩ :=
        exists_finset_rightAnnihilator_eq hacc ((J ^ i : Ideal R) : Set R)
      have hAi : A i = rightAnnihilator (F : Set R) := by
        change rightAnnihilator ((J ^ i : Ideal R) : Set R) = rightAnnihilator (F : Set R)
        exact hFeq.symm
      have hg : ∀ (y : ↥(A (i + 1))) (b : {x // x ∈ F}), (b : R) * (y : R) ∈ A 1 := by
        rintro ⟨y, hy⟩ ⟨b, hbF⟩ j hj
        have hjJ : j ∈ J := by
          have hj' : j ∈ ((J ^ 1 : Ideal R) : Set R) := hj
          rwa [Submodule.pow_one, SetLike.mem_coe] at hj'
        have hbJ : b ∈ (J ^ i : Ideal R) :=
          SetLike.mem_coe.mp (hFsub (Finset.mem_coe.mpr hbF))
        rw [← mul_assoc]
        refine hy _ ?_
        rw [SetLike.mem_coe]
        exact mul_pow_le_pow_succ J i (Ideal.mul_mem_mul hjJ hbJ)
      let g : ↥(A (i + 1)) →ₗ[Rᵐᵒᵖ] ({x // x ∈ F} → ↥(A 1)) :=
        { toFun := fun y b => ⟨(b : R) * (y : R), hg y b⟩
          map_add' := fun y z => by ext b; simp [mul_add]
          map_smul' := fun a y => by
            ext b
            simp only [MulOpposite.smul_eq_mul_unop, RingHom.id_apply, Pi.smul_apply,
              Submodule.coe_smul_of_tower]
            simp [mul_assoc] }
      have _ : IsArtinian Rᵐᵒᵖ ↥(A i) := ih
      have _ : IsArtinian Rᵐᵒᵖ ↥(A 1) := hsoc1
      refine isArtinian_of_range_eq_ker (Submodule.inclusion (hmono i)) g ?_
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨z, hz⟩, rfl⟩
        ext b
        change (b : R) * z = 0
        rw [hAi] at hz
        exact hz _ (Finset.mem_coe.mpr b.property)
      · intro hx
        have hxA : (x : R) ∈ A i := by
          rw [hAi]
          intro b hb
          exact congrArg Subtype.val (congrFun hx ⟨b, Finset.mem_coe.mp hb⟩)
        exact ⟨⟨(x : R), hxA⟩, Subtype.ext rfl⟩
  have hfin : IsArtinian Rᵐᵒᵖ ↥(A N) := key N
  rw [hAN] at hfin
  exact isArtinian_of_linearEquiv (Submodule.topEquiv (R := Rᵐᵒᵖ) (M := R))

/-! ### Rutter's theorem -/

/-- **Rutter's theorem** (Nicholson–Yousif, *Quasi-Frobenius Rings*, Proposition 5.15, p. 100),
mirrored: a **left P-injective** ring with the **ACC on left annihilators** is **right Artinian**.

This is the mathematical content of DART `LOG_000417`. -/
theorem isArtinianRing_op_of_pInjective (hacc : P89.left R) (hpi : P95.left R) :
    IsArtinianRing Rᵐᵒᵖ := by
  have hdcc : IsDCCPrincipalRight R := isDCCPrincipalRight_of_pInjective hacc hpi
  have hnil : IsNilpotent (Ring.jacobson R) := isNilpotent_jacobson_of_pInjective hacc hpi
  have _ : IsSemiprimaryRing R := hdcc.isSemiprimaryRing hnil
  obtain ⟨N, hN⟩ := hnil
  refine isArtinianRing_op_of_isArtinian
    (isArtinian_of_isArtinian_rightAnnihilator_jacobson hacc (N := N) ?_
      (isArtinian_rightAnnihilator_jacobson_of_pInjective hpi))
  rwa [Submodule.zero_eq_bot] at hN

end DartLean
