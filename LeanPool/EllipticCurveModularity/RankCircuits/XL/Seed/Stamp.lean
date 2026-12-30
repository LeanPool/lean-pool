/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Ray
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Dance
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! # Logarithmic lattice replacement -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField

open Module hiding Finite

variable (K : Type) [Field K] [NumberField K]

open scoped Classical in
/-- The group of `ℚ`-algebra automorphisms of `K`. -/
abbrev Deck := K ≃ₐ[ℚ] K

open scoped Classical in
/-- The infinite places of `K`. -/
abbrev Rim := InfinitePlace K

open scoped Classical in
/-- The multiplicative group `Kˣ` written additively. -/
abbrev Token := Additive Kˣ

open scoped Classical in
/-- The product of the additive unit group of `K` with `ℤ`. -/
abbrev Scroll := Token K × ℤ

open scoped Classical in
/-- Integer-valued functions on the infinite places of `K`. -/
abbrev Face := Rim K → ℤ

variable {K}

open scoped Classical in
/-- The element of `K` underlying a token. -/
def Token.raw (x : Token K) : K := x.toMul

namespace Token
omit [NumberField K]

open scoped Classical in
lemma ne (x : Token K) : x.raw ≠ 0 := x.toMul.ne_zero
open scoped Classical in
@[simp] lemma zero_raw : (0 : Token K).raw = 1 := rfl
open scoped Classical in
lemma add (x y : Token K) : raw (x+y) = x.raw*y.raw := rfl
open scoped Classical in
lemma neg (x : Token K) : raw (-x) = x.raw⁻¹ := by simp [raw]
open scoped Classical in
lemma sub (x y : Token K) : raw (x-y) = x.raw/y.raw := by simp [raw]
open scoped Classical in
lemma nsmul (n : ℕ) (x : Token K) : raw (n • x) = x.raw^n := rfl

open scoped Classical in
lemma ext {x y : Token K} (h : x.raw = y.raw) : x = y :=
  Additive.toMul.injective (Units.ext h)

open scoped Classical in
/-- The token given by a nonzero element of `K`. -/
def of (x : K) (n : x ≠ 0) : Token K := .ofMul (Units.mk0 x n)
open scoped Classical in
@[simp] lemma of_raw (x : K) (n) : (of x n).raw = x := rfl
end Token

open scoped Classical in
/-- The action of `Deck K` on the additive unit group of `K`. -/
def tokens : Dance (Deck K) (Token K) where
  act g := (Units.map g.toRingEquiv.toMulEquiv.toMonoidHom).toAdditive
  one _ := Token.ext rfl
  mul _ _ _ := Token.ext rfl

open scoped Classical in
@[simp] lemma tokens_raw (g : Deck K) (x : Token K) :
    Token.raw (tokens g x) = g x.raw := rfl

open scoped Classical in
/-- The action on scrolls: the Galois action on tokens and the trivial action on `ℤ`. -/
def scrolls := tokens.prod (Dance.trivial (Deck K) ℤ)
open scoped Classical in
/-- The action of `Deck K` on the infinite places of `K`. -/
def rims : Move (Deck K) (Rim K) := ⟨(· • ·), one_smul _,mul_smul⟩
open scoped Classical in
lemma rims_apply (g : Deck K) (w : Rim K) (x : K) :
    rims g w x = w (g⁻¹ x) := rfl
open scoped Classical in
/-- The induced action on integer functions on infinite places. -/
def faces := (rims (K := K)).row ℤ

open scoped Classical in
lemma div_token (x : Token K) : divAdd x = divisor x.raw := rfl

open scoped Classical in
/-- The subgroup of tokens with trivial divisor. -/
abbrev stamps (K : Type) [Field K] [NumberField K] : AddSubgroup (Token K) := divAdd.ker

open scoped Classical in
/-- The map from units of the ring of integers into tokens. -/
def mintStamp : Additive (𝓞 K)ˣ →+ Token K :=
  (Units.map (algebraMap (𝓞 K) K).toMonoidHom).toAdditive

open scoped Classical in
lemma mint_stamp (x : Additive (𝓞 K)ˣ) : mintStamp x ∈ stamps K := by
  have pos (y : Additive (𝓞 K)ˣ) : 0 ≤ divAdd (mintStamp y) :=
    divisor_int y.toMul.val
  have := pos (-x)
  rw [map_neg,map_neg,neg_nonneg] at this
  exact this.antisymm (pos _)

open scoped Classical in
lemma stamp_int (x : Token K) (h : x ∈ stamps K) : ∃ a : 𝓞 K, (a:K) = x.raw :=
  lat_zero.mp ((lat_iff x.ne).mpr ((show divisor x.raw = 0 from h).ge))

open scoped Classical in
lemma stamp_cover (x : Token K) (h : x ∈ stamps K) :
    ∃ a, mintStamp a = x := by
  obtain ⟨a,e⟩ := stamp_int x h
  obtain ⟨b,f⟩ := stamp_int (-x) (neg_mem h)
  have eq : a * b = 1 := Subtype.ext (show (a:K)*b = 1 by rw [e,f,← Token.add]; simp)
  exact ⟨.ofMul ⟨a,b,eq,(mul_comm ..).trans eq⟩,Token.ext e⟩

open scoped Classical in
/-- The isomorphism between units of the ring of integers and tokens with trivial divisor. -/
def mintEquiv : Additive (𝓞 K)ˣ ≃+ stamps K :=
  AddEquiv.ofBijective (mintStamp.codRestrict _ mint_stamp)
    ⟨fun _ _ e ↦ Additive.toMul.injective (Units.ext
      (Subtype.ext (congrArg (fun x : stamps K ↦ x.val.raw) e))),
      fun x ↦ let ⟨a,e⟩ := stamp_cover x.val x.property; ⟨a,Subtype.ext e⟩⟩

open scoped Classical in
lemma token_stable : tokens.Stable (stamps K) := by
  intro g x h
  obtain ⟨a,rfl⟩ := stamp_cover x h
  let b := Units.map (RingOfIntegers.mapRingHom g.toAlgHom.toRingHom).toMonoidHom a.toMul
  rw [show tokens g (mintStamp a) = mintStamp (.ofMul b) from Token.ext rfl]
  exact mint_stamp _

open scoped Classical in
/-- The logarithmic embedding component `x ↦ mult(w) * log w(x)` at the infinite place `w`. -/
def slant (w : Rim K) : Token K →+ ℝ where
  toFun x := w.mult * Real.log (w x.raw)
  map_zero' := by simp
  map_add' x y := by
    rw [Token.add,map_mul, Real.log_mul, mul_add]
    · exact (w.val.pos x.ne).ne'
    · exact (w.val.pos y.ne).ne'

open scoped Classical in
lemma slant_sum {x : Token K} (h : x ∈ stamps K) : ∑ w, slant w x = 0 := by
  obtain ⟨a,rfl⟩ := stamp_cover x h
  exact Units.sum_mult_mul_log a.toMul

open scoped Classical in
omit [NumberField K] in
lemma slant_neg (w : Rim K) (x : Token K) :
    slant w x < 0 ↔ Real.log (w x.raw) < 0 :=
  by simpa [slant] using
    (mul_lt_mul_iff_right₀ (show 0 < (w.mult:ℝ) by
        exact_mod_cast (show 0 < w.mult from InfinitePlace.mult_pos))
      (b := Real.log (w x.raw)) (c := 0))

open scoped Classical in
lemma flags : ∃ a : Rim K → Token K,
    (∀ w, a w ∈ stamps K) ∧ (∀ g w, tokens g (a w) = a (rims g w)) ∧
    ∀ w v, v ≠ w → slant v (a w) < 0 := by
  let := Fintype.ofFinite (Deck K)
  choose u hu using Units.dirichletUnitTheorem.exists_unit K
  let f (w : Rim K) := mintStamp (.ofMul (u w))
  refine ⟨fun w ↦ ∑ g : Deck K, tokens g (f (rims g⁻¹ w)),
    fun w ↦ sum_mem (fun _ _ ↦ token_stable _ (mint_stamp _)), ?_, ?_⟩
  · intro g w
    beta_reduce
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft g)
      (fun k ↦ tokens k (f (rims k⁻¹ (rims g w))))]
    simp [tokens.mul,rims.mul]
  · intro w v ne
    rw [map_sum]
    refine Finset.sum_neg (fun g _ ↦ (slant_neg ..).mpr ?_) Finset.univ_nonempty
    simpa [rims_apply,f] using! hu (rims g⁻¹ w) (rims g⁻¹ v)
      ((rims.injective _).ne ne)

open scoped Classical in
private lemma slant_indep {a : Rim K → Token K} (ha : ∀ w, a w ∈ stamps K)
    (n : ∀ w v, v ≠ w → slant v (a w) < 0)
    (x : Face K) (hs : ∑ w, x w = 0) (he : ∑ w, x w • a w = 0) : x = 0 := by
  by_contra hx
  obtain ⟨p,hp⟩ : ∃ p, 0 < x p := by
    by_contra! h
    exact hx (funext fun p ↦ (Finset.sum_eq_zero_iff_of_nonpos (fun i _ ↦ h i)).mp hs p
      (Finset.mem_univ p))
  let s := Finset.univ.filter (fun w ↦ 0 < x w)
  have mem (w) : w ∈ s ↔ 0 < x w := by simp [s]
  have non : sᶜ.Nonempty := by
    by_contra! h
    exact (Finset.sum_pos (s := Finset.univ) (f := x)
      (fun w _ ↦ (mem w).mp (by by_contra nh; simpa [h] using Finset.mem_compl.mpr nh))
      ⟨p,Finset.mem_univ p⟩).ne' hs
  let L (w) := ∑ v ∈ s, slant v (a w)
  have pos (w) (hw : 0 < x w) : 0 < x w • L w := by
    have eq : ∑ v ∈ sᶜ, slant v (a w) < 0 :=
      Finset.sum_neg (fun v h ↦ n _ _ (ne_of_mem_of_not_mem ((mem w).mpr hw)
        (Finset.mem_compl.mp h)).symm) non
    have lp : 0 < L w := by
      unfold L
      linarith [Finset.sum_add_sum_compl s (fun v ↦ slant v (a w)), slant_sum (ha w)]
    rw [zsmul_eq_mul]; exact mul_pos (by exact_mod_cast hw) lp
  have nn (w) : 0 ≤ x w • L w := by
    by_cases hw : 0 < x w
    · exact (pos w hw).le
    have nw : w ∉ s := mt (mem w).mp hw
    rw [zsmul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast le_of_not_gt hw)
      (Finset.sum_nonpos (fun v h ↦ (n w v (ne_of_mem_of_not_mem h nw)).le))
  have : 0 < ∑ w, x w • L w :=
    Finset.sum_pos' (fun w _ ↦ nn w) ⟨p,Finset.mem_univ p,pos p hp⟩
  simp_rw [L,Finset.smul_sum,← map_zsmul] at this
  rw [Finset.sum_comm] at this
  simp only [← map_sum,he,map_zero,Finset.sum_const_zero,lt_self_iff_false] at this

open scoped Classical in
/-- The product of the group of tokens with trivial divisor and `ℤ`. -/
abbrev Blank (K : Type) [Field K] [NumberField K] := stamps K × ℤ

open scoped Classical in
/-- The action on `Blank K`: the Galois action on units and the trivial action on `ℤ`. -/
def clean : Dance (Deck K) (Blank K) :=
  (tokens.sub token_stable).prod (Dance.trivial _ _)

open scoped Classical in
lemma inscribe : ∃ f : Face K →+ Blank K, faces.Sync clean f ∧ Function.Injective f := by
  obtain ⟨a,ha,e,n⟩ := flags (K := K)
  let v (w : Rim K) : stamps K := ⟨a w,ha w⟩
  let f : Face K →+ Blank K :=
    { toFun := fun x ↦ (∑ w, x w • v w, ∑ w, x w)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [add_zsmul,Finset.sum_add_distrib] }
  refine ⟨f,fun g x ↦ Prod.ext ?_ ?_,(injective_iff_map_eq_zero f).mpr ?_⟩
  · change ∑ w, x (rims g⁻¹ w) • v w =
      (tokens.sub token_stable) g (∑ w, x w • v w)
    rw [map_sum]
    exact Fintype.sum_equiv (rims.perm g⁻¹) _ _ (fun w ↦ by
      rw [map_zsmul]
      congr 1
      exact Subtype.ext (by simp [v,e]))
  · exact Equiv.sum_comp (rims.perm g⁻¹) x
  · intro x h
    refine slant_indep ha n x (congrArg Prod.snd h) ?_
    have hh : ∑ w, x w • v w = 0 := congrArg Prod.fst h
    apply_fun (stamps K).subtype at hh
    simp only [map_sum,map_zero,map_zsmul] at hh
    exact hh

open scoped Classical in
lemma finite_quot_rank {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ B]
    {f : A →+ B} (i : Function.Injective f)
    (h : finrank ℤ A = finrank ℤ B) : Finite (B ⧸ f.range) := by
  have z := f.toIntLinearMap.range.finrank_quotient_add_finrank
  rw [← (LinearEquiv.ofInjective f.toIntLinearMap i).finrank_eq, h] at z
  let := Submodule.Quotient.module f.toIntLinearMap.range
  exact finite_of_fg_torsion (B ⧸ f.toIntLinearMap.range)
    (finrank_eq_zero_iff_isTorsion.mp (by simpa using z))

open scoped Classical in
private lemma rank_extra {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    finrank ℤ (A × ℤ) = 1 + finrank ℤ A := by
  rw [← (LinearMap.snd ℤ A ℤ).ker.finrank_quotient_add_finrank,
    ((LinearMap.snd ℤ A ℤ).quotKerEquivOfSurjective LinearMap.snd_surjective).finrank_eq,
    finrank_self, ← LinearMap.range_inl,
    ← (LinearEquiv.ofInjective _ LinearMap.inl_injective).finrank_eq]

open scoped Classical in
lemma stamps_fg : Module.Finite ℤ (stamps K) :=
  Module.Finite.equiv mintEquiv.toIntLinearEquiv

open scoped Classical in
lemma blank_quot {f : Face K →+ Blank K} (i : Function.Injective f) :
    Finite (Blank K ⧸ f.range) := by
  have := stamps_fg (K := K)
  apply finite_quot_rank i
  unfold Blank Face Rim
  have e : finrank ℤ (Additive (𝓞 K)ˣ) = finrank ℤ (stamps K) :=
    mintEquiv.toIntLinearEquiv.finrank_eq
  rw [rank_extra, ← e, Units.finrank_eq,
    Units.rank, finrank_fintype_fun_eq_card]
  exact (Nat.add_sub_of_le Fintype.card_pos).symm

end OAI.NumberTheory.RankCircuits.XL.Seed
