/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module

public import LeanPool.DeligneDrinfeld.Pentagon
public import Mathlib.Algebra.Lie.BaseChange

/-!
Copied from openai/math, commit 25d68c0,
`lean/OAI/Algebra/Drinfeld/Descent.lean` (Apache-2.0).
Modified for Lean Pool: module paths, the `OAI` namespace prefix removed, Mathlib imports made
explicit, style.
-/

@[expose] public section


noncomputable section

namespace DeligneDrinfeld

namespace RationalDescent
open scoped TensorProduct
variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E]

theorem factor_of_kernel (f : V →ₗ[K] E) (l : V →ₗ[K] K) (h : f.ker ≤ l.ker) :
    ∃ g : E →ₗ[K] K,g.comp f=l := by
  let r : f.range →ₗ[K] K := ((f.ker).liftQ l h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := r.exists_extend
  refine ⟨g,?_⟩
  ext v
  have hh := LinearMap.congr_fun hg (f.rangeRestrict v)
  change g (f v)=r (f.rangeRestrict v) at hh
  change g (f v)=l v
  rw [hh]
  simp only [r,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  exact congrArg (f.ker.liftQ l h) (f.quotKerEquivRange.symm_apply_apply (f.ker.mkQ v))

theorem nonvanishing {S : Type*} [AddCommGroup S] [Module K S]
    (f : V →ₗ[K] E) (l : V →ₗ[K] K)
    (u : S ⊗[K] V) (hu : f.lTensor S u = 0) (hl : l.lTensor S u ≠ 0) :
    ∃ v : V,f v=0 ∧ l v≠0 := by
  by_contra hn
  have hk : f.ker≤l.ker := by
    intro v hv
    by_contra hv'
    exact hn ⟨v,hv,hv'⟩
  obtain ⟨g,hg⟩ := factor_of_kernel f l hk
  apply hl
  rw [←hg,LinearMap.lTensor_comp,LinearMap.comp_apply,hu,map_zero]

end RationalDescent

namespace RationalScalar

section
open scoped TensorProduct
open AssociativeElimination UniversalEmbedding
attribute [local instance] LieRing.ofAssociativeRing
variable {M N : Type*} [LieRing M] [LieAlgebra ℚ M] [LieRing N] [LieAlgebra ℚ N]
/-- Extension of scalars from the rationals to the reals by tensor product. -/
abbrev T (M : Type*) [AddCommGroup M] [Module ℚ M] := ℝ ⊗[ℚ] M
/-- The canonical Lie map sending a rational element to its tensor with one. -/
def one : M →ₗ⁅ℚ⁆ T M where
  toLinearMap := TensorProduct.mk ℚ ℝ M 1
  map_lie' := by
    intro a b
    change 1 ⊗ₜ[ℚ] ⁅a,b⁆=⁅(1:ℝ) ⊗ₜ[ℚ] a,(1:ℝ) ⊗ₜ[ℚ] b⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul,one_mul]
/-- The real Lie homomorphism obtained by extending a rational Lie homomorphism linearly. -/
def base (f : M →ₗ⁅ℚ⁆ N) : T M →ₗ⁅ℝ⁆ T N where
  toLinearMap := f.toLinearMap.baseChange ℝ
  map_lie' := by
    intro a b
    change (f.toLinearMap.baseChange ℝ) ⁅a,b⁆=
      ⁅(f.toLinearMap.baseChange ℝ) a,(f.toLinearMap.baseChange ℝ) b⁆
    induction a using TensorProduct.inductionOn with
    | tmul s a =>
      induction b using TensorProduct.inductionOn with
      | tmul t b =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul,LinearMap.baseChange_tmul]
        change (s*t) ⊗ₜ[ℚ] f ⁅a,b⁆=(s*t) ⊗ₜ[ℚ] ⁅f a,f b⁆
        rw [LieHom.map_lie]
      | add a b ha hb => simp only [lie_add,map_add,ha,hb]
    | add a b ha hb => simp only [add_lie,map_add,ha,hb]
@[simp] theorem base_tmul (f : M →ₗ⁅ℚ⁆ N) (s : ℝ) (p : M) : base f (s ⊗ₜ[ℚ] p)=s ⊗ₜ[ℚ] f p := rfl
variable {α : Type*}
/-- The map from the real free Lie algebra taking each generator to the corresponding rational
generator tensored with one.
-/
def free : FreeLieAlgebra ℝ α →ₗ⁅ℝ⁆ T (FreeLieAlgebra ℚ α) :=
  FreeLieAlgebra.lift ℝ (fun a => 1 ⊗ₜ[ℚ] FreeLieAlgebra.of ℚ a)
@[simp] theorem free_of (a : α) : free (FreeLieAlgebra.of ℝ a)=1 ⊗ₜ[ℚ] FreeLieAlgebra.of ℚ a :=
   FreeLieAlgebra.lift_of_apply _ _
theorem free_tree (t : UniversalEmbedding.Tree α) : free (t.eval : FreeLieAlgebra ℝ α)=
   1 ⊗ₜ[ℚ] (t.eval : FreeLieAlgebra ℚ α) := by
  induction t with
  | leaf a => exact free_of a
  | node t u ht hu => simp only [Tree.eval,LieHom.map_lie,ht,hu,
      LieAlgebra.ExtendScalars.bracket_tmul,one_mul]
theorem cast_tree {S : Type*} [CommRing S] (t : UniversalEmbedding.Tree α) :
    IntegralBaseChange.lie (t.eval : FreeLieAlgebra ℤ α)=(t.eval : FreeLieAlgebra S α) := by
  induction t with
  | leaf a => exact IntegralBaseChange.lie_of a
  | node t u ht hu => simp only [Tree.eval,LieHom.map_lie,ht,hu]
theorem tree_coefficient (t : UniversalEmbedding.Tree α) (w : FreeMonoid α) :
    ((embed (t.eval : FreeLieAlgebra ℚ α)).coeff w:ℝ)=
      (embed (t.eval : FreeLieAlgebra ℝ α)).coeff w := by
  rw [←cast_tree (S:=ℚ) t,←cast_tree (S:=ℝ) t,IntegralBaseChange.embed_lie,
    IntegralBaseChange.embed_lie,
    IntegralBaseChange.words_coeff,IntegralBaseChange.words_coeff]
  simp
/-- The linear functional extracting a word coefficient from the rational associative image. -/
def coefficient (w : FreeMonoid α) : FreeLieAlgebra ℚ α →ₗ[ℚ] ℚ :=
  (FunLike.evalLinearMap ℚ (FreeMonoid α →₀ ℚ) w).comp
    ((MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap.comp embed.toLinearMap)
/-- The real scalar extension of the rational word coefficient functional. -/
def realCoefficient (w : FreeMonoid α) : T (FreeLieAlgebra ℚ α) →ₗ[ℝ] ℝ :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    ((Algebra.linearMap ℚ ℝ).comp (coefficient w)))
@[simp] theorem realCoefficient_tmul (w : FreeMonoid α) (s : ℝ) (p : FreeLieAlgebra ℚ α) :
    realCoefficient w (s ⊗ₜ[ℚ] p)=s*(coefficient w p:ℝ) := rfl
theorem coefficient_free {wt : α → ℕ} {n : ℕ} {p : FreeLieAlgebra ℝ α}
    (hp : p ∈ RealDeligneDrinfeld.weightPiece wt n) (w : FreeMonoid α) :
    realCoefficient w (free p)=(embed p).coeff w := by
  rw [RealDeligneDrinfeld.WeightBridge.piece_eq] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨t,_ht,rfl⟩ := hp
    rw [free_tree,realCoefficient_tmul,one_mul]
    exact tree_coefficient t w
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add,hp,hq,MonoidAlgebra.coeff_add,add_apply]
  | smul s p _ hp => simp only [map_smul,hp,MonoidAlgebra.coeff_smul,smul_apply]
theorem realCoefficient_tensor (w : FreeMonoid α) (u : T (FreeLieAlgebra ℚ α)) :
    realCoefficient w u=TensorProduct.rid ℚ ℝ ((coefficient w).lTensor ℝ u) := by
  induction u using TensorProduct.inductionOn with
  | tmul s p =>
    simp only [realCoefficient_tmul,LinearMap.lTensor_tmul,TensorProduct.rid_tmul]
    change s*(coefficient w p:ℝ)=(coefficient w p:ℝ)*s
    exact mul_comm _ _
  | add a b ha hb => simp only [map_add,ha,hb]
end

open scoped TensorProduct
/-- The comparison into the scalar extension of the rational four-strand braid Lie algebra. -/
def realT4 : RealDeligneDrinfeld.T4 →ₗ⁅ℝ⁆ T T4 :=
  RealDeligneDrinfeld.T4Universal.lift (fun i j => one (t i j))
    (fun i j => congrArg one (t_comm i j)) (fun i => by rw [t_self,map_zero])
    (fun i j k l hij hik hil hjk hjl hkl => by rw [←LieHom.map_lie,
      t_disjoint i j k l hij hik hil hjk hjl hkl,map_zero])
    (fun i j k hij hik hjk => by rw [←map_add,←LieHom.map_lie,t_three i j k hij hik hjk,map_zero])
@[simp] theorem realT4_t (i j : Fin 4) : realT4 (RealDeligneDrinfeld.t i j)=one (t i j) := by
  simp [realT4]
theorem eval_natural {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    {P : Type*} [LieRing P] [LieAlgebra ℝ P] (g : P →ₗ⁅ℝ⁆ T M)
    (a b : M) (a' b' : P) (ha : g a' = one a) (hb : g b' = one b) (p : RealDeligneDrinfeld.L) :
    base (eval a b) (free p)=g (RealDeligneDrinfeld.eval a' b' p) := by
  have hh : (base (eval a b)).comp free=g.comp (RealDeligneDrinfeld.eval a' b') := by
    apply FreeLieAlgebra.hom_ext
    intro i
    cases i <;> simp only [LieHom.comp_apply,free_of,base_tmul,BaseChangeEquations.eval,
      FreeLieAlgebra.lift_of_apply,Bool.false_eq_true,ite_false,ite_true] <;> first
      | exact ha.symm
      | exact hb.symm
  exact DFunLike.congr_fun hh p
/-- The antisymmetry test sending an element to its sum with the swapped element. -/
def antiMap : L →ₗ[ℚ] L := LinearMap.id+(eval y x).toLinearMap
/-- The cyclic three-term test on a rational free Lie element. -/
def cyclicMap : L →ₗ[ℚ] L := LinearMap.id+(eval y (-x-y)).toLinearMap+(eval (-x-y) x).toLinearMap
/-- The linear defect of the four-strand pentagon relation. -/
def pentagonMap : L →ₗ[ℚ] T4 :=
  (eval (t 0 1) (t 1 2+t 1 3)).toLinearMap+(eval (t 0 2+t 1 2) (t 2 3)).toLinearMap-
  ((eval (t 1 2) (t 2 3)).toLinearMap+(eval (t 0 1+t 0 2) (t 1 3+t 2 3)).toLinearMap+(eval (t 0 1)
    (t 1 2)).toLinearMap)
theorem tensor_add {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (f g : A →ₗ[ℚ] B) (u : T A) : (f+g).lTensor ℝ u=f.lTensor ℝ u+g.lTensor ℝ u := by
  induction u using TensorProduct.inductionOn with
  | tmul s p => simp
  | add a b ha hb => simp only [map_add,ha,hb]; abel
theorem tensor_sub {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (f g : A →ₗ[ℚ] B) (u : T A) : (f-g).lTensor ℝ u=f.lTensor ℝ u-g.lTensor ℝ u := by
  induction u using TensorProduct.inductionOn with
  | tmul s p => simp
  | add a b ha hb => simp only [map_add,ha,hb]; abel
theorem tensor_id (u : T L) : (LinearMap.id : L →ₗ[ℚ] L).lTensor ℝ u=u := by simp
theorem eval_tensor {M : Type*} [LieRing M] [LieAlgebra ℚ M] (a b : M) (u : T L) :
    (eval a b).toLinearMap.lTensor ℝ u=base (eval a b) u := rfl
@[simp] theorem free_x : free RealDeligneDrinfeld.x=one x := free_of false
@[simp] theorem free_y : free RealDeligneDrinfeld.y=one y := free_of true
theorem equations {p : RealDeligneDrinfeld.L} (hp : p ∈ RealDeligneDrinfeld.W) :
    antiMap.lTensor ℝ (free p)=0 ∧ cyclicMap.lTensor ℝ (free p)=0 ∧ pentagonMap.lTensor ℝ (free p)=
      0 := by
  rcases hp with ⟨h1,h2,h3⟩
  constructor
  · rw [antiMap,tensor_add,tensor_id,eval_tensor,eval_natural free y x _ _ free_y free_x,←map_add,
      h1,map_zero]
  constructor
  · have hz : free (-RealDeligneDrinfeld.x-RealDeligneDrinfeld.y)=one (-x-y) := by simp
    rw [cyclicMap,tensor_add,tensor_add,tensor_id,eval_tensor,eval_tensor,
      eval_natural free y (-x-y) _ _ free_y hz,eval_natural free (-x-y) x _ _ hz free_x,←map_add,
        ←map_add,h2,map_zero]
  · rw [pentagonMap,tensor_sub,tensor_add,tensor_add,tensor_add]
    simp only [eval_tensor]
    have hsum (i j k l : Fin 4) : realT4 (RealDeligneDrinfeld.t i j+RealDeligneDrinfeld.t k l)=
      one (t i j+t k l) := by
      simp only [map_add,realT4_t]
    rw [eval_natural realT4 _ _ _ _ (realT4_t 0 1) (hsum 1 2 1 3),
      eval_natural realT4 _ _ _ _ (hsum 0 2 1 2) (realT4_t 2 3),
      eval_natural realT4 _ _ _ _ (realT4_t 1 2) (realT4_t 2 3),
      eval_natural realT4 _ _ _ _ (hsum 0 1 0 2) (hsum 1 3 2 3),
      eval_natural realT4 _ _ _ _ (realT4_t 0 1) (realT4_t 1 2)]
    rw [←map_add,←map_add,←map_add,h3,sub_self]

theorem homogeneous_tensor {n : ℕ} {p : RealDeligneDrinfeld.L} (hp : p ∈ RealDeligneDrinfeld.Ln n) :
    (Ln n).mkQ.lTensor ℝ (free p)=0 := by
  change p∈RealDeligneDrinfeld.weightPiece (fun _ => 1) n at hp
  rw [RealDeligneDrinfeld.WeightBridge.piece_eq] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨t,ht,rfl⟩ := hp
    have hm : (t.eval : L)∈Ln n := by
      change t.eval∈weightPiece (fun _ => 1) n
      rw [LieGrading.weightPiece_eq]
      exact Submodule.subset_span ⟨t,ht,rfl⟩
    rw [free_tree,LinearMap.lTensor_tmul]
    have hz : (Ln n).mkQ (t.eval : L)=0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
    rw [hz,TensorProduct.tmul_zero]
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add,hp,hq,add_zero]
  | smul s p _ hp =>
    rw [map_smul]
    change ((Ln n).mkQ.baseChange ℝ) (s • free p)=0
    rw [map_smul]
    change s • ((Ln n).mkQ.lTensor ℝ (free p))=0
    rw [hp,smul_zero]
theorem tensor_prod {A B C : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C] (f : A →ₗ[ℚ] B) (g : A →ₗ[ℚ] C) (u : T A)
    (hf : f.lTensor ℝ u = 0) (hg : g.lTensor ℝ u = 0) : (f.prod g).lTensor ℝ u=0 := by
  have hh : TensorProduct.prodRight ℚ ℝ ℝ B C ((f.prod g).lTensor ℝ u)=
    (f.lTensor ℝ u,g.lTensor ℝ u) := by
    clear hf hg
    induction u using TensorProduct.inductionOn with
    | tmul s a => simp
    | add a b ha hb => simp only [map_add,ha,hb,Prod.mk_add_mk]
  apply (TensorProduct.prodRight ℚ ℝ ℝ B C).injective
  rw [hh,hf,hg,map_zero]; rfl
/-- The combined test for weight, antisymmetry, the three-term relation, and the pentagon. -/
def system (n : ℕ) : L →ₗ[ℚ] (L ⧸ Ln n) × L × L × T4 :=
  (Ln n).mkQ.prod (antiMap.prod (cyclicMap.prod pentagonMap))
theorem descend {n : ℕ} {p : RealDeligneDrinfeld.L} (hp : p ∈ RealDeligneDrinfeld.W)
    (hpn : p ∈ RealDeligneDrinfeld.Ln n) (w : FreeMonoid Bool)
    (hc : (AssociativeElimination.embed p).coeff w ≠ 0) :
    ∃ q : L,q∈Wn n ∧ (AssociativeElimination.embed q).coeff w≠0 := by
  have hs : (system n).lTensor ℝ (free p)=0 := by
    obtain ⟨h1,h2,h3⟩ := equations hp
    exact tensor_prod _ _ _ (homogeneous_tensor hpn)
      (tensor_prod _ _ _ h1 (tensor_prod _ _ _ h2 h3))
  have hn : (coefficient w).lTensor ℝ (free p)≠0 := by
    intro he
    apply hc
    rw [←coefficient_free hpn w,realCoefficient_tensor,he,map_zero]
  obtain ⟨q,hq,hc⟩ := RationalDescent.nonvanishing (system n) (coefficient w) (free p) hs hn
  have hh : (Ln n).mkQ q=0 ∧ antiMap q=0 ∧ cyclicMap q=0 ∧ pentagonMap q=0 := by
    change ((Ln n).mkQ q,antiMap q,cyclicMap q,pentagonMap q)=(0,0,0,0) at hq
    simpa only [Prod.mk.injEq] using hq
  refine ⟨q,⟨⟨hh.2.1,hh.2.2.1,?_⟩,(Submodule.Quotient.mk_eq_zero _).mp hh.1⟩,hc⟩
  exact sub_eq_zero.mp hh.2.2.2
end RationalScalar

namespace T4Basic
open BraidSix

/-- The edge generator joining strands zero and one. -/
def a : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.a (R := ℚ)

/-- The edge generator joining strands one and two. -/
def b : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.b (R := ℚ)

/-- The edge generator joining strands two and three. -/
def c : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.c (R := ℚ)

/-- The edge generator joining strands zero and two. -/
def d : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.d (R := ℚ)

/-- The edge generator joining strands one and three. -/
def e : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.e (R := ℚ)

/-- The edge generator joining strands zero and three. -/
def f : T4 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.f (R := ℚ)

theorem induction {P : T4 → Prop} (hz : P 0) (ht : ∀ i j, P (t i j))
    (ha : ∀ p q, P p → P q → P (p + q)) (hs : ∀ (r : ℚ) p, P p → P (r • p))
    (hl : ∀ p q, P p → P q → P ⁅p, q⁆) (p : T4) : P p :=
  DeligneDrinfeld.ScalarBraid.T4Basic.induction hz ht ha hs hl p

theorem hom_ext {M : Type*} [LieRing M] [LieAlgebra ℚ M] {F G : T4 →ₗ⁅ℚ⁆ M}
    (h : ∀ i j, F (t i j) = G (t i j)) : F=G :=
  DeligneDrinfeld.ScalarBraid.T4Basic.hom_ext h

theorem matrix_t (i j : Fin 4) : matrix a b c d e f i j=t i j :=
  DeligneDrinfeld.ScalarBraid.T4Basic.matrix_t i j

theorem central_a : ⁅a,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_a (R := ℚ)

theorem central_b : ⁅b,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_b (R := ℚ)

theorem central_c : ⁅c,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_c (R := ℚ)

theorem central_d : ⁅d,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_d (R := ℚ)

theorem central_e : ⁅e,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_e (R := ℚ)

theorem central_f : ⁅f,total a b c d e f⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central_f (R := ℚ)

theorem central (p : T4) : ⁅total a b c d e f,p⁆=0 :=
  DeligneDrinfeld.ScalarBraid.T4Basic.central p

theorem relations : Relations a b c d e f :=
  DeligneDrinfeld.ScalarBraid.T4Basic.relations (R := ℚ)

end T4Basic

namespace TriangleSolutions
variable {M : Type} [LieRing M] [LieAlgebra ℚ M]
variable {n : ℕ} {q : L} (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n)
variable (u v w : M) (hu : ⁅u, u + v + w⁆ = 0) (hv : ⁅v, u + v + w⁆ = 0)

omit [LieAlgebra ℚ M] in
include hu hv in
theorem third : ⁅w,u+v+w⁆=0 :=
  DeligneDrinfeld.ScalarBraid.TriangleSolutions.third u v w hu hv
include hqn hn hu hv in
theorem shift_u : eval u w q=eval u (-u-v) q :=
  DeligneDrinfeld.ScalarBraid.TriangleSolutions.shift_u hqn hn u v w hu hv
include hqn hn hu hv in
theorem shift_v : eval v w q=eval v (-u-v) q :=
  DeligneDrinfeld.ScalarBraid.TriangleSolutions.shift_v hqn hn u v w hu hv
include hq hqn hn hu hv in
theorem cyclic : eval u v q+eval v w q=eval u w q :=
  DeligneDrinfeld.ScalarBraid.TriangleSolutions.cyclic hq hqn hn u v w hu hv
include hq hqn hn hu hv in
theorem special : ⁅v,eval u v q⁆+⁅w,eval u v q+eval v w q⁆=0 :=
  DeligneDrinfeld.ScalarBraid.TriangleSolutions.special hq hqn hn u v w hu hv
    (Differentiation.special_identity hq hqn hn v u)

end TriangleSolutions

namespace T4SolutionData
open T4Basic

/-- The evaluation at the first and second edge generators used in the braid comparison. -/
def A (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.A q

/-- The evaluation with the two sums of edge generators on the middle pentagon insertion. -/
def B (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.B q

/-- The evaluation at the adjacent second and third edge generators. -/
def C (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.C q

/-- The evaluation at the sum of the fourth and second edges and at the third edge. -/
def D (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.D q

/-- The evaluation at the first edge and the sum of the second and fifth edges. -/
def E (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.E q

/-- The auxiliary evaluation at the second and fourth edge generators. -/
def H (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.H q

/-- The auxiliary evaluation at the third and fifth edge generators. -/
def I (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.I q

/-- The auxiliary evaluation at the second and fifth edge generators. -/
def J (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.J q

/-- The auxiliary evaluation at the sum of the first two edges and at the fifth edge. -/
def P (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.P q

/-- The auxiliary evaluation at the fourth edge and the sum of the second and third edges. -/
def Q (q : L) : T4 :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.Q q

theorem pentagon {q : L} (hq : q ∈ W) : D q+E q=A q+B q+C q :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.pentagon hq

theorem permuted {q : L} (hq : q ∈ W) : P q+Q q= -H q+B q+J q :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.permuted hq

theorem data {n : ℕ} {q : L} (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    TangentBraid.Data a b c d e f (A q) (B q) (C q) (D q) (E q)
      (H q) (I q) (J q) (P q) (Q q) :=
  DeligneDrinfeld.ScalarBraid.T4SolutionData.data
    hq hqn hn (Differentiation.special_identity hq hqn hn)

end T4SolutionData

namespace T4Derivation
open T4Basic T4SolutionData FreeDerivations TangentBraid
variable {n : ℕ} {q : L}

/-- The matrix of four-strand chord generators with their assigned tangent velocities. -/
def jets (q : L) : Fin 4 → Fin 4 → Jet ℚ T4 :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.jets q

@[simp] theorem jets_base (q : L) (i j : Fin 4) : (jets q i j).base=t i j :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.jets_base q i j

/-- The Lie homomorphism lifting the braid presentation into tangent jets. -/
def lift (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : T4 →ₗ⁅ℚ⁆ Jet ℚ T4 :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.lift (T4SolutionData.data hq hqn hn)

@[simp] theorem lift_t (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) (i j : Fin 4) :
    lift hq hqn hn (t i j)=jets q i j :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.lift_t (T4SolutionData.data hq hqn hn) i j

@[simp] theorem lift_base (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) (p : T4) :
    (lift hq hqn hn p).base=p :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.lift_base (T4SolutionData.data hq hqn hn) p

/-- The Lie derivation obtained by taking the velocity of the tangent lift. -/
def derivation (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : LieDerivation ℚ T4 T4 :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation (T4SolutionData.data hq hqn hn)

@[simp] theorem derivation_t (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) (i j : Fin 4) :
    derivation hq hqn hn (t i j)=(jets q i j).velocity :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_t (T4SolutionData.data hq hqn hn) i j

@[simp] theorem derivation_a (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : derivation hq hqn hn a=
    0 :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_a (T4SolutionData.data hq hqn hn)
@[simp] theorem derivation_b (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : derivation hq hqn hn b=
    ⁅b,A q⁆ :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_b (T4SolutionData.data hq hqn hn)
@[simp] theorem derivation_c (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : derivation hq hqn hn c=
    ⁅c,T4SolutionData.D q⁆ :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_c (T4SolutionData.data hq hqn hn)
@[simp] theorem derivation_d (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) : derivation hq hqn hn d=
    -⁅b,A q⁆ :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_d (T4SolutionData.data hq hqn hn)
@[simp] theorem derivation_e (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    derivation hq hqn hn e=⁅b+e,T4SolutionData.D q+E q⁆-⁅b,A q⁆ :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_e (T4SolutionData.data hq hqn hn)
@[simp] theorem derivation_f (hq : q ∈ W) (hqn : q ∈ Ln n) (hn : 2 < n) :
    derivation hq hqn hn f= -⁅c,T4SolutionData.D q⁆-(⁅b+e,T4SolutionData.D q+E q⁆-⁅b,A q⁆) :=
  DeligneDrinfeld.ScalarBraid.T4Derivation.derivation_f (T4SolutionData.data hq hqn hn)

end T4Derivation

end DeligneDrinfeld

end
