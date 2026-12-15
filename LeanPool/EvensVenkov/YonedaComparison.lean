/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.StandardResolution
public import LeanPool.EvensVenkov.SyzygyTower
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.RepresentationTheory.FiniteIndex

/-! # Comparison of invariant cocycles and Yoneda classes -/

@[expose] public section

/- Chain endomorphisms of the standard resolution lifting a homogeneous cocycle -/

namespace OMA.EV

open Function Finset
open scoped DirectSum

universe u

noncomputable section Degree

variable {k G : Type u} [CommRing k] [Group G] {Γ : Type*} [Group Γ] (t : Triv Γ G)

namespace Triv

/-- The standard resolution as a contractible target. -/
def base : CTarget k Γ (StdM k G) :=
  (stdCx k G).baseTarget t.ρm (fun γ => ρM_dM (t.φ γ)) (fun γ => εM_ρM (t.φ γ))

theorem av_lof (m n : ℕ) (A : Nn k G m →ₗ[k] Nn k G n) :
    t.av t.ρm m (lofN k G n ∘ₗ A) = lofN k G n ∘ₗ t.av (t.ρn n) m A :=
  (t.comp_av (t.ρn n) t.ρm m A (lofN k G n) (fun γ => t.lof_ρn γ n)).symm

variable (f : StdM k G →ₗ[k] k)

/-- The chain endomorphism lifting a cocycle. -/
def lf : Module.End k (StdM k G) := t.lift t.base f

/-- The graded pieces of the chain endomorphism lifting a cocycle of degree `a`. -/
def rN (a : ℕ) : ∀ n, Nn k G (a + n) →ₗ[k] Nn k G n
  | 0 => t.av (t.ρn 0) a ((f ∘ₗ lofN k G a).smulRight (e₀ k G))
  | n + 1 => t.av (t.ρn (n + 1)) (a + n + 1) (coneN k G n ∘ₗ rN a n ∘ₗ dN k G (a + n))

theorem rN_equivariant (a n : ℕ) (γ : Γ) :
    t.rN f a n ∘ₗ t.ρn (a + n) γ = t.ρn n γ ∘ₗ t.rN f a n := by
  cases n <;> exact t.av_equivariant _ _ _ γ

theorem lf_equivariant (γ : Γ) : t.lf f * t.ρm γ = t.ρm γ * t.lf f :=
  t.lift_equivariant t.base f γ

variable (hinv : ∀ γ, f ∘ₗ t.ρm γ = f) (hcoc : f ∘ₗ dM k G = 0)

include hinv hcoc in
theorem dM_lf : dM k G * t.lf f = t.lf f * dM k G := t.D_lift t.base f hinv hcoc

include hinv in
theorem εM_lf : εM k G ∘ₗ t.lf f = f := t.ε_lift t.base f hinv

variable (a : ℕ) (hdeg : ∀ m, m ≠ a → f ∘ₗ lofN k G m = 0)

omit [Group G] in
theorem zero_smulRight' {N : Type*} [AddCommGroup N] [Module k N] {M' : Type*}
    [AddCommGroup M'] [Module k M'] (x : M') : (0 : N →ₗ[k] k).smulRight x = 0 := by
  refine LinearMap.ext fun y => ?_
  simp

include hdeg in
theorem liftN_base_lt (m : ℕ) (hm : m < a) : t.liftN t.base f m = 0 := by
  induction m with
  | zero =>
    change t.av t.ρm 0 ((f ∘ₗ lofN k G 0).smulRight (eM k G)) = 0
    rw [hdeg 0 hm.ne, zero_smulRight', t.av_zero]
  | succ m ih =>
    change t.av t.ρm (m + 1) ((f ∘ₗ lofN k G (m + 1)).smulRight (eM k G) +
      sM k G ∘ₗ t.liftN t.base f m ∘ₗ dN k G m) = 0
    rw [hdeg (m + 1) hm.ne, zero_smulRight', ih (Nat.lt_of_succ_lt hm), LinearMap.zero_comp,
      LinearMap.comp_zero, add_zero, t.av_zero]

theorem smulRight_eM (m : ℕ) (g : Nn k G m →ₗ[k] k) :
    g.smulRight (eM k G) = lofN k G 0 ∘ₗ g.smulRight (e₀ k G) := by
  refine LinearMap.ext fun x => ?_
  simp [eM]

include hdeg in
theorem liftN_base_add (n : ℕ) : t.liftN t.base f (a + n) = lofN k G n ∘ₗ t.rN f a n := by
  induction n with
  | zero =>
    cases a with
    | zero =>
      change t.av t.ρm 0 ((f ∘ₗ lofN k G 0).smulRight (eM k G)) = _
      rw [smulRight_eM, t.av_lof]
      rfl
    | succ a' =>
      change t.av t.ρm (a' + 1) ((f ∘ₗ lofN k G (a' + 1)).smulRight (eM k G) +
        sM k G ∘ₗ t.liftN t.base f a' ∘ₗ dN k G a') = _
      rw [t.liftN_base_lt f (a' + 1) hdeg a' (Nat.lt_succ_self a'), LinearMap.zero_comp,
        LinearMap.comp_zero, add_zero, smulRight_eM, t.av_lof]
      rfl
  | succ n ih =>
    change t.av t.ρm (a + n + 1) ((f ∘ₗ lofN k G (a + n + 1)).smulRight (eM k G) +
      sM k G ∘ₗ t.liftN t.base f (a + n) ∘ₗ dN k G (a + n)) = _
    have hs : sM k G ∘ₗ (lofN k G n ∘ₗ t.rN f a n) ∘ₗ dN k G (a + n) =
        lofN k G (n + 1) ∘ₗ (coneN k G n ∘ₗ t.rN f a n ∘ₗ dN k G (a + n)) := by
      refine LinearMap.ext fun x => ?_
      simp
    rw [hdeg (a + n + 1) (by omega), zero_smulRight', zero_add, ih, hs, t.av_lof]
    rfl

include hdeg in
theorem lf_lof_lt (m : ℕ) (hm : m < a) (x : Nn k G m) : t.lf f (lofN k G m x) = 0 := by
  rw [lf, t.lift_lof, t.liftN_base_lt f a hdeg m hm]
  rfl

include hdeg in
theorem lf_lof_add (n : ℕ) (x : Nn k G (a + n)) :
    t.lf f (lofN k G (a + n) x) = lofN k G n (t.rN f a n x) := by
  rw [lf, t.lift_lof, t.liftN_base_add f a hdeg n]
  rfl

include hinv hcoc hdeg in
/-- The graded pieces form a chain map. -/
theorem rN_chain (n : ℕ) :
    dN k G n ∘ₗ t.rN f a (n + 1) = t.rN f a n ∘ₗ dN k G (a + n) := by
  refine LinearMap.ext fun x => lofN_injective n ?_
  have h := congrArg (fun F : Module.End k (StdM k G) => F (lofN k G (a + n + 1) x))
    (t.dM_lf f hinv hcoc)
  simp only [mul_apply_eq_comp, dM_lof_succ] at h
  have h1 : t.lf f (lofN k G (a + n + 1) x) = lofN k G (n + 1) (t.rN f a (n + 1) x) :=
    t.lf_lof_add f a hdeg (n + 1) x
  rw [h1, dM_lof_succ, t.lf_lof_add f a hdeg n] at h
  exact h

include hinv hdeg in
theorem ε₀_rN_zero : ε₀ k G ∘ₗ t.rN f a 0 = f ∘ₗ lofN k G a := by
  refine LinearMap.ext fun x => ?_
  have h := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G a x)) (t.εM_lf f hinv)
  simp only [LinearMap.comp_apply] at h
  have h1 : t.lf f (lofN k G a x) = lofN k G 0 (t.rN f a 0 x) := t.lf_lof_add f a hdeg 0 x
  rw [h1, εM_lof_zero] at h
  exact h

include hdeg in
/-- The lift of a cocycle of degree `a` shifts parities by `a`. -/
theorem lf_PM (c : ZMod 2) : t.lf f * PM k G c = PM k G (c + a) * t.lf f := by
  refine stdM_ext fun m => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, mul_apply_eq_comp, PM_lof]
  by_cases hm : m < a
  · rw [t.lf_lof_lt f a hdeg m hm x, map_zero]
    split_ifs
    · exact t.lf_lof_lt f a hdeg m hm x
    · exact map_zero _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hm)
    rw [t.lf_lof_add f a hdeg n x, PM_lof]
    have h2 : (a : ZMod 2) + a = 0 := CharTwo.add_self_eq_zero _
    have hiff : ((a + n : ℕ) : ZMod 2) = c ↔ (n : ZMod 2) = c + a := by
      rw [Nat.cast_add]
      constructor
      · intro h
        calc (n : ZMod 2) = (a + a) + n := by rw [h2, zero_add]
          _ = a + (a + n) := add_assoc _ _ _
          _ = a + c := by rw [h]
          _ = c + a := add_comm _ _
      · intro h
        rw [h, add_comm c, ← add_assoc, h2, zero_add]
    by_cases hc : ((a + n : ℕ) : ZMod 2) = c
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), t.lf_lof_add f a hdeg n x]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h)), map_zero]

end Triv

end Degree

end OMA.EV

/- Yoneda classes of invariant cocycles on the standard resolution -/

namespace OMA.EV

open CategoryTheory Abelian Limits
open scoped DirectSum

universe u

noncomputable section Bridge

local instance bridgeHasExt (k' G' : Type u) [Field k'] [Group G'] : HasExt.{u} (Rep.{u} k' G') :=
  hasExt_of_enoughProjectives.{u} (Rep.{u} k' G')

variable (k G : Type u) [Field k] [Group G]

/-- The differential of the standard resolution as a morphism of representations. -/
def dRep (n : ℕ) :
    Rep.ofMulAction k G (Fin (n + 2) → G) ⟶ Rep.ofMulAction k G (Fin (n + 1) → G) :=
  Rep.ofHom ⟨dN k G n, fun g => dN_ρN n g⟩

/-- The augmentation of the standard resolution as a morphism of representations. -/
def εRep : Rep.ofMulAction k G (Fin 1 → G) ⟶ Rep.trivial k G k :=
  Rep.ofHom ⟨ε₀ k G, fun g => (ε₀_ρN g).trans rfl⟩

theorem dRep_eq (n : ℕ) : (Rep.standardComplex k G).d (n + 1) n = dRep k G n :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (Rep.standardComplex.d_eq k G n))

theorem dRep_comp (n : ℕ) : (dRep k G (n + 1) ≫ dRep k G n) = 0 := by
  have h := (Rep.standardComplex k G).d_comp_d (n + 2) (n + 1) n
  rw [dRep_eq, dRep_eq] at h
  exact h

theorem dRep_ε : (dRep k G 0 ≫ εRep k G) = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  exact ε₀_dN

theorem εRep_eq : Rep.standardComplex.ε k G = εRep k G := rfl

theorem π_f_zero_eq' : (Rep.standardResolution k G).π.f 0 = Rep.standardComplex.ε k G :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

theorem π_f_zero_eq : (Rep.standardResolution k G).π.f 0 = εRep k G :=
  (π_f_zero_eq' k G).trans (εRep_eq k G)

/-- The standard resolution as an exact augmented complex. -/
def stdAug : ExactAug (Rep.{u} k G) where
  X := Rep.trivial k G k
  R n := Rep.ofMulAction k G (Fin (n + 1) → G)
  d := dRep k G
  ε := εRep k G
  d_ε := dRep_ε k G
  d_d := dRep_comp k G
  epi := (Rep.epi_iff_surjective _).2 fun r =>
    ⟨MonoidAlgebra.single (fun _ => 1) r, ε₀_single _ _⟩
  exact₀ := by
    have h := (Rep.standardResolution k G).exact₀
    have e : ShortComplex.mk ((Rep.standardResolution k G).complex.d 1 0)
        ((Rep.standardResolution k G).π.f 0)
        (Rep.standardResolution k G).complex_d_comp_π_f_zero ≅
        ShortComplex.mk (dRep k G 0) (εRep k G) (dRep_ε k G) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp (dRep k G 0)).trans
          ((dRep_eq k G 0).symm.trans (Category.comp_id _).symm))
        ((Category.id_comp (εRep k G)).trans
          ((π_f_zero_eq k G).symm.trans (Category.comp_id _).symm))
    exact ShortComplex.exact_of_iso e h
  exact n := by
    have h := (Rep.standardResolution k G).exact_succ n
    have e : ShortComplex.mk ((Rep.standardResolution k G).complex.d (n + 2) (n + 1))
        ((Rep.standardResolution k G).complex.d (n + 1) n)
        ((Rep.standardResolution k G).complex.d_comp_d (n + 2) (n + 1) n) ≅
        ShortComplex.mk (dRep k G (n + 1)) (dRep k G n) (dRep_comp k G n) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp (dRep k G (n + 1))).trans
          ((dRep_eq k G (n + 1)).symm.trans (Category.comp_id _).symm))
        ((Category.id_comp (dRep k G n)).trans
          ((dRep_eq k G n).symm.trans (Category.comp_id _).symm))
    exact ShortComplex.exact_of_iso e h

/-- The syzygy tower of the standard resolution. -/
def stdTower : SyzygyTower (Rep.{u} k G) := (stdAug k G).tower

section Classes

variable {k G : Type u} [Field k] [Group G] {Γ : Type u} [Group Γ] (t : Triv Γ G)

namespace Triv

/-- The syzygy tower of the standard resolution, restricted along the homomorphism. -/
def tower : SyzygyTower (Rep.{u} k Γ) := (stdTower k G).map (Rep.resFunctor t.φ)

/-- The morphism of representations given by an equivariant linear map of simplices. -/
def hom (m n : ℕ) (A : Nn k G m →ₗ[k] Nn k G n) (hA : ∀ γ, A ∘ₗ t.ρn m γ = t.ρn n γ ∘ₗ A) :
    (t.tower (k := k)).R m ⟶ (t.tower (k := k)).R n :=
  Rep.ofHom (ρ := t.ρn m) (σ := t.ρn n) ⟨A, hA⟩

/-- The morphism to the trivial representation given by an invariant functional. -/
def homk (n : ℕ) (c : Nn k G n →ₗ[k] k) (hc : ∀ γ, c ∘ₗ t.ρn n γ = c) :
    (t.tower (k := k)).R n ⟶ Rep.trivial k Γ k :=
  Rep.ofHom (ρ := t.ρn n) (σ := Representation.trivial k Γ k) ⟨c, fun γ => (hc γ).trans rfl⟩

theorem hom_homk (m n : ℕ) (A : Nn k G m →ₗ[k] Nn k G n)
    (hA : ∀ γ, A ∘ₗ t.ρn m γ = t.ρn n γ ∘ₗ A) (c : Nn k G n →ₗ[k] k)
    (hc : ∀ γ, c ∘ₗ t.ρn n γ = c) (hcA : ∀ γ, (c ∘ₗ A) ∘ₗ t.ρn m γ = c ∘ₗ A) :
    (t.hom m n A hA ≫ t.homk n c hc) = t.homk m (c ∘ₗ A) hcA := rfl

theorem homk_congr (n : ℕ) (c c' : Nn k G n →ₗ[k] k) (hc : ∀ γ, c ∘ₗ t.ρn n γ = c)
    (hc' : ∀ γ, c' ∘ₗ t.ρn n γ = c') (h : c = c') : t.homk n c hc = t.homk n c' hc' := by
  subst h
  rfl

theorem tower_d (n : ℕ) : (t.tower (k := k)).d n = t.hom (n + 1) n (dN k G n) (t.dN_ρn n) := by
  have h : (t.tower (k := k)).d n = (Rep.resFunctor t.φ).map ((stdTower k G).d n) :=
    SyzygyTower.map_d (stdTower k G) (Rep.resFunctor t.φ) n
  rw [h, show (stdTower k G).d n = dRep k G n from (stdAug k G).tower_d n]
  rfl

theorem tower_p_zero :
    (t.tower (k := k)).p 0 = t.homk 0 (ε₀ k G) (fun γ => ε₀_ρN (t.φ γ)) := rfl

theorem d_homk (n : ℕ) (c : Nn k G n →ₗ[k] k) (hc : ∀ γ, c ∘ₗ t.ρn n γ = c)
    (h0 : c ∘ₗ dN k G n = 0) : ((t.tower (k := k)).d n ≫ t.homk n c hc) = 0 := by
  rw [t.tower_d]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  exact h0

omit [Group G] in
theorem c_lof_dN (c : StdM k G →ₗ[k] k) (hcoc : c ∘ₗ dM k G = 0) (n : ℕ) :
    (c ∘ₗ lofN k G n) ∘ₗ dN k G n = 0 := by
  refine LinearMap.ext fun x => ?_
  have h := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G (n + 1) x)) hcoc
  simpa using h

/-- The Yoneda class in degree `n` of an invariant cocycle of the standard resolution. -/
def cls (n : ℕ) (c : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) : Ext (Rep.trivial k Γ k) (Rep.trivial k Γ k) n :=
  (t.tower (k := k)).ofCocycle n (t.homk n (c ∘ₗ lofN k G n) (t.f_lof_invariant c hinv n))
    ((t.tower (k := k)).i_comp_of_d_comp n _ (t.d_homk n _ _ (c_lof_dN c hcoc n)))

theorem cls_add (n : ℕ) (c c' : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c') (hcoc' : c' ∘ₗ dM k G = 0)
    (hinv'' : ∀ γ, (c + c') ∘ₗ t.ρm γ = c + c') (hcoc'' : (c + c') ∘ₗ dM k G = 0) :
    t.cls n (c + c') hinv'' hcoc'' = t.cls n c hinv hcoc + t.cls n c' hinv' hcoc' := by
  exact (SyzygyTower.ofCocycle_eq _ n _ _ _ _ rfl).trans
    (SyzygyTower.ofCocycle_add (t.tower (k := k)) n _ _
      ((t.tower (k := k)).i_comp_of_d_comp n _ (t.d_homk n _ _ (c_lof_dN c hcoc n)))
      ((t.tower (k := k)).i_comp_of_d_comp n _ (t.d_homk n _ _ (c_lof_dN c' hcoc' n))))

theorem cls_eq (n : ℕ) (c c' : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c') (hcoc' : c' ∘ₗ dM k G = 0)
    (h : c = c') : t.cls n c hinv hcoc = t.cls n c' hinv' hcoc' := by
  subst h
  rfl

theorem cls_zero (n : ℕ) (hinv : ∀ γ, (0 : StdM k G →ₗ[k] k) ∘ₗ t.ρm γ = 0)
    (hcoc : (0 : StdM k G →ₗ[k] k) ∘ₗ dM k G = 0) : t.cls n 0 hinv hcoc = 0 := by
  have h := t.cls_add n 0 0 hinv hcoc hinv hcoc (by rw [add_zero]; exact hinv)
    (by rw [add_zero]; exact hcoc)
  have h2 : t.cls n (0 + 0) (by rw [add_zero]; exact hinv) (by rw [add_zero]; exact hcoc) =
      t.cls n 0 hinv hcoc := t.cls_eq n _ _ _ _ _ _ (add_zero 0)
  rw [h2] at h
  exact left_eq_add.mp h

/-- Cocycles differing by the coboundary of an invariant cochain have the same class. -/
theorem cls_congr (n : ℕ) (c c' w : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c') (hcoc' : c' ∘ₗ dM k G = 0)
    (hw : ∀ γ, w ∘ₗ t.ρm γ = w) (h : c = c' + w ∘ₗ dM k G) :
    t.cls n c hinv hcoc = t.cls n c' hinv' hcoc' := by
  unfold cls
  cases n with
  | zero =>
    refine SyzygyTower.ofCocycle_eq _ 0 _ _ _ _ (t.homk_congr 0 _ _ _ _ ?_)
    refine LinearMap.ext fun x => ?_
    simp [h]
  | succ n =>
    refine SyzygyTower.ofCocycle_congr _ n _ _ _ _
      (t.homk n (w ∘ₗ lofN k G n) (t.f_lof_invariant w hw n)) ?_
    rw [t.tower_d]
    refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun (x : Nn k G (n + 1)) => ?_))
    have hx := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G (n + 1) x)) h
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hx
    rw [dM_lof_succ] at hx
    exact hx

theorem cls_unit :
    t.cls 0 (εM k G) (fun γ => εM_ρM (t.φ γ)) (stdCx k G).ε_d = Ext.mk₀ (𝟙 _) := by
  have e : t.homk 0 (εM k G ∘ₗ lofN k G 0)
      (t.f_lof_invariant (εM k G) (fun γ => εM_ρM (t.φ γ)) 0) =
      t.homk 0 (ε₀ k G) (fun γ => ε₀_ρN (t.φ γ)) :=
    t.homk_congr 0 _ _ _ _ (LinearMap.ext fun x => εM_lof_zero x)
  exact (SyzygyTower.ofCocycle_eq _ 0 _ _ _ ((t.tower (k := k)).w 0)
    (e.trans t.tower_p_zero.symm)).trans (SyzygyTower.ofCocycle_p_zero (t.tower (k := k)))

/-- Every class is represented by an invariant cocycle concentrated in its degree. -/
theorem cls_surjective (hproj : ∀ n, Projective ((t.tower (k := k)).R n)) (n : ℕ)
    (x : Ext (Rep.trivial k Γ k) (Rep.trivial k Γ k) n) :
    ∃ (c : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c) (hcoc : c ∘ₗ dM k G = 0),
      (∀ m, m ≠ n → c ∘ₗ lofN k G m = 0) ∧ t.cls n c hinv hcoc = x := by
  obtain ⟨f, hf, rfl⟩ := (t.tower (k := k)).ofCocycle_surjective hproj n x
  let fl : Nn k G n →ₗ[k] k := f.hom.toLinearMap
  let c : StdM k G →ₗ[k] k := fl ∘ₗ compN k G n
  have hself : c ∘ₗ lofN k G n = fl := by
    refine LinearMap.ext fun y => ?_
    simp only [c, LinearMap.comp_apply]
    rw [compN_lof_self]
  have hne : ∀ m, m ≠ n → c ∘ₗ lofN k G m = 0 := by
    intro m hm
    refine LinearMap.ext fun y => ?_
    simp only [c, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [compN_lof_ne n m hm, map_zero]
  have hfl : ∀ γ, fl ∘ₗ t.ρn n γ = fl := fun γ => f.hom.isIntertwining' γ
  have hd : fl ∘ₗ dN k G n = 0 := by
    have h1 : ((t.tower (k := k)).d n ≫ f) = 0 := by
      rw [SyzygyTower.d, Category.assoc, hf, comp_zero]
    rw [t.tower_d] at h1
    exact congrArg (fun F => (Rep.Hom.hom F).toLinearMap) h1
  have hinv : ∀ γ, c ∘ₗ t.ρm γ = c := by
    intro γ
    refine stdM_ext fun m => ?_
    rw [LinearMap.comp_assoc, ← t.lof_ρn, ← LinearMap.comp_assoc]
    by_cases hm : m = n
    · subst hm
      rw [hself, hfl]
    · rw [hne m hm, LinearMap.zero_comp]
  have hcoc : c ∘ₗ dM k G = 0 := by
    refine stdM_ext fun m => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    cases m with
    | zero => simp
    | succ m =>
      rw [dM_lof_succ]
      by_cases hm : m = n
      · subst hm
        have h1 := congrArg (fun F : Nn k G m →ₗ[k] k => F (dN k G m y)) hself
        have h2 := congrArg (fun F : Nn k G (m + 1) →ₗ[k] k => F y) hd
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
        rw [h1, h2]
      · exact congrArg (fun F : Nn k G m →ₗ[k] k => F (dN k G m y)) (hne m hm)
  refine ⟨c, hinv, hcoc, hne, ?_⟩
  unfold cls
  refine SyzygyTower.ofCocycle_eq _ n _ _ _ _ ?_
  exact Rep.hom_ext (Representation.IntertwiningMap.ext hself)

/-- The Yoneda product of the class of a homogeneous cocycle with another class is computed by
the chain endomorphism lifting the cocycle. -/
theorem cls_comp (a b n : ℕ) (h : a + b = n) (c c' : StdM k G →ₗ[k] k)
    (hinv : ∀ γ, c ∘ₗ t.ρm γ = c) (hcoc : c ∘ₗ dM k G = 0) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c')
    (hcoc' : c' ∘ₗ dM k G = 0) (hdeg : ∀ m, m ≠ a → c ∘ₗ lofN k G m = 0)
    (hinv'' : ∀ γ, (c' ∘ₗ t.lf c) ∘ₗ t.ρm γ = c' ∘ₗ t.lf c)
    (hcoc'' : (c' ∘ₗ t.lf c) ∘ₗ dM k G = 0) :
    (t.cls a c hinv hcoc).comp (t.cls b c' hinv' hcoc') h =
      t.cls n (c' ∘ₗ t.lf c) hinv'' hcoc'' := by
  subst h
  let r : ∀ m, (t.tower (k := k)).R (a + m) ⟶ (t.tower (k := k)).R m := fun m =>
    t.hom (a + m) m (t.rN c a m) (t.rN_equivariant c a m)
  have hr : ∀ m, ((t.tower (k := k)).d (a + m) ≫ r m) = (r (m + 1) ≫ (t.tower (k := k)).d m) := by
    intro m
    rw [t.tower_d, t.tower_d]
    exact Rep.hom_ext (Representation.IntertwiningMap.ext (t.rN_chain c hinv hcoc a hdeg m).symm)
  have e0 : (r 0 ≫ (t.tower (k := k)).p 0) =
      t.homk a (c ∘ₗ lofN k G a) (t.f_lof_invariant c hinv a) := by
    rw [t.tower_p_zero]
    exact Rep.hom_ext (Representation.IntertwiningMap.ext (t.ε₀_rN_zero c hinv a hdeg))
  have eb : (r b ≫ t.homk b (c' ∘ₗ lofN k G b) (t.f_lof_invariant c' hinv' b)) =
      t.homk (a + b) ((c' ∘ₗ t.lf c) ∘ₗ lofN k G (a + b))
        (t.f_lof_invariant _ hinv'' (a + b)) := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
    change c' (lofN k G b (t.rN c a b x)) = c' (t.lf c (lofN k G (a + b) x))
    rw [t.lf_lof_add c a hdeg b x]
  have h₁ : ((t.tower (k := k)).i a ≫ r 0 ≫ (t.tower (k := k)).p 0) = 0 := by
    rw [e0]
    exact (t.tower (k := k)).i_comp_of_d_comp a _ (t.d_homk a _ _ (c_lof_dN c hcoc a))
  have h₂ : ((t.tower (k := k)).i (a + b) ≫ r b ≫
      t.homk b (c' ∘ₗ lofN k G b) (t.f_lof_invariant c' hinv' b)) = 0 := by
    rw [eb]
    exact (t.tower (k := k)).i_comp_of_d_comp (a + b) _
      (t.d_homk (a + b) _ _ (c_lof_dN _ hcoc'' (a + b)))
  have key := (t.tower (k := k)).ofCocycle_comp a b r hr
    (t.homk b (c' ∘ₗ lofN k G b) (t.f_lof_invariant c' hinv' b))
    ((t.tower (k := k)).i_comp_of_d_comp b _ (t.d_homk b _ _ (c_lof_dN c' hcoc' b))) h₁ h₂
  have e1 : t.cls a c hinv hcoc =
      (t.tower (k := k)).ofCocycle a (r 0 ≫ (t.tower (k := k)).p 0) h₁ :=
    SyzygyTower.ofCocycle_eq _ a _ _ _ _ e0.symm
  have e2 : t.cls (a + b) (c' ∘ₗ t.lf c) hinv'' hcoc'' =
      (t.tower (k := k)).ofCocycle (a + b)
        (r b ≫ t.homk b (c' ∘ₗ lofN k G b) (t.f_lof_invariant c' hinv' b)) h₂ :=
    SyzygyTower.ofCocycle_eq _ (a + b) _ _ _ _ eb.symm
  rw [e1, e2]
  exact key

end Triv

/-- Restriction of the class of a cocycle to a subgroup is the class of the same cocycle. -/
theorem res_cls (H : Subgroup G) (n : ℕ) (c : StdM k G →ₗ[k] k)
    (hinv : ∀ g, c ∘ₗ (Triv.self G).ρm g = c) (hcoc : c ∘ₗ dM k G = 0) :
    ((Triv.self G).cls n c hinv hcoc).mapExactFunctor (Rep.resFunctor H.subtype) =
      (Triv.ofSubgroup H).cls n c (fun h => hinv (h : G)) hcoc :=
  SyzygyTower.map_ofCocycle _ (Rep.resFunctor H.subtype) n _ _

theorem projective_tower_self (n : ℕ) :
    Projective (((Triv.self G).tower (k := k)).R n) :=
  inferInstanceAs (Projective (Rep.diagonal k G (n + 1)))

theorem projective_tower_subgroup (H : Subgroup G) (n : ℕ) :
    Projective (((Triv.ofSubgroup H).tower (k := k)).R n) :=
  Functor.PreservesProjectiveObjects.projective_obj (F := Rep.resFunctor H.subtype)
    (inferInstanceAs (Projective (Rep.diagonal k G (n + 1))))

end Classes

end Bridge

end OMA.EV
