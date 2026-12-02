/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.SignedTensor
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Contracting homotopies and slot operators on tensor powers -/

@[expose] public section

/- Contraction, functionals and slot operators on signed tensor powers -/

namespace OMA.EV

open Function Finset

section Functionals

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M]
variable {ι : Type*} [Fintype ι]

/-- The product of a family of linear functionals, as a functional on the tensor power. -/
def Phi (F : ι → M →ₗ[k] k) : TP k ι M →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k ι k).compLinearMap F)

theorem Phi_tprod (F : ι → M →ₗ[k] k) (x : ι → M) :
    Phi F (PiTensorProduct.tprod k x) = ∏ i, F i (x i) := by
  rw [Phi, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

theorem Phi_zero (F : ι → M →ₗ[k] k) (i : ι) (h : F i = 0) : Phi F = 0 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Phi_tprod, LinearMap.zero_apply]
  exact prod_eq_zero (mem_univ i) (by rw [h]; rfl)

theorem Phi_tmap (F : ι → M →ₗ[k] k) (A : ι → Module.End k M) :
    Phi F ∘ₗ PiTensorProduct.map A = Phi fun i => F i ∘ₗ A i := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    PiTensorProduct.map_tprod, Phi_tprod]

end Functionals

namespace ParCx

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M] (C : ParCx k M)
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
theorem tmap_update_sub (F : ι → Module.End k M) (i : ι) (u v : Module.End k M) :
    PiTensorProduct.map (update F i (u - v)) =
      PiTensorProduct.map (update F i u) - PiTensorProduct.map (update F i v) := by
  rw [eq_sub_iff_add_eq, ← PiTensorProduct.map_update_add, sub_add_cancel]

/-- Base points in the factors before `j`. -/
def baseS (j : ι) : ι → Module.End k M := fun i => if i < j then C.ηε else 1

/-- The factors of the `j`-th summand of the contraction. -/
def famS (j : ι) : ι → Module.End k M := update (C.baseS j) j C.s

/-- The contraction of the tensor power. -/
def sT : Module.End k (TP k ι M) := ∑ j, PiTensorProduct.map (C.famS j)

/-- The projection of the tensor power onto its base point. -/
def ET : Module.End k (TP k ι M) := PiTensorProduct.map fun _ => C.ηε

omit [Fintype ι] in
theorem cross (l j : ι) :
    PiTensorProduct.map (C.famD l) * PiTensorProduct.map (C.famS j) +
      PiTensorProduct.map (C.famS j) * PiTensorProduct.map (C.famD l) =
    if l = j then PiTensorProduct.map (C.baseS j) -
      PiTensorProduct.map (update (C.baseS j) j C.ηε) else 0 := by
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  rcases lt_trichotomy l j with h | h | h
  · rw [ite_eq_right h.ne, tmap_zero _ l ?_, tmap_zero _ l ?_, add_zero]
    · simp only [famS, famD, update_self, update_of_ne h.ne, baseS, ite_eq_left h]
      exact C.ηε_d
    · simp only [famS, famD, update_self, update_of_ne h.ne, baseS, ite_eq_left h]
      exact C.d_ηε
  · subst h
    rw [ite_eq_left rfl]
    have h1 : (fun i => C.famD l i * C.famS l i) = update (C.baseS l) l (C.d * C.s) := by
      funext i
      by_cases hi : i = l
      · subst hi
        simp [famD, famS]
      · simp only [famD, famS, update_of_ne hi, baseS]
        split_ifs
        · exact C.κ_ηε
        · exact one_mul 1
    have h2 : (fun i => C.famS l i * C.famD l i) = update (C.baseS l) l (C.s * C.d) := by
      funext i
      by_cases hi : i = l
      · subst hi
        simp [famD, famS]
      · simp only [famD, famS, update_of_ne hi, baseS]
        split_ifs
        · exact C.ηε_κ
        · exact one_mul 1
    rw [h1, h2, ← PiTensorProduct.map_update_add, C.htpy', tmap_update_sub]
    congr 2
    refine update_eq_self_iff.mpr ?_
    simp [baseS]
  · rw [ite_eq_right h.ne']
    have h2 : (fun i => C.famS j i * C.famD l i) =
        update (fun i => C.famD l i * C.famS j i) j (C.s * C.κ) := by
      funext i
      by_cases hi : i = j
      · subst hi
        rw [update_self]
        simp only [famS, famD, update_self, update_of_ne h.ne, ite_eq_left h]
      · rw [update_of_ne hi]
        simp only [famS, update_of_ne hi, baseS]
        split_ifs with hij
        · have hil : i < l := hij.trans h
          simp only [famD, update_of_ne hil.ne, ite_eq_left hil]
          rw [C.ηε_κ, C.κ_ηε]
        · rw [one_mul, mul_one]
    have h1 : (fun i => C.famD l i * C.famS j i) =
        update (fun i => C.famD l i * C.famS j i) j (C.κ * C.s) := by
      symm
      refine update_eq_self_iff.mpr ?_
      simp only [famS, famD, update_self, update_of_ne h.ne, ite_eq_left h]
    rw [h2]
    nth_rewrite 1 [h1]
    rw [← PiTensorProduct.map_update_add, C.s_κ, add_neg_cancel]
    exact tmap_zero _ j (update_self _ _ _)

theorem telescope : ∑ j : ι, (PiTensorProduct.map (C.baseS j) -
    PiTensorProduct.map (update (C.baseS j) j C.ηε)) = 1 - C.ET := by
  let e := monoEquivOfFin ι rfl
  let V : ℕ → ι → Module.End k M := fun n i => if ((e.symm i : Fin _) : ℕ) < n then C.ηε else 1
  have h1 : ∀ j, C.baseS j = V (e.symm j) := by
    intro j
    funext i
    have : i < j ↔ ((e.symm i : Fin _) : ℕ) < (e.symm j : Fin _) := by
      rw [← Fin.lt_def, OrderIso.lt_iff_lt]
    simp only [baseS, V, this]
  have h2 : ∀ j, update (C.baseS j) j C.ηε = V ((e.symm j : Fin _) + 1) := by
    intro j
    funext i
    by_cases hi : i = j
    · subst hi
      simp [V]
    · rw [update_of_ne hi]
      have : i < j ↔ ((e.symm i : Fin _) : ℕ) < (e.symm j : Fin _) + 1 := by
        rw [Nat.lt_succ_iff, ← Fin.le_def, OrderIso.le_iff_le]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hi⟩
      simp only [baseS, V, this]
  simp_rw [h2, h1]
  rw [← Equiv.sum_comp e.toEquiv]
  simp only [RelIso.coe_fn_toEquiv, OrderIso.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun n => PiTensorProduct.map (V n) - PiTensorProduct.map (V (n + 1))) (Fintype.card ι),
    sum_range_sub']
  congr 1
  · have : V 0 = fun _ => 1 := by
      funext i
      simp [V]
    rw [this]
    exact PiTensorProduct.map_one
  · have : V (Fintype.card ι) = fun _ => C.ηε := by
      funext i
      simp [V]
    rw [this]
    rfl

/-- The contraction identity on the tensor power. -/
theorem D_sT : C.D * C.sT (ι := ι) + C.sT * C.D = 1 - C.ET := by
  have h : C.D * C.sT (ι := ι) + C.sT * C.D =
      ∑ l, ∑ j, (PiTensorProduct.map (C.famD l) * PiTensorProduct.map (C.famS j) +
        PiTensorProduct.map (C.famS j) * PiTensorProduct.map (C.famD l)) := by
    rw [D, sT, sum_mul_sum, sum_mul_sum, sum_comm (s := univ) (t := univ)
      (f := fun j l => PiTensorProduct.map (C.famS j) * PiTensorProduct.map (C.famD l))]
    simp_rw [← sum_add_distrib]
  rw [h]
  simp_rw [C.cross, sum_ite_eq, mem_univ, ite_true]
  exact C.telescope

/-- The augmentation of the tensor power. -/
def εT : TP k ι M →ₗ[k] k := Phi fun _ => C.ε

/-- The base point of the tensor power. -/
def eT : TP k ι M := PiTensorProduct.tprod k fun _ => C.e

omit [LinearOrder ι] in
theorem ET_eq : C.ET (ι := ι) = LinearMap.smulRight C.εT C.eT := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, ET, PiTensorProduct.map_tprod,
    LinearMap.smulRight_apply, εT, Phi_tprod, eT]
  exact (PiTensorProduct.tprod k).map_smul_univ (fun i => C.ε (x i)) (fun _ => C.e)

theorem εT_sT : C.εT (ι := ι) ∘ₗ C.sT = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, sT, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
  refine sum_eq_zero fun j _ => ?_
  change (C.εT ∘ₗ PiTensorProduct.map (C.famS j)) v = 0
  rw [εT, Phi_tmap, Phi_zero _ j]
  · rfl
  · simp only [famS, update_self]
    exact C.ε_s

theorem εT_D : C.εT (ι := ι) ∘ₗ C.D = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, D, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
  refine sum_eq_zero fun l _ => ?_
  change (C.εT ∘ₗ PiTensorProduct.map (C.famD l)) v = 0
  rw [εT, Phi_tmap, Phi_zero _ l]
  · rfl
  · simp only [famD, update_self]
    exact C.ε_d

theorem D_eT : C.D (C.eT (ι := ι)) = 0 := by
  rw [D, LinearMap.sum_apply]
  refine sum_eq_zero fun l _ => ?_
  rw [eT, PiTensorProduct.map_tprod]
  apply (PiTensorProduct.tprod k).map_coord_zero l
  simp only [famD, update_self]
  exact C.d_e

omit [LinearOrder ι] in
theorem εT_eT : C.εT (C.eT (ι := ι)) = 1 := by
  rw [εT, eT, Phi_tprod]
  simp only [C.ε_e, prod_const_one]

/-- Functionals vanishing on odd vectors do not see the Koszul sign. -/
theorem Phi_perm (F : ι → M →ₗ[k] k) (hF : ∀ i, F i ∘ₗ C.P 1 = 0) (σ : Equiv.Perm ι) :
    Phi F ∘ₗ C.perm σ = Phi fun i => F (σ i) := by
  apply C.ext_hom
  intro o x hx
  rw [LinearMap.comp_apply, C.perm_tprod σ hx, map_smul, Phi_tprod, Phi_tprod]
  have hprod : ∏ i, F i ((x ∘ σ.symm) i) = ∏ i, F (σ i) (x i) := by
    rw [← Equiv.prod_comp σ]
    simp
  rw [hprod]
  by_cases ho : o = 0
  · subst ho
    rw [kinv_zero, sg_zero, one_smul]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ho
    have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hi1 : o i = 1 := h2 _ hi
    have hz : F (σ i) (x i) = 0 := by
      rw [← hx i, hi1]
      exact congrArg (fun f : M →ₗ[k] k => f (x i)) (hF (σ i))
    rw [prod_eq_zero (mem_univ i) hz, smul_zero]

section Action

variable {Γ : Type*} [Group Γ] (π : Γ →* Equiv.Perm ι) (ρ : Γ →* Module.End k M)
  (hP : ∀ g a, ρ g * C.P a = C.P a * ρ g)

theorem Phi_act (F : ι → M →ₗ[k] k) (hF : ∀ i, F i ∘ₗ C.P 1 = 0) (g : Γ) :
    Phi F ∘ₗ C.act π ρ hP g = Phi fun i => F (π g i) ∘ₗ ρ g := by
  rw [act_apply]
  change (Phi F ∘ₗ C.perm (π g)) ∘ₗ dg (ρ g) = _
  rw [C.Phi_perm F hF, dg, Phi_tmap]

theorem εT_act (hε : ∀ g, C.ε ∘ₗ ρ g = C.ε) (g : Γ) :
    C.εT ∘ₗ C.act π ρ hP g = C.εT := by
  rw [εT, C.Phi_act π ρ hP _ (fun _ => C.ε_P)]
  simp only [hε]

/-- The signed tensor power as a contractible target. -/
def tensorTarget (hd : ∀ g, ρ g * C.d = C.d * ρ g) (hε : ∀ g, C.ε ∘ₗ ρ g = C.ε) :
    CTarget k Γ (TP k ι M) where
  ρ := C.act π ρ hP
  D := C.D
  s := C.sT
  ε := C.εT
  e := C.eT
  D_ρ := C.D_act π ρ hP hd
  ε_ρ := C.εT_act π ρ hP hε
  htpy := by rw [C.D_sT, C.ET_eq]
  ε_e := C.εT_eT
  ε_s := C.εT_sT
  D_e := C.D_eT
  ε_D := C.εT_D

omit [Fintype ι] [LinearOrder ι] in
/-- The module itself as a contractible target. -/
def baseTarget (hd : ∀ g, ρ g * C.d = C.d * ρ g) (hε : ∀ g, C.ε ∘ₗ ρ g = C.ε) :
    CTarget k Γ M where
  ρ := ρ
  D := C.d
  s := C.s
  ε := C.ε
  e := C.e
  D_ρ g := (hd g).symm
  ε_ρ := hε
  htpy := C.htpy
  ε_e := C.ε_e
  ε_s := C.ε_s
  D_e := C.d_e
  ε_D := C.ε_d

end Action

/-- An endomorphism applied to a single factor. -/
def slot (j : ι) (A : Module.End k M) : Module.End k (TP k ι M) :=
  PiTensorProduct.map (update (fun _ => 1) j A)

omit [Fintype ι] in
theorem slot_tprod (j : ι) (A : Module.End k M) (x : ι → M) :
    slot j A (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k (update x j (A (x j))) := by
  rw [slot, PiTensorProduct.map_tprod]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp
  · simp [update_of_ne hi]

/-- A slot operator commutes with the differential if it commutes with the differential of the
factor and with the sign involution, the latter being needed only if later factors exist. -/
theorem slot_D (j : ι) (A : Module.End k M) (hd : A * C.d = C.d * A)
    (hκ : (∃ l, j < l) → A * C.κ = C.κ * A) : slot j A * C.D = C.D * slot j A := by
  rw [D, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [slot, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp only [update_self]
    by_cases hl : i = l
    · subst hl
      simp only [famD, update_self]
      exact hd
    · simp only [famD, update_of_ne hl]
      split_ifs with h
      · exact hκ ⟨l, h⟩
      · rw [mul_one, one_mul]
  · simp only [update_of_ne hi]
    rw [mul_one, one_mul]

omit [Fintype ι] in
theorem slot_comm (i j : ι) (hij : i ≠ j) (A B : Module.End k M) :
    slot i A * slot j B = slot j B * slot i A := by
  rw [slot, slot, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext m
  by_cases hi : m = i
  · subst hi
    simp [update_of_ne hij]
  · by_cases hj : m = j
    · subst hj
      simp [update_of_ne hi]
    · simp [update_of_ne hi, update_of_ne hj]

omit [Fintype ι] in
theorem isHom_update_even {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x)
    (A : Module.End k M) (hA : ∀ a, A * C.P a = C.P a * A) (j : ι) :
    C.IsHom o (update x j (A (x j))) := by
  intro i
  by_cases hi : i = j
  · subst hi
    rw [update_self]
    change (C.P (o i) * A) (x i) = _
    rw [← hA, mul_apply_eq_comp, hx i]
  · rw [update_of_ne hi]
    exact hx i

theorem perm_slot (σ : Equiv.Perm ι) (j : ι) (A : Module.End k M)
    (hA : ∀ a, A * C.P a = C.P a * A) : C.perm σ * slot j A = slot (σ j) A * C.perm σ := by
  apply C.ext_hom
  intro o x hx
  rw [mul_apply_eq_comp, mul_apply_eq_comp, slot_tprod,
    C.perm_tprod σ (C.isHom_update_even hx A hA j), C.perm_tprod σ hx, map_smul, slot_tprod]
  congr 2
  rw [update_comp_equiv, Equiv.symm_symm, comp_apply, Equiv.symm_apply_apply]

omit [Fintype ι] in
theorem dg_slot (j : ι) (A B : Module.End k M) (h : B * A = A * B) :
    dg B * slot j A = slot j A * dg B := by
  rw [dg, slot, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext m
  by_cases hm : m = j
  · subst hm
    simp only [update_self]
    exact h
  · simp only [update_of_ne hm]
    rw [mul_one, one_mul]

theorem act_slot {Γ : Type*} [Group Γ] (π : Γ →* Equiv.Perm ι) (ρ : Γ →* Module.End k M)
    (hP : ∀ g a, ρ g * C.P a = C.P a * ρ g) (g : Γ) (j : ι) (hj : π g j = j)
    (A : Module.End k M) (hA : ∀ a, A * C.P a = C.P a * A) (h : ρ g * A = A * ρ g) :
    C.act π ρ hP g * slot j A = slot j A * C.act π ρ hP g := by
  rw [act_apply, mul_assoc, dg_slot j A (ρ g) h, ← mul_assoc, C.perm_slot (π g) j A hA, hj,
    mul_assoc]

omit [LinearOrder ι] in
theorem Phi_slot [DecidableEq ι] (F : ι → M →ₗ[k] k) (j : ι) (A : Module.End k M) :
    Phi F ∘ₗ PiTensorProduct.map (update (fun _ => (1 : Module.End k M)) j A) =
      Phi (update F j (F j ∘ₗ A)) := by
  rw [Phi_tmap]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp
  · simp only [update_of_ne hi]
    rfl

/-- Evaluate the augmentation on all factors but one. -/
def prFun (j : ι) (x : ι → M) : M := (∏ i, if i = j then 1 else C.ε (x i)) • x j

theorem prFun_update (j i₀ : ι) (m : ι → M) (v : M) :
    C.prFun j (update m i₀ v) =
      if i₀ = j then (∏ i, if i = j then 1 else C.ε (m i)) • v
      else (C.ε v * ∏ i ∈ univ.erase i₀, if i = j then 1 else C.ε (m i)) • m j := by
  unfold prFun
  split_ifs with h
  · subst h
    rw [update_self]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · rw [update_of_ne hi]
  · rw [update_of_ne (Ne.symm h), ← mul_prod_erase univ _
    (mem_univ i₀), ite_eq_right h, update_self]
    congr 2
    refine prod_congr rfl fun i hi => ?_
    rw [update_of_ne (ne_of_mem_erase hi)]

theorem prFun_add (j i₀ : ι) (m : ι → M) (a b : M) :
    C.prFun j (update m i₀ (a + b)) = C.prFun j (update m i₀ a) + C.prFun j (update m i₀ b) := by
  rw [prFun_update, prFun_update, prFun_update]
  split_ifs
  · rw [smul_add]
  · rw [map_add, add_mul, add_smul]

theorem prFun_smul (j i₀ : ι) (m : ι → M) (c : k) (a : M) :
    C.prFun j (update m i₀ (c • a)) = c • C.prFun j (update m i₀ a) := by
  rw [prFun_update, prFun_update]
  split_ifs
  · rw [smul_comm]
  · rw [map_smul, smul_eq_mul, mul_assoc, mul_smul]

/-- The multilinear map evaluating the augmentation on all factors but one. -/
def prM (j : ι) : (Π _ : ι, M) →ₘₗ[k] M where
  toFun := C.prFun j
  map_update_add' := by
    intro inst m i₀ a b
    convert C.prFun_add j i₀ m a b
  map_update_smul' := by
    intro inst m i₀ c a
    convert C.prFun_smul j i₀ m c a

/-- The projection of the tensor power onto one factor. -/
def pr (j : ι) : TP k ι M →ₗ[k] M := PiTensorProduct.lift (C.prM j)

theorem pr_tprod (j : ι) (x : ι → M) :
    C.pr j (PiTensorProduct.tprod k x) = (∏ i, if i = j then 1 else C.ε (x i)) • x j :=
  PiTensorProduct.lift.tprod _

theorem pr_D (j : ι) : C.d ∘ₗ C.pr j = C.pr j ∘ₗ C.D := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, pr_tprod, map_smul]
  rw [D, LinearMap.sum_apply, map_sum, sum_eq_single j]
  · rw [PiTensorProduct.map_tprod, pr_tprod]
    simp only [famD, update_self]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · rw [update_of_ne hi]
      split_ifs
      · exact (congrArg (fun f : M →ₗ[k] k => f (x i)) C.ε_κ).symm
      · rfl
  · intro l _ hl
    rw [PiTensorProduct.map_tprod, pr_tprod, prod_eq_zero (mem_univ l), zero_smul]
    rw [ite_eq_right hl]
    simp only [famD, update_self]
    exact congrArg (fun f : M →ₗ[k] k => f (x l)) C.ε_d
  · intro h
    exact absurd (mem_univ j) h

/-- A functional on one factor, extended by the augmentation on the other factors. -/
theorem cochain_pr (j : ι) (c : M →ₗ[k] k) :
    c ∘ₗ C.pr j = Phi (update (fun _ => C.ε) j c) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, pr_tprod, map_smul,
    smul_eq_mul, Phi_tprod]
  rw [← mul_prod_erase univ (fun i => (update (fun _ => C.ε) j c i) (x i)) (mem_univ j),
    ← mul_prod_erase univ (fun i => if i = j then (1 : k) else C.ε (x i)) (mem_univ j),
    ite_eq_left rfl, one_mul, update_self, mul_comm]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [ite_eq_right (ne_of_mem_erase hi), update_of_ne (ne_of_mem_erase hi)]

theorem ε_pr (j : ι) : C.ε ∘ₗ C.pr j = C.εT := by
  rw [C.cochain_pr j C.ε, εT]
  congr 1
  exact update_eq_self_iff.mpr rfl

theorem pr_perm (j : ι) (σ : Equiv.Perm ι) (hσ : σ j = j) : C.pr j ∘ₗ C.perm σ = C.pr j := by
  apply C.ext_hom
  intro o x hx
  rw [LinearMap.comp_apply, C.perm_tprod σ hx, map_smul, pr_tprod, pr_tprod]
  have hj : σ.symm j = j := by rw [Equiv.symm_apply_eq, hσ]
  have hprod : (∏ i, if i = j then (1 : k) else C.ε ((x ∘ σ.symm) i)) =
      ∏ i, if i = j then 1 else C.ε (x i) := by
    rw [← Equiv.prod_comp σ]
    refine prod_congr rfl fun i _ => ?_
    have hiff : σ i = j ↔ i = j := by
      constructor
      · intro h
        exact σ.injective (h.trans hσ.symm)
      · intro h
        rw [h, hσ]
    simp only [comp_apply, Equiv.symm_apply_apply, hiff]
  rw [hprod, comp_apply, hj]
  by_cases h : ∀ i, i ≠ j → o i = 0
  · have hsub : ∀ a b, o a ≠ 0 → o b ≠ 0 → a = b := by
      intro a b ha hb
      have haj : a = j := by
        by_contra hne
        exact ha (h a hne)
      have hbj : b = j := by
        by_contra hne
        exact hb (h b hne)
      rw [haj, hbj]
    rw [kinv_eq_zero_of_subsingleton σ o hsub, sg_zero, one_smul]
  · push Not at h
    obtain ⟨i, hij, hi⟩ := h
    have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hz : (∏ i, if i = j then (1 : k) else C.ε (x i)) = 0 := by
      refine prod_eq_zero (mem_univ i) ?_
      rw [ite_eq_right hij, ← hx i, h2 _ hi]
      exact congrArg (fun f : M →ₗ[k] k => f (x i)) C.ε_P
    rw [hz, zero_smul, smul_zero]

theorem pr_dg (j : ι) (A : Module.End k M) (hA : C.ε ∘ₗ A = C.ε) :
    C.pr j ∘ₗ dg A = A ∘ₗ C.pr j := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, dg,
    PiTensorProduct.map_tprod, pr_tprod, map_smul]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact congrArg (fun f : M →ₗ[k] k => f (x i)) hA

theorem pr_act {Γ : Type*} [Group Γ] (π : Γ →* Equiv.Perm ι) (ρ : Γ →* Module.End k M)
    (hP : ∀ g a, ρ g * C.P a = C.P a * ρ g) (hε : ∀ g, C.ε ∘ₗ ρ g = C.ε) (g : Γ) (j : ι)
    (hj : π g j = j) : C.pr j ∘ₗ C.act π ρ hP g = ρ g ∘ₗ C.pr j := by
  rw [act_apply]
  change (C.pr j ∘ₗ C.perm (π g)) ∘ₗ dg (ρ g) = _
  rw [C.pr_perm j (π g) hj, C.pr_dg j (ρ g) (hε g)]

end ParCx

end OMA.EV
