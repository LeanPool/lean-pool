/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import LeanPool.OneRelatorDerivedSeries.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Embedding the base group in an HNN extension -/

@[expose] public section

namespace LNB2501C273.HnnEmbed

universe u

section RightCosets

variable {H : Type*} [Group H]

/-- Right-coset equivalence relation for a subgroup `K ≤ H`: `x ≈ y ↔ x * y⁻¹ ∈ K`. -/
def rightCosetSetoid (K : Subgroup H) : Setoid H where
  r x y := x * y⁻¹ ∈ K
  iseqv :=
    { refl := fun x => by simp
      symm := fun {x y} h => by
        have h' := K.inv_mem h
        simpa [mul_inv_rev] using h'
      trans := fun {x y z} hxy hyz => by
        have h := K.mul_mem hxy hyz
        simpa [mul_assoc] using h }

/-- Canonical right-coset representative `rep K h` satisfying `h * (rep K h)⁻¹ ∈ K`
and `rep K k = 1` for `k ∈ K`. -/
noncomputable def rep (K : Subgroup H) (h : H) : H :=
  letI := Classical.decEq (Quotient (rightCosetSetoid K))
  if Quotient.mk (rightCosetSetoid K) h = Quotient.mk (rightCosetSetoid K) (1 : H) then 1
  else Quotient.out (Quotient.mk (rightCosetSetoid K) h)

lemma rep_spec (K : Subgroup H) (h : H) : h * (rep K h)⁻¹ ∈ K := by
  unfold rep
  split_ifs with hq
  · have hrel : h * (1 : H)⁻¹ ∈ K := Quotient.exact hq
    simpa using hrel
  · have hrel : Quotient.out (Quotient.mk (rightCosetSetoid K) h) * h⁻¹ ∈ K :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (rightCosetSetoid K) h))
    have hinv := K.inv_mem hrel
    simpa [mul_inv_rev] using hinv

lemma rep_eq_of_mem (K : Subgroup H) {x y : H} (h : x * y⁻¹ ∈ K) :
    rep K x = rep K y := by
  have hq : Quotient.mk (rightCosetSetoid K) x = Quotient.mk (rightCosetSetoid K) y :=
    Quotient.sound h
  unfold rep
  rw [hq]

lemma rep_mul_left (K : Subgroup H) {k : H} (hk : k ∈ K) (h : H) :
    rep K (k * h) = rep K h :=
  rep_eq_of_mem K (by simpa [mul_assoc] using hk)

lemma rep_eq_one_iff (K : Subgroup H) (h : H) : rep K h = 1 ↔ h ∈ K := by
  constructor
  · intro hr
    have := rep_spec K h
    rwa [hr, inv_one, mul_one] at this
  · intro hk
    have hrel : (rightCosetSetoid K).r h (1 : H) := by
      change h * (1 : H)⁻¹ ∈ K
      simpa using hk
    have hq : Quotient.mk (rightCosetSetoid K) h = Quotient.mk (rightCosetSetoid K) (1 : H) :=
      Quotient.sound hrel
    unfold rep
    simp [hq]

lemma rep_of_mem (K : Subgroup H) {k : H} (hk : k ∈ K) : rep K k = 1 :=
  (rep_eq_one_iff K k).2 hk

lemma rep_idem (K : Subgroup H) (h : H) : rep K (rep K h) = rep K h :=
  (rep_eq_of_mem K (rep_spec K h)).symm

/-- The `K`-factor of `h` with respect to `rep K`: `h = (res K h : H) * rep K h`. -/
noncomputable def res (K : Subgroup H) (h : H) : K :=
  ⟨h * (rep K h)⁻¹, rep_spec K h⟩

lemma res_mul_rep (K : Subgroup H) (h : H) : (res K h : H) * rep K h = h := by
  simp [res]

lemma res_mul_left (K : Subgroup H) (k : K) (h : H) :
    res K ((k : H) * h) = k * res K h := by
  ext
  simp [res, rep_mul_left K k.2 h, mul_assoc]

lemma res_of_rep_eq_self (K : Subgroup H) {g : H} (hg : rep K g = g) :
    res K g = 1 := by
  ext
  simp [res, hg]

lemma res_of_mem (K : Subgroup H) (k : K) : res K (k : H) = k := by
  ext
  simp [res, rep_of_mem K k.2]

end RightCosets

section VanDerWaerden

variable {H : Type u} [Group H] (A B : Subgroup H) (φ : A ≃* B)

/-- Normal-form condition on the tail of an HNN reduced sequence. -/
def IsReduced : List (Bool × H) → Prop
  | [] => True
  | (true, r) :: rest =>
      rep A r = r ∧ (∀ g rest', rest = (false, g) :: rest' → r ≠ 1) ∧ IsReduced rest
  | (false, r) :: rest =>
      rep B r = r ∧ (∀ g rest', rest = (true, g) :: rest' → r ≠ 1) ∧ IsReduced rest

/-- The set `Ω` of normal-form HNN sequences `(h, tail)`. -/
abbrev Omega : Type u :=
  { p : H × List (Bool × H) // IsReduced A B p.2 }

/-- Left-multiplication action of `H` on `Ω`. -/
def rho : H →* Equiv.Perm (Omega A B) where
  toFun k :=
    { toFun := fun ⟨(h, tail), ht⟩ => ⟨(k * h, tail), ht⟩
      invFun := fun ⟨(h, tail), ht⟩ => ⟨(k⁻¹ * h, tail), ht⟩
      left_inv := fun ⟨(h, tail), ht⟩ => by ext <;> simp
      right_inv := fun ⟨(h, tail), ht⟩ => by ext <;> simp }
  map_one' := by
    ext ⟨⟨h, tail⟩, ht⟩ <;> simp
  map_mul' k₁ k₂ := by
    ext ⟨⟨h, tail⟩, ht⟩ <;> simp [mul_assoc]

lemma rho_injective : Function.Injective (rho A B) := by
  intro k₁ k₂ hk
  have h1 := congr_arg (fun e : Equiv.Perm (Omega A B) => (e ⟨(1, []), trivial⟩).1.1) hk
  simpa [rho] using h1

/-- Action of the stable letter `t` on `Ω`. -/
noncomputable def tauFun (ω : Omega A B) : Omega A B :=
  letI := Classical.decEq H
  match ω with
  | ⟨(h, tail), ht⟩ =>
    let a := res A h
    let r := rep A h
    match tail, ht with
    | (false, g) :: rest, ht =>
      if hr : r = 1 then ⟨((φ a : H) * g, rest), ht.2.2⟩
      else ⟨((φ a : H), (true, r) :: (false, g) :: rest),
        ⟨rep_idem A h, fun _ _ _ => hr, ht⟩⟩
    | [], _ =>
      ⟨((φ a : H), [(true, r)]), ⟨rep_idem A h, fun _ _ hc => by simp at hc, trivial⟩⟩
    | (true, g) :: rest, ht =>
      ⟨((φ a : H), (true, r) :: (true, g) :: rest),
        ⟨rep_idem A h, fun _ _ hc => by simp at hc, ht⟩⟩

/-- Action of `t⁻¹` on `Ω`. -/
noncomputable def tauInvFun (ω : Omega A B) : Omega A B :=
  letI := Classical.decEq H
  match ω with
  | ⟨(h, tail), ht⟩ =>
    let b := res B h
    let r := rep B h
    match tail, ht with
    | (true, g) :: rest, ht =>
      if hr : r = 1 then ⟨((φ.symm b : H) * g, rest), ht.2.2⟩
      else ⟨((φ.symm b : H), (false, r) :: (true, g) :: rest),
        ⟨rep_idem B h, fun _ _ _ => hr, ht⟩⟩
    | [], _ =>
      ⟨((φ.symm b : H), [(false, r)]), ⟨rep_idem B h, fun _ _ hc => by simp at hc, trivial⟩⟩
    | (false, g) :: rest, ht =>
      ⟨((φ.symm b : H), (false, r) :: (false, g) :: rest),
        ⟨rep_idem B h, fun _ _ hc => by simp at hc, ht⟩⟩

lemma tauInvFun_tauFun (ω : Omega A B) : tauInvFun A B φ (tauFun A B φ ω) = ω := by
  classical
  rcases ω with ⟨⟨h, tail⟩, ht⟩
  cases tail with
  | nil =>
    simp only [tauFun, tauInvFun, rep_of_mem B (φ (res A h)).2, res_of_mem B (φ (res A h)),
      ↓reduceDIte, MulEquiv.symm_apply_apply, res_mul_rep]
  | cons hd rest =>
    rcases hd with ⟨b, g⟩
    cases b with
    | true =>
      simp only [tauFun, tauInvFun, rep_of_mem B (φ (res A h)).2, res_of_mem B (φ (res A h)),
        ↓reduceDIte, MulEquiv.symm_apply_apply, res_mul_rep]
    | false =>
      simp only [tauFun]
      split_ifs with hr
      · have hrep_g : rep B g = g := ht.1
        have hres_g : res B g = 1 := res_of_rep_eq_self B hrep_g
        have hrep_prod : rep B ((φ (res A h) : H) * g) = g := by
          rw [rep_mul_left B (φ (res A h)).2 g, hrep_g]
        have hres_prod : res B ((φ (res A h) : H) * g) = φ (res A h) := by
          rw [res_mul_left B (φ (res A h)) g, hres_g, mul_one]
        have hha : (res A h : H) = h := by
          have := res_mul_rep A h
          rwa [hr, mul_one] at this
        cases rest with
        | nil =>
          simp only [tauInvFun, hrep_prod, hres_prod, MulEquiv.symm_apply_apply, hha]
        | cons hd2 rest2 =>
          rcases hd2 with ⟨b2, g2⟩
          cases b2 with
          | false =>
            simp only [tauInvFun, hrep_prod, hres_prod, MulEquiv.symm_apply_apply, hha]
          | true =>
            have hg_ne : g ≠ 1 := ht.2.1 g2 rest2 rfl
            simp only [tauInvFun, hrep_prod, hres_prod, hg_ne, ↓reduceDIte,
              MulEquiv.symm_apply_apply, hha]
      · simp only [tauInvFun, rep_of_mem B (φ (res A h)).2, res_of_mem B (φ (res A h)),
          ↓reduceDIte, MulEquiv.symm_apply_apply, res_mul_rep]

lemma tauFun_tauInvFun (ω : Omega A B) : tauFun A B φ (tauInvFun A B φ ω) = ω := by
  classical
  rcases ω with ⟨⟨h, tail⟩, ht⟩
  cases tail with
  | nil =>
    simp only [tauInvFun, tauFun, rep_of_mem A (φ.symm (res B h)).2,
      res_of_mem A (φ.symm (res B h)), ↓reduceDIte, MulEquiv.apply_symm_apply, res_mul_rep]
  | cons hd rest =>
    rcases hd with ⟨b, g⟩
    cases b with
    | false =>
      simp only [tauInvFun, tauFun, rep_of_mem A (φ.symm (res B h)).2,
        res_of_mem A (φ.symm (res B h)), ↓reduceDIte, MulEquiv.apply_symm_apply, res_mul_rep]
    | true =>
      simp only [tauInvFun]
      split_ifs with hr
      · have hrep_g : rep A g = g := ht.1
        have hres_g : res A g = 1 := res_of_rep_eq_self A hrep_g
        have hrep_prod : rep A ((φ.symm (res B h) : H) * g) = g := by
          rw [rep_mul_left A (φ.symm (res B h)).2 g, hrep_g]
        have hres_prod : res A ((φ.symm (res B h) : H) * g) = φ.symm (res B h) := by
          rw [res_mul_left A (φ.symm (res B h)) g, hres_g, mul_one]
        have hhb : (res B h : H) = h := by
          have := res_mul_rep B h
          rwa [hr, mul_one] at this
        cases rest with
        | nil =>
          simp only [tauFun, hrep_prod, hres_prod, MulEquiv.apply_symm_apply, hhb]
        | cons hd2 rest2 =>
          rcases hd2 with ⟨b2, g2⟩
          cases b2 with
          | true =>
            simp only [tauFun, hrep_prod, hres_prod, MulEquiv.apply_symm_apply, hhb]
          | false =>
            have hg_ne : g ≠ 1 := ht.2.1 g2 rest2 rfl
            simp only [tauFun, hrep_prod, hres_prod, hg_ne, ↓reduceDIte,
              MulEquiv.apply_symm_apply, hhb]
      · simp only [tauFun, rep_of_mem A (φ.symm (res B h)).2,
          res_of_mem A (φ.symm (res B h)), ↓reduceDIte, MulEquiv.apply_symm_apply, res_mul_rep]

/-- The permutation `τ : Equiv.Perm (Omega A B)` representing the HNN stable letter. -/
noncomputable def tau : Equiv.Perm (Omega A B) where
  toFun := tauFun A B φ
  invFun := tauInvFun A B φ
  left_inv := tauInvFun_tauFun A B φ
  right_inv := tauFun_tauInvFun A B φ

lemma tau_mul_rho (a : A) :
    tau A B φ * rho A B (a : H) * (tau A B φ)⁻¹ = rho A B (φ a : H) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Equiv.ext
  rintro ⟨⟨h, tail⟩, ht⟩
  apply Subtype.ext
  change (tauFun A B φ ⟨((a : H) * h, tail), ht⟩).1 =
    (rho A B (φ a : H) (tauFun A B φ ⟨(h, tail), ht⟩)).1
  have hrep : rep A ((a : H) * h) = rep A h := rep_mul_left A a.2 h
  have hres : res A ((a : H) * h) = a * res A h := res_mul_left A a h
  cases tail with
  | nil =>
    simp [tauFun, rho, hrep, hres, map_mul]
  | cons hd rest =>
    rcases hd with ⟨b, g⟩
    cases b with
    | true =>
      simp [tauFun, rho, hrep, hres, map_mul]
    | false =>
      by_cases hr : rep A h = 1
      · simp [tauFun, rho, hrep, hres, hr, map_mul, mul_assoc]
      · simp [tauFun, rho, hrep, hres, hr, map_mul]

end VanDerWaerden

/-- **HNN Embedding Lemma (van der Waerden's trick):** Given a group `H` and an isomorphism
`φ : A ≃* B` between subgroups `A, B ≤ H`, there exist a type `Ω`, an injective homomorphism
`ρ : H →* Equiv.Perm Ω`, and a permutation `τ : Equiv.Perm Ω` conjugating `ρ(a)` to `ρ(φ(a))`. -/
theorem exists_hnn_embedding {H : Type u} [Group H] (A B : Subgroup H) (φ : A ≃* B) :
    ∃ (Ω : Type u) (ρ : H →* Equiv.Perm Ω) (τ : Equiv.Perm Ω),
      Function.Injective ρ ∧ ∀ a : A, τ * ρ a * τ⁻¹ = ρ (φ a) :=
  ⟨Omega A B, rho A B, tau A B φ, rho_injective A B, tau_mul_rho A B φ⟩

end LNB2501C273.HnnEmbed
