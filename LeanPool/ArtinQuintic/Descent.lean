/-
Copyright (c) 2026 The Artin Quintic Green 98 Lean Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.ArtinQuintic.Mod2FormQ
public import LeanPool.ArtinQuintic.Mod4FormH
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.Tactic.Ring

/-!
# 2-Adic Descent for the 27-Variable Quintic Counterexample `formF`

We assemble the 27-variable homogeneous degree-5 form
$$F(X, Y, Z) = H(X) + 4 H(Y) + 16 Q(Z) \in \mathbb{Z}[x_0, \dots, x_{26}]$$
where $X = (x_0, \dots, x_{10})$, $Y = (x_{11}, \dots, x_{21})$, and $Z = (x_{22}, \dots, x_{26})$,
using:
- `formH : MvPolynomial (Fin 11) ℤ` (homogeneous of degree 5, anisotropic modulo 4), and
- `formQ : MvPolynomial (Fin 5) ℤ` (homogeneous of degree 5, anisotropic modulo 2).

We prove:
1. `formF_isHomogeneous`: `formF` is homogeneous of exact degree `5`.
2. `formF_anisotropic_int`: `formF` has no nontrivial integer zero (`x ≠ 0 → eval x formF ≠ 0`),
   by strong induction on `∑ i : Fin 27, (x i).natAbs`.
3. `formF_anisotropic_padic`: `formF` has no nontrivial 2-adic zero
   (`x ≠ 0 → aeval x formF ≠ 0` for `x : Fin 27 → ℚ_[2]`), by rescaling into `ℤ_[2]` with a unit
   coordinate and running the 3-step descent via `PadicInt.toZModPow`.
-/

@[expose] public section

namespace ArtinQuintic

/-- Embed the 11 variables of the first `H` block into indices `0..10` of `Fin 27`. -/
def embX (i : Fin 11) : Fin 27 := ⟨i.val, by omega⟩

/-- Embed the 11 variables of the second `H` block into indices `11..21` of `Fin 27`. -/
def embY (i : Fin 11) : Fin 27 := ⟨i.val + 11, by omega⟩

/-- Embed the 5 variables of the `Q` block into indices `22..26` of `Fin 27`. -/
def embZ (i : Fin 5) : Fin 27 := ⟨i.val + 22, by omega⟩

/-- Every index `i : Fin 27` lies in the image of `embX`, `embY`, or `embZ`. -/
theorem fin27_cases (i : Fin 27) :
    (∃ j : Fin 11, i = embX j) ∨ (∃ j : Fin 11, i = embY j) ∨ (∃ j : Fin 5, i = embZ j) := by
  by_cases h1 : i.val < 11
  · exact Or.inl ⟨⟨i.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : i.val < 22
    · exact Or.inr (Or.inl ⟨⟨i.val - 11, by omega⟩, Fin.ext (by simp [embY]; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨i.val - 22, by omega⟩, Fin.ext (by simp [embZ]; omega)⟩)

/-- The 27-variable homogeneous degree-5 counterexample
`F(X, Y, Z) = H(X) + 4 * H(Y) + 16 * Q(Z)`. -/
noncomputable def formF : MvPolynomial (Fin 27) ℤ :=
  MvPolynomial.rename embX formH +
    MvPolynomial.C 4 * MvPolynomial.rename embY formH +
    MvPolynomial.C 16 * MvPolynomial.rename embZ formQ

/-- `formF` is homogeneous of exact degree `5`. -/
theorem formF_isHomogeneous : formF.IsHomogeneous 5 := by
  unfold formF
  exact ((formH_isHomogeneous.rename_isHomogeneous).add
    ((formH_isHomogeneous.rename_isHomogeneous).C_mul 4)).add
    ((formQ_isHomogeneous.rename_isHomogeneous).C_mul 16)

/-- Evaluation formula for `formF` over `ℤ`. -/
theorem eval_formF (x : Fin 27 → ℤ) :
    MvPolynomial.eval x formF =
      MvPolynomial.eval (x ∘ embX) formH +
        4 * MvPolynomial.eval (x ∘ embY) formH +
        16 * MvPolynomial.eval (x ∘ embZ) formQ := by
  simp only [formF, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename]

/-- Evaluation formula for `formF` over any commutative ring `S`. -/
theorem aeval_formF {S : Type*} [CommRing S] (x : Fin 27 → S) :
    MvPolynomial.aeval x formF =
      MvPolynomial.aeval (x ∘ embX) formH +
        4 * MvPolynomial.aeval (x ∘ embY) formH +
        16 * MvPolynomial.aeval (x ∘ embZ) formQ := by
  simp only [formF, map_add, map_mul, MvPolynomial.aeval_rename, map_ofNat]

/-- Scaling inputs of a degree-`d` homogeneous integer polynomial by a scalar `c` in any
commutative ring `S` scales `aeval` by `c ^ d`. -/
private lemma aeval_smul_right {σ : Type*} {S : Type*} [CommRing S]
    {F : MvPolynomial σ ℤ} {d : ℕ} (hF : F.IsHomogeneous d) (c : S) (p : σ → S) :
    MvPolynomial.aeval (c • p) F = c ^ d * MvPolynomial.aeval p F := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hF.degree_eq_sum_deg_support hm, mul_left_comm]

/-! ### Integer 2-Adic Descent -/

/-- Any integer zero of `formF` has all 27 coordinates even. -/
theorem formF_eval_zero_imp_even (x : Fin 27 → ℤ) (hx : MvPolynomial.eval x formF = 0) :
    ∀ i : Fin 27, (2 : ℤ) ∣ x i := by
  rw [eval_formF] at hx
  -- Step 1: `4 ∣ H(X)` implies `2 ∣ X`, hence `H(X) = 32 * H(X')`.
  have hX4 : (4 : ℤ) ∣ MvPolynomial.eval (x ∘ embX) formH :=
    ⟨-(MvPolynomial.eval (x ∘ embY) formH + 4 * MvPolynomial.eval (x ∘ embZ) formQ), by omega⟩
  have hX2 : ∀ j : Fin 11, (2 : ℤ) ∣ (x ∘ embX) j := formH_anisotropic_mod4 (x ∘ embX) hX4
  let xX' : Fin 11 → ℤ := fun j => (x ∘ embX) j / 2
  have hxX : x ∘ embX = (2 : ℤ) • xX' := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, xX']
    exact (Int.mul_ediv_cancel' (hX2 j)).symm
  have hevX : MvPolynomial.eval (x ∘ embX) formH = 32 * MvPolynomial.eval xX' formH := by
    rw [hxX, formH_isHomogeneous.eval_smul]
    rfl
  -- Step 2: Divide by 4; `4 ∣ H(Y)` implies `2 ∣ Y`, hence `H(Y) = 32 * H(Y')`.
  have h2 : 8 * MvPolynomial.eval xX' formH + MvPolynomial.eval (x ∘ embY) formH +
      4 * MvPolynomial.eval (x ∘ embZ) formQ = 0 := by omega
  have hY4 : (4 : ℤ) ∣ MvPolynomial.eval (x ∘ embY) formH :=
    ⟨-(2 * MvPolynomial.eval xX' formH + MvPolynomial.eval (x ∘ embZ) formQ), by omega⟩
  have hY2 : ∀ j : Fin 11, (2 : ℤ) ∣ (x ∘ embY) j := formH_anisotropic_mod4 (x ∘ embY) hY4
  let xY' : Fin 11 → ℤ := fun j => (x ∘ embY) j / 2
  have hxY : x ∘ embY = (2 : ℤ) • xY' := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, xY']
    exact (Int.mul_ediv_cancel' (hY2 j)).symm
  have hevY : MvPolynomial.eval (x ∘ embY) formH = 32 * MvPolynomial.eval xY' formH := by
    rw [hxY, formH_isHomogeneous.eval_smul]
    rfl
  -- Step 3: Divide by 4 again; `2 ∣ Q(Z)` implies `2 ∣ Z`.
  have h3 : 2 * MvPolynomial.eval xX' formH + 8 * MvPolynomial.eval xY' formH +
      MvPolynomial.eval (x ∘ embZ) formQ = 0 := by omega
  have hZ2 : (2 : ℤ) ∣ MvPolynomial.eval (x ∘ embZ) formQ :=
    ⟨-(MvPolynomial.eval xX' formH + 4 * MvPolynomial.eval xY' formH), by omega⟩
  have hZ : ∀ j : Fin 5, (2 : ℤ) ∣ (x ∘ embZ) j := formQ_anisotropic_mod2 (x ∘ embZ) hZ2
  intro i
  rcases fin27_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact hX2 j
  · exact hY2 j
  · exact hZ j

/-- **Integer Anisotropy of `formF`**: `formF` has no nontrivial zero in `ℤ^27`. -/
theorem formF_anisotropic_int :
    ∀ x : Fin 27 → ℤ, x ≠ 0 → MvPolynomial.eval x formF ≠ 0 := by
  intro x hx
  suffices h : ∀ N : ℕ, ∀ y : Fin 27 → ℤ,
      (∑ i : Fin 27, (y i).natAbs) = N → y ≠ 0 → MvPolynomial.eval y formF ≠ 0 from
    h _ x rfl hx
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro y hsum hy heval
    have heven : ∀ i : Fin 27, (2 : ℤ) ∣ y i := formF_eval_zero_imp_even y heval
    let y' : Fin 27 → ℤ := fun i => y i / 2
    have hy_eq : y = (2 : ℤ) • y' := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, y']
      exact (Int.mul_ediv_cancel' (heven i)).symm
    have hy'_ne : y' ≠ 0 := by
      intro h0
      apply hy
      rw [hy_eq, h0, smul_zero]
    have heval' : MvPolynomial.eval y' formF = 0 := by
      rw [hy_eq, formF_isHomogeneous.eval_smul] at heval
      change (32 : ℤ) * MvPolynomial.eval y' formF = 0 at heval
      omega
    have hsum_eq : ∑ i : Fin 27, (y i).natAbs = 2 * ∑ i : Fin 27, (y' i).natAbs := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : y i = 2 * y' i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hy_eq i
      rw [h1, Int.natAbs_mul]
      rfl
    have hpos : 0 < ∑ i : Fin 27, (y' i).natAbs := by
      obtain ⟨i, hi⟩ : ∃ i : Fin 27, y' i ≠ 0 := Function.ne_iff.mp hy'_ne
      exact Finset.sum_pos' (fun j _ => Nat.zero_le _)
        ⟨i, Finset.mem_univ i, Int.natAbs_pos.mpr hi⟩
    have hlt : ∑ i : Fin 27, (y' i).natAbs < N := by omega
    exact ih _ hlt y' rfl hy'_ne heval'

/-! ### 2-Adic (`ℚ_[2]`) Anisotropy -/

/-- Reducing `MvPolynomial.aeval u P` modulo `2 ^ n` agrees with evaluating `P` on canonical
integer lifts of `u` in `ZMod (2 ^ n)`. -/
private lemma toZModPow_aeval {σ : Type*} (n : ℕ) (P : MvPolynomial σ ℤ) (u : σ → ℤ_[2]) :
    PadicInt.toZModPow n (MvPolynomial.aeval u P) =
      ((MvPolynomial.eval (fun i => ((PadicInt.toZModPow n (u i)).val : ℤ)) P : ℤ) :
        ZMod (2 ^ n)) := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  rw [MvPolynomial.map_aeval]
  have hhom : (PadicInt.toZModPow n).comp (algebraMap ℤ ℤ_[2]) =
      Int.castRingHom (ZMod (2 ^ n)) :=
    RingHom.ext fun k => by simp
  rw [hhom]
  change MvPolynomial.eval₂Hom (Int.castRingHom (ZMod (2 ^ n)))
      (fun i => PadicInt.toZModPow n (u i)) P =
    Int.castRingHom (ZMod (2 ^ n))
      (MvPolynomial.eval₂ (RingHom.id ℤ)
        (fun i => ((PadicInt.toZModPow n (u i)).val : ℤ)) P)
  rw [MvPolynomial.hom_eval₂]
  change MvPolynomial.eval₂ (Int.castRingHom (ZMod (2 ^ n)))
      (fun i => PadicInt.toZModPow n (u i)) P = _
  congr 1
  funext i
  simp

/-- Lifting mod-4 anisotropy of `formH` from `ℤ` to `ℤ_[2]`. -/
theorem formH_anisotropic_mod4_padicInt (u : Fin 11 → ℤ_[2])
    (h : (4 : ℤ_[2]) ∣ MvPolynomial.aeval u formH) :
    ∀ i : Fin 11, (2 : ℤ_[2]) ∣ u i := by
  let z : Fin 11 → ℤ := fun i => ((PadicInt.toZModPow 2 (u i)).val : ℤ)
  have hker : PadicInt.toZModPow 2 (MvPolynomial.aeval u formH) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    have h4 : ((2 : ℕ) : ℤ_[2]) ^ 2 = 4 := by push_cast; ring
    rwa [h4]
  have hzmod4 : ((MvPolynomial.eval z formH : ℤ) : ZMod 4) = 0 := by
    have h1 := toZModPow_aeval 2 formH u
    rw [hker] at h1
    exact h1.symm
  have hz4 : (4 : ℤ) ∣ MvPolynomial.eval z formH :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hzmod4
  have hz2 : ∀ i : Fin 11, (2 : ℤ) ∣ z i := formH_anisotropic_mod4 z hz4
  intro i
  have h2z : ((z i : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) 2).mpr (hz2 i)
  have hcast : PadicInt.toZModPow 1 (u i) = 0 := by
    have hc := PadicInt.cast_toZModPow 1 2 (by decide) (u i)
    rw [← hc]
    have hzi : PadicInt.toZModPow 2 (u i) = ((z i : ℤ) : ZMod 4) := by
      simp only [z, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hzi, ZMod.cast_intCast (show 2 ^ 1 ∣ 2 ^ 2 by decide)]
    exact h2z
  have hmem : u i ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} := by
    rw [← PadicInt.ker_toZModPow 1, RingHom.mem_ker]
    exact hcast
  simpa [Ideal.mem_span_singleton] using hmem

/-- Lifting mod-2 anisotropy of `formQ` from `ℤ` to `ℤ_[2]`. -/
theorem formQ_anisotropic_mod2_padicInt (u : Fin 5 → ℤ_[2])
    (h : (2 : ℤ_[2]) ∣ MvPolynomial.aeval u formQ) :
    ∀ i : Fin 5, (2 : ℤ_[2]) ∣ u i := by
  let z : Fin 5 → ℤ := fun i => ((PadicInt.toZModPow 1 (u i)).val : ℤ)
  have hker : PadicInt.toZModPow 1 (MvPolynomial.aeval u formQ) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simpa using h
  have hzmod2 : ((MvPolynomial.eval z formQ : ℤ) : ZMod 2) = 0 := by
    have h1 := toZModPow_aeval 1 formQ u
    rw [hker] at h1
    exact h1.symm
  have hz2 : (2 : ℤ) ∣ MvPolynomial.eval z formQ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzmod2
  have hz : ∀ i : Fin 5, (2 : ℤ) ∣ z i := formQ_anisotropic_mod2 z hz2
  intro i
  have h2z : ((z i : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) 2).mpr (hz i)
  have hcast : PadicInt.toZModPow 1 (u i) = 0 := by
    have hzi : PadicInt.toZModPow 1 (u i) = ((z i : ℤ) : ZMod 2) := by
      simp only [z, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hzi]
    exact h2z
  have hmem : u i ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} := by
    rw [← PadicInt.ker_toZModPow 1, RingHom.mem_ker]
    exact hcast
  simpa [Ideal.mem_span_singleton] using hmem

/-- Any 2-adic integer zero of `formF` has all 27 coordinates divisible by `2` in `ℤ_[2]`. -/
theorem formF_aeval_zero_imp_even_padicInt (y : Fin 27 → ℤ_[2])
    (hy : MvPolynomial.aeval y formF = 0) :
    ∀ i : Fin 27, (2 : ℤ_[2]) ∣ y i := by
  rw [aeval_formF] at hy
  have h4ne : (4 : ℤ_[2]) ≠ 0 := by
    intro h4
    simp at h4
  -- Step 1: `4 ∣ H(X)` in `ℤ_[2]` implies `2 ∣ X`, hence `H(X) = 32 * H(X')`.
  have hX4 : (4 : ℤ_[2]) ∣ MvPolynomial.aeval (y ∘ embX) formH := by
    refine ⟨-(MvPolynomial.aeval (y ∘ embY) formH + 4 * MvPolynomial.aeval (y ∘ embZ) formQ), ?_⟩
    exact eq_of_sub_eq_zero (by rw [← hy]; ring)
  have hX2 : ∀ j : Fin 11, (2 : ℤ_[2]) ∣ (y ∘ embX) j :=
    formH_anisotropic_mod4_padicInt (y ∘ embX) hX4
  let yX' : Fin 11 → ℤ_[2] := fun j => Classical.choose (hX2 j)
  have hyX : y ∘ embX = (2 : ℤ_[2]) • yX' := by
    funext j
    exact Classical.choose_spec (hX2 j)
  have hevX : MvPolynomial.aeval (y ∘ embX) formH = 32 * MvPolynomial.aeval yX' formH := by
    rw [hyX, aeval_smul_right formH_isHomogeneous]
    ring
  -- Step 2: Cancel `4 ≠ 0`; `4 ∣ H(Y)` in `ℤ_[2]` implies `2 ∣ Y`, hence `H(Y) = 32 * H(Y')`.
  have h2mul : (4 : ℤ_[2]) * (8 * MvPolynomial.aeval yX' formH +
      MvPolynomial.aeval (y ∘ embY) formH + 4 * MvPolynomial.aeval (y ∘ embZ) formQ) = 0 := by
    rw [← hy, hevX]; ring
  have h2 : 8 * MvPolynomial.aeval yX' formH + MvPolynomial.aeval (y ∘ embY) formH +
      4 * MvPolynomial.aeval (y ∘ embZ) formQ = 0 :=
    (mul_eq_zero.mp h2mul).resolve_left h4ne
  have hY4 : (4 : ℤ_[2]) ∣ MvPolynomial.aeval (y ∘ embY) formH := by
    refine ⟨-(2 * MvPolynomial.aeval yX' formH + MvPolynomial.aeval (y ∘ embZ) formQ), ?_⟩
    exact eq_of_sub_eq_zero (by rw [← h2]; ring)
  have hY2 : ∀ j : Fin 11, (2 : ℤ_[2]) ∣ (y ∘ embY) j :=
    formH_anisotropic_mod4_padicInt (y ∘ embY) hY4
  let yY' : Fin 11 → ℤ_[2] := fun j => Classical.choose (hY2 j)
  have hyY : y ∘ embY = (2 : ℤ_[2]) • yY' := by
    funext j
    exact Classical.choose_spec (hY2 j)
  have hevY : MvPolynomial.aeval (y ∘ embY) formH = 32 * MvPolynomial.aeval yY' formH := by
    rw [hyY, aeval_smul_right formH_isHomogeneous]
    ring
  -- Step 3: Cancel `4 ≠ 0` again; `2 ∣ Q(Z)` in `ℤ_[2]` implies `2 ∣ Z`.
  have h3mul : (4 : ℤ_[2]) * (2 * MvPolynomial.aeval yX' formH +
      8 * MvPolynomial.aeval yY' formH + MvPolynomial.aeval (y ∘ embZ) formQ) = 0 := by
    rw [← h2, hevY]; ring
  have h3 : 2 * MvPolynomial.aeval yX' formH + 8 * MvPolynomial.aeval yY' formH +
      MvPolynomial.aeval (y ∘ embZ) formQ = 0 :=
    (mul_eq_zero.mp h3mul).resolve_left h4ne
  have hZ2 : (2 : ℤ_[2]) ∣ MvPolynomial.aeval (y ∘ embZ) formQ := by
    refine ⟨-(MvPolynomial.aeval yX' formH + 4 * MvPolynomial.aeval yY' formH), ?_⟩
    exact eq_of_sub_eq_zero (by rw [← h3]; ring)
  have hZ : ∀ j : Fin 5, (2 : ℤ_[2]) ∣ (y ∘ embZ) j :=
    formQ_anisotropic_mod2_padicInt (y ∘ embZ) hZ2
  intro i
  rcases fin27_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact hX2 j
  · exact hY2 j
  · exact hZ j

/-- **Full 2-Adic (`ℚ_[2]`) Anisotropy of `formF`**: `formF` has no nontrivial zero in `ℚ_[2]^27`,
disproving Artin's conjecture for odd degree `d = 5` over `ℚ_[2]` (`27 > 5 ^ 2`). -/
theorem formF_anisotropic_padic :
    ∀ x : Fin 27 → ℚ_[2], x ≠ 0 → MvPolynomial.aeval x formF ≠ 0 := by
  intro x hx heval
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 27 => ‖x i‖)
    ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  have hi₀_ne : x i₀ ≠ 0 := by
    intro h0
    apply hx
    funext j
    have hj : ‖x j‖ ≤ 0 := by
      have := hi₀_max j (Finset.mem_univ j)
      simpa [h0] using this
    exact norm_eq_zero.mp (le_antisymm hj (norm_nonneg _))
  have hi₀_norm_pos : 0 < ‖x i₀‖ := norm_pos_iff.mpr hi₀_ne
  have hle : ∀ i : Fin 27, ‖(x i₀)⁻¹ * x i‖ ≤ 1 := by
    intro i
    rw [norm_mul, norm_inv]
    exact (inv_mul_le_one₀ hi₀_norm_pos).mpr (hi₀_max i (Finset.mem_univ i))
  let y : Fin 27 → ℤ_[2] := fun i => Padic.lift ((x i₀)⁻¹ * x i) (hle i)
  have hyeval_coe : ((MvPolynomial.aeval y formF : ℤ_[2]) : ℚ_[2]) = 0 := by
    have hmap : algebraMap ℤ_[2] ℚ_[2] (MvPolynomial.aeval y formF) =
        MvPolynomial.aeval (fun i => (y i : ℚ_[2])) formF := by
      rw [MvPolynomial.map_aeval]
      have hcomp : (algebraMap ℤ_[2] ℚ_[2]).comp (algebraMap ℤ ℤ_[2]) = algebraMap ℤ ℚ_[2] :=
        RingHom.ext fun k => by simp
      rw [hcomp]
      rfl
    rw [← PadicInt.algebraMap_apply, hmap]
    have hy_smul : (fun i => (y i : ℚ_[2])) = (x i₀)⁻¹ • x := by
      funext i
      rfl
    rw [hy_smul, aeval_smul_right formF_isHomogeneous, heval, mul_zero]
  have hyeval : MvPolynomial.aeval y formF = 0 :=
    PadicInt.coe_inj.mp hyeval_coe
  have hdvd : (2 : ℤ_[2]) ∣ y i₀ := formF_aeval_zero_imp_even_padicInt y hyeval i₀
  have hyi₀ : y i₀ = 1 := by
    apply PadicInt.coe_inj.mp
    change (x i₀)⁻¹ * x i₀ = 1
    exact inv_mul_cancel₀ hi₀_ne
  rw [hyi₀] at hdvd
  exact PadicInt.p_nonunit (isUnit_of_dvd_one hdvd)

end ArtinQuintic
