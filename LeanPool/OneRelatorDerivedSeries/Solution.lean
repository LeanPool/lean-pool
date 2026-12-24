/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import LeanPool.OneRelatorDerivedSeries.Defs
public import LeanPool.OneRelatorDerivedSeries.SanovResidual
public import LeanPool.OneRelatorDerivedSeries.Freiheitssatz
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A counterexample to the one-relator derived-series conjecture -/

@[expose] public section

namespace LNB2501C273

open scoped commutatorElement
open LNB2501C273.SanovResidual
open LNB2501C273.Freiheitssatz

/-! ### Counterexample relator `w = a t a⁴ t⁻¹ a t a⁻⁴ t⁻¹` in `F(a, t)` -/

/-- The generator `a` in the counterexample's presentation. -/
def aGen : FreeGroup (Fin 2) := FreeGroup.of 0
/-- The generator `t` in the counterexample's presentation. -/
def tGen : FreeGroup (Fin 2) := FreeGroup.of 1

/-- The length-14 relator `w = a t a⁴ t⁻¹ a t a⁻⁴ t⁻¹` used in the counterexample. -/
def wRel : FreeGroup (Fin 2) :=
  aGen * tGen * aGen ^ (4 : ℤ) * tGen⁻¹ * aGen * tGen * aGen ^ (-4 : ℤ) * tGen⁻¹

/-- Conjugate `X_g = g a² g⁻¹ ∈ N = ⟨⟨a²⟩⟩_F`. -/
def Xconj (g : FreeGroup (Fin 2)) : FreeGroup (Fin 2) :=
  g * aGen ^ (2 : ℕ) * g⁻¹

lemma Xconj_zpow (g : FreeGroup (Fin 2)) (k : ℤ) :
    Xconj g ^ k = g * aGen ^ (2 * k) * g⁻¹ := by
  simp only [Xconj, conj_zpow]
  rw [← zpow_natCast, ← zpow_mul]
  rfl

lemma wRel_eq_Xconj :
    wRel = Xconj (aGen * tGen) ^ (2 : ℤ) * Xconj 1 * Xconj tGen ^ (-2 : ℤ) := by
  simp only [Xconj_zpow]
  simp only [wRel, Xconj]
  group

lemma aSqRelator_eq : aSqRelator = aGen ^ (2 : ℕ) := rfl

lemma Xconj_mem_N (g : FreeGroup (Fin 2)) :
    Xconj g ∈ Subgroup.normalClosure ({aGen ^ (2 : ℕ)} : Set (FreeGroup (Fin 2))) :=
  Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) g

lemma wRel_mem_N :
    wRel ∈ Subgroup.normalClosure ({aGen ^ (2 : ℕ)} : Set (FreeGroup (Fin 2))) := by
  rw [wRel_eq_Xconj]
  exact mul_mem (mul_mem (zpow_mem (Xconj_mem_N _) _) (Xconj_mem_N _))
    (zpow_mem (Xconj_mem_N _) _)

/-! ### Section 1.1: Exact 3-commutator identity and `H = ⟨⟨a²⟩⟩_G ≤ G^(ω)` -/

lemma three_comm_identity :
    ((aGen * tGen) * wRel⁻¹ * (aGen * tGen)⁻¹) *
    ((aGen * tGen * aGen) * wRel⁻¹ * (aGen * tGen * aGen)⁻¹) *
    wRel *
    (tGen * wRel * tGen⁻¹) *
    ((tGen * aGen) * wRel * (tGen * aGen)⁻¹) =
    ⁅Xconj (aGen * tGen ^ (2 : ℕ)) ^ (2 : ℤ), (Xconj (aGen * tGen))⁻¹⁆ *
    aGen ^ (2 : ℕ) *
    ⁅Xconj tGen ^ (-2 : ℤ), Xconj (tGen * aGen * tGen) ^ (2 : ℤ)⁆ *
    ⁅Xconj (tGen * aGen * tGen) ^ (2 : ℤ) * (Xconj tGen)⁻¹ * Xconj (tGen * aGen * tGen) ^ (-2 : ℤ),
     Xconj (tGen * aGen * tGen) ^ (2 : ℤ) * Xconj (tGen ^ (2 : ℕ)) ^ (-2 : ℤ) *
       Xconj (tGen * aGen * tGen) ^ (-2 : ℤ)⁆ := by
  have h1 : wRel = Xconj (aGen * tGen) ^ (2 : ℤ) * Xconj 1 * Xconj tGen ^ (-2 : ℤ) :=
    wRel_eq_Xconj
  have h2 : tGen * wRel * tGen⁻¹ =
      Xconj (tGen * aGen * tGen) ^ (2 : ℤ) * Xconj tGen * Xconj (tGen ^ (2 : ℕ)) ^ (-2 : ℤ) := by
    simp only [Xconj_zpow]
    simp only [wRel, Xconj, sq]
    group
  have h3 : (tGen * aGen) * wRel * (tGen * aGen)⁻¹ =
      Xconj tGen * Xconj (tGen ^ (2 : ℕ)) ^ (2 : ℤ) * Xconj (tGen * aGen * tGen) ^ (-2 : ℤ) := by
    simp only [Xconj_zpow]
    simp only [wRel, Xconj, sq]
    group
  have h4 : (aGen * tGen) * wRel⁻¹ * (aGen * tGen)⁻¹ =
      Xconj (aGen * tGen ^ (2 : ℕ)) ^ (2 : ℤ) * (Xconj (aGen * tGen))⁻¹ *
        Xconj (aGen * tGen * aGen * tGen) ^ (-2 : ℤ) := by
    simp only [Xconj_zpow]
    simp only [wRel, Xconj, sq]
    group
  have h5 : (aGen * tGen * aGen) * wRel⁻¹ * (aGen * tGen * aGen)⁻¹ =
      Xconj (aGen * tGen * aGen * tGen) ^ (2 : ℤ) *
        Xconj (aGen * tGen ^ (2 : ℕ)) ^ (-2 : ℤ) * (Xconj (aGen * tGen))⁻¹ := by
    simp only [Xconj_zpow]
    simp only [wRel, Xconj, sq]
    group
  have hX1 : Xconj 1 = aGen ^ (2 : ℕ) := by simp [Xconj]
  rw [h4, h5, h2, h3, h1, hX1]
  simp only [commutatorElement_def]
  group

lemma H_le_derivedOmega :
    Subgroup.normalClosure {PresentedGroup.mk ({wRel} : Set (FreeGroup (Fin 2))) (aGen ^ (2 : ℕ))} ≤
      derivedOmega (OneRelatorGroup wRel) := by
  let q := PresentedGroup.mk ({wRel} : Set (FreeGroup (Fin 2)))
  let H : Subgroup (OneRelatorGroup wRel) := Subgroup.normalClosure {q (aGen ^ (2 : ℕ))}
  have hqX : ∀ g : FreeGroup (Fin 2), q (Xconj g) ∈ H := by
    intro g
    simp only [Xconj, map_mul, map_inv]
    exact Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton _)) (q g)
  have hqw : q wRel = 1 := PresentedGroup.one_of_mem (Set.mem_singleton wRel)
  have hq_lhs : q (((aGen * tGen) * wRel⁻¹ * (aGen * tGen)⁻¹) *
      ((aGen * tGen * aGen) * wRel⁻¹ * (aGen * tGen * aGen)⁻¹) *
      wRel *
      (tGen * wRel * tGen⁻¹) *
      ((tGen * aGen) * wRel * (tGen * aGen)⁻¹)) = 1 := by
    simp [map_mul, map_inv, hqw]
  have hid := congrArg q three_comm_identity
  rw [hq_lhs] at hid
  simp only [map_mul, map_commutatorElement, map_zpow, map_inv] at hid
  set c₁ := ⁅q (Xconj (aGen * tGen ^ (2 : ℕ))) ^ (2 : ℤ), (q (Xconj (aGen * tGen)))⁻¹⁆
  set c₂ := ⁅q (Xconj tGen) ^ (-2 : ℤ), q (Xconj (tGen * aGen * tGen)) ^ (2 : ℤ)⁆
  set c₃ := ⁅q (Xconj (tGen * aGen * tGen)) ^ (2 : ℤ) * (q (Xconj tGen))⁻¹ *
      q (Xconj (tGen * aGen * tGen)) ^ (-2 : ℤ),
    q (Xconj (tGen * aGen * tGen)) ^ (2 : ℤ) * q (Xconj (tGen ^ (2 : ℕ))) ^ (-2 : ℤ) *
      q (Xconj (tGen * aGen * tGen)) ^ (-2 : ℤ)⁆
  have hc₁ : c₁ ∈ ⁅H, H⁆ :=
    Subgroup.commutator_mem_commutator (zpow_mem (hqX _) _) (inv_mem (hqX _))
  have hc₂ : c₂ ∈ ⁅H, H⁆ :=
    Subgroup.commutator_mem_commutator (zpow_mem (hqX _) _) (zpow_mem (hqX _) _)
  have hc₃ : c₃ ∈ ⁅H, H⁆ :=
    Subgroup.commutator_mem_commutator
      (mul_mem (mul_mem (zpow_mem (hqX _) _) (inv_mem (hqX _))) (zpow_mem (hqX _) _))
      (mul_mem (mul_mem (zpow_mem (hqX _) _) (zpow_mem (hqX _) _)) (zpow_mem (hqX _) _))
  have ha2_mem : q (aGen ^ (2 : ℕ)) ∈ ⁅H, H⁆ := by
    have heq : q (aGen ^ (2 : ℕ)) = c₁⁻¹ * c₃⁻¹ * c₂⁻¹ := by
      have h1 : c₁ * q (aGen ^ (2 : ℕ)) * c₂ * c₃ = 1 := hid.symm
      calc q (aGen ^ (2 : ℕ))
          = c₁⁻¹ * (c₁ * q (aGen ^ (2 : ℕ)) * c₂ * c₃) * c₃⁻¹ * c₂⁻¹ := by group
        _ = c₁⁻¹ * 1 * c₃⁻¹ * c₂⁻¹ := by rw [h1]
        _ = c₁⁻¹ * c₃⁻¹ * c₂⁻¹ := by group
    rw [heq]
    exact mul_mem (mul_mem (inv_mem hc₁) (inv_mem hc₃)) (inv_mem hc₂)
  have hperf : H ≤ ⁅H, H⁆ :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ha2_mem)
  have hle : ∀ n : ℕ, H ≤ Subgroup.derivedSeries (OneRelatorGroup wRel) n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ]
      exact hperf.trans (Subgroup.commutator_mono ih ih)
  exact le_iInf hle

/-! ### Section 1.2: `G^(ω) = H = ⟨⟨a²⟩⟩_G` via residual solvability of `C₂ * ℤ` -/

lemma derivedOmega_wRel_eq_H :
    derivedOmega (OneRelatorGroup wRel) =
      Subgroup.normalClosure
        {PresentedGroup.mk ({wRel} : Set (FreeGroup (Fin 2))) (aGen ^ (2 : ℕ))} := by
  refine le_antisymm ?_ H_le_derivedOmega
  -- Canonical projection π : G →* Q = ⟨a, t | a² = 1⟩
  let π : OneRelatorGroup wRel →* OneRelatorGroup aSqRelator :=
    PresentedGroup.toGroup (f := fun i : Fin 2 => PresentedGroup.of i) (fun r hr => by
      rw [Set.mem_singleton_iff] at hr; subst hr
      have hlift :
          FreeGroup.lift (fun i : Fin 2 => (PresentedGroup.of i : OneRelatorGroup aSqRelator)) =
            PresentedGroup.mk {aSqRelator} := by
        apply FreeGroup.ext_hom; intro i; rfl
      rw [hlift, PresentedGroup.mk_eq_one_iff]
      exact wRel_mem_N)
  have hπ_mk : ∀ u : FreeGroup (Fin 2),
      π (PresentedGroup.mk {wRel} u) = PresentedGroup.mk {aSqRelator} u := by
    have hcomp : π.comp (PresentedGroup.mk {wRel}) = PresentedGroup.mk {aSqRelator} := by
      apply FreeGroup.ext_hom; intro i
      change π (PresentedGroup.of i) = PresentedGroup.of i
      simp [π]
    exact fun u => DFunLike.congr_fun hcomp u
  intro x hx
  have hπx : π x ∈ derivedOmega (OneRelatorGroup aSqRelator) := by
    rw [derivedOmega, Subgroup.mem_iInf]
    intro n
    exact derivedSeries_map_le π n ⟨x, Subgroup.mem_iInf.1 hx n, rfl⟩
  rw [derivedOmega_c2_free_z, Subgroup.mem_bot] at hπx
  obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective {wRel} x
  rw [hπ_mk, PresentedGroup.mk_eq_one_iff] at hπx
  have hmap : (Subgroup.normalClosure ({aGen ^ (2 : ℕ)} : Set (FreeGroup (Fin 2)))).map
      (PresentedGroup.mk {wRel}) ≤
      Subgroup.normalClosure
        {PresentedGroup.mk ({wRel} : Set (FreeGroup (Fin 2))) (aGen ^ (2 : ℕ))} := by
    rw [Subgroup.map_le_iff_le_comap]
    refine Subgroup.normalClosure_le_normal ?_
    rw [Set.singleton_subset_iff]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  exact hmap ⟨u, hπx, rfl⟩

/-! ### Section 1.3: Uniqueness of normal generator `r = g a^(±2) g⁻¹` via Freiheitssatz -/

lemma mk_eq_aGen_zpow_of_all_zero :
    ∀ L : List (Fin 2 × Bool), (∀ p ∈ L, p.1 = 0) →
      FreeGroup.mk L = aGen ^ (listExpSum 0 L)
  | [], _ => by simp [listExpSum]; rfl
  | (i, b) :: rest, hall => by
    have hi : i = 0 := hall (i, b) (by simp)
    subst hi
    have hrest := mk_eq_aGen_zpow_of_all_zero rest (fun p hp => hall p (by simp [hp]))
    have hmk : FreeGroup.mk ((0, b) :: rest) =
        (if b then aGen else aGen⁻¹) * FreeGroup.mk rest := by
      cases b
      · change FreeGroup.mk ([(0, false)] ++ rest) = aGen⁻¹ * FreeGroup.mk rest
        rw [← FreeGroup.mul_mk]; rfl
      · change FreeGroup.mk ([(0, true)] ++ rest) = aGen * FreeGroup.mk rest
        rw [← FreeGroup.mul_mk]; rfl
    rw [hmk, hrest]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, listExpSum]
      rw [zpow_add, zpow_neg_one]
    · simp only [↓reduceIte, listExpSum]
      rw [zpow_add, zpow_one]

lemma dvd_expSumInt_of_mem_normalClosure_aGen_zpow {k : ℤ} {u : FreeGroup (Fin 2)}
    (hu : u ∈ Subgroup.normalClosure ({aGen ^ k} : Set (FreeGroup (Fin 2)))) :
    k ∣ expSumInt 0 u := by
  let K : Subgroup (FreeGroup (Fin 2)) :=
    { carrier := {v | k ∣ expSumInt 0 v}
      one_mem' := by simp [expSumInt_one]
      mul_mem' := fun {x y} hx hy => by
        change k ∣ expSumInt 0 (x * y); rw [expSumInt_mul]; exact dvd_add hx hy
      inv_mem' := fun {x} hx => by
        change k ∣ expSumInt 0 x⁻¹; rw [expSumInt_inv]; exact dvd_neg.2 hx }
  have hK_norm : K.Normal :=
    { conj_mem := fun v hv g => by
        change k ∣ expSumInt 0 (g * v * g⁻¹)
        rwa [expSumInt_conj] }
  have hle : Subgroup.normalClosure ({aGen ^ k} : Set (FreeGroup (Fin 2))) ≤ K := by
    refine Subgroup.normalClosure_le_normal ?_
    rw [Set.singleton_subset_iff]
    change k ∣ expSumInt 0 (aGen ^ k)
    rw [expSumInt_zpow, aGen, expSumInt_of]
    simp
  exact hle hu

lemma normalClosure_r_eq_N_and_conj {r : FreeGroup (Fin 2)} (hr : IsResidualRelator wRel r) :
    Subgroup.normalClosure ({r} : Set (FreeGroup (Fin 2))) =
      Subgroup.normalClosure ({aGen ^ (2 : ℕ)} : Set (FreeGroup (Fin 2))) ∧
    ∃ g : FreeGroup (Fin 2), r = g * aGen ^ (2 : ℤ) * g⁻¹ ∨ r = g * aGen ^ (-2 : ℤ) * g⁻¹ := by
  rcases hr with ⟨hcoset, homega, -⟩
  let q := PresentedGroup.mk ({wRel} : Set (FreeGroup (Fin 2)))
  let Nr := Subgroup.normalClosure ({r} : Set (FreeGroup (Fin 2)))
  let N := Subgroup.normalClosure ({aGen ^ (2 : ℕ)} : Set (FreeGroup (Fin 2)))
  -- wRel ∈ Nr
  have hcomm_le : ⁅Nr, Nr⁆ ≤ Nr := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  have hw_mem_Nr : wRel ∈ Nr := by
    have hr_mem : r ∈ Nr := Subgroup.subset_normalClosure (Set.mem_singleton r)
    have hmul := mul_mem hr_mem (hcomm_le hcoset)
    simpa [mul_assoc] using hmul
  have hw_le_Nr : Subgroup.normalClosure ({wRel} : Set (FreeGroup (Fin 2))) ≤ Nr :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hw_mem_Nr)
  have hw_le_N : Subgroup.normalClosure ({wRel} : Set (FreeGroup (Fin 2))) ≤ N :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 wRel_mem_N)
  -- Nr = N via preimage under q
  have hNr_eq_N : Nr = N := by
    have hq_Nr : Nr.map q = Subgroup.normalClosure {q r} :=
      Subgroup.map_normalClosure {r} q (PresentedGroup.mk_surjective {wRel}) |>.trans (by simp)
    have hq_N : N.map q = Subgroup.normalClosure {q (aGen ^ (2 : ℕ))} :=
      (Subgroup.map_normalClosure {aGen ^ (2 : ℕ)} q
        (PresentedGroup.mk_surjective {wRel})).trans (by simp)
    have hmaps_eq : Nr.map q = N.map q := by
      rw [hq_Nr, hq_N, ← homega, derivedOmega_wRel_eq_H]
    ext u
    have hker : q.ker = Subgroup.normalClosure ({wRel} : Set (FreeGroup (Fin 2))) := by
      ext v; exact PresentedGroup.mk_eq_one_iff
    constructor
    · intro hu
      have h1 : q u ∈ N.map q := hmaps_eq ▸ ⟨u, hu, rfl⟩
      rcases h1 with ⟨v, hv, hqv⟩
      have hdiff : u * v⁻¹ ∈ q.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hqv, mul_inv_cancel]
      rw [hker] at hdiff
      have := mul_mem (hw_le_N hdiff) hv
      simpa [mul_assoc] using this
    · intro hu
      have h1 : q u ∈ Nr.map q := hmaps_eq.symm ▸ ⟨u, hu, rfl⟩
      rcases h1 with ⟨v, hv, hqv⟩
      have hdiff : u * v⁻¹ ∈ q.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hqv, mul_inv_cancel]
      rw [hker] at hdiff
      have := mul_mem (hw_le_Nr hdiff) hv
      simpa [mul_assoc] using this
  refine ⟨hNr_eq_N, ?_⟩
  -- Cyclically reduce r to r0 = h * r * h⁻¹
  obtain ⟨h, r0, hr0_eq, hr0_cr, -⟩ := exists_cyclicallyReduced_conj r
  have hNr0_eq_N : Subgroup.normalClosure ({r0} : Set (FreeGroup (Fin 2))) = N := by
    rw [← hNr_eq_N]
    apply le_antisymm
    · refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
      rw [hr0_eq]
      exact Subgroup.normalClosure_normal.conj_mem _
        (Subgroup.subset_normalClosure (Set.mem_singleton r)) h
    · refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
      have hr_eq : r = h⁻¹ * r0 * h := by rw [hr0_eq]; group
      rw [hr_eq]
      simpa [inv_inv] using Subgroup.normalClosure_normal.conj_mem _
        (Subgroup.subset_normalClosure (Set.mem_singleton r0)) h⁻¹
  -- r0 cannot involve generator 1 (t), by Magnus's Freiheitssatz!
  have hr0_no_t : ∀ p ∈ r0.toWord, p.1 = 0 := by
    rintro ⟨i, b⟩ hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · rfl
    · exfalso
      have hinj := magnus_freiheitssatz r0 (1 : Fin 2) hr0_cr ⟨b, hi⟩
      let u0 : FreeGroup {s : Fin 2 // s ≠ 1} := FreeGroup.of ⟨0, by decide⟩ ^ (2 : ℕ)
      have hmap_u0 :
          FreeGroup.map (Subtype.val : {s : Fin 2 // s ≠ 1} → Fin 2) u0 = aGen ^ (2 : ℕ) := by
        simp [u0, aGen, map_pow]
      have hkill_u0 : ((PresentedGroup.mk ({r0} : Set (FreeGroup (Fin 2)))).comp
          (FreeGroup.map (Subtype.val : {s : Fin 2 // s ≠ 1} → Fin 2))) u0 = 1 := by
        simp only [MonoidHom.comp_apply, hmap_u0, PresentedGroup.mk_eq_one_iff, hNr0_eq_N]
        exact Subgroup.subset_normalClosure (Set.mem_singleton _)
      have hu0_one : u0 = 1 := hinj (hkill_u0.trans (map_one _).symm)
      have ha2_one : aGen ^ (2 : ℕ) = 1 := by
        rw [← hmap_u0, hu0_one, map_one]
      have hexp : expSumInt 0 (aGen ^ (2 : ℕ)) = 0 := by rw [ha2_one, expSumInt_one]
      have hexp2 : expSumInt 0 (aGen ^ (2 : ℕ)) = 2 := by
        rw [← zpow_natCast, expSumInt_zpow, aGen, expSumInt_of]; simp
      omega
  -- Therefore r0 = aGen ^ k for some k : ℤ
  set k : ℤ := expSumInt 0 r0
  have hr0_pow : r0 = aGen ^ k := by
    rw [← FreeGroup.mk_toWord (x := r0), mk_eq_aGen_zpow_of_all_zero r0.toWord hr0_no_t,
      expSumInt_toWord]
  have hk_dvd_2 : k ∣ (2 : ℤ) := by
    have ha2_mem : aGen ^ (2 : ℕ) ∈
        Subgroup.normalClosure ({aGen ^ k} : Set (FreeGroup (Fin 2))) := by
      rw [← hr0_pow, hNr0_eq_N]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    have h1 := dvd_expSumInt_of_mem_normalClosure_aGen_zpow ha2_mem
    have h2 : expSumInt 0 (aGen ^ (2 : ℕ)) = 2 := by
      rw [← zpow_natCast, expSumInt_zpow, aGen, expSumInt_of]; simp
    rwa [h2] at h1
  have h2_dvd_k : (2 : ℤ) ∣ k := by
    have hr0_mem : aGen ^ k ∈
        Subgroup.normalClosure ({aGen ^ (2 : ℤ)} : Set (FreeGroup (Fin 2))) := by
      have h2eq : aGen ^ (2 : ℤ) = aGen ^ (2 : ℕ) := zpow_natCast aGen 2
      rw [← hr0_pow, h2eq]
      have : r0 ∈ N := hNr0_eq_N ▸ Subgroup.subset_normalClosure (Set.mem_singleton r0)
      exact this
    have h1 := dvd_expSumInt_of_mem_normalClosure_aGen_zpow hr0_mem
    have h2 : expSumInt 0 (aGen ^ k) = k := by
      rw [expSumInt_zpow, aGen, expSumInt_of]; simp
    rwa [h2] at h1
  have hk_cases : k = 2 ∨ k = -2 := by
    rcases h2_dvd_k with ⟨c, hc⟩
    rcases hk_dvd_2 with ⟨d, hd⟩
    have hcd : c * d = 1 := by
      have : 2 * (c * d) = 2 * 1 := by rw [← mul_assoc, ← hc]; exact hd.symm
      omega
    have hc_cases : c = 1 ∨ c = -1 :=
      (Int.mul_eq_one_iff_eq_one_or_neg_one.1 hcd).imp And.left And.left
    rcases hc_cases with rfl | rfl <;> [left; right] <;> omega
  refine ⟨h⁻¹, ?_⟩
  have hr_eq : r = h⁻¹ * r0 * h := by rw [hr0_eq]; group
  rcases hk_cases with hk2 | hkm2
  · left; rw [hr_eq, hr0_pow, hk2, inv_inv]
  · right; rw [hr_eq, hr0_pow, hkm2, inv_inv]

/-! ### Section 1.4: Refutation of the coset condition via `ℤ³ ⋊ S₃` -/

/-- The semidirect product `ℤ³ ⋊ S₃` with `S₃` permuting the 3 coordinates. -/
structure Z3S3 where
  /-- The translation component of the semidirect product. -/
  vec : Fin 3 → ℤ
  /-- The permutation of the three coordinate positions. -/
  perm : Equiv.Perm (Fin 3)

namespace Z3S3

@[ext]
lemma ext {x y : Z3S3} (hv : x.vec = y.vec) (hp : x.perm = y.perm) : x = y := by
  cases x; cases y; simp_all

instance : Group Z3S3 where
  one := ⟨fun _ => 0, 1⟩
  mul x y := ⟨fun i => x.vec i + y.vec (x.perm⁻¹ i), x.perm * y.perm⟩
  inv x := ⟨fun i => -x.vec (x.perm i), x.perm⁻¹⟩
  mul_assoc x y z := by
    apply Z3S3.ext
    · funext i
      change (x.vec i + y.vec (x.perm⁻¹ i)) + z.vec ((x.perm * y.perm)⁻¹ i) =
        x.vec i + (y.vec (x.perm⁻¹ i) + z.vec (y.perm⁻¹ (x.perm⁻¹ i)))
      simp [mul_inv_rev, add_assoc]
    · exact mul_assoc x.perm y.perm z.perm
  one_mul x := by
    apply Z3S3.ext
    · funext i; change 0 + x.vec ((1 : Equiv.Perm (Fin 3))⁻¹ i) = x.vec i; simp
    · exact one_mul x.perm
  mul_one x := by
    apply Z3S3.ext
    · funext i; change x.vec i + 0 = x.vec i; simp
    · exact mul_one x.perm
  inv_mul_cancel x := by
    apply Z3S3.ext
    · funext i
      change -x.vec (x.perm i) + x.vec (x.perm⁻¹⁻¹ i) = 0
      simp
    · exact inv_mul_cancel x.perm

lemma conj_translation (g : Z3S3) (u : Fin 3 → ℤ) :
    g * ⟨u, 1⟩ * g⁻¹ = ⟨fun i => u (g.perm⁻¹ i), 1⟩ := by
  apply Z3S3.ext
  · funext i
    change (g.vec i + u (g.perm⁻¹ i)) + (-g.vec (g.perm ((g.perm * 1)⁻¹ i))) = u (g.perm⁻¹ i)
    simp
  · change g.perm * 1 * g.perm⁻¹ = 1
    group

lemma zpow_translation (u : Fin 3 → ℤ) (k : ℤ) :
    (⟨u, 1⟩ : Z3S3) ^ k = ⟨fun i => k * u i, 1⟩ := by
  refine Int.induction_on k ?_ ?_ ?_
  · apply Z3S3.ext
    · funext i; simp; rfl
    · rfl
  · intro n ihn
    rw [zpow_add, zpow_one, ihn]
    apply Z3S3.ext
    · funext i
      change ((n : ℤ) * u i) + u ((1 : Equiv.Perm (Fin 3))⁻¹ i) = ((n : ℤ) + 1) * u i
      simp; ring
    · change (1 : Equiv.Perm (Fin 3)) * 1 = 1; simp
  · intro n ihn
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ihn]
    apply Z3S3.ext
    · funext i
      change (-(n : ℤ) * u i) + (-u ((1 : Equiv.Perm (Fin 3)) ((1 : Equiv.Perm (Fin 3))⁻¹ i))) =
        (-(n : ℤ) - 1) * u i
      simp; ring
    · change (1 : Equiv.Perm (Fin 3)) * 1⁻¹ = 1; simp

end Z3S3

/-- The first standard basis vector of the translation subgroup. -/
def e0Vec : Fin 3 → ℤ := fun i => if i = 0 then 1 else 0
/-- The transposition of the second and third coordinate positions. -/
def swap12 : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
/-- The cycle sending coordinate positions zero to one, one to two, and two to zero. -/
def cycle012 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2

/-- Sends the relator and every conjugate of `a^(±2)` to distinct elements of `ℤ³ ⋊ S₃`. -/
def phiTilde : FreeGroup (Fin 2) →* Z3S3 :=
  FreeGroup.lift (fun i => if i = 0 then ⟨e0Vec, swap12⟩ else ⟨fun _ => 0, cycle012⟩)

lemma phiTilde_aGen : phiTilde aGen = ⟨e0Vec, swap12⟩ := by
  simp [phiTilde, aGen]

lemma phiTilde_tGen : phiTilde tGen = ⟨fun _ => 0, cycle012⟩ := by
  simp [phiTilde, tGen]

lemma phiTilde_aSq :
    phiTilde (aGen ^ (2 : ℕ)) = ⟨fun i => if i = 0 then 2 else 0, 1⟩ := by
  rw [sq, map_mul, phiTilde_aGen]
  apply Z3S3.ext
  · funext i
    change e0Vec i + e0Vec (swap12⁻¹ i) = if i = 0 then 2 else 0
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> decide
  · change swap12 * swap12 = 1
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> decide

lemma phiTilde_aZpow (k : ℤ) :
    phiTilde (aGen ^ (2 * k)) = ⟨fun i => if i = 0 then 2 * k else 0, 1⟩ := by
  have h1 : aGen ^ (2 * k) = (aGen ^ (2 : ℕ)) ^ k := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  rw [h1, map_zpow, phiTilde_aSq, Z3S3.zpow_translation]
  apply Z3S3.ext
  · funext i
    by_cases hi : i = 0
    · simp [hi]; ring
    · simp [hi]
  · rfl

lemma phiTilde_Xconj (g : FreeGroup (Fin 2)) :
    phiTilde (Xconj g) = ⟨fun i => if i = (phiTilde g).perm 0 then 2 else 0, 1⟩ := by
  simp only [Xconj, map_mul, map_inv, phiTilde_aSq, Z3S3.conj_translation]
  apply Z3S3.ext
  · funext i
    have hiff : (phiTilde g).perm⁻¹ i = 0 ↔ i = (phiTilde g).perm 0 := by
      constructor
      · intro h
        calc i = (phiTilde g).perm ((phiTilde g).perm.symm i) := (Equiv.apply_symm_apply _ _).symm
          _ = (phiTilde g).perm 0 := congrArg (phiTilde g).perm h
      · intro h
        rw [h]
        exact Equiv.symm_apply_apply (phiTilde g).perm 0
    dsimp only
    by_cases h : i = (phiTilde g).perm 0
    · have h2 : (phiTilde g).perm⁻¹ i = 0 := hiff.2 h
      rw [h2, h]
      simp
    · have h' : (phiTilde g).perm⁻¹ i ≠ 0 := fun hc => h (hiff.1 hc)
      simp only [h', h, ↓reduceIte]
  · rfl

lemma phiTilde_comm_N_eq_one {c : FreeGroup (Fin 2)}
    (hc : c ∈ ⁅Subgroup.normalClosure ({aGen ^ (2 : ℕ)} : Set (FreeGroup (Fin 2))),
               Subgroup.normalClosure ({aGen ^ (2 : ℕ)} : Set (FreeGroup (Fin 2)))⁆) :
    phiTilde c = 1 := by
  let K : Subgroup (FreeGroup (Fin 2)) :=
    { carrier := {u | (phiTilde u).perm = 1}
      one_mem' := by simp; rfl
      mul_mem' := fun {x y} hx hy => by
        change (phiTilde (x * y)).perm = 1
        rw [map_mul]
        change (phiTilde x).perm * (phiTilde y).perm = 1
        rw [hx, hy, mul_one]
      inv_mem' := fun {x} hx => by
        change (phiTilde x⁻¹).perm = 1
        rw [map_inv]
        change (phiTilde x).perm⁻¹ = 1
        rw [hx, inv_one] }
  have hK_norm : K.Normal :=
    { conj_mem := fun u hu g => by
        change (phiTilde (g * u * g⁻¹)).perm = 1
        rw [map_mul, map_mul, map_inv]
        change (phiTilde g).perm * (phiTilde u).perm * (phiTilde g).perm⁻¹ = 1
        rw [hu, mul_one, mul_inv_cancel] }
  have hN_le_K : Subgroup.normalClosure ({aGen ^ (2 : ℕ)} : Set (FreeGroup (Fin 2))) ≤ K := by
    refine Subgroup.normalClosure_le_normal ?_
    rw [Set.singleton_subset_iff]
    change (phiTilde (aGen ^ (2 : ℕ))).perm = 1
    rw [phiTilde_aSq]
  have hcomm_le_ker : ⁅K, K⁆ ≤ phiTilde.ker := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    apply Z3S3.ext
    · funext i
      change (phiTilde x).vec i + (phiTilde y).vec ((phiTilde x).perm⁻¹ i) =
        (phiTilde y).vec i + (phiTilde x).vec ((phiTilde y).perm⁻¹ i)
      rw [hx, hy]
      simp [add_comm]
    · change (phiTilde x).perm * (phiTilde y).perm = (phiTilde y).perm * (phiTilde x).perm
      rw [hx, hy]
  exact MonoidHom.mem_ker.1 (hcomm_le_ker (Subgroup.commutator_mono hN_le_K hN_le_K hc))

lemma phiTilde_wRel_vec (i : Fin 3) :
    (phiTilde wRel).vec i = if i = 0 then 2 else if i = 1 then -4 else 4 := by
  rw [wRel_eq_Xconj, map_mul, map_mul, map_zpow, map_zpow, phiTilde_Xconj, phiTilde_Xconj,
    phiTilde_Xconj, Z3S3.zpow_translation, Z3S3.zpow_translation]
  have h1 : (phiTilde 1).perm 0 = 0 := by simp; rfl
  have ht : (phiTilde tGen).perm 0 = 1 := by
    rw [phiTilde_tGen]; change cycle012 0 = 1; decide
  have hat : (phiTilde (aGen * tGen)).perm 0 = 2 := by
    rw [map_mul, phiTilde_aGen, phiTilde_tGen]
    change (swap12 * cycle012) 0 = 2; decide
  rw [h1, ht, hat]
  change ((2 : ℤ) * (if i = 2 then 2 else 0) +
      (if ((1 : Equiv.Perm (Fin 3))⁻¹ i) = 0 then 2 else 0)) +
    ((-2 : ℤ) * (if ((1 : Equiv.Perm (Fin 3)) * 1)⁻¹ i = 1 then 2 else 0)) = _
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> decide

/-- Refutation of Conjecture 2.7.3 using `G = ⟨a, t | wRel = 1⟩`, as stated in the
concluding sentence of Theorem 1 of the pinned research note linked in `formalization.yaml`. -/
theorem not_derivedSeriesConjecture : ¬ DerivedSeriesConjecture := by
  intro hconj
  obtain ⟨r, hr⟩ := hconj (Fin 2) wRel
  obtain ⟨hNr_eq_N, g, hrcases⟩ := normalClosure_r_eq_N_and_conj hr
  have hcoset : r⁻¹ * wRel ∈ ⁅Subgroup.normalClosure ({aGen ^ (2 : ℕ)} : Set (FreeGroup (Fin 2))),
      Subgroup.normalClosure ({aGen ^ (2 : ℕ)} : Set (FreeGroup (Fin 2)))⁆ := by
    rw [← hNr_eq_N]
    exact hr.1
  have hphi_eq : phiTilde r = phiTilde wRel := by
    have h1 : phiTilde (r⁻¹ * wRel) = 1 := phiTilde_comm_N_eq_one hcoset
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1
  set i0 : Fin 3 := (phiTilde g).perm 0
  have hphi_r_zero : ∀ j : Fin 3, j ≠ i0 → (phiTilde r).vec j = 0 := by
    intro j hj
    have hinv_ne : (phiTilde g).perm⁻¹ j ≠ 0 := by
      intro hc
      apply hj
      change j = (phiTilde g).perm 0
      calc j = (phiTilde g).perm ((phiTilde g).perm.symm j) := (Equiv.apply_symm_apply _ _).symm
        _ = (phiTilde g).perm 0 := congrArg (phiTilde g).perm hc
    rcases hrcases with rfl | rfl
    · have h2 : aGen ^ (2 : ℤ) = aGen ^ (2 * (1 : ℤ)) := by norm_num
      rw [h2, map_mul, map_mul, map_inv, phiTilde_aZpow, Z3S3.conj_translation]
      change (if (phiTilde g).perm⁻¹ j = 0 then 2 * 1 else 0) = 0
      simp only [hinv_ne, ↓reduceIte]
    · have h2 : aGen ^ (-2 : ℤ) = aGen ^ (2 * (-1 : ℤ)) := by norm_num
      rw [h2, map_mul, map_mul, map_inv, phiTilde_aZpow, Z3S3.conj_translation]
      change (if (phiTilde g).perm⁻¹ j = 0 then 2 * (-1) else 0) = 0
      simp only [hinv_ne, ↓reduceIte]
  have hi0 : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by omega
  rcases hi0 with h0 | h1 | h2
  · have hzero := hphi_r_zero 1 (by omega)
    rw [hphi_eq, phiTilde_wRel_vec] at hzero
    norm_num at hzero
  · have hzero := hphi_r_zero 0 (by omega)
    rw [hphi_eq, phiTilde_wRel_vec] at hzero
    norm_num at hzero
  · have hzero := hphi_r_zero 0 (by omega)
    rw [hphi_eq, phiTilde_wRel_vec] at hzero
    norm_num at hzero

/-- The truth value of Conjecture 2.7.3: **FALSE**. -/
def answer : Bool := false

/-- Main target: Conjecture 2.7.3 of `arXiv:2501.18306v1` (PDF p. 133) is false. -/
theorem main_target :
    if answer then DerivedSeriesConjecture else ¬ DerivedSeriesConjecture :=
  not_derivedSeriesConjecture

end LNB2501C273
