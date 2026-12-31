/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/
module

public import LeanPool.KloostermanWeil.Carlitz.FactorWeight
public import LeanPool.KloostermanWeil.Carlitz.IrreducibleGhost
public import Mathlib.Data.Multiset.Replicate


/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s
module system, Mathlib version, quality requirements and compilation performance.

# Indexing Newton sums

Finite indexing and coefficient identities for the Newton-sum recurrence associated
with Carlitz (1969).
-/

@[expose] public section

namespace KloostermanWeil.Carlitz

open Polynomial
open KloostermanWeil.Dickson

theorem prod_heq_of_heq
    {α α' β β' : Type}
    {a : α} {a' : α'} {b : β} {b' : β'}
    (ha : a ≍ a') (hb : b ≍ b') :
    (a,b) ≍ (a',b') := by
  cases ha
  cases hb
  rfl

theorem nested_sigma_heq
    {α : Type}
    {γ : α → Type}
    {δ : (a : α) → γ a → Type}
    {a a' : α} (ha : a = a')
    {q : γ a} {q' : γ a'}
    (hq : q ≍ q')
    {k : δ a q} {k' : δ a' q'}
    (hk : k ≍ k') :
    (Sigma.mk q k : Σ z : γ a, δ a z) ≍
      (Sigma.mk q' k' : Σ z : γ a', δ a' z) := by
  subst a'
  have hqe : q = q' := eq_of_heq hq
  subst q'
  have hke : k = k' := eq_of_heq hk
  subst k'
  rfl

noncomputable instance factorDataFintype
    (p n : ℕ) [Fact p.Prime] :
    Fintype (FactorData p n) :=
  Fintype.ofEquiv (Fin n → ZMod p) (coeffFactorEquiv p n)

noncomputable instance relevantIrredFintype
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Fintype (RelevantIrred p n) := by
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  exact Fintype.ofEquiv
    (ConjRootClass (Fp p) (Ext p n))
    (classRelevantEquiv p n)

/-- Factor data with a chosen irreducible factor and one occurrence of that factor. -/
abbrev PointedFactorData
    (p n : ℕ) [Fact p.Prime] :=
  Σ s : FactorData p n,
    Σ q : {q : Polynomial (ZMod p) // q ∈ s.val.toFinset},
      Fin (s.val.count q.val)

/-- An irreducible prime-power contribution together with complementary factor data. -/
abbrev PrimePowerDecomp
    (p n : ℕ) [Fact p.Prime] :=
  Σ j : Fin n,
    RelevantIrred p (j.val + 1) ×
      FactorData p (n - (j.val + 1))

/-- Insert the indicated irreducible power and mark its final occurrence. -/
noncomputable def primePowerToPointed
    (p n : ℕ) [Fact p.Prime] :
    PrimePowerDecomp p n → PointedFactorData p n := by
  rintro ⟨j, P, u⟩
  let d := P.val.natDegree
  have hdpos : 0 < d := P.property.2.1.natDegree_pos
  have hdvd : d ∣ j.val + 1 := P.property.2.2
  let r := (j.val + 1) / d
  have hrpos : 0 < r := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) hdvd
    · exact hdpos
  have hrne : r ≠ 0 := Nat.ne_of_gt hrpos
  have hrd : r * d = j.val + 1 := by
    dsimp [r]
    exact Nat.div_mul_cancel hdvd
  let sm : Multiset (Polynomial (ZMod p)) :=
    Multiset.replicate r P.val + u.val
  have hfac :
      ∀ q ∈ sm, Irreducible q ∧ q.Monic := by
    intro q hq
    rcases Multiset.mem_add.mp hq with hq | hq
    · have hqp : q = P.val :=
        (Multiset.mem_replicate.mp hq).2
      subst q
      exact ⟨P.property.2.1, P.property.1⟩
    · exact u.property.1 q hq
  have hdeg :
      (sm.map Polynomial.natDegree).sum = n := by
    dsimp [sm]
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate]
    rw [Nat.nsmul_eq_mul, u.property.2, hrd]
    have hjle : j.val + 1 ≤ n := by omega
    omega
  let s : FactorData p n := ⟨sm, hfac, hdeg⟩
  have hmem : P.val ∈ s.val.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_add.mpr
    exact Or.inl (Multiset.mem_replicate.mpr ⟨hrne, rfl⟩)
  let qsub : {q : Polynomial (ZMod p) // q ∈ s.val.toFinset} :=
    ⟨P.val, hmem⟩
  have hcount : r - 1 < s.val.count P.val := by
    dsimp [s, sm]
    rw [Multiset.count_add, Multiset.count_replicate_self]
    omega
  exact ⟨s, qsub, ⟨r - 1, hcount⟩⟩

/-- Remove the irreducible power ending at the marked occurrence. -/
noncomputable def pointedToPrimePower
    (p n : ℕ) [Fact p.Prime] :
    PointedFactorData p n → PrimePowerDecomp p n := by
  rintro ⟨s, qsub, k⟩
  let q := qsub.val
  have hq : q ∈ s.val := by
    exact Multiset.mem_toFinset.mp qsub.property
  have hqfac := s.property.1 q hq
  have hdpos : 0 < q.natDegree := hqfac.1.natDegree_pos
  let r := k.val + 1
  have hrcount : r ≤ s.val.count q := by
    simp [r, q]
  have hrep : Multiset.replicate r q ≤ s.val :=
    Multiset.le_count_iff_replicate_le.mp hrcount
  let um : Multiset (Polynomial (ZMod p)) :=
    s.val - Multiset.replicate r q
  have hadd : Multiset.replicate r q + um = s.val := by
    dsimp [um]
    exact add_tsub_cancel_of_le hrep
  have hjle : r * q.natDegree ≤ n := by
    have hsdeg := s.property.2
    rw [← hadd] at hsdeg
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul] at hsdeg
    omega
  have hjpos : 0 < r * q.natDegree := Nat.mul_pos (by
    dsimp [r]; omega) hdpos
  let jval := r * q.natDegree
  let j : Fin n := ⟨jval - 1, by
    dsimp [jval]
    omega⟩
  have hj1 : j.val + 1 = jval := by
    dsimp [j, jval]
    omega
  let P : RelevantIrred p (j.val + 1) := by
    refine ⟨q, hqfac.2, hqfac.1, ?_⟩
    rw [hj1]
    exact dvd_mul_left q.natDegree r
  have hufac :
      ∀ a ∈ um, Irreducible a ∧ a.Monic := by
    intro a ha
    have ha' : a ∈ s.val := by
      rw [← hadd]
      exact Multiset.mem_add.mpr (Or.inr ha)
    exact s.property.1 a ha'
  have hudeg :
      (um.map Polynomial.natDegree).sum =
        n - (j.val + 1) := by
    have hsdeg := s.property.2
    rw [← hadd] at hsdeg
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul] at hsdeg
    rw [hj1]
    omega
  let u : FactorData p (n - (j.val + 1)) :=
    ⟨um, hufac, hudeg⟩
  exact ⟨j, P, u⟩



theorem pointed_primePower_left
    (p n : ℕ) [Fact p.Prime]
    (z : PrimePowerDecomp p n) :
    pointedToPrimePower p n (primePowerToPointed p n z) = z := by
  rcases z with ⟨j, P, u⟩
  let out :=
    pointedToPrimePower p n
      (primePowerToPointed p n ⟨j, (P, u)⟩)
  have hdpos : 0 < P.val.natDegree := P.property.2.1.natDegree_pos
  have hdvd : P.val.natDegree ∣ j.val + 1 := P.property.2.2
  have hqpos : 0 < (j.val + 1) / P.val.natDegree := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) hdvd
    · exact hdpos
  have hqone : 1 ≤ (j.val + 1) / P.val.natDegree := by omega
  have hmul :
      ((j.val + 1) / P.val.natDegree) * P.val.natDegree = j.val + 1 :=
    Nat.div_mul_cancel hdvd
  have hidx :
      (((j.val + 1) / P.val.natDegree - 1 + 1) *
          P.val.natDegree) - 1 = j.val := by
    rw [Nat.sub_add_cancel hqone, hmul]
    omega
  have hidx1 :
      ((((j.val + 1) / P.val.natDegree - 1 + 1) *
          P.val.natDegree) - 1) + 1 = j.val + 1 := by
    rw [hidx]
  have hres :
      (Multiset.replicate ((j.val + 1) / P.val.natDegree) P.val + u.val) -
          Multiset.replicate ((j.val + 1) / P.val.natDegree) P.val = u.val := by
    exact add_tsub_cancel_left _ _
  have hrepQ :
      Multiset.replicate ((j.val + 1) / P.val.natDegree) P.val =
        P.val ::ₘ Multiset.replicate
          ((j.val + 1) / P.val.natDegree - 1) P.val := by
    calc
      Multiset.replicate ((j.val + 1) / P.val.natDegree) P.val =
          Multiset.replicate
            (((j.val + 1) / P.val.natDegree - 1) + 1) P.val := by
              rw [Nat.sub_add_cancel hqone]
      _ = _ := Multiset.replicate_succ _ _
  have hres' :
      (Multiset.replicate ((j.val + 1) / P.val.natDegree) P.val + u.val).erase P.val -
          Multiset.replicate ((j.val + 1) / P.val.natDegree - 1) P.val = u.val := by
    simp [hrepQ]
  have hj : out.1 = j := by
    apply Fin.ext
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul]
  have hPval : out.2.1.val = P.val := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower]
  have hUval : out.2.2.val = u.val := by
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul, hidx, hidx1] using hres'
  have hjval : out.1.val = j.val := congrArg Fin.val hj
  have hpPred :
      ∀ Q : Polynomial (ZMod p),
        (Q.Monic ∧ Irreducible Q ∧ Q.natDegree ∣ out.1.val + 1) ↔
        (Q.Monic ∧ Irreducible Q ∧ Q.natDegree ∣ j.val + 1) := by
    intro Q
    rw [hjval]
  have huPred :
      ∀ sm : Multiset (Polynomial (ZMod p)),
        ((∀ q ∈ sm, Irreducible q ∧ q.Monic) ∧
          (sm.map Polynomial.natDegree).sum = n - (out.1.val + 1)) ↔
        ((∀ q ∈ sm, Irreducible q ∧ q.Monic) ∧
          (sm.map Polynomial.natDegree).sum = n - (j.val + 1)) := by
    intro sm
    rw [hjval]
  have hP : out.2.1 ≍ P := by
    exact (Subtype.heq_iff_coe_eq hpPred).2 hPval
  have hU : out.2.2 ≍ u := by
    exact (Subtype.heq_iff_coe_eq huPred).2 hUval
  have hsnd : out.2 ≍ (P, u) :=
    prod_heq_of_heq hP hU
  exact Sigma.ext hj hsnd

theorem primePower_pointed_left
    (p n : ℕ) [Fact p.Prime]
    (z : PointedFactorData p n) :
    primePowerToPointed p n (pointedToPrimePower p n z) = z := by
  rcases z with ⟨s, q, k⟩
  let out :=
    primePowerToPointed p n
      (pointedToPrimePower p n ⟨s, ⟨q, k⟩⟩)
  have hqmem : q.val ∈ s.val :=
    Multiset.mem_toFinset.mp q.property
  have hdpos : 0 < q.val.natDegree :=
    (s.property.1 q.val hqmem).1.natDegree_pos
  have hrcount : k.val + 1 ≤ s.val.count q.val :=
    Nat.succ_le_of_lt k.isLt
  have hrep : Multiset.replicate (k.val + 1) q.val ≤ s.val :=
    Multiset.le_count_iff_replicate_le.mp hrcount
  have hcancel :
      Multiset.replicate (k.val + 1) q.val +
          (s.val - Multiset.replicate (k.val + 1) q.val) = s.val :=
    add_tsub_cancel_of_le hrep
  have hprodpos : 0 < (k.val + 1) * q.val.natDegree :=
    Nat.mul_pos (by omega) hdpos
  have hsubadd :
      (k.val + 1) * q.val.natDegree - 1 + 1 =
        (k.val + 1) * q.val.natDegree :=
    Nat.sub_add_cancel (by omega)
  have hdiv :
      ((k.val + 1) * q.val.natDegree) / q.val.natDegree =
        k.val + 1 := by
    simpa [Nat.mul_comm] using Nat.mul_div_right (k.val + 1) hdpos
  have hidx :
      (((k.val + 1) * q.val.natDegree - 1 + 1) /
          q.val.natDegree) - 1 = k.val := by
    rw [hsubadd, hdiv]
    omega
  have hsval :
      Multiset.replicate
          (((k.val + 1) * q.val.natDegree - 1 + 1) /
            q.val.natDegree) q.val +
        (s.val - q.val ::ₘ Multiset.replicate k.val q.val) = s.val := by
    rw [hsubadd, hdiv]
    simpa [Multiset.replicate_succ] using hcancel
  have hs : out.1 = s := by
    apply Subtype.ext
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      hsubadd, hdiv, hidx] using hsval
  have hqval : out.2.1.val = q.val := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower, hsubadd, hdiv]
  have hkval : out.2.2.val = k.val := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower, hsubadd, hdiv]
  have hsvalFD : out.1.val = s.val := congrArg Subtype.val hs
  have hqPred :
      ∀ a : Polynomial (ZMod p),
        a ∈ out.1.val.toFinset ↔ a ∈ s.val.toFinset := by
    intro a
    rw [hsvalFD]
  have hQ : out.2.1 ≍ q := by
    exact (Subtype.heq_iff_coe_eq hqPred).2 hqval
  have hcount :
      out.1.val.count out.2.1.val = s.val.count q.val := by
    rw [hqval, hsvalFD]
  have hkPred :
      ∀ i : ℕ,
        i < out.1.val.count out.2.1.val ↔
          i < s.val.count q.val := by
    intro i
    rw [hcount]
  have hK : out.2.2 ≍ k := by
    exact (Fin.heq_ext_iff hcount).2 hkval
  have hsnd : out.2 ≍
      (⟨q, k⟩ :
        Σ q' : {a : Polynomial (ZMod p) // a ∈ s.val.toFinset},
          Fin (s.val.count q'.val)) :=
    @nested_sigma_heq
      (FactorData p n)
      (fun ss => {a : Polynomial (ZMod p) // a ∈ ss.val.toFinset})
      (fun ss qq => Fin (ss.val.count qq.val))
      out.1 s hs
      out.2.1 q hQ
      out.2.2 k hK
  exact Sigma.ext hs hsnd

/-- Reindex prime-power contributions as factor multisets with a marked occurrence. -/
noncomputable def primePowerPointedEquiv
    (p n : ℕ) [Fact p.Prime] :
    PrimePowerDecomp p n ≃ PointedFactorData p n where
  toFun := primePowerToPointed p n
  invFun := pointedToPrimePower p n
  left_inv := pointed_primePower_left p n
  right_inv := primePower_pointed_left p n


end KloostermanWeil.Carlitz
