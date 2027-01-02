/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Code
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.CodeFacts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.CodeProvider

/-! # Consequences of `CodeFacts` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

namespace CodeFacts
/-- Torsion evaluation as an isomorphism from sections of a line onto its code. -/
def evalTEquiv (L : Line M) : L.sects ≃ₗ[KB] code L :=
  .ofBijective (evalTLin L) ⟨evalT_injective L, evalTLin_surjective L⟩

/-- Torsion evaluation as an isomorphism from sections onto the code, on a power of the curve. -/
def evalTsEquiv (L : Line (mp I)) : L.sects ≃ₗ[KB] codeP L :=
  .ofBijective (evalTsLin L) ⟨evalTs_injective L, evalTsLin_surjective L⟩

lemma sect_ext {L : Line M} {s t : M.Fn} (hs : s ∈ L.sects) (ht : t ∈ L.sects)
    (h : evalT s = evalT t) : s = t := by
  have e : (⟨s,hs⟩ : L.sects) = ⟨t,ht⟩ := evalT_injective L (Subtype.ext h)
  exact congrArg Subtype.val e

lemma sectP_ext {L : Line (mp I)} {s t : (mp I).Fn} (hs : s ∈ L.sects) (ht : t ∈ L.sects)
    (h : evalTs s = evalTs t) : s = t := by
  have e : (⟨s,hs⟩ : L.sects) = ⟨t,ht⟩ := evalTs_injective L (Subtype.ext h)
  exact congrArg Subtype.val e

lemma code_ext {L : Line M} {d} (h : IsTwist L d)
    {u v} (hu : u ∈ code L) (hv : v ∈ code L)
    {S : Finset Γ} (hS : d < S.card) (he : ∀ x ∈ S, u x = v x) : u = v :=
  sub_eq_zero.mp (code_detect h ((code L).sub_mem hu hv) hS
    (fun x hx => sub_eq_zero.mpr (he x hx)))

lemma codeP_detect [Fintype I] {L : Line (mp I)} {B} (h : IsMat L B)
    {u} (hu : u ∈ codeP L) {S : I → Finset Γ}
    (hS : ∀ i, B i i < (S i).card) (hz : ∀ x, (∀ i, x i ∈ S i) → u x = 0) :
    u = 0 := by
  classical
  suffices hall : ∀ t : Finset I, ∀ x, (∀ i ∉ t, x i ∈ S i) → u x = 0 from
    funext fun x => hall Finset.univ x (by simp)
  intro t
  induction t using Finset.induction with
  | empty => simpa using hz
  | @insert i t _ ih =>
    intro x hx
    let a := Function.update x i 0
    let w : I → ℤ := Pi.single i 1
    have hpath : u ∘ pathT a w = 0 := by
      apply code_detect (h.pull_path a w) (codeP_path hu a w) (S := S i)
      · rw [qval_single]; exact hS i
      intro y hy
      apply ih
      intro j hj
      rcases eq_or_ne j i with rfl | hn
      · simpa [pathT, a, w] using hy
      · simpa [pathT, a, w, hn] using hx j (by simpa [hn] using hj)
    have hpt : pathT a w (x i) = x := by
      funext j
      rcases eq_or_ne j i with rfl | hn
      · simp [pathT, a, w]
      · simp [pathT, a, w, hn]
    rw [← hpt]
    exact congrFun hpath _

lemma codeP_ext [Fintype I] {L : Line (mp I)} {B} (h : IsMat L B)
    {u v} (hu : u ∈ codeP L) (hv : v ∈ codeP L) {S : I → Finset Γ}
    (hS : ∀ i, B i i < (S i).card) (he : ∀ x, (∀ i, x i ∈ S i) → u x = v x) :
    u = v :=
  sub_eq_zero.mp (codeP_detect h ((codeP L).sub_mem hu hv) hS
    (fun x hx => sub_eq_zero.mpr (he x hx)))

lemma surf_detect {L : Line surf} {B} (h : IsMat L B)
    {u} (hu : u ∈ codeP L)
    {S T : Finset Γ} (hS : B 0 0 < S.card) (hT : B 1 1 < T.card)
    (hz : ∀ x ∈ S, ∀ y ∈ T, u ![x, y] = 0) : u = 0 := by
  apply codeP_detect h hu (S := ![S,T])
  · intro i; fin_cases i
    · exact hS
    · exact hT
  intro x hx
  rw [show x = ![x 0,x 1] by funext i; fin_cases i <;> rfl]
  exact hz _ (hx 0) _ (hx 1)

lemma code_neg {L : Line M} {d} (h : IsTwist L d) (hd : d < 0) :
    code L = ⊥ :=
  eq_bot_iff.mpr fun _ hu => code_detect h hu (S := ∅) (by simpa using hd) (by simp)

lemma code_zero {u} (hu : u ∈ code 0) (x y : Γ) : u x = u y :=
  congrFun (code_ext .zero hu (code_const (u y)) (S := {y}) (by simp) (by simp)) x

lemma codeP_zero [Finite I] {u} (hu : u ∈ codeP 0) (x y : I → Γ) : u x = u y := by
  cases nonempty_fintype I
  refine congrFun (codeP_ext .zero hu (codeP_const (u y)) (S := fun i => {y i})
    (by simp) ?_) x
  intro z hz
  rw [show z = y from funext fun i => Finset.mem_singleton.mp (hz i)]

lemma code_pencil {H L : Line M} {d} (h : IsTwist (L - H) d) (hd : 0 < d)
    {p q : M.Fn} (hp : p ∈ H.sects) (hq : q ∈ H.sects) (hpq : IsCoprime p q)
    {s} (hs : s ∈ code (L + H)) :
    ∃ u ∈ code L, ∃ v ∈ code L, evalT p * u + evalT q * v = s := by
  obtain ⟨s,hs',rfl⟩ := mem_code.mp hs
  obtain ⟨u,hu,v,hv,rfl⟩ := sections_pencil h hd hp hq hpq hs'
  exact ⟨_,evalT_mem hu,_,evalT_mem hv,by rw [map_add, map_mul, map_mul]⟩

lemma codeP_pencil {H L : Line surf} {B} (h : IsMat (L - H) B) (hd : BinPos B)
    {p q : surf.Fn} (hp : p ∈ H.sects) (hq : q ∈ H.sects) (hpq : IsCoprime p q)
    {s} (hs : s ∈ codeP (L + H)) :
    ∃ u ∈ codeP L, ∃ v ∈ codeP L, evalTs p * u + evalTs q * v = s := by
  obtain ⟨s,hs',rfl⟩ := mem_codeP.mp hs
  obtain ⟨u,hu,v,hv,rfl⟩ := surf_pencil h hd hp hq hpq hs'
  exact ⟨_,evalTs_mem hu,_,evalTs_mem hv,by rw [map_add, map_mul, map_mul]⟩

lemma code_boost {L : Line M} {d} (h : IsTwist L d) (hd : 2 ≤ d) (S : Finset Γ) :
    ∃ D : Finset Γ, (D.card : ℤ) = d ∧ Disjoint D S ∧
      ∃ u ∈ code L, ∀ x, u x = 0 ↔ x ∈ D := by
  obtain ⟨D,hD,dis,s,hs,hz⟩ := boost h hd S
  exact ⟨D,hD,dis,_,evalT_mem hs,hz⟩

end CodeFacts

end OAI.NumberTheory.BSD.RADCOM.C11EC
