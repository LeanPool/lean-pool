/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BalanceCollapse

/-!
# A parallel edge and its bigon

Allow independent renaming of individual occurrences of a letter. The
new relation identifies the two names. Projecting cellular boundaries
back to the old alphabet detects all the old coefficients, and one
coordinate detects the remaining bigon coefficient. The argument
applies to an infinite ambient presentation as well.
-/

@[expose] public section

open CyclicTowers.Presentation

namespace WhiteheadDirect
noncomputable section
universe u

namespace Parallel

variable {J A : Type*}

/-- The relator identifying a new parallel generator with the corresponding original one. -/
def bigon (a : A) : FreeGroup (A ⊕ Unit) :=
  FreeGroup.of (.inl a) * (FreeGroup.of (.inr ()))⁻¹

/-- Adjoin the parallel-generator bigon to the existing relator family. -/
def adjoin (a : A) (s : J → FreeGroup (A ⊕ Unit)) : J ⊕ Unit → FreeGroup (A ⊕ Unit) :=
  Sum.elim s (fun _ => bigon a)

section Extension

variable {F G B C : Type*}

/-- Decompose any finitely supported chain into a chain on the original
indices and a multiple of the extra basis vector. -/
private theorem decompose (i : F → G) (e : G) (cover : ∀ g, g = e ∨ ∃ f, i f = g)
    (x : G →₀ ℤ) :
    ∃ (y : F →₀ ℤ) (z : ℤ),
      x = Finsupp.lmapDomain ℤ ℤ i y + Finsupp.single e z := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,0,by simp⟩
  | add x x' h h' =>
    obtain ⟨y,z,rfl⟩ := h
    obtain ⟨y',z',rfl⟩ := h'
    exact ⟨y+y',z+z',by rw [map_add,Finsupp.single_add,add_add_add_comm]⟩
  | single g a =>
    rcases cover g with rfl|⟨f,rfl⟩
    · exact ⟨0,a,by simp⟩
    · exact ⟨Finsupp.single f a,0,by simp [Finsupp.lmapDomain_apply]⟩

/-- Injectivity survives an arbitrary lift of the old rows, provided
the additional row identifies two different letters over the same one. -/
theorem independent (r : F → FreeGroup B) (s : G → FreeGroup C)
    (i : F → G) (e : G) (cover : ∀ g, g = e ∨ ∃ f, i f = g)
    (p : C → B) (compat : ∀ j, FreeGroup.map p (s (i j)) = r j)
    (a b : C) (different : a ≠ b) (same : p a = p b)
    (extra : s e = FreeGroup.of a * (FreeGroup.of b)⁻¹)
    (inj : Function.Injective (boundary ℤ r)) :
    Function.Injective (boundary ℤ s) := by
  let P := Finsupp.lmapDomain ℤ ℤ p
  let L := Finsupp.lmapDomain ℤ ℤ i
  have old : P.comp ((boundary ℤ s).comp L) = boundary ℤ r := by
    apply Finsupp.lhom_ext
    intro j z
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    change P (boundary ℤ s (Finsupp.lmapDomain ℤ ℤ i (Finsupp.single j z))) = _
    have lift : L (Finsupp.single j z) = Finsupp.single (i j) z := by
      simp [L,Finsupp.lmapDomain_apply]
    rw [lift,boundary,boundary,
      Finsupp.linearCombination_single,Finsupp.linearCombination_single,map_smul]
    unfold P
    rw [← chain_map,compat]
  have zero (z : ℤ) : P (boundary ℤ s (Finsupp.single e z)) = 0 := by
    rw [boundary,Finsupp.linearCombination_single,map_smul]
    unfold P
    rw [← chain_map,extra,map_mul,map_inv,FreeGroup.map.of,FreeGroup.map.of,same]
    simp
  have coord (z : ℤ) : (boundary ℤ s (Finsupp.single e z)) a = z := by
    simp [boundary,extra,chain_of,Finsupp.single_eq_of_ne different]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,z,rfl⟩ := decompose i e cover x
  rw [map_add] at hx
  have hz := congrArg P hx
  rw [map_add,zero,add_zero,map_zero] at hz
  have hy : y = 0 := inj ((DFunLike.congr_fun old y).symm.trans (hz.trans (map_zero _).symm))
  subst y
  rw [map_zero,map_zero,zero_add] at hx
  have h : z = 0 := (coord z).symm.trans (DFunLike.congr_fun hx a)
  simp [h]

/-- Every relator of the original presentation dies in the new group
under the inclusion of old letters. Every new letter agrees there with
the included image of its projection. -/
theorem trivial (r : F → FreeGroup B) (s : G → FreeGroup C)
    (i : F → G) (e : G) (p : C → B) (l : B → C)
    (compat : ∀ j, FreeGroup.map p (s (i j)) = r j)
    (a b : C) (retract : ∀ c, l (p c) = c ∨ l (p c) = a ∧ c = b)
    (extra : s e = FreeGroup.of a * (FreeGroup.of b)⁻¹)
    (ht : Subsingleton (Old r)) : Subsingleton (Old s) := by
  let q := PresentedGroup.mk (Set.range s)
  have he : q (FreeGroup.of a) = q (FreeGroup.of b) := by
    have hh : q (s e) = 1 := PresentedGroup.one_of_mem (Set.mem_range_self e)
    rwa [extra,map_mul,map_inv,mul_inv_eq_one] at hh
  let f := q.comp (FreeGroup.map l)
  have factors : f.comp (FreeGroup.map p) = q := by
    refine FreeGroup.ext_hom _ _ fun c => ?_
    unfold f
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.map.of,FreeGroup.map.of]
    rcases retract c with same|⟨changeName,hb⟩
    · rw [same]
    · rw [changeName,hb,he]
  have ker : Subgroup.normalClosure (Set.range r) ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    apply MonoidHom.mem_ker.mpr
    rw [← compat j,← MonoidHom.comp_apply,factors]
    exact PresentedGroup.one_of_mem (Set.mem_range_self (i j))
  apply subsingleton_of_forall_eq (1 : Old s)
  intro x
  obtain ⟨v,rfl⟩ := PresentedGroup.mk_surjective _ x
  have h := ker (PresentedGroup.mk_eq_one_iff.mp
    (ht.elim (PresentedGroup.mk (Set.range r) (FreeGroup.map p v)) 1))
  exact (DFunLike.congr_fun factors v).symm.trans (MonoidHom.mem_ker.mp h)

end Extension

end Parallel

namespace Ambient

variable {J A : Type} {r : J → FreeGroup A}

/-- Split some occurrences of a letter off onto a parallel edge.
Adjoining the bigon preserves the ambient condition. -/
theorem parallel (h : Ambient.{u} r) (a : A) (s : J → FreeGroup (A ⊕ Unit))
    (compat : ∀ j, FreeGroup.map (Sum.elim id (fun _ : Unit => a)) (s j) = r j) :
    Ambient.{u} (Parallel.adjoin a s) := by
  obtain ⟨I,U,w,hi,hg⟩ := h
  let i : J ⊕ I → (J ⊕ Unit) ⊕ I := Sum.map Sum.inl id
  let e : (J ⊕ Unit) ⊕ I := .inl (.inr ())
  let p : (A ⊕ Unit) ⊕ U → A ⊕ U := Sum.map (Sum.elim id (fun _ => a)) id
  let l : A ⊕ U → (A ⊕ Unit) ⊕ U := Sum.map Sum.inl id
  let old : (A ⊕ Unit) ⊕ U := .inl (.inl a)
  let new : (A ⊕ Unit) ⊕ U := .inl (.inr ())
  let v : I → FreeGroup ((A ⊕ Unit) ⊕ U) := fun j => FreeGroup.map l (w j)
  let q := combined (Parallel.adjoin a s) v
  have cover : ∀ g, g = e ∨ ∃ f, i f = g := by
    rintro ((j|_)|b)
    · exact .inr ⟨.inl j,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨.inr b,rfl⟩
  have hc : ∀ j, FreeGroup.map p (q (i j)) = combined r w j := by
    rintro (j|b)
    · change FreeGroup.map p (FreeGroup.map Sum.inl (s j)) =
        FreeGroup.map (Sum.inl : A → A ⊕ U) (r j)
      rw [← compat j, FreeGroup.map.comp, FreeGroup.map.comp]
      rfl
    · change FreeGroup.map p (FreeGroup.map l (w b)) = w b
      have identity : p ∘ l = id := by funext x; cases x <;> rfl
      rw [FreeGroup.map.comp,identity,FreeGroup.map.id]
  have retract : ∀ c, l (p c) = c ∨ l (p c) = old ∧ c = new := by
    rintro ((c|_)|u)
    · exact .inl rfl
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl rfl
  have extra : q e = FreeGroup.of old * (FreeGroup.of new)⁻¹ := by
    change FreeGroup.map (Sum.inl : A ⊕ Unit → (A ⊕ Unit) ⊕ U) (Parallel.bigon a) = _
    rw [Parallel.bigon,map_mul,map_inv,FreeGroup.map.of,FreeGroup.map.of]
  exact ⟨I,U,v,Parallel.independent _ q i e cover p hc old new (by simp [old,new]) rfl extra hi,
      Parallel.trivial _ q i e p l hc old new retract extra hg⟩

/-- If the bigon is absent from the image, retain it among the
additional ambient relators. -/
theorem parallel_without_bigon (h : Ambient.{u} r) (a : A) (s : J → FreeGroup (A ⊕ Unit))
    (compat : ∀ j, FreeGroup.map (Sum.elim id (fun _ : Unit => a)) (s j) = r j) :
    Ambient.{u} s := by
  obtain ⟨I,U,w,hi,hg⟩ := h.parallel a s compat
  let v : Unit ⊕ I → FreeGroup ((A ⊕ Unit) ⊕ U) :=
    Sum.elim (fun _ => FreeGroup.map Sum.inl (Parallel.bigon a)) w
  let e := (Equiv.sumAssoc J Unit I).symm
  let q := combined (Parallel.adjoin a s) w
  have he : combined s v = q ∘ e := by funext x; rcases x with (j|b|i) <;> rfl
  refine ⟨Unit ⊕ I,U,v,?_,?_⟩
  · apply restricted_injective ℤ q _ e id e.injective _ hi
    intro i
    rw [FreeGroup.map.id,he]
    rfl
  · unfold Old
    rw [he,e.surjective.range_comp]
    exact hg

end Ambient
end
end WhiteheadDirect
