/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.AdaptiveSlots
public import LeanPool.C179Clock.C179Ax.LineElimination
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Upper Count

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.UpperCount
open Set IntermediateField Polynomial Cardinal
variable {C F : Type} [Field C] [Field F] [Algebra C F] [CharZero C] [CharZero F]

/-- The adaptive selected-coordinate *upper* dimension is strictly below the
differential Ax lower threshold. This conclusion uses no differential Ax input.
Host exponential units are algebraic over the one actual height, guest exponentials
over the L actual recurrence generators, and genuine guest logs over K(x_i). -/
theorem strict_upper {N b L : ℕ} (count : L + 2 * b < N)
    (x y ex ey : Fin N → F) (ind : AlgebraicIndependent C x)
    (coef : Fin b → F) (mask : Fin L → F) (time : F)
    (he : ∀ i, IsAlgebraic (adjoin C {time}) (ex i))
    (heGuest : ∀ i, IsAlgebraic (adjoin C (range mask)) (ey i))
    (P Q : (adjoin C (range coef))[X]) (nq : 0 < Q.natDegree)
    (fit : ∀ i, aeval (x i) P = aeval (y i) Q) :
    ∃ (s:ℕ) (site:Fin s→Fin N),Function.Injective site ∧ N≤b+s ∧
      AlgebraicIndependent (adjoin C (range coef)) (x ∘ site) ∧
      Algebra.trdeg C (adjoin C (range (x ∘ site)∪range (y ∘ site)∪range (ex ∘ site)∪range (ey ∘
        site)))
        < ((2*s+1:ℕ):Cardinal) := by
  classical
  let K := adjoin C (range coef)
  obtain ⟨s,site,inj,large,ind'⟩ := AdaptiveSlots.select_slots x ind coef
  refine ⟨s,site,inj,large,ind',?_⟩
  let v := Fin.append (x ∘ site) (Fin.cons time mask)
  let U := adjoin K (range v)
  let U' := U.restrictScalars C
  have xmem (i : Fin s) : x (site i)∈U := subset_adjoin K _ ⟨i.castAdd _,Fin.append_left ..⟩
  have tmem : time ∈ U := subset_adjoin K _ ⟨Fin.natAdd s 0,by simp [v]⟩
  have mmem (i) : mask i∈U := subset_adjoin K _ ⟨Fin.natAdd s i.succ,by simp [v]⟩
  have grow {A : IntermediateField C F} (le : A≤U') {z : F} (hz : IsAlgebraic A z) :
      IsAlgebraic U' z := IsAlgebraic.tower_top_of_subalgebra_le
        (A:=A.toSubalgebra) (B:=U'.toSubalgebra) le hz
  let E := Algebra.IsAlgebraic.toIntermediateField (Subalgebra.algebraicClosure U' F)
  have inE (z:F) : z∈E ↔ IsAlgebraic U' z := Iff.rfl
  let H := adjoin C (range (x ∘ site) ∪ range (y ∘ site) ∪ range (ex ∘ site) ∪ range (ey ∘ site))
  have incl : H≤E.restrictScalars C := by
    apply adjoin_le_iff.mpr
    rintro _ (((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩)
    · exact E.algebraMap_mem (⟨_,xmem i⟩ : U')
    · exact (inE _).mpr (LineElimination.guest_algebraic P Q nq _ _ (fit (site i)) U (xmem i))
    · exact (inE _).mpr (grow (adjoin_le_iff.mpr (singleton_subset_iff.mpr tmem)) (he (site i)))
    · exact (inE _).mpr (grow (adjoin_le_iff.mpr (range_subset_iff.mpr mmem)) (heGuest (site i)))
  let gen : Fin b ⊕ Fin (s+(L+1)) → F := Sum.elim coef v
  have same : U'=adjoin C (range gen) := by
    change (adjoin (adjoin C (range coef)) (range v)).restrictScalars C=_
    rw [adjoin_adjoin_left]
    apply congrArg (adjoin C)
    ext z;constructor
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
    · rintro ⟨i,rfl⟩;rcases i with i|i
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
  have upper := AmbientCapacity.degree H gen (fun z => by
    rw [←same]
    exact (inE z.val).mp (incl z.prop))
  apply lt_of_le_of_lt upper
  have lt : b+(s+(L+1))<2*s+1 := by omega
  simpa only [Fintype.card_sum,Fintype.card_fin,Nat.cast_lt] using lt

end C179Ax.UpperCount
