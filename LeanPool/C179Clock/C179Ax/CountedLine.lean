/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.Ordinary
public import LeanPool.C179Clock.C179Ax.UpperCount

/-! # Counted Line

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.CountedLine
open Set IntermediateField Cardinal Polynomial
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin
variable {C F : Type} [Field C] [Field F] [Algebra C F] [CharZero C] [CharZero F]

/-- The rational-dependence or transcendence-degree alternative on each nonempty sample set. -/
def AxRank {N : ℕ} (C : Type) [Field C] [Algebra C F] (x y ex ey : Fin N → F) : Prop :=
  ∀ (s : ℕ), 0<s → ∀ site : Fin s → Fin N, Function.Injective site →
    (∃ (u v : Fin s → ℚ) (k : C), (∃ i, u i≠0 ∨ v i≠0) ∧
      ∑ i, ((u i:F)*x (site i)+(v i:F)*y (site i))=algebraMap C F k) ∨
    ((2*s+1:ℕ):Cardinal) ≤ Algebra.trdeg C (adjoin C
      (range (x ∘ site) ∪ range (y ∘ site) ∪ range (ex ∘ site) ∪ range (ey ∘ site)))

/-- Apply Ax in the germ parameter, before selecting any private derivative axis. -/
theorem ax_rank_of_differential {N : ℕ} (d : Derivation C F F)
    (constants : ∀ u, d u = 0 → ∃ k : C, algebraMap C F k = u)
    (x y ex ey : Fin N → F) (xn : ∀ i, ex i ≠ 0) (yn : ∀ i, ey i ≠ 0)
    (dx : ∀ i, d (ex i) = ex i * d (x i)) (dy : ∀ i, d (ey i) = ey i * d (y i)) :
    AxRank C x y ex ey := by
  classical
  intro s hs site _
  let I := Fin s ⊕ Fin s
  let t : I → F := Sum.elim (x ∘ site) (y ∘ site)
  let z : I → F := Sum.elim (ex ∘ site) (ey ∘ site)
  let : Nonempty I := ⟨Sum.inl ⟨0,hs⟩⟩
  by_cases rel : ∃ a : I → ℚ, (∃ i, a i≠0) ∧ d (∑ i, (a i:F)*t i)=0
  · obtain ⟨a,⟨i,hi⟩,hz⟩ := rel
    obtain ⟨k,hk⟩ := constants _ hz
    left;refine ⟨a ∘ Sum.inl,a ∘ Sum.inr,k,?_,?_⟩
    · cases i with
      | inl j => exact ⟨j,Or.inl hi⟩
      | inr j => exact ⟨j,Or.inr hi⟩
    · rw [Finset.sum_add_distrib]
      simpa only [I,Fintype.sum_sum_type,t,Sum.elim_inl,Sum.elim_inr,Function.comp_apply] using
        hk.symm
  · have upper := Ordinary.rank d (fun a h => (constants a h).imp fun _ eq => eq.symm) t z (by
    rintro (i|i); exacts [xn _,yn _])
      (by rintro (i|i); exacts [dx _,dy _])
      (fun a h i => by_contra fun ne => rel ⟨a,⟨i,ne⟩,h⟩)
    have ran (f g : Fin s → F) : range (Sum.elim f g)=range f∪range g := by
      ext v;constructor
      · rintro ⟨i,rfl⟩;cases i with
        | inl j => exact Or.inl ⟨j,rfl⟩
        | inr j => exact Or.inr ⟨j,rfl⟩
      · rintro (⟨j,rfl⟩|⟨j,rfl⟩); exacts [⟨Sum.inl j,rfl⟩,⟨Sum.inr j,rfl⟩]
    have er : range t∪range z=range (x ∘ site)∪range (y ∘ site)∪range (ex ∘ site)∪range (ey ∘ site)
      := by
      rw [show range t=_ from ran (x ∘ site) (y ∘ site), show range z=_ from ran (ex ∘ site) (ey ∘
        site)]
      simp only [union_assoc]
    have back := (congrArg (fun S : Set F => ((Fintype.card I+1:ℕ):Cardinal)≤Algebra.trdeg C
      (adjoin C S)) er).mp upper
    right;simpa only [I,Fintype.card_sum,Fintype.card_fin,two_mul] using back
/-- N>L+2b guarantees a single rational polynomial line through an actual chosen
contact on a represented analytic section. Neither a rational relation, selected
coordinates, partial derivation, nor coefficient/clock independence is postulated. -/
theorem counted_line {N b L : ℕ} (count : L + 2 * b < N)
    (x y ex ey : Fin N → F) (ind : AlgebraicIndependent C x)
    (coef : Fin b → F) (mask : Fin L → F) (time : F)
    (he : ∀ i, IsAlgebraic (adjoin C {time}) (ex i))
    (heGuest : ∀ i, IsAlgebraic (adjoin C (range mask)) (ey i))
    (d : Derivation C F F) (constants : ∀ z, d z = 0 → ∃ k : C, algebraMap C F k = z)
    (nonx : ∀ i, ex i ≠ 0) (nony : ∀ i, ey i ≠ 0)
    (dx : ∀ i, d (ex i) = ex i * d (x i)) (dy : ∀ i, d (ey i) = ey i * d (y i))
    (P Q : (adjoin C (range coef))[X]) (nq : 0 < Q.natDegree)
    (fit : ∀ i, aeval (x i) P = aeval (y i) Q) :
    ∃ (j : Fin N) (r : ℚ), P.map (algebraMap _ F)=(Q.map (algebraMap _ F)).comp
      (Polynomial.C (r:F)*X+Polynomial.C (y j-(r:F)*x j)) := by
  classical
  let K := adjoin C (range coef)
  obtain ⟨s,site,inj,large,ind',upper⟩ := UpperCount.strict_upper count x y ex ey ind coef mask time
    he heGuest P Q nq fit
  have ax := ax_rank_of_differential d constants x y ex ey nonx nony dx dy
  rcases ax s (by omega) site inj with ⟨u,v,k,nz,rel⟩|rank
  · obtain ⟨j,r,_,_,eq⟩ := LineElimination.line_of_dependence P Q nq (x ∘ site) (y ∘ site) ind'
      (fun i => fit (site i)) u v nz (algebraMap C K k) rel
    exact ⟨site j,r,eq⟩
  exact (not_lt_of_ge rank upper).elim

end C179Ax.CountedLine
