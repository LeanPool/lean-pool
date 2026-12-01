/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FiniteTestInductionTools
public import LeanPool.C149.C149CHSpecialization

/-! The strict degree/count descent at one maximal-degree polynomial. Every
actual degree branch, including zero and constants, is retained finitely. -/

@[expose] public section

noncomputable section
open Polynomial
namespace C149.SymbolicDegreeBranches
open C149.PolynomialDegreeBranches C149.PolynomialSignTable C149.CohenHormander
variable {R : Type*} [CommRing R]

theorem finiteTests_head_step (hLift : CHLifting) (N : ℕ) (hN : 0 < N)
    (p : R[X]) (hp : p.natDegree = N) (rest : List R[X])
    (hrest : ∀ q ∈ rest, q.natDegree ≤ N)
    (ih : ∀ qs : List R[X], (∀ q ∈ qs, q.natDegree ≤ N) →
      topCount N qs < 1 + topCount N rest → HasFiniteTests qs) :
    HasFiniteTests (p :: rest) := by
  classical
  let smallp := trunc p (N-1)
  have hsmall : smallp.natDegree < N := (natDegree_trunc_le p (N-1)).trans_lt (by omega)
  have hsmallBound : ∀ q ∈ smallp :: rest, q.natDegree ≤ N := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hsmall.le
    · exact hrest q hq
  have hsmallCount : topCount N (smallp :: rest) < 1 + topCount N rest := by
    simp [topCount, ne_of_lt hsmall]
  obtain ⟨ts0, ht0⟩ := ih (smallp::rest) hsmallBound hsmallCount
  let Q : List R[X] := rest ++ [p.derivative]
  have hder : p.derivative.natDegree < N := by
    simpa [hp] using natDegree_derivative_lt (p := p) (by omega : p.natDegree ≠ 0)
  have hQ : ∀ q ∈ Q, q.natDegree ≤ N := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hrest q hq
    · have he : q = p.derivative := by simpa using hq
      simpa [he] using hder.le
  have hQCount : topCount N Q = topCount N rest := by
    simp [Q, ne_of_lt hder]
  let B := Fin Q.length → Choice N
  let rs : B → Fin Q.length → R[X] := fun b i => remBranch N p (Q.get i) (b i)
  have hrs (b : B) (q : R[X]) (hq : q ∈ List.ofFn (rs b)) : q.natDegree < N := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact remBranch_degree_lt N hN p (Q.get i) hp.le (b i)
  have haug (b : B) : HasFiniteTests (Q ++ List.ofFn (rs b)) := by
    apply ih
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hQ q hq
      · exact (hrs b q hq).le
    · have hzero : topCount N (List.ofFn (rs b)) = 0 :=
        topCount_eq_zero N _ (fun q hq => ne_of_lt (hrs b q hq))
      rw [topCount_append, hQCount, hzero]
      omega
  choose tss htss using haug
  let allts := Finset.univ.toList.flatMap tss
  refine ⟨[p.coeff N] ++ ts0 ++ coeffTests N Q ++ allts, fun f g hs => ?_⟩
  have hlead : SignType.sign (f (p.coeff N)) = SignType.sign (g (p.coeff N)) :=
    hs (p.coeff N) (by simp)
  have hziff : f (p.coeff N) = 0 ↔ g (p.coeff N) = 0 := by
    rw [← sign_eq_zero_iff, hlead, sign_eq_zero_iff]
  have hs0 : Agree ts0 f g := by
    intro a ha
    exact hs a (by simp [ha])
  have hsc : Agree (coeffTests N Q) f g := by
    intro a ha
    exact hs a (by simp [ha])
  have hsa : Agree allts f g := by
    intro a ha
    exact hs a (by simp [ha])
  by_cases hz : f (p.coeff N) = 0
  · have hzf : smallp.map f = p.map f := map_trunc_of_top_zero f N hN p hp.le hz
    have hzg : smallp.map g = p.map g :=
      map_trunc_of_top_zero g N hN p hp.le (hziff.mp hz)
    simpa only [List.map_cons, hzf, hzg] using ht0 f g hs0
  · have hzg : g (p.coeff N) ≠ 0 := fun hg => hz (hziff.mpr hg)
    have hpf : (p.map f).natDegree ≠ 0 := by
      rw [map_natDegree_of_top_nonzero f N p hp.le hz]
      omega
    have hpg : (p.map g).natDegree ≠ 0 := by
      rw [map_natDegree_of_top_nonzero g N p hp.le hzg]
      omega
    have hv : ∀ i : Fin Q.length, ∃ b : Choice N, Valid f (Q.get i) b := by
      intro i
      exact exists_valid f (Q.get i) N (hQ _ (List.get_mem Q i))
    choose b hb using hv
    have hbg (i : Fin Q.length) : Valid g (Q.get i) (b i) := by
      apply (valid_congr f g (Q.get i) N (hQ _ (List.get_mem Q i)) ?_ (b i)).mp (hb i)
      intro j hj
      exact coeff_agree_of_mem N Q f g hsc (Q.get i) (List.get_mem Q i) j hj
    have htables := htss b f g (agree_flatMap tss f g hsa b)
    apply hLift.specialize p rest (rs b) f g hpf hpg
    · intro i hi t ht
      exact (sign_remBranch f N p (Q.get i) (b i) (hb i) hi t ht).symm
    · intro i hi t ht
      exact (sign_remBranch g N p (Q.get i) (b i) (hbg i) hi t ht).symm
    · exact htables

end C149.SymbolicDegreeBranches
