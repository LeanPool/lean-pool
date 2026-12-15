/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialSignTableDeletion

/-! Polynomial operations that preserve or transport ordered sign-table coordinates. -/

@[expose] public section


namespace C149.PolynomialSignTable

open Polynomial

/-- A shared transformation of rows preserves tables whenever it preserves the
actual nonzero-polynomial boundary sets on both sides. -/
lemma SameTable.transform {ps qs ps' qs' : List ℝ[X]} (h : SameTable ps qs)
    (f : List SignType → List SignType)
    (hrootp : ∀ t, HasRoot ps' t ↔ HasRoot ps t)
    (hrootq : ∀ t, HasRoot qs' t ↔ HasRoot qs t)
    (hrowp : ∀ t, row ps' t = f (row ps t))
    (hrowq : ∀ t, row qs' t = f (row qs t)) : SameTable ps' qs' := by
  rcases h with ⟨T, ⟨r, hr, hpr, hpp, hpc⟩, ⟨s, hs, hqr, hqp, hqc⟩⟩
  let T' : Table := ⟨T.k, f ∘ T.points, f ∘ T.cells⟩
  refine ⟨T', ⟨r, hr, fun t => (hrootp t).trans (hpr t), ?_, ?_⟩,
    ⟨s, hs, fun t => (hrootq t).trans (hqr t), ?_, ?_⟩⟩
  · intro i
    exact (hrowp _).trans (congrArg f (hpp i))
  · intro j t ht
    exact (hrowp _).trans (congrArg f (hpc j t ht))
  · intro i
    exact (hrowq _).trans (congrArg f (hqp i))
  · intro j t ht
    exact (hrowq _).trans (congrArg f (hqc j t ht))

lemma hasRoot_append_rotate (a b : List ℝ[X]) (t : ℝ) :
    HasRoot (b ++ a) t ↔ HasRoot (a ++ b) t := by
  simp only [HasRoot, List.mem_append]
  exact ⟨fun ⟨p, hp, hn, he⟩ => ⟨p, hp.symm, hn, he⟩,
    fun ⟨p, hp, hn, he⟩ => ⟨p, hp.symm, hn, he⟩⟩

/-- The same block rotation on matching families preserves their whole table. -/
lemma SameTable.rotate_append {a b a' b' : List ℝ[X]}
    (h : SameTable (a ++ b) (a' ++ b')) (ha : a.length = a'.length)
    (_hb : b.length = b'.length) : SameTable (b ++ a) (b' ++ a') := by
  apply h.transform (fun v => v.drop a.length ++ v.take a.length)
    (hasRoot_append_rotate a b) (hasRoot_append_rotate a' b')
  · intro t
    simp [row, List.map_append]
  · intro t
    simp [row, List.map_append, ha]

lemma hasRoot_const_cons (p : ℝ[X]) (hp : p.natDegree = 0) (rest : List ℝ[X]) (t : ℝ) :
    HasRoot (p :: rest) t ↔ HasRoot rest t := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
  simp [HasRoot, or_and_right, exists_or]

/-- Constants, including zero, add a common sign coordinate and no boundaries. -/
lemma SameTable.const_cons {rest rest' : List ℝ[X]} (h : SameTable rest rest')
    {p p' : ℝ[X]} (hp : p.natDegree = 0) (hp' : p'.natDegree = 0)
    (hsg : SignType.sign (p.coeff 0) = SignType.sign (p'.coeff 0)) :
    SameTable (p :: rest) (p' :: rest') := by
  apply h.transform (fun v => SignType.sign (p.coeff 0) :: v)
    (hasRoot_const_cons p hp rest) (hasRoot_const_cons p' hp' rest')
  · intro t
    have he : p.eval t = p.coeff 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hp]; simp
    simp [row, he]
  · intro t
    have he : p'.eval t = p'.coeff 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hp']; simp
    simp [row, he, hsg]


end C149.PolynomialSignTable
