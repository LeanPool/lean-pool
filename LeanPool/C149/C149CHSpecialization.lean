/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149CHKernelInterface

/-! Specializing the exact real CH kernel without exposing dependent finite-list
index casts to the symbolic induction. The kernel remains an explicit argument.
This theorem is not an unconditional CH lifting or QE result. -/

@[expose] public section


noncomputable section

namespace C149.CohenHormander

open Polynomial C149.PolynomialSignTable

private theorem ofFn_cast_map {α β : Type*} {m n : ℕ} (h : m = n)
    (f : Fin n → α) (g : α → β) :
    List.ofFn (fun i : Fin m => g (f (Fin.cast h i))) = (List.ofFn f).map g := by
  subst n
  simp [List.map_ofFn, Function.comp_def]

/-- Transport the concrete real CH kernel through arbitrary coefficient-ring
specializations. All remainder hypotheses use the original symbolic indexing.
No assumption about global coefficient nonvanishing is introduced. -/
theorem CHLifting.specialize {R : Type*} [CommRing R] (hLift : CHLifting)
    (p : R[X]) (rest : List R[X])
    (rs : Fin (rest ++ [p.derivative]).length → R[X])
    (f g : R →+* ℝ)
    (hp : (p.map f).natDegree ≠ 0) (hp' : (p.map g).natDegree ≠ 0)
    (hr : ∀ i : Fin (rest ++ [p.derivative]).length,
      ((rest ++ [p.derivative]).get i).map f ≠ 0 → ∀ t : ℝ,
      (((rest ++ [p.derivative]).get i).map f).eval t = 0 →
        SignType.sign ((p.map f).eval t) = SignType.sign (((rs i).map f).eval t))
    (hr' : ∀ i : Fin (rest ++ [p.derivative]).length,
      ((rest ++ [p.derivative]).get i).map g ≠ 0 → ∀ t : ℝ,
      (((rest ++ [p.derivative]).get i).map g).eval t = 0 →
        SignType.sign ((p.map g).eval t) = SignType.sign (((rs i).map g).eval t))
    (hs : SameTable
      (((rest ++ [p.derivative]) ++ List.ofFn rs).map (Polynomial.map f))
      (((rest ++ [p.derivative]) ++ List.ofFn rs).map (Polynomial.map g))) :
    SameTable ((p :: rest).map (Polynomial.map f))
      ((p :: rest).map (Polynomial.map g)) := by
  let qs := rest ++ [p.derivative]
  have hqf : lowerFamily (p.map f) (rest.map (Polynomial.map f)) =
      qs.map (Polynomial.map f) := by
    simp [lowerFamily, qs, Polynomial.derivative_map]
  have hqg : lowerFamily (p.map g) (rest.map (Polynomial.map g)) =
      qs.map (Polynomial.map g) := by
    simp [lowerFamily, qs, Polynomial.derivative_map]
  have hf : (lowerFamily (p.map f) (rest.map (Polynomial.map f))).length = qs.length := by
    rw [hqf, List.length_map]
  have hg : (lowerFamily (p.map g) (rest.map (Polynomial.map g))).length = qs.length := by
    rw [hqg, List.length_map]
  let rf : Fin (lowerFamily (p.map f) (rest.map (Polynomial.map f))).length → ℝ[X] :=
    fun i => (rs (Fin.cast hf i)).map f
  let rg : Fin (lowerFamily (p.map g) (rest.map (Polynomial.map g))).length → ℝ[X] :=
    fun i => (rs (Fin.cast hg i)).map g
  have hrf : List.ofFn rf = (List.ofFn rs).map (Polynomial.map f) :=
    ofFn_cast_map hf rs (Polynomial.map f)
  have hrg : List.ofFn rg = (List.ofFn rs).map (Polynomial.map g) :=
    ofFn_cast_map hg rs (Polynomial.map g)
  have hgetf (i : Fin (lowerFamily (p.map f) (rest.map (Polynomial.map f))).length) :
      (lowerFamily (p.map f) (rest.map (Polynomial.map f))).get i =
        (qs.get (Fin.cast hf i)).map f := by
    simp [hqf, List.get_eq_getElem]
  have hgetg (i : Fin (lowerFamily (p.map g) (rest.map (Polynomial.map g))).length) :
      (lowerFamily (p.map g) (rest.map (Polynomial.map g))).get i =
        (qs.get (Fin.cast hg i)).map g := by
    simp [hqg, List.get_eq_getElem]
  have hrootf : RootRemainders (p.map f)
      (lowerFamily (p.map f) (rest.map (Polynomial.map f))) rf := by
    intro i hi t ht
    rw [hgetf] at hi ht
    exact hr (Fin.cast hf i) hi t ht
  have hrootg : RootRemainders (p.map g)
      (lowerFamily (p.map g) (rest.map (Polynomial.map g))) rg := by
    intro i hi t ht
    rw [hgetg] at hi ht
    exact hr' (Fin.cast hg i) hi t ht
  have haug : SameTable
      (lowerFamily (p.map f) (rest.map (Polynomial.map f)) ++ List.ofFn rf)
      (lowerFamily (p.map g) (rest.map (Polynomial.map g)) ++ List.ofFn rg) := by
    rw [hrf, hrg, hqf, hqg]
    simpa only [qs, List.map_append] using hs
  simpa only [List.map_cons] using
    hLift (p.map f) (p.map g) (rest.map (Polynomial.map f))
      (rest.map (Polynomial.map g)) rf rg hp hp' (by simp) hrootf hrootg haug


end C149.CohenHormander
