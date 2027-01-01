/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Directions

/-! # Finite dependence for both C19 fields -/

@[expose] public section

noncomputable section

namespace C19Bell
open LeanEinstein LeanEinstein.Stage1 LeanEinstein.V37Substrate
open Stage1Native Stage1Native.SharedAction C19Born

/-- Backward paths including the on-site term. No body diagonal is added. -/
inductive Past : ℕ → Site → Site → Prop
  | here (x) : Past 0 x x
  | stay {n x y} : Past n x y → Past (n+1) x y
  | step {n x y} (d : C19Neighbor) :
      Past n (infiniteGeometry.neighbor x d) y → Past (n+1) x y

theorem axis_bound {n : ℕ} {x y : Site} (p : Past n x y) (j : Fin 3) :
    x j - n ≤ y j ∧ y j ≤ x j + n := by
  induction p with
  | here => simp
  | stay _ ih => omega
  | @step n x y d _ ih =>
    have bd : ∀ i e, -1 ≤ c19Coord i e ∧ c19Coord i e ≤ 1 := by decide
    have h := bd j d
    change x j + c19Coord j d - n ≤ y j ∧ y j ≤ x j + c19Coord j d + n at ih
    omega

private theorem lap_eq {p q : Site → C3} {x : Site}
    (hc : p x = q x) (hn : ∀ d, p (infiniteGeometry.neighbor x d) =
      q (infiniteGeometry.neighbor x d)) : lap p x = lap q x := by
  funext j
  unfold lap scalarC19Laplacian
  apply Finset.sum_congr rfl
  intro d _
  simp only [hc, hn d]

/-- Both on-site forces and the two spatial terms use the same incoming sites. -/
theorem step_local (h : ℝ) {p q r s : C19Born.Field} {x : Site}
    (hp : cell p x = cell r x) (hq : cell q x = cell s x)
    (hn : ∀ d, cell q (infiniteGeometry.neighbor x d) =
      cell s (infiniteGeometry.neighbor x d)) :
    cell (C19Born.next h p q) x = cell (C19Born.next h r s) x := by
  simp only [cell, Prod.mk.injEq] at hp hq hn
  have a : areaLap q x = areaLap s x := by
    unfold areaLap InfiniteDynamics.W
    apply lap_eq
    · rw [hq.1, hq.2]
    · intro d
      rw [(hn d).1, (hn d).2]
  have c : lap q.chi x = lap s.chi x := lap_eq hq.2 fun d => (hn d).2
  simp only [cell, C19Born.next, gradP, gradC,
    InfiniteDynamics.matterGradient, InfiniteDynamics.regulatorGradient,
    hp.1, hp.2, hq.1, hq.2, a, c]

/-- Agreement of the two starting layers on the entire backward neighborhood. -/
def Initial (n : ℕ) (x : Site) (f g : History) : Prop :=
  ∀ y, Past n x y → cell (f 0) y = cell (g 0) y ∧ cell (f 1) y = cell (g 1) y

theorem layers {h : ℝ} {f g : History} (hf : FreelyEvolves h f)
    (hg : FreelyEvolves h g) (n : ℕ) (x : Site) (hi : Initial n x f g) :
    cell (f n) x = cell (g n) x ∧ cell (f (n + 1)) x = cell (g (n+1)) x := by
  induction n generalizing x with
  | zero => exact hi x (.here x)
  | succ n ih =>
    have c := ih x (fun y p => hi y (.stay p))
    refine ⟨c.2, ?_⟩
    rw [unique_step (hf n) (next_step h _ _), unique_step (hg n) (next_step h _ _)]
    apply step_local h c.1 c.2
    intro d
    exact (ih _ (fun y p => hi y (.step d p))).2

/-- A detector can retain all observations in an arbitrary region through layer n+1. -/
abbrev Trace (n : ℕ) (zone : Set Site) := zone → Fin (n+2) → C3 × C3

/-- Record all samples in the given region through layer n + 1. -/
def traceAt (n : ℕ) (zone : Set Site) (f : History) : Trace n zone :=
  fun x i => cell (f i.val) x.val

theorem trace_eq {h : ℝ} {f g : History} {n : ℕ} {zone : Set Site}
    (hf : FreelyEvolves h f) (hg : FreelyEvolves h g)
    (hi : ∀ x ∈ zone, Initial n x f g) :
    traceAt n zone f = traceAt n zone g := by
  funext x i
  have weaken (k : ℕ) (hk : k ≤ n) : Initial k x.val f g := by
    intro y p
    apply hi x.val x.property y
    clear hi i
    induction hk with
    | refl => exact p
    | step _ ih => exact .stay ih
  unfold traceAt
  cases e : i.val with
  | zero => exact (layers hf hg 0 _ (weaken 0 (Nat.zero_le _))).1
  | succ k => exact (layers hf hg k _ (weaken k (by omega))).2

end C19Bell
