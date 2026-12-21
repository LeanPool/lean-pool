/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Polynomial
public import LeanPool.OrdinaryChowla.MarkedGraph.Piece
public import LeanPool.OrdinaryChowla.MarkedGraph.Scene
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Abelian terminal graphs -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Sieve
open Polynomial (natDegree_sub_le eval_sub eval_comp eval_add eval_mul eval_C eval_X)
open scoped Polynomial

private def phase (P : ℝ[X]) (n : ℤ) : ℂ := ePhase (P.eval n)

private theorem polynomial_piece {P : ℝ[X]} {f : Word} {d h z : ℕ} {T : ℝ}
    (hf : Abelian.Test d h z T P f) :
    Piece T (phase P) f := by
  obtain ⟨l, r, m, _, _, _, hm, hb, ψ, hper, hunit, he⟩ := hf.data
  exact ⟨l, r, m, hm, hb, ψ, hper, hunit, fun i => by simpa [phase] using he i⟩

private theorem product_poly {P G : ℝ[X]} {d : ℕ} (hp : P.natDegree ≤ d)
    (hg : G.natDegree ≤ d) (q p x : ℕ) :
    ∃ F : ℝ[X], F.natDegree ≤ d ∧ productWord (phase P) (phase G) p q x = phase F := by
  let L (a : ℕ) : ℝ[X] := Polynomial.C (a : ℝ) * Polynomial.X + Polynomial.C ((a * x : ℕ) : ℝ)
  refine ⟨G.comp (L p) - P.comp (L q), (natDegree_sub_le _ _).trans
    (max_le (Abelian.degree_affine hg _ _) (Abelian.degree_affine hp _ _)), ?_⟩
  funext n
  simp only [phase, productWord, L, eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, ePhase_sub]
  rw [mul_comm]

theorem abelian_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d k t : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, ∃ F, Abelian.Test d D.h i.val (rate D.x t) F (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k + 2)) := by
  obtain ⟨c, _, hpoly⟩ := exists_cyclic_poly d hd
  let l := max (k + 3) (t + 1)
  filter_upwards [graph ha hb hB hC j d c k l hd hk (le_max_left _ _),
    log_rad_tendsto.eventually_ge_atTop 2] with D hgraph hr
  intro V f hv hy hlarge hmodel
  apply hgraph V f hv hy hlarge
  intro a _ b _ i n x
  obtain ⟨P, hP⟩ := hmodel i
  obtain ⟨G, hG⟩ := hmodel n
  obtain ⟨F, hF, hprod⟩ := product_poly hP.degree hG.degree b a x
  have hr' : 1 ≤ log (R D.x) := by linarith only [hr]
  apply (polynomial_piece hP).allowed (polynomial_piece hG)
  · rw [hprod]
    exact hpoly _ (pow_nonneg (zero_le_one.trans hr') _) _ hF
  · rw [hprod]
    exact fun n => (norm_ePhase _).le
  · exact (rate_nat_pow (by simpa using hr) (zero_le_one.trans hr') t).trans
      (rate_mono hr' (le_max_right _ _))

end Chowla.Terminal
