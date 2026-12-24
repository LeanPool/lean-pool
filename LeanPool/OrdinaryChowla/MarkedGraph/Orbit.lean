/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Piece
public import LeanPool.OrdinaryChowla.MarkedGraph.Scene
public import LeanPool.OrdinaryChowla.Terminal.Native
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The terminal graph for periodically weighted nilsequences -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open OAI.Erdos3 Direct
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

theorem NativeTest.piece {s d h z : ℕ} {G : Geometry s d} {p : ℝ} {f : Word}
    (ht : NativeTest G h p z f) :
    ∃ u, NativeWord s p u ∧ Piece (exp p) u f := by
  obtain ⟨T, ht⟩ := ht
  obtain ⟨l, r, m, _, _, _, hm, hb, ψ, hper, hunit, he⟩ := ht.data
  exact ⟨fun n => T.eval (fun _ => n), ⟨d, G, T, ht.complexity, ht.norm, rfl⟩,
    l, r, m, hm, hb, ψ, hper, hunit, he⟩

/-- Uniform bounds for a conjugated product on arbitrary affine inputs. -/
def NativeDetector (s : ℕ) : Prop :=
  ∃ c A : ℕ, 2 ≤ A ∧ ∀ {p q : ℝ}, 2 ≤ p → (p + A) ^ A ≤ q →
    ∀ {u v : ℤ → ℂ}, NativeWord s p u → NativeWord s p v →
    ∀ a b x : ℕ, CyclicWitness s c q (productWord u v a b x)

theorem native_graph_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d}
      (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, NativeTest G D.h (log (rate D.x t)) i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k + 2)) := by
  obtain ⟨c, A, hA, hword⟩ := hdet
  let l := max (k + 3) ((t + 2) * A)
  have hA' : 1 ≤ A := by omega
  have hle : t + 1 ≤ (t + 2) * A := by
    have h₁ := Nat.mul_le_mul_left (t + 2) hA'
    omega
  filter_upwards [graph ha hb hB hC j s c k l hs hk (le_max_left _ _),
    log_rad_tendsto.eventually_ge_atTop 2, large_x.eventually (rate_comp (t + 1) A)]
    with D hgraph hr hc
  intro d G V f hv hy hlarge hmodel
  apply hgraph V f hv hy hlarge
  intro a _ b _ i n x
  have hr' : 1 ≤ log (R D.x) := by linarith only [hr]
  have hmon : log (rate D.x t) ≤ log (rate D.x (t + 1)) :=
    Real.log_le_log (rate_pos ..) (rate_mono hr' (by omega))
  have hlow : 2 ≤ log (rate D.x (t + 1)) := by
    rw [rate, Real.log_exp]
    exact hr.trans (le_self_pow₀ hr' (by omega))
  obtain ⟨u, hu, he⟩ := (hmodel i).piece
  obtain ⟨v, hv', he'⟩ := (hmodel n).piece
  apply he.allowed he'
  · apply hword hlow _ (hu.mono hmon) (hv'.mono hmon)
    apply hc.trans
    rw [rate, Real.log_exp]
    exact pow_le_pow_right₀ hr' (le_max_right _ _)
  · intro m
    rw [productWord, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu.bound _)).trans (hv'.bound _)
  · rw [Real.exp_log (rate_pos ..)]
    exact (rate_nat_pow (by simpa using hr) (zero_le_one.trans hr') t).trans
      (rate_mono hr' (hle.trans (le_max_right _ _)))

end Chowla.Terminal
