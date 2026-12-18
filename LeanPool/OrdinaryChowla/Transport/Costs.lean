/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Budget
public import LeanPool.OrdinaryChowla.Transport.Growth

/-! # Quantitative admissibility of the full factorization list -/

@[expose] public section
noncomputable section
open OAI.Erdos3

namespace Chowla.Transport

namespace Cost

variable {f g : Data → ℕ}

lemma coord (hg : Cost g) (hf : Cost f) :
    Cost (fun u => coordCap u.d (g u) (f u)) := by
  unfold coordCap coordGrid
  simp only [pow_mul]
  exact ((dim.mul hg).mul hf).sup (hg.dim_pow.dim_pow.mul hf)

lemma chart : Cost (fun u => chartHeight u.d u.H) := by
  unfold chartHeight rationalSolveHeight
  simp only [pow_add, pow_mul]
  exact height.sup ((dim.dim_pow.down (fun u => Nat.factorial_le_pow u.d)).mul
    ((height.dim_pow.dim_pow.mul height.dim_pow).dim_pow))

lemma project (hf : Cost f) :
    Cost (fun u => projectionCap u.d u.H (f u)) := chart.coord hf

lemma piece (hf : Cost f) : Cost (fun u => pieceCap u.d u.H (f u)) :=
  height.coord hf.project

lemma step (hf : Cost f) : Cost (fun u => stepCost u.d (f u)) := by
  have h : Cost (fun u => width (f u) (f u)) := by
    apply ((hf.mul hf).add (const 1)).down
    intro u
    apply Nat.ceil_le.mpr
    simp
  exact hf.mul (((const 2).mul h).add (const 1)).dim_pow

lemma affine (hf : Cost f) (s : ℕ) : Cost (fun u => affineCost s (f u)) :=
  ((const ((s + 1) * 2 ^ s)).mul hf).mul (const (4 ^ s))

lemma iterate (T : Data → ℕ → ℕ)
    (ht : ∀ {f : Data → ℕ}, Cost f → Cost (fun u => T u (f u)))
    (hf : Cost f) (n : ℕ) : Cost (fun u => (T u)^[n] (f u)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ht ih

variable (s C K : ℕ)

lemma common : Cost (fun u => commonCost s u.d u.H (productCap C K u.d u.H) u.D) := by
  apply Cost.project
  exact iterate (fun u => advance s u.d u.H (productCap C K u.d u.H))
    (fun hf => (hf.sup (hf.piece.affine s)).product C K) input _

lemma output : Cost (fun u => globalCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  iterate (fun u => combine u.d u.H (commonCost s u.d u.H (productCap C K u.d u.H) u.D)
    (productCap C K u.d u.H))
    (fun hf => ((height.coord (common s C K)).sup hf).product C K) (const 1) _

lemma residual : Cost (fun u => residualCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (input.sup ((output s C K).affine s)).product C K

lemma tests : Cost (fun u => testCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (dim.mul (common s C K)).mul ((((common s C K).step.add (const 1)).pow (length s)).down
    (fun _ => nodes_le _ _))

lemma list : Cost (fun u => listCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (common s C K).step.pow (length s)

end Cost

/-- Uniform bound covering all local, global and residual transport costs. -/
def envelope (s C K d H D : ℕ) :=
  let m := productCap C K d H
  max (max (commonCost s d H m D) (globalCost s d H m D))
    (max (residualCost s d H m D) (max (testCost s d H m D) (listCost s d H m D)))

theorem envelope_bound (s C K : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p : ℝ, 0 ≤ p → ∀ d H D : ℕ, (d : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (D : ℝ) ≤ Real.exp p →
      (envelope s C K d H D : ℝ) ≤ Real.exp ((p + B) ^ B) := by
  have h : Cost (fun u => envelope s C K u.d u.H u.D) :=
    ((Cost.common s C K).sup (Cost.output s C K)).sup ((Cost.residual s C K).sup
      ((Cost.tests s C K).sup (Cost.list s C K)))
  obtain ⟨B, hB, h⟩ := h.bound
  exact ⟨B, hB, fun p hp d H D hd hh hb => h ⟨d, H, D, p, hp, hd, hh, hb⟩⟩

end Chowla.Transport
