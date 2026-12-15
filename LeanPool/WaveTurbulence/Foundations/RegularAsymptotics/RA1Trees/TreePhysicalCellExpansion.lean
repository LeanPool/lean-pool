/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.RA1Trees.TreeKernelReindex
public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.RA1Trees.TreeSourcePhaseBound
public import LeanPool.WaveTurbulence.Foundations.IncohInst.InputProductIdentity
public import LeanPool.WaveTurbulence.Foundations.IncohInst.CosetDecorationIdentity
public import LeanPool.WaveTurbulence.Foundations.RegAsymp.TreeLatticeCellExchange
public import LeanPool.WaveTurbulence.Foundations.Incoh.TreeAugmentedInputBounds

/-! # Exact global original KTstar cell expansion with the temporary root input -/

@[expose] public section
noncomputable section
namespace WaveTurbulence.RegAsymp
open MeasureTheory Incoh IncohInst Links

/-- The literal original squared-Wick and time coefficient, before a profile expansion. -/
def treeOriginalLatticeCoefficient {d : ℕ} (L γ δ : ℝ) (LG : LayeredGarden 1)
    {X : RegChain} (hX : X.DecodesTree LG.garden) (t s : ℝ) (k : Mom d)
    (p : (Fin (X.treeLinks (LG.garden.sig 0)).length × Fin 2) → Fin d → ℤ) : ℂ :=
  ((∏ j, linkWickFactor (p (j,0)) (p (j,1))):ℂ) *
    phaseIntegral L γ δ LG.garden (kDomain LG (fun _ => t) s) s
      (cosetDecoration LG.garden L k (treeDecOfParams hX (0:Fin d → ℤ)
        (fun j => (p (j,0),p (j,1)))).val)

/-- The original source coefficient is bounded uniformly over all lattice decorations. -/
theorem treeOriginalLatticeCoefficient_norm_le {d : ℕ} (L γ δ : ℝ) (LG : LayeredGarden 1)
    {X : RegChain} (hX : X.DecodesTree LG.garden) (h0 : ∀ a, LG.layer a = 0)
    (t s : ℝ) (k : Mom d)
    (p : (Fin (X.treeLinks (LG.garden.sig 0)).length × Fin 2) → Fin d → ℤ) :
    ‖treeOriginalLatticeCoefficient L γ δ LG hX t s k p‖ ≤ 1 := by
  rw [treeOriginalLatticeCoefficient,norm_mul,← Complex.ofReal_prod]
  have hw : ‖(((∏ j, linkWickFactor (p (j,0)) (p (j,1))):ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun j _ => abs_linkWickFactor_le _ _)
  exact (mul_le_mul hw (tree_norm_phaseIntegral_le_one L γ δ LG h0 _ _ _ _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Source input rows recover the original physical kernel, with no analytic exchanges. -/
theorem KTstar_eq_original_lattice_source {d : ℕ} (L γ δ : ℝ) (LG : LayeredGarden 1)
    {X : RegChain} (hX : X.DecodesTree LG.garden) (F : Mom d → ℝ) (t s : ℝ) (k : Mom d) :
    KTstar L γ δ (fun _ => F) LG t s k =
      (coupling d L γ δ:ℂ)^LG.garden.order*LG.garden.zeta*
        ∑' p : (Fin (X.treeLinks (LG.garden.sig 0)).length × Fin 2) → Fin d → ℤ,
          treeOriginalLatticeCoefficient L γ δ LG hX t s k p *
            (treeCarrier hX).sourceLeafWeight (treeInputFunctions LG (fun _ => F)) k
              (fun j i => latticePoint L (p (j,i))) := by
  rw [KTstar_treeLatticeEquiv L γ δ F LG hX]
  congr 1
  apply tsum_congr
  intro p
  rw [tree_sourceLeafWeight_eq hX (fun _ => F) k]
  unfold treeOriginalLatticeCoefficient
  rw [tree_decOfParams_eq_coset hX L k (fun j => (p (j,0),p (j,1)))]

end WaveTurbulence.RegAsymp
