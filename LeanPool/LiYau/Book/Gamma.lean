/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Density
public import LeanPool.LiYau.Form.LocalGamma

/-! # Identification of the carré du champ on the whole closed domain -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
open FormData.IsDirichlet
variable [NeZero N]

theorem gamma_lip (a : Space N d) (m : a.val ∈ core N d) :
    ∀ᵐ x ∂μ N d, (dirichlet N d).formGamma (dominant N d) a x = ‖slopeL N d a x‖ ^ 2 := by
  obtain ⟨u,K,l,rfl⟩ := realize a m
  apply ((dirichlet N d).formGamma_core (dominant N d) u).trans
  unfold gammaCore
  rw [measure_eq u l]
  have i := (Lp.memLp (slopeL N d ((dirichlet N d).coreLift u))).norm.integrable_sq
  filter_upwards [Measure.rnDeriv_withDensity₀ _ i.aemeasurable.ennreal_ofReal] with x hx
  rw [hx,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem gamma (a : Space N d) :
    ∀ᵐ x ∂μ N d, (dirichlet N d).formGamma (dominant N d) a x = ‖slopeL N d a x‖ ^ 2 := by
  obtain ⟨f,m,l⟩ := seq a
  obtain ⟨p,hp,A⟩ := (dirichlet N d).formGamma_subseq (dominant N d) l
  obtain ⟨q,hq,B⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((slopeL N d).continuous.tendsto a).comp (l.comp hp.tendsto_atTop))).exists_seq_tendsto_ae
  filter_upwards [A,B,ae_all_iff.mpr (fun n => gamma_lip (f n) (m n))] with x u v w
  exact tendsto_nhds_unique_of_eventuallyEq (u.comp hq.tendsto_atTop)
    (v.norm.pow 2) (Eventually.of_forall fun n => w (p (q n)))

theorem local_gamma {a : Space N d} (e : ⇑((form N d).j a) =ᵐ[μ N d] f) :
    ∀ᵐ x ∂μ N d, (dirichlet N d).localGamma (dominant N d) f x = ‖slopeL N d a x‖ ^ 2 := by
  have j := (dirichlet N d).localGamma_rep (dominant N d) (f := f) (u := a) isOpen_univ
    (e.mono fun _ h _ => h)
  rw [Measure.restrict_univ] at j
  exact j.trans (gamma a)

end
end LiYau.Book
