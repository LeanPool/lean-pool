/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.EnergyMeasure
public import LeanPool.LiYau.Form.LocalGamma

/-! # Arclength density on the entire closed domain -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable {T : Atlas X} [MeasurableSpace X] [BorelSpace X]
  {f g : X → ℝ} {K L : ℝ≥0}
local notation "ℓ" => (μH[1] : Measure X)
variable [Nontrivial X] [ProperSpace X] [GeodesicSpace X]
  [IsLocallyFiniteMeasure (μH[1] : Measure X)]

open FormData.IsDirichlet
theorem gamma_core (u : T.form.coreSpace) :
    ∀ᵐ x ∂ℓ, T.dirichlet.gammaCore u x = T.slopeL (T.dirichlet.coreLift u) x ^ 2 := by
  let h := T.dirichlet
  have i := h.gammaCore_integrable u
  have j := (Lp.memLp (T.slopeL (h.coreLift u))).integrable_sq
  have e := h.core_detect (i.sub j) (by
    intro k
    simp only [Pi.sub_apply,sub_mul,integral_sub (test_integrable i k) (test_integrable j k)]
    apply sub_eq_zero.mpr
    exact (h.gammaCore_test T.dominant u k).trans
      ((h.coreMeasure_test u k).symm.trans (core_integral u k)))
  exact e.mono fun _ he => sub_eq_zero.mp he

theorem gamma (a : T.Space) :
    ∀ᵐ x ∂ℓ, T.dirichlet.formGamma T.dominant a x = T.slopeL a x ^ 2 := by
  let h := T.dirichlet
  obtain ⟨f,l⟩ := h.coreLift_seq a
  obtain ⟨p,hp,A⟩ := h.formGamma_subseq T.dominant l
  obtain ⟨q,hq,B⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((T.slopeL.continuous.tendsto a).comp (l.comp hp.tendsto_atTop))).exists_seq_tendsto_ae
  have e (k : ℕ) : ∀ᵐ x ∂ℓ, h.formGamma T.dominant (h.coreLift (f k)) x =
      T.slopeL (h.coreLift (f k)) x ^ 2 :=
    (h.formGamma_core T.dominant (f k)).trans (gamma_core (f k))
  filter_upwards [A,B,ae_all_iff.mpr e] with x u v w
  exact tendsto_nhds_unique_of_eventuallyEq (u.comp hq.tendsto_atTop)
    (v.pow 2) (Eventually.of_forall fun n => w (p (q n)))

theorem local_gamma {a : T.Space} (e : ⇑(T.form.j a) =ᵐ[ℓ] f) :
    ∀ᵐ x ∂ℓ, T.dirichlet.localGamma T.dominant f x = T.slopeL a x ^ 2 := by
  have j := T.dirichlet.localGamma_rep T.dominant (f := f) (u := a) isOpen_univ
    (e.mono fun _ h _ => h)
  rw [Measure.restrict_univ] at j
  exact j.trans (gamma a)

end Atlas
end Tree
end
end LiYau
