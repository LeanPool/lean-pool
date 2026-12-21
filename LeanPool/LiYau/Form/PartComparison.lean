/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartIdeal
public import LeanPool.LiYau.Form.PosPart
public import LeanPool.LiYau.Form.Markov

/-! # Energy comparison for the killed and ambient heat equations -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]


omit [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [μ.Regular] [MetricSpace X] in
theorem cutL2_posPart (i : MeasurableSet U) (v : Lp ℝ 2 μ) :
    cutL2 i (Lp.posPart v) = Lp.posPart (cutL2 i v) := by
  apply Lp.ext
  have t := (ae_restrict_iff_subtype i).mp (ae_restrict_of_ae (s := U) (Lp.coeFn_posPart v))
  filter_upwards [cutL2_ae i (Lp.posPart v),t,cutL2_ae i v,Lp.coeFn_posPart (cutL2 i v)]
    with x hx hy hz he
  rw [hx,he,hz]
  exact hy

include h in
theorem energy_posPart (i : D.j b = Lp.posPart (D.j a)) :
    0 ≤ D.energy a b := by
  have l : LipschitzWith 1 (fun x : ℝ => min x 0) := by
    simpa using (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).min (LipschitzWith.const 0)
  obtain ⟨v,e,k⟩ := h.normal_contraction _ (by simp) l a
  have q : v = a-b := by
    apply h.injective
    rw [map_sub,i]
    apply Lp.ext
    filter_upwards [e,Lp.coeFn_sub (D.j a) (Lp.posPart (D.j a)),Lp.coeFn_posPart (D.j a)]
      with x hx hy hz
    rw [hx,hy,Pi.sub_apply,hz]
    simp only [Function.comp_apply]
    rcases le_total (D.j a x) 0 with j | j <;> simp [j]
  rw [q] at k
  simp [map_sub,h.symm b a] at k
  linarith [h.nonneg b]

variable {s t : ℝ} (o : IsOpen U) (v : Lp ℝ 2 μ)

/-- The squared L² norm of the positive excess of part heat over global heat. -/
def partExcess (h : D.IsDirichlet) (o : IsOpen U) (v : Lp ℝ 2 μ) (t : ℝ) :=
  ‖Lp.posPart (h.partHeat o t (cutL2 o.measurableSet v) - cutL2 o.measurableSet (h.heat t v))‖^2

theorem partExcess_deriv (hv : ∀ᵐ x ∂μ, 0 ≤ v x) (ht : 0 < t) :
    ∃ r ≤ (0:ℝ), HasDerivAt (h.partExcess o v) r t := by
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (subMeasure μ U) := cutL2 o.measurableSet
  let H := h.part_dirichlet o
  obtain ⟨w,⟨a,i,j⟩,q,_⟩ := H.heat_equation ht (L v)
  obtain ⟨z,⟨b,k,l⟩,p,_⟩ := h.heat_equation ht v
  obtain ⟨y,e,d⟩ := h.part_positive (b := b) a.property (by
    rw [k]; exact h.heat_nonneg ht.le v hv)
  let u : D.partSpace U := ⟨y,e⟩
  have c := posPart_deriv (q.sub (L.hasFDerivAt.comp_hasDerivAt t p))
  refine ⟨_,?_,c⟩
  have f : Lp.posPart (H.heat t (L v) - L (h.heat t v)) = (D.part o.measurableSet).j u := by
    change _ = L (D.j y)
    rw [d,cutL2_posPart,map_sub,map_sub,k]
    exact congrArg (fun x => Lp.posPart (x - L (h.heat t v))) i.symm
  rw [Pi.sub_apply, Function.comp_apply, f, map_neg, inner_sub_right, inner_neg_right,
    inner_neg_right, real_inner_comm w, real_inner_comm (L z), ← j]
  have g : inner ℝ (L z) ((D.part o.measurableSet).j u) = D.energy b y :=
    (cutL2_inner o.measurableSet z (D.j y) (part_zero e)).trans (l y).symm
  rw [g]
  have t' := h.energy_posPart d
  rw [map_sub] at t'
  change 0 ≤ D.energy a.val y - D.energy b y at t'
  change 2 * (-D.energy a.val y - -D.energy b y) ≤ 0
  linarith

end IsDirichlet
end
end LiYau.FormData
