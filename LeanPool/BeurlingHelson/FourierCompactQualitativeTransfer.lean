/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierTorusDecomposition

/-! # Qualitative transfer from torus approximations -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactQualitativeTransfer
open UnitAddTorus MeasureTheory FourierHitCover FourierNearUnitMain FourierDiagonalInduction
open FourierTorusDecomposition
open scoped ComplexConjugate BigOperators ENNReal
/-- The unit circle carries its normalized Haar measure. -/
local instance haarMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {G : Type*} [TopologicalSpace G]

theorem close_torus_phase_decomposition (r : ℕ)
    (ev : C(G, UnitAddTorus (Fin r))) (hev : Function.Surjective ev)
    (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
    (g : C(UnitAddTorus (Fin r), ℂ))
    (hclose : ∀ x, ‖f x - g (ev x)‖ ≤ 1 / 4) :
    ∃ (P : C(G,ℝ)) (k : Fin r→ℤ),
      ∀ x,f x=phaseExp (P x)*mFourier k (ev x) := by
  have hnear (z : UnitAddTorus (Fin r)) : |‖g z‖-1|≤(1/4:ℝ) := by
    obtain ⟨x,rfl⟩:=hev z
    have hh := norm_sub_norm_le (g (ev x)) (f x)
    rw [hu,norm_sub_rev] at hh
    have hh' := norm_sub_norm_le (f x) (g (ev x))
    rw [hu] at hh'
    exact abs_le.mpr ⟨by linarith [hh',hclose x],hh.trans (hclose x)⟩
  have hg (z : UnitAddTorus (Fin r)) : g z≠0 := by
    intro he
    have hh := abs_le.mp (hnear z)
    simp [he] at hh
    linarith
  obtain ⟨Q,k,hQ⟩:=normalized_torus_winding_decomposition g hg
  let h : G→ℂ := fun x=>g (ev x)
  have hh (x : G) : |‖h x‖-1|≤(1/4:ℝ) := hnear (ev x)
  have hnz (x : G) : h x≠0 := by
    intro he
    have hb := abs_le.mp (hh x)
    simp [he] at hb
    linarith
  let z : G→ℂ := fun x=>f x*conj (h x)
  have hzc : Continuous z :=
      f.continuous.mul (Complex.continuous_conj.comp (g.continuous.comp ev.continuous))
  have hzclose (x : G) : ‖z x-1‖≤(1/4:ℝ) := by
    have hF : f x*conj (f x)=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu];norm_num
    have he : z x-1=f x*conj (h x-f x) := by
      unfold z
      rw [map_sub,mul_sub,hF]
    rw [he,norm_mul,hu,one_mul,Complex.norm_conj,norm_sub_rev]
    exact hclose x
  have hzre (x : G) : 0<(z x).re := by
    have hb := Complex.abs_re_le_norm (z x-1)
    simp only [Complex.sub_re,Complex.one_re] at hb
    have H := abs_le.mp (hb.trans (hzclose x))
    linarith
  let E : C(G,ℝ) := ⟨fun x=>(z x).arg, continuous_iff_continuousAt.mpr
    (fun x=>(Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hzre x)))).comp
        hzc.continuousAt)⟩
  have hphase (x : G) : phaseExp (E x)*(h x/(‖h x‖:ℂ))=f x := by
    have hn : (‖h x‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr (hnz x)
    have hzNorm : ‖z x‖=‖h x‖ := by unfold z;rw [norm_mul,hu,one_mul,Complex.norm_conj]
    have hp := Complex.norm_mul_exp_arg_mul_I (z x)
    rw [hzNorm] at hp
    change (‖h x‖:ℂ)*phaseExp (E x)=z x at hp
    have he : phaseExp (E x)=z x/(‖h x‖:ℂ) := (eq_div_iff hn).mpr (by rw [mul_comm];exact hp)
    rw [he]
    unfold z
    have hprod : conj (h x)*h x=(‖h x‖:ℂ)^2 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;ring
    field_simp
    calc
      _=f x*(conj (h x)*h x):=by ring
      _=_:=by rw [hprod]
  let P : C(G,ℝ) := Q.comp ev + E
  refine ⟨P,k,?_⟩
  · intro x
    have hEq := (hQ (ev x))
    change h x/(‖h x‖:ℂ)=phaseExp (Q (ev x))*mFourier k (ev x) at hEq
    have he := hphase x
    rw [hEq] at he
    change f x=phaseExp (Q (ev x)+E x)*mFourier k (ev x)
    unfold phaseExp
    push_cast
    rw [add_mul,Complex.exp_add]
    unfold phaseExp at he
    rw [←he]
    ring

end FourierCompactQualitativeTransfer

end
end FourierBank
