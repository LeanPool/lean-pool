/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.PairChordSetup
public import LeanPool.BlaschkeLebesgue.Certificates.CenteredPointIntegral

/-! Lower bounds on a retained integration square for every point in a parameter rectangle. -/

@[expose] public noncomputable section

open Set MeasureTheory

namespace BlaschkeLebesgue.Certificates.PairChord

open FixedPoint ProjectiveExpressions ParameterChord

/-- Bilinearly interpolate the four dyadic corner values using the two normalized parameters. -/
def interpolated (p : ℕ) (s t : ℝ) (v : Corners ℤ) : ℝ :=
  bilinear s t (value p v.ll) (value p v.lh) (value p v.hl) (value p v.hh)

theorem lower_sound {p : ℕ} {pr : Prepared} {AS TS U V Um Vm half area : Interval}
    {al ah tl th u v ms mt h : ℝ} {out : Corners ℤ}
    (hc : lower p pr U V Um Vm half area = some out) (cfg : PreparedOK p pr AS TS al ah tl th)
    (haOrder : al ≤ ah) (htOrder : tl ≤ th) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1)
    (hU : ∀ s ∈ Icc (ms - h) (ms + h), U.Contains p s) (hV : ∀ t ∈ Icc (mt - h) (mt + h),
      V.Contains p t)
    (hUm : Um.Contains p ms) (hVm : Vm.Contains p mt) (hhalf : half.Contains p h)
    (harea : area.Contains p (4 * h * h)) (hh : 0 ≤ h)
    (hcell : Icc (ms - h) (ms + h) ×ˢ Icc (mt - h) (mt + h) ⊆ Icc 0 1 ×ˢ Icc 0 1)
    (ha : 0 ≤ blend u al ah * (1 - blend v tl th))
    (hchi : |Completion.obliquity (blend u al ah * (1 - blend v tl th)) (blend u al ah * blend v tl
      th)| < 1) :
    interpolated p u v out ≤ ∫ s in (ms - h)..(ms + h), ∫ t in (mt - h)..(mt + h),
      Completion.unitSquareDensity (blend u al ah * (1 - blend v tl th)) (blend u al ah * blend v
        tl th)
        s t := by
  simp only [lower, Option.bind_eq_some_iff] at hc
  obtain ⟨js,hjs,jt,hjt,mid,hmid,hc⟩ := hc
  split_ifs at hc with hret
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨ja,hja,jp,hjp,vll,hll,vlh,hlh,vhl,hhl,vhh,hhh,rfl⟩ := hc
    let A := blend u al ah
    let T := blend v tl th
    let f := fun A T ↦ smooth A T ms mt
    let ma := value p (max 0 ja.V.dd.hi)
    let mp := value p (max 0 jp.V.dd.hi)
    let sp := h^2 / 6 * (value p js.V.dd.absMax + value p jt.V.dd.absMax)
    let ea := (ah - al)^2 / 8 * ma
    let ep := (th - tl)^2 / 8 * mp
    have hAI := cfg.totals A (blend_mem hu haOrder)
    have hTI := cfg.fractions T (blend_mem hv htOrder)
    have hax := directed_chord (dir := true) (fixed := T) haOrder hu cfg.total hja
      (fun z hz ↦ cfg.totals z hz) (fun _ _ ↦ hTI) hUm hVm
    have htx (x : ℝ) (hx : x ∈ Icc al ah) := directed_chord (dir := false) (fixed := x) htOrder hv
      cfg.fraction hjp
      (fun _ _ ↦ cfg.totals x hx) (fun z hz ↦ cfg.fractions z hz) hUm hVm
    have hx : blend u (f al T) (f ah T) - ea ≤ f A T := by
      convert hax using 1 <;> simp only [A,T,f,ea,ma,axisA,axisB,ite_true]; ring
    have hy (x : ℝ) (hx : x ∈ Icc al ah) : blend v (f x tl) (f x th) - ep ≤ f x T := by
      convert htx x hx using 1 <;> simp only [T,f,ep,mp,axisA,axisB,ite_false,Bool.false_eq_true];
        ring
    have hbox := rectangle_lower hu hx (hy _ ⟨le_rfl,haOrder⟩) (hy _ ⟨haOrder,le_rfl⟩)
    have hp := path_params_values cfg.total (Jet.contains_var hAI) (Jet.contains_const hTI)
    have hquad := CenteredProjective.retained_quadrature_lower hjs hjt hmid hret hp
      hU hV hUm hVm hhalf ha hchi hh hcell
    have hsp : (f A T - sp) * (4 * h * h) ≤ 4 * h * h * max
        (f A T - value p js.V.dd.absMax * h^2 / 6 - value p jt.V.dd.absMax * h^2 / 6) 0 := by
      rw [mul_comm _ (4 * h * h)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (le_of_eq (by dsimp [f, smooth, sp]; ring)).trans (le_max_left _ _)
    have herr := errorBound_sound js.V.dd jt.V.dd ja.V.dd jp.V.dd hhalf cfg.totalFactor
      cfg.fractionFactor
    have ll := cornerValue_le hll cfg.ll hUm hVm herr harea
    have lh := cornerValue_le hlh cfg.lh hUm hVm herr harea
    have hl := cornerValue_le hhl cfg.hl hUm hVm herr harea
    have hr := cornerValue_le hhh cfg.hh hUm hVm herr harea
    have hc := blend_mono hu (blend_mono hv ll lh) (blend_mono hv hl hr)
    change interpolated p u v _ ≤ _
    apply le_trans hc
    apply le_trans _ (hsp.trans hquad)
    change blend u (blend v ((f al tl - (sp + ea + ep)) * (4 * h * h)) ((f al th - (sp + ea + ep))
      * (4 * h * h)))
      (blend v ((f ah tl - (sp + ea + ep)) * (4 * h * h)) ((f ah th - (sp + ea + ep)) * (4 * h *
        h))) ≤ (f A T - sp) * (4 * h * h)
    have h := mul_le_mul_of_nonneg_right (show bilinear u v (f al tl) (f al th) (f ah tl) (f ah th)
      -
      (sp + ea + ep) ≤ f A T - sp by linarith only [hbox]) (show 0 ≤ 4 * h * h by positivity)
    convert h using 1
    unfold bilinear blend
    ring

end BlaschkeLebesgue.Certificates.PairChord
