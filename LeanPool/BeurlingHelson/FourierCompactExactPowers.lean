/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactUncountable
public import LeanPool.BeurlingHelson.FourierCompactSeries
public import LeanPool.BeurlingHelson.FourierCompactActualPowers
public import LeanPool.BeurlingHelson.FourierCompactPowerRoot
public import LeanPool.BeurlingHelson.FourierCompactHaar
public import LeanPool.BeurlingHelson.FourierNativeCompact

/-! # Exact phase representations and powers on compact groups -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactExactPowers
open UnitAddTorus FourierCompactUncountable FourierCompactPhaseTransfer FourierCompactSeries
open FourierCompactActualPowers FourierCompactApproximation FourierCompactPowerRoot
    FourierCompactPowerScale
open FourierHitCover FourierDiagonalInduction FourierM8Exponent FourierNearUnitMain
variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [PreconnectedSpace G] [AddCommGroup Γ]

omit [IsTopologicalAddGroup G] [CompactSpace G] [PreconnectedSpace G] in
/-- The unimodular function `f` regarded as a continuous `Circle`-valued map on `Multiplicative G`.
-/
def asCircle (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1) : C(Multiplicative G,Circle) :=
  ⟨fun x=>⟨f (Multiplicative.toAdd x),(mem_sphere_zero_iff_norm).2 (hu _)⟩,
    f.continuous.subtype_mk _⟩

/-- Every admitted signed integer power of a genuine noncharacter on an
arbitrary compact connected abelian group, from its actual absolutely
summable character series. No dual separation, countability, or supplied
phase decomposition, and no additive pi defect correction. -/
theorem compact_exact_every_admitted_power (χf : Γ →+ (G →+ UnitAddCircle))
    (hi : Function.Injective χf) (hc : ∀ γ, Continuous (χf γ))
    (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
    (hna : ¬∃ (a:Circle) (ψ:Multiplicative G→*Circle),∀ x,asCircle f hu x=a*ψ x)
    (c : ℤ → Γ → ℂ) (admissible : ℤ → Prop)
    (hs : ∀ n, admissible n → Summable (fun γ => ‖c n γ‖))
    (he : ∀ n, admissible n → ∀ x, compactIntPower f hu n x = ∑' γ, c n γ * charMap χf hc γ x) :
    ∃ D>0,∀ n:ℤ,admissible n→Real.exp 1≤Real.log (2+|(n:ℝ)| *D)→
      Real.log (2+|(n:ℝ)| *D)/(4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| *D)))^2)
      ≤(∑' γ,‖c n γ‖)^8 := by
  classical
  let : Module.IsTorsionFree ℤ Γ := connected_character_torsion_free χf hi hc
  let : PreconnectedSpace (Multiplicative G):=inferInstanceAs (PreconnectedSpace G)
  let : CompactSpace (Multiplicative G):=inferInstanceAs (CompactSpace G)
  let M : ℤ→ℝ := fun n=>∑' γ,‖c n γ‖
  let F := asCircle f hu
  have hM (n:ℤ) (ha:admissible n):1≤M n:=compact_series_mass_ge_one χf hc (compactIntPower f hu n)
    (compactIntPower_norm f hu n) (c n) (hs n ha) (he n ha)
  have hBound (n:ℤ) (ha:admissible n) :
      ∃ (Q:C(Multiplicative G,ℝ)) (ψ:Multiplicative G→*Circle),
        (∀ x,F x^n=Circle.exp (Q x)*ψ x) ∧
        ∀ x y,Real.log (2+|Q x-Q y|)≤realLineConstant*(M n)^8*(Real.log (2*M n))^2 := by
    obtain ⟨P,k,hP,_⟩:=compact_actual_series_phase_transfer χf hi hc
      (compactIntPower f hu n) (compactIntPower_norm f hu n) (c n) (hs n ha) (he n ha)
    let Q : C(Multiplicative G,ℝ):=⟨fun x=>P (Multiplicative.toAdd x),P.continuous⟩
    refine ⟨Q,asCircleChar χf k,?_,?_⟩
    · intro x
      apply Subtype.ext
      rw [Circle.coe_zpow]
      exact hP (Multiplicative.toAdd x)
    · have hne (x:G):|‖compactIntPower f hu n x‖-1|≤tolerance (M n):=by
        rw [compactIntPower_norm,sub_self,abs_zero]
        exact (tolerance_pos _).le
      have hPhase (x:G) : compactIntPower f hu n x/(‖compactIntPower f hu n x‖:ℂ)=
          (Circle.exp (P x):ℂ)*(AddCircle.toCircle (χf k x):Circle) :=by
        rw [compactIntPower_norm,Complex.ofReal_one,div_one]
        exact hP x
      have hh:=compact_phase_oscillation_all_characters χf hi hc (c n) (hs n ha)
        (compactIntPower f hu n) (he n ha) (M n) (hM n ha) le_rfl hne P k hPhase
      intro x y
      exact hh (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  by_cases h : ∃ n:ℤ,n≠0∧admissible n
  · obtain ⟨n,hn,ha⟩:=h
    obtain ⟨Q,χ,hQ,_⟩:=hBound n ha
    obtain ⟨P,ψ,hP⟩:=extract_character_phase_root F n hn Q χ hQ
    have hnc : ∃ x y,P x≠P y := by
      by_contra! h
      apply hna
      exact ⟨Circle.exp (P 1),ψ,fun x=>by change F x=_;rw [hP,h x 1]⟩
    obtain ⟨x,y,hxy⟩:=hnc
    refine ⟨|P x-P y|,abs_pos.mpr (sub_ne_zero.mpr hxy),?_⟩
    intro n ha hLarge
    obtain ⟨Q,χ,hQ,hosc⟩:=hBound n ha
    have H:=hosc x y
    rw [integer_phase_pair_scale F P Q ψ χ n hP hQ x y] at H
    exact invert_m8 _ _ _ (hM n ha) realLineConstant_ge_one hLarge H
  · refine ⟨1,by norm_num,?_⟩
    intro n ha hLarge
    have hn:n=0:=by by_contra hn;exact h ⟨n,hn,ha⟩
    simp [hn] at hLarge
    have H:=Real.log_lt_sub_one_of_pos (show (0:ℝ)<2 by norm_num) (by norm_num : (2:ℝ)≠1)
    have H':1<Real.exp 1:=Real.one_lt_exp_iff.mpr zero_lt_one
    linarith

/-- Actual full-dual near-unit series, with phase decomposition obtained from
a finite approximation and the exact continuous-measure bound applied to
the entire original series. No additive pi defect loss. -/
theorem native_nearunit_exact_phase (f : C(G, ℂ))
    (c : FourierNativeCompact.Characters G → ℂ) (hs : Summable (fun γ => ‖c γ‖))
    (he : ∀ x, f x = ∑' γ, c γ * (AddCircle.toCircle (γ x) : ℂ))
    (M : ℝ) (hM : 1 ≤ M) (hMass : (∑' γ, ‖c γ‖) ≤ M)
    (hne : ∀ x, |‖f x‖ - 1| ≤ tolerance M / 2) :
    ∃ (P:C(G,ℝ)) (k:FourierNativeCompact.Characters G),
      (∀ x,f x/(‖f x‖:ℂ)=phaseExp (P x)*(AddCircle.toCircle (k x):ℂ)) ∧
      ∀ x y,Real.log (2+|P x-P y|)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  obtain ⟨P,k,hP,_⟩:=FourierNativeCompact.native_compact_nearunit_series_phase_transfer f c hs he M
      hM hMass hne
  refine ⟨P,k,hP,?_⟩
  exact compact_phase_oscillation_all_characters FourierNativeCompact.forget
      FourierNativeCompact.forget_inj
    FourierNativeCompact.forget_continuous c hs f he M hM hMass
    (fun x=>(hne x).trans (by linarith [tolerance_pos M])) P k hP


variable [MeasurableSpace G] [BorelSpace G]

/-- Literal normalized Haar Fourier norm version for a point-separating
character family. The absolutely summable expansion is now a theorem,
not an assumption. -/
theorem compact_exact_every_haar_power (χf : Γ →+ (G →+ UnitAddCircle))
    (hi : Function.Injective χf) (hc : ∀ γ, Continuous (χf γ))
    (hsep : ∀ x y:G,x≠y→∃ γ,χf γ x≠χf γ y)
    (f:C(G,ℂ)) (hu:∀ x,‖f x‖=1)
    (hna:¬∃ (a:Circle) (ψ:Multiplicative G→*Circle),∀ x,asCircle f hu x=a*ψ x) :
    ∃ D>0,∀ n:ℤ,
      Summable (fun γ=>‖FourierCompactHaar.haarCoeff χf hc (compactIntPower f hu n) γ‖) →
      Real.exp 1≤Real.log (2+|(n:ℝ)| *D) →
      Real.log (2+|(n:ℝ)| *D)/(4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| *D)))^2)
      ≤(∑' γ,‖FourierCompactHaar.haarCoeff χf hc (compactIntPower f hu n) γ‖)^8 := by
  let c:ℤ→Γ→ℂ:=fun n=>FourierCompactHaar.haarCoeff χf hc (compactIntPower f hu n)
  let admissible:ℤ→Prop:=fun n=>Summable (fun γ=>‖c n γ‖)
  exact compact_exact_every_admitted_power χf hi hc f hu hna c admissible (fun _ h=>h)
    (fun n ha x=>FourierCompactHaar.haar_series_pointwise χf hc hi hsep (compactIntPower f hu n) ha
        x)

/-- Actual full continuous additive dual, with no abstract family premise.
Only point separation is explicit in the Haar-coefficient route. -/
theorem native_compact_exact_every_haar_power
    (hsep : ∀ x y:G,x≠y→∃ γ:FourierNativeCompact.Characters G,γ x≠γ y)
    (f:C(G,ℂ)) (hu:∀ x,‖f x‖=1)
    (hna:¬∃ (a:Circle) (ψ:Multiplicative G→*Circle),∀ x,asCircle f hu x=a*ψ x) :
    ∃ D>0,∀ n:ℤ,
      Summable (fun γ=>‖FourierCompactHaar.haarCoeff FourierNativeCompact.forget
          FourierNativeCompact.forget_continuous (compactIntPower f hu n) γ‖) →
      Real.exp 1≤Real.log (2+|(n:ℝ)| *D) →
      Real.log (2+|(n:ℝ)| *D)/(4*realLineConstant*(Real.log (Real.log (2+|(n:ℝ)| *D)))^2)
      ≤(∑' γ,‖FourierCompactHaar.haarCoeff FourierNativeCompact.forget
          FourierNativeCompact.forget_continuous (compactIntPower f hu n) γ‖)^8 :=
  compact_exact_every_haar_power FourierNativeCompact.forget FourierNativeCompact.forget_inj
    FourierNativeCompact.forget_continuous hsep f hu hna

end FourierCompactExactPowers

end
end FourierBank
