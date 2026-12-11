/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.PairChordInterpolation

/-! Containment of the rectangle parameters, curvature allowances and endpoint densities. -/

@[expose] public noncomputable section

open Set

namespace BlaschkeLebesgue.Certificates.PairChord

open FixedPoint ProjectiveExpressions ParameterChord

/-- Certificate that the prepared data comes from the parameter rectangle and its four corners. -/
structure PreparedOK (p : ℕ) (pr : Prepared) (A T : Interval) (a₀ a₁ t₀ t₁ : ℝ) : Prop where
  total : pathParams p (Jet.var p A) (Jet.const p T) = some pr.alongTotal
  fraction : pathParams p (Jet.const p A) (Jet.var p T) = some pr.alongFraction
  totals : ∀ x ∈ Icc a₀ a₁, A.Contains p x
  fractions : ∀ y ∈ Icc t₀ t₁, T.Contains p y
  ll : pr.corners.ll.Rel (fun I z ↦ I.Contains p z) (realParams (a₀*(1-t₀)) (a₀*t₀))
  lh : pr.corners.lh.Rel (fun I z ↦ I.Contains p z) (realParams (a₀*(1-t₁)) (a₀*t₁))
  hl : pr.corners.hl.Rel (fun I z ↦ I.Contains p z) (realParams (a₁*(1-t₀)) (a₁*t₀))
  hh : pr.corners.hh.Rel (fun I z ↦ I.Contains p z) (realParams (a₁*(1-t₁)) (a₁*t₁))
  totalFactor : pr.totalFactor.Contains p ((a₁-a₀)^2/8)
  fractionFactor : pr.fractionFactor.Contains p ((t₁-t₀)^2/8)

theorem factor_sound {p : ℕ} {A B : Interval} {a b : ℝ} (ha : A.Contains p a) (hb : B.Contains p b)
    :
    (factor p A B).Contains p ((b-a)^2/8) := by
  have height : (Interval.integer p 8).Contains p (8:ℝ) := by
    exact_mod_cast Interval.contains_integer p 8
  apply Interval.contains_div (Interval.contains_sq (Interval.contains_sub hb ha)) height
  simp [Interval.invCheck, Interval.integer, scale]

theorem prepare_sound {p : ℕ} {A₀ A₁ T₀ T₁ : Interval} {pr : Prepared} {a₀ a₁ t₀ t₁ : ℝ}
    (hc : prepare p A₀ A₁ T₀ T₁ = some pr)
    (ha₀ : A₀.Contains p a₀) (ha₁ : A₁.Contains p a₁) (ht₀ : T₀.Contains p t₀) (ht₁ : T₁.Contains p
      t₁) :
    PreparedOK p pr (Interval.span A₀ A₁) (Interval.span T₀ T₁) a₀ a₁ t₀ t₁ := by
  simp only [prepare, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨pa,hpa,pt,hpt,ll,hll,lh,hlh,hl,hhl,hh,hhh,rfl⟩ := hc
  exact ⟨hpa,hpt, (fun _ hx ↦ Interval.contains_span ha₀ ha₁ hx.1 hx.2),
    (fun _ hy ↦ Interval.contains_span ht₀ ht₁ hy.1 hy.2),
    cornerParams_sound hll ha₀ ht₀, cornerParams_sound hlh ha₀ ht₁,
    cornerParams_sound hhl ha₁ ht₀, cornerParams_sound hhh ha₁ ht₁, factor_sound ha₀ ha₁,
      factor_sound ht₀ ht₁⟩

theorem singleton_contains (p : ℕ) (v : ℤ) : (singleton v).Contains p (value p v) := ⟨le_rfl,le_rfl⟩

theorem errorBound_sound {p : ℕ} {half fa ft : Interval} (sx sy pa pt : Interval) {h A T : ℝ}
    (hh : half.Contains p h) (ha : fa.Contains p A) (ht : ft.Contains p T) :
    (errorBound p half fa ft sx sy pa pt).Contains p
      (h^2/6*(value p sx.absMax+value p sy.absMax) + A*value p (max 0 pa.hi) + T*value p (max 0
        pt.hi)) := by
  have h6 : (Interval.integer p 6).Contains p (6:ℝ) := by
    exact_mod_cast Interval.contains_integer p 6
  have hs := Interval.contains_div (Interval.contains_sq hh) h6
    (show (Interval.integer p 6).invCheck = true by simp [Interval.invCheck, Interval.integer,
      scale])
  have hsp := singleton_contains p (sx.absMax + sy.absMax)
  rw [value_add] at hsp
  exact Interval.contains_add (Interval.contains_add (Interval.contains_mul hs hsp)
    (Interval.contains_mul ha (singleton_contains p _))) (Interval.contains_mul ht
      (singleton_contains p _))

theorem cornerValue_le {p : ℕ} {err area U V : Interval} {par : Params Interval} {z : ℤ}
    {A T ms mt E ar : ℝ} (h : cornerValue p err area U V par = some z)
    (hp : par.Rel (fun I x ↦ I.Contains p x) (realParams (A * (1 - T)) (A * T)))
    (hu : U.Contains p ms) (hv : V.Contains p mt) (he : err.Contains p E) (har : area.Contains p
      ar) :
    value p z ≤ (smooth A T ms mt - E) * ar := by
  obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (Interval.contains_mul (Interval.contains_sub (valuesInterval_sound hm hp hu hv).2.2 he)
      har).1

end BlaschkeLebesgue.Certificates.PairChord
