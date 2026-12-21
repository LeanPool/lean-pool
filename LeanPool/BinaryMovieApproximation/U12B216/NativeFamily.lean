/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B216.NativeBox
public import LeanPool.BinaryMovieApproximation.U12B216.WholeTransfer

/-! Wholly native joint completion transfer: initial and proxy laws
are the measured finite stationary competitors, even with varying
state spaces; only their long observations are compared through
finite word convergence. -/

@[expose] public section
namespace U12B216
open Set Filter MeasureTheory A62U12.Path U12B206 U12B209 U12B213
open A62U12.Ideal (Rival rivalSkeleton)
open scoped Topology ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
theorem actual_native_epoch_box (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (Q : Measure (RegularPath X)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (h0 : 0 < h)
    (lq : hiddenLaw (rivalSkeleton (U12B105.retimedRival C h h0)) (Q.map Subtype.val))
    (seed : X) (l r m : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    boxedMean (Q.map (colorFilm d)) l r m G=
      epochMean (P.map (rivalGridWord d h)) h l r m G := by
  have ab : boxLo m<boxHi m := by unfold boxLo boxHi;omega
  have T : ((boxHi m:ℤ):ℝ)-((boxLo m:ℤ):ℝ)=horizon m := by unfold boxHi boxLo horizon;push_cast;ring
  have L : -((boxLo m:ℤ):ℝ)=(m:ℝ) := by simp [boxLo]
  have R : 1-((boxLo m:ℤ):ℝ)=(m:ℝ)+1 := by simp [boxLo];ring
  have e := (native_proxy_unclipped_box C d P Q lp h0 ab lq seed l r mG).symm
  rw [T,L,R] at e
  exact e

open scoped Classical in
theorem actual_native_proxy_mass (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (Q : Measure (RegularPath X)) [IsProbabilityMeasure Q]
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (h0 : 0 < h)
    (lq : hiddenLaw (rivalSkeleton (U12B105.retimedRival C h h0)) (Q.map Subtype.val)) :
    Integrable trueCount (Q.map (colorFilm d)) ∧
      (∫ f,trueCount f ∂Q.map (colorFilm d))=(P.map (rivalGridWord d h)).real ingress/h := by
  have x := actual_color_count_flux _ d Q lq
  have p := proxy_visible_flux C d P lp h0
  exact ⟨x.1,x.2.trans p⟩

open scoped Classical in
/-- Finite-rival version of the robust whole fixed-step comparison.
No assumed completion or arrival law for the target; the native
rivals can have different hidden state spaces. -/
theorem native_family_whole_fixed_step {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)]
    [∀ n, MeasurableSingletonClass (S n)]
    (C : ∀ n, Rival (S n)) (d : ∀ n, S n → Bool) (seed : ∀ n, S n)
    (P : ∀ n, Measure (ℝ → S n)) (Q : ∀ n, Measure (RegularPath (S n)))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (lp : ∀ n, hiddenLaw (rivalSkeleton (C n)) (P n))
    {h : ℝ} (h0 : 0 < h)
    (lq : ∀ n, hiddenLaw (rivalSkeleton (U12B105.retimedRival (C n) h h0))
      ((Q n).map Subtype.val))
    (W : Measure GridWord) [IsProbabilityMeasure W] (st : stationaryGrid W)
    (wc : WordConverges (fun n => (P n).map (rivalGridWord (d n) h)) W)
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    let V (n : ℕ) := (Q n).map (colorFilm (d n))
    Tendsto (fun n=>wholeMean (V n) l r G) atTop
      (𝓝 (⨆ m : ℕ,epochMean W h l r m G)) ∧
    (0<W.real ingress→Tendsto
      (fun n=>wholeMean (V n) l r G/(((P n).map (rivalGridWord (d n) h)).real ingress/h))
        atTop (𝓝 ((⨆ m : ℕ,epochMean W h l r m G)/(W.real ingress/h)))) ∧
    (∀ m : ℕ,0≤(⨆ k : ℕ,epochMean W h l r k G)-epochMean W h l r m G ∧
      (⨆ k : ℕ,epochMean W h l r k G)-epochMean W h l r m G≤
        W.real ingress/h-epochMean W h l r m Set.univ) := by
  dsimp only
  let Pn (n : ℕ) := (P n).map (rivalGridWord (d n) h)
  let V (n : ℕ) := (Q n).map (colorFilm (d n))
  let _ (n : ℕ) : IsProbabilityMeasure (Pn n) := (Measure.isProbabilityMeasure_map_iff
    (rivalGridWord_measurable (d n) h).aemeasurable).mpr inferInstance
  have mass (n : ℕ) := actual_native_proxy_mass (C n) (d n) (P n) (Q n) (lp n) h0 (lq n)
  have box (n m : ℕ) (D : Set (Fin (l+r)→ℝ)) (mD : MeasurableSet D) :
      boxedMean (V n) l r m D=epochMean (Pn n) h l r m D :=
    actual_native_epoch_box (C n) (d n) (P n) (Q n) (lp n) h0 (lq n) (seed n) l r m mD
  exact ⟨whole_proxy_fixed_step Pn W wc st h0 V (fun n=>(mass n).1) l r (fun n=>(mass n).2) box mG,
    fun pos=>whole_proxy_palm_fixed_step Pn W wc st h0 V (fun n=>(mass n).1) l r
      (fun n=>(mass n).2) box pos mG,
    fun m=>fixed_limit_deficiency Pn W wc st h0 V (fun n=>(mass n).1) l r m
      (fun n=>(mass n).2) box mG⟩

end
end U12B216
