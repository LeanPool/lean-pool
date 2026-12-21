/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B216.NativeFamily
public import LeanPool.BinaryMovieApproximation.U12B216.TargetCompletion
public import LeanPool.BinaryMovieApproximation.U12B213.TargetSwap

/-! The native unselected deficiency, the exact bounded physical cut
comparison, and proper finite adjacent visits give whole target
transfer in the prescribed successive order. -/

@[expose] public section
namespace U12B216
open Set Filter MeasureTheory A62U12.Path U12B206 U12B209 U12B213 U12B136 U12B143 U12B176
open A62U12.Ideal (Rival rivalSkeleton)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
theorem target_epoch_box (P : Measure Film) [IsProbabilityMeasure P]
    (st : lineStationary P) (fin : Integrable trueCount P) (l r m : ℕ)
    {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G)
    (zero : (∫ f, fullNativeMarks l r (frontier G) f ∂P) = 0) :
    Tendsto (fun j=>epochMean (P.map (sample (mesh j))) (mesh j) l r m G)
      atTop (𝓝 (boxedMean P l r m G)) := by
  have ab : boxLo m<boxHi m := by unfold boxLo boxHi;omega
  have T : ((boxHi m:ℤ):ℝ)-((boxLo m:ℤ):ℝ)=horizon m := by unfold boxHi boxLo horizon;push_cast;ring
  have L : -((boxLo m:ℤ):ℝ)=(m:ℝ) := by simp [boxLo]
  have R : 1-((boxLo m:ℤ):ℝ)=(m:ℝ)+1 := by simp [boxLo];ring
  have e := native_timed_target_expectation P st fin ab l r mG
    (boundary_zero_gives_local P fin l r G zero m)
  rw [T,L,R] at e
  exact e

open scoped Classical in
theorem whole_dyadic_target_transfer (P : Measure Film) [IsProbabilityMeasure P]
    (st : lineStationary P) (fin : Integrable trueCount P) (l r : ℕ)
    (proper : ∀ᵐ f ∂P, properPackets f l r)
    {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G)
    (zero : (∫ f, fullNativeMarks l r (frontier G) f ∂P) = 0)
    (deficiency : ∀ j m : ℕ,
      let W := P.map (sample (mesh j))
      let T := ⨆ k : ℕ,epochMean W (mesh j) l r k G
      0≤T-epochMean W (mesh j) l r m G ∧ T-epochMean W (mesh j) l r m G≤
        W.real ingress/mesh j-epochMean W (mesh j) l r m Set.univ) :
    Tendsto (fun j=>⨆ m : ℕ,epochMean (P.map (sample (mesh j))) (mesh j) l r m G)
      atTop (𝓝 (wholeMean P l r G)) := by
  let W (j : ℕ) := P.map (sample (mesh j))
  let A (j : ℕ) := ⨆ k : ℕ,epochMean (W j) (mesh j) l r k G
  let ρ := ∫ f,trueCount f ∂P
  let β := wholeMean P l r G
  have mass : Tendsto (fun j=>(W j).real ingress/mesh j) atTop (𝓝 ρ) :=
    native_dyadic_intensity P st fin
  have all : (∫ f,fullNativeMarks l r (frontier (Set.univ : Set (Fin (l+r)→ℝ))) f ∂P)=0 := by
    rw [frontier_univ]
    have e (f : Film) : fullNativeMarks l r (∅ : Set (Fin (l+r)→ℝ)) f=0 := by
      have E := full_mark_add_complement l r (∅ : Set (Fin (l+r)→ℝ)) f
      rw [compl_empty] at E
      linarith
    simp only [e,integral_zero]
  have limBox (m : ℕ) := target_epoch_box P st fin l r m mG zero
  have limAll (m : ℕ) := target_epoch_box P st fin l r m MeasurableSet.univ all
  have up : Tendsto (boxedMean P l r · G) atTop (𝓝 β) :=
    physical_expectation_exhaustion P fin l r mG
  have upAll : Tendsto (boxedMean P l r · Set.univ) atTop (𝓝 ρ) := by
    have u := physical_expectation_exhaustion P fin l r MeasurableSet.univ
    change Tendsto (boxedMean P l r · Set.univ) atTop (𝓝 (wholeMean P l r Set.univ)) at u
    rw [proper_unselected_mean P l r proper] at u
    exact u
  rw [Metric.tendsto_nhds]
  intro ε e0
  obtain ⟨m,em,um⟩:=((up.eventually (Ioo_mem_nhds
    (show β-ε/4<β by linarith) (show β<β+ε/4 by linarith))).and
    (upAll.eventually (Ioi_mem_nhds (show ρ-ε/4<ρ by linarith)))).exists
  let BM (j : ℕ) := epochMean (W j) (mesh j) l r m G
  let BA (j : ℕ) := epochMean (W j) (mesh j) l r m Set.univ
  have nM : ∀ᶠ j in atTop,boxedMean P l r m G-ε/4<BM j ∧ BM j<boxedMean P l r m G+ε/4 :=
    (limBox m).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have nA : ∀ᶠ j in atTop,(W j).real ingress/mesh j-BA j<ε/2 :=
    (mass.sub (limAll m)).eventually (Iio_mem_nhds
      (show ρ-boxedMean P l r m Set.univ<ε/2 by linarith))
  filter_upwards [nM,nA] with j b a
  change dist (A j) β<ε
  rw [Real.dist_eq,abs_lt]
  have d : 0≤A j-BM j ∧ A j-BM j≤(W j).real ingress/mesh j-BA j := deficiency j m
  constructor <;> linarith [em.1,em.2,b.1,b.2,d.1,d.2]

open scoped Classical in
/-- The fixed-mesh whole count limit of genuine finite native proxies,
followed by the dyadic target limit. The normalized statement requires
only positive target intensity, not any raw rival crossing limit. -/
theorem native_family_whole_two_stage {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, MeasurableSpace (S n)]
    [∀ n, MeasurableSingletonClass (S n)]
    (C : ∀ n, Rival (S n)) (d : ∀ n, S n → Bool) (seed : ∀ n, S n)
    (P : ∀ n, Measure (ℝ → S n)) (Q : ∀ _j n, Measure (RegularPath (S n)))
    [∀ n, IsProbabilityMeasure (P n)] [∀ j n, IsProbabilityMeasure (Q j n)]
    (lp : ∀ n, hiddenLaw (rivalSkeleton (C n)) (P n))
    (lq : ∀ j n, hiddenLaw (rivalSkeleton (U12B105.retimedRival (C n) (mesh j) (mesh_pos j)))
      ((Q j n).map Subtype.val))
    (V : Measure Film) [IsProbabilityMeasure V] (st : lineStationary V)
    (fin : Integrable trueCount V)
    (wc : ∀ j, WordConverges (fun n => (P n).map (rivalGridWord (d n) (mesh j))) (V.map (sample
      (mesh j))))
    (l r : ℕ) (proper : ∀ᵐ f ∂V, properPackets f l r)
    {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G)
    (zero : (∫ f, fullNativeMarks l r (frontier G) f ∂V) = 0) :
    let W (j : ℕ) := V.map (sample (mesh j))
    let B (j : ℕ) := ⨆ m : ℕ,epochMean (W j) (mesh j) l r m G
    (∀ j,Tendsto (fun n=>wholeMean ((Q j n).map (colorFilm (d n))) l r G) atTop (𝓝 (B j))) ∧
    Tendsto B atTop (𝓝 (wholeMean V l r G)) ∧
    (∀ j,0<(W j).real ingress→
      Tendsto (fun n=>wholeMean ((Q j n).map (colorFilm (d n))) l r G/
        (((P n).map (rivalGridWord (d n) (mesh j))).real ingress/mesh j))
          atTop (𝓝 (B j/((W j).real ingress/mesh j)))) ∧
    (0<(∫ f,trueCount f ∂V) →
      (∀ᶠ j in atTop,0<(W j).real ingress) ∧
      Tendsto (fun j=>B j/((W j).real ingress/mesh j)) atTop
        (𝓝 (wholeMean V l r G/(∫ f,trueCount f ∂V)))) := by
  dsimp only
  let _ (j : ℕ) : IsProbabilityMeasure (V.map (sample (mesh j))) :=
    (Measure.isProbabilityMeasure_map_iff (sample_measurable _).aemeasurable).mpr inferInstance
  have fixed (j : ℕ) := native_family_whole_fixed_step C d seed P (Q j) lp (mesh_pos j) (lq j)
    (V.map (sample (mesh j))) (grid_stationary_of_line V st _) (wc j) l r mG
  have full := whole_dyadic_target_transfer V st fin l r proper mG zero (fun j=>(fixed j).2.2)
  refine ⟨fun j=>(fixed j).1,full,fun j=>(fixed j).2.1,fun pos=>⟨?_,?_⟩⟩
  · exact ((native_dyadic_intensity V st fin).eventually (Ioi_mem_nhds pos)).mono
      (fun j e=>(div_pos_iff_of_pos_right (mesh_pos j)).mp e)
  · exact full.div (native_dyadic_intensity V st fin) pos.ne'


end
end U12B216
