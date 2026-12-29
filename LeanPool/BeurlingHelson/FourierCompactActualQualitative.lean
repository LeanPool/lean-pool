/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactApproximation
public import LeanPool.BeurlingHelson.FourierCompactQualitativeTransfer

/-! # Qualitative phase decomposition on compact groups -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactActualQualitative
open FourierCompactApproximation FourierCompactQualitativeTransfer
open FourierCharacterRelations FourierHitCover UnitAddTorus
open scoped BigOperators
variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G]
  [AddCommGroup Γ] [Module.IsTorsionFree ℤ Γ]

theorem compact_character_phase_decomposition (χ : Γ →+ (G →+ UnitAddCircle))
    (hi : Function.Injective χ) (hc : ∀ γ, Continuous (χ γ))
    (hsep : ∀ x y : G,x≠y→∃ γ,χ γ x≠χ γ y)
    (f : C(G,ℂ)) (hu : ∀ x,‖f x‖=1) :
    ∃ (P : C(G,ℝ)) (γ : Γ),∀ x,f x=phaseExp (P x)*charMap χ hc γ x := by
  classical
  obtain ⟨L,hL⟩:=compact_character_polynomial_approx χ hc hsep f (1/4) (by norm_num)
  let S : Finset Γ:=(L.map Prod.fst).toFinset
  obtain ⟨r,a,e,hev,_,he⟩:=finite_character_factor χ hi hc S
  let ev : C(G,UnitAddTorus (Fin r)):=⟨fun x i=>χ (a i) x,continuous_pi (fun i=>hc (a i))⟩
  let g : C(UnitAddTorus (Fin r),ℂ):=(L.map (fun b=>b.2 • mFourier (e b.1))).sum
  have hEval (K : List (Γ × ℂ)) (hK : ∀ b∈K,b.1∈S) (x : G) :
    ((K.map (fun b=>b.2 • mFourier (e b.1))).sum : C(UnitAddTorus (Fin r),ℂ)) (ev x)=
      (K.map (fun b=>b.2*charMap χ hc b.1 x)).sum := by
    induction K with
    | nil => simp
    | cons b K ih =>
      simp only [List.map_cons,List.sum_cons,ContinuousMap.add_apply,ContinuousMap.smul_apply,
          smul_eq_mul]
      rw [ih (fun b hb=>hK b (List.mem_cons_of_mem _ hb)),he b.1 (hK b (List.mem_cons_self))]
      rfl
  have hclose (x : G) : ‖f x-g (ev x)‖≤1/4 := by
    change ‖f x-((L.map (fun b=>b.2 • mFourier (e b.1))).sum : C(UnitAddTorus (Fin r),ℂ))
        (ev x)‖≤1/4
    rw [hEval L (fun b hb=>by
      simpa [S] using ⟨b.2,hb⟩)]
    exact (hL x).le
  obtain ⟨P,k,hP⟩:=close_torus_phase_decomposition r ev hev f hu g hclose
  refine ⟨P,∑ i,k i • a i,?_⟩
  intro x
  rw [hP]
  congr 1
  rw [mFourier_sum_eval]
  change ((AddCircle.toCircle (∑ i,k i • χ (a i) x):Circle):ℂ)=
    ((AddCircle.toCircle (χ (∑ i,k i • a i) x):Circle):ℂ)
  congr 2
  let evx : Γ→+UnitAddCircle := { toFun:=fun γ=>χ γ x, map_zero':=by simp, map_add':=by simp }
  change (∑ i,k i • evx (a i))=evx (∑ i,k i • a i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]

end FourierCompactActualQualitative

end
end FourierBank
