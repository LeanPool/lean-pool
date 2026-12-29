/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierStandardizedTerminal

/-! # Raw witnesses for products in standardized states -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStandardizedStateProducts
open MeasureTheory FourierActualM10 FourierStrongComposition FourierMeasureTransfer FourierMaskList
    FourierListTermination FourierStandardizedTerminal
open FourierStandardizedHistory FourierDiagonalProducts FourierConcreteGates
open scoped BigOperators

theorem std_state_row_raw (ν : Measure ℝ) [IsFiniteMeasure ν] (M lam ε γ : ℝ)
    (hM : 0 < M) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (base : ℝ → ℝ) (R : ℕ) (L : List MaskRow) (hL : StdStateGood ν base M lam ε γ R L)
    (i : Fin L.length) :
    StdRawWitness ν (lam/M) (((levelCap M:ℝ)+1)*ε) (fun x=>((L.get i).mask x:ℂ)) := by
  obtain ⟨α,β,fα,fβ,hRows⟩:=hL.witnesses
  let _ : Fintype α:=fα
  let _ : Fintype β:=fβ
  obtain ⟨p,q,s,hRow⟩:=hRows (L.get i) (List.get_mem _ _)
  have hraw:=std_row_raw ν M lam ε hM hlam hε (L.get i) p q s hRow
  apply std_raw_mono ν (lam/M) _ _ (div_nonneg hlam hM.le) (by positivity) _ _ hraw
  apply mul_le_mul_of_nonneg_right _ hε
  have hLe : (L.get i).level+2≤levelCap M+1:=by
    have :=(hL.masks.each _ (List.get_mem L i)).cap
    unfold levelCap
    omega
  exact_mod_cast hLe

theorem std_state_raw_mask (ν : Measure ℝ) [IsFiniteMeasure ν] (M lam ε γ F : ℝ)
    (hM : 0 < M) (hlam : 0 ≤ lam) (hε : 0 ≤ ε) (hF : 0 ≤ F)
    (base : ℝ → ℝ) (R : ℕ) (L : List MaskRow) (hL : StdStateGood ν base M lam ε γ R L)
    (hBase : StdRawWitness ν (lam / M) F (fun x => (base x : ℂ)))
    (A : Finset (Fin L.length)) :
    StdRawWitness ν (lam/M) (F+(A.card:ℝ)*(((levelCap M:ℝ)+1)*ε))
      (fun x=>(rawMask base L A x:ℂ)) := by
  let k:=lam/M
  let E:=((levelCap M:ℝ)+1)*ε
  have hk : 0≤k:=div_nonneg hlam hM.le
  have hE : 0≤E:=by positivity
  have hraw:=std_raw_finset_product ν k E hk hE A (fun i x=>((L.get i).mask x:ℂ))
    (fun i _=>std_state_row_raw ν M lam ε γ hM hlam hε base R L hL i)
  have hh:=std_raw_mul ν k F ((A.card:ℝ)*E) hk hF (by positivity) (fun x=>(base x:ℂ))
    (fun x=>∏ i∈A,((L.get i).mask x:ℂ)) hBase hraw
  have heq : (fun x=>(rawMask base L A x:ℂ))=
      (fun x=>(base x:ℂ)*∏ i∈A,((L.get i).mask x:ℂ)):=by
    funext x
    unfold rawMask
    push_cast
    rfl
  rw [heq]
  exact hh

theorem std_raw_nearunit (ν : Measure ℝ) [IsFiniteMeasure ν]
    (θ : ℝ → ℂ) (M lam E ω : ℝ)
    (hM : 0 < M) (hlam : 0 ≤ lam) (hE : 0 ≤ E) (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hne : ∀ t, |‖maskedFourier ν θ (fun _ => 1) t‖ - 1| ≤ ω)
    (w : ℝ → ℂ) (hW : StdRawWitness ν (lam / M) E w) :
    ∀ x,|‖maskedFourier ν θ w x‖^2-1|≤lam*(1+E)+3*ω := by
  obtain ⟨τ,hτ,p,s,hp,hp1,hm,hs⟩:=std_raw_to_strong ν M (lam/M) E
    (div_nonneg hlam hM.le) hE w hW
  let _ : Fintype τ:=hτ
  have hId : lam/M*(1+E)*M=lam*(1+E):=by field_simp
  rw [hId] at hs
  have hw:=strongWeak_to_mweak ν p (fun t=>χ (s t)) M (lam*(1+E)) hν hs
  intro x
  rw [←hm]
  exact actual_raw_nearunit ν θ p s x _ ω (by positivity) hω hω1 hθm hθ hp hp1 hne hw


end FourierStandardizedStateProducts

end
end FourierBank
