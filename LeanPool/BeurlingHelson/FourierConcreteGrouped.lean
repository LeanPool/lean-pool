/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierActualChains
public import LeanPool.BeurlingHelson.FourierGroupedCoverStep

/-! # Grouped correction estimates for concrete chains -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierConcreteGrouped
open MeasureTheory FourierMeasureTransfer FourierConcreteGates FourierMaskList
open FourierActualScan FourierActualChains FourierCanonicalChains FourierGroupedCoverStep
open FourierHitCover FourierTerminalCover FourierSmoothGate
open scoped BigOperators
variable (ν : Measure ℝ) [IsFiniteMeasure ν]
variable {L : List MaskRow}

/-- The union correction for adding `b` between a pair of kept sets, and zero when the two sets
agree. -/
def pairValue (C : ChainContext L) (b : Fin L.length)
    (K : Finset (Fin L.length) × Finset (Fin L.length)) (x : ℝ) : ℝ :=
  if K.1=K.2 then 0 else
    unionCorrection (angle ν C x) K.1 K.2 b (insert b (K.1∪K.2))

omit [IsFiniteMeasure ν] in
theorem equal_kept_zero (C : ChainContext L) (x : ℝ) (A : Finset (Fin L.length)) (b : Fin L.length)
    (hb : b ∉ A) (hEq : kept ν C A = kept ν C (insert b A)) :
    actualCorrection ν C x A b=0 := by
  let K := kept ν C A
  have hbK : b∉K := fun H=>hb (kept_subset ν C A H)
  have hU : localUnion ν C A b=insert b K := by simp [localUnion,←hEq,K]
  have h1 : (insert b K).erase b=K := Finset.erase_insert hbK
  have h2 : insert b K\K={b} := by
    ext j
    by_cases hj:j=b <;> simp [hj,hbK]
  unfold actualCorrection unionCorrection
  rw [hU,h1,←hEq]
  change chainTo (angle ν C x) K K + angle ν C x K b-chainTo (angle ν C x) K (insert b K)=0
  simp [chainTo,h2,chainSum,stepAngle,hbK]

omit [IsFiniteMeasure ν] in
theorem pairValue_actual (C : ChainContext L) (x : ℝ) (A : Finset (Fin L.length)) (b : Fin L.length)
    (hb : b ∉ A) :
    pairValue ν C b (kept ν C A,kept ν C (insert b A)) x=actualCorrection ν C x A b := by
  by_cases H:kept ν C A=kept ν C (insert b A)
  · simp [pairValue,H,equal_kept_zero ν C x A b hb H]
  · simp [pairValue,H,actualCorrection,localUnion]

open FourierActualChains

theorem ctx_congruent (C : ChainContext L) (h : ℕ) (M lam e0 e x : ℝ)
    (H : SmallWitnessContext ν C h M lam e0 e)
    (A : Finset (Fin L.length)) (b : Fin L.length) (hb : b ∉ A)
    (hU : (localUnion ν C A b).card ≤ h)
    (hg : x ∈ gateOpen ν C.θ C.base L h M b) (p : Finset (Fin L.length) → ℝ)
    (harg : ∀ V, V.card ≤ h → phaseExp (p V) = maskedFourier ν C.θ
      (fun y => (rawMask C.base L V y : ℂ)) x /
      (‖maskedFourier ν C.θ (fun y => (rawMask C.base L V y : ℂ)) x‖ : ℂ)) :
    PhaseCong (actualCorrection ν C x A b) (p (kept ν C A)-p (kept ν C (insert b A))) :=
  actualCorrection_congruent ν C x A b hb p
    (fun V hV=>ctx_goodBase ν C h M lam e0 e x H V ((Finset.card_le_card hV).trans hU))
    (ctx_goodGate ν C h M lam e0 e x H _ ((Finset.card_le_card (Finset.erase_subset _ _)).trans hU)
        b hg)
    (fun V hV=>harg V ((Finset.card_le_card hV).trans hU))

theorem ctx_continuous (C : ChainContext L) (h : ℕ) (M lam e0 e : ℝ)
    (H : SmallWitnessContext ν C h M lam e0 e)
    (A : Finset (Fin L.length)) (b : Fin L.length) (hb : b ∉ A)
    (hU : (localUnion ν C A b).card ≤ h) :
    ContinuousOn (fun x=>actualCorrection ν C x A b) (gateOpen ν C.θ C.base L h M b) :=
  actualCorrection_continuousOn ν C _ (gateOpen_isOpen ν C.θ C.base L h M C.γ (1/(100000*M))
    H.M_ge_one C.basebound C.basem C.θm C.θbound H.listGood b) A b hb
    (fun x _ V hV=>ctx_goodBase ν C h M lam e0 e x H V ((Finset.card_le_card hV).trans hU))
    (fun x hx=>ctx_goodGate ν C h M lam e0 e x H _
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans hU) b hx)

theorem ctx_bound (C : ChainContext L) (h : ℕ) (M lam e0 e x : ℝ)
    (H : SmallWitnessContext ν C h M lam e0 e)
    (A : Finset (Fin L.length)) (b : Fin L.length) (hb : b ∉ A)
    (hU : (localUnion ν C A b).card ≤ h)
    (hg : x ∈ gateOpen ν C.θ C.base L h M b) :
    |actualCorrection ν C x A b|≤ (2*((localUnion ν C A b).card:ℝ)+1)*edgeCost C M :=
  actualCorrection_bound ν C M x A b hb (by linarith [H.M_ge_one]) H.mass_le
    (fun V hV=>ctx_goodBase ν C h M lam e0 e x H V ((Finset.card_le_card hV).trans hU))
    (ctx_goodGate ν C h M lam e0 e x H _ ((Finset.card_le_card (Finset.erase_subset _ _)).trans hU)
        b hg)

theorem edgeCost_nonnegative (C : ChainContext L) (M : ℝ) (hM : 0 ≤ M) : 0≤edgeCost C M := by
  unfold edgeCost
  have hh := Real.log_nonpos (smoothEps_pos C.δ C.δpos).le (smoothEps_le_one C.δ C.δpos)
  exact mul_nonneg (by positivity) (by linarith)

/-- The cost `(4 h0 + 3)` times the single edge cost. -/
def correctionCost (C : ChainContext L) (M : ℝ) (h0 : ℕ) : ℝ :=
  (4*(h0:ℝ)+3)*edgeCost C M

/-- Apply the grouped cover estimate with correction bounds from the chosen witness context. -/
theorem concrete_grouped_step_of_corrections (ctx : ChainContext L) (h0 : ℕ) (M : ℝ)
    (hM : 1 ≤ M) (hList : MaskListGood ν ctx.base M ctx.γ (1 / (100000 * M)) L)
    (hrank : ∀ A, (kept ν ctx A).card ≤ h0)
    (p : Finset (Fin L.length) → ℝ → ℝ) (hp : ∀ V, UniformContinuous (p V))
    (hcontinuous : ∀ A b, b ∉ A → (localUnion ν ctx A b).card ≤ 4 * h0 + 2 →
      ContinuousOn (fun x => actualCorrection ν ctx x A b)
        (gateOpen ν ctx.θ ctx.base L (4 * h0 + 2) M b))
    (hcoherent : ∀ x A b c, b ≠ c → b ∉ A → c ∉ A →
      (commonUnion ν ctx A b c).card ≤ 4 * h0 + 2 →
      x ∈ gateOpen ν ctx.θ ctx.base L (4 * h0 + 2) M b →
      x ∈ gateOpen ν ctx.θ ctx.base L (4 * h0 + 2) M c →
      actualCorrection ν ctx x A b + actualCorrection ν ctx x (insert b A) c =
        actualCorrection ν ctx x A c + actualCorrection ν ctx x (insert c A) b)
    (hcongruent : ∀ x A b, b ∉ A → (localUnion ν ctx A b).card ≤ 4 * h0 + 2 →
      x ∈ gateOpen ν ctx.θ ctx.base L (4 * h0 + 2) M b →
      PhaseCong (actualCorrection ν ctx x A b)
        (p (kept ν ctx A) x - p (kept ν ctx (insert b A)) x))
    (hbound : ∀ x A b, b ∉ A → (localUnion ν ctx A b).card ≤ 4 * h0 + 2 →
      x ∈ gateOpen ν ctx.θ ctx.base L (4 * h0 + 2) M b →
      |actualCorrection ν ctx x A b| ≤ (2 * ((localUnion ν ctx A b).card : ℝ) + 1) * edgeCost ctx M)
    (C b₀ B : ℝ) (hC : 0 ≤ C) (hb₀ : 0 ≤ b₀)
    (hB : (((h0 + 1) * (L.length + 1) ^ h0 : ℕ) : ℝ) ≤ B)
    (hdef : ∀ A, kept ν ctx A ≠ ∅ → ∀ t, phaseDefect (p (kept ν ctx A)) t ≤ C)
    (N : ℕ) (hNo : ¬SeparatedIn (concreteHit ν ctx.θ ctx.base L (4*h0+2) M)
      (phaseDefect (p ∅)) b₀ N) :
    ∀ t,phaseDefect (p ∅) t≤(64*((N:ℝ)+2)^2*B^2+B)*(C+(b₀+correctionCost ctx M h0+1)) := by
  let h := 4*h0+2
  let G := fun b=>gateOpen ν ctx.θ ctx.base L h M b
  let T := List.finRange L.length
  let test := actualTest ν ctx.base L ctx.γ
  let v := pairValue ν ctx
  let D := correctionCost ctx M h0
  have hM0 : 0≤M := by linarith
  have hE : 0≤edgeCost ctx M := edgeCost_nonnegative ctx M hM0
  have hD : 0≤D := by unfold D correctionCost;positivity
  have hcount : T.toFinset.card=L.length := by
    have ht : T.toFinset=(Finset.univ : Finset (Fin L.length)) := by ext i;simp [T]
    rw [ht,Finset.card_univ,Fintype.card_fin]
  have hlocal (A : Finset (Fin L.length)) (b : Fin L.length) : (localUnion ν ctx A b).card≤h :=
    (localUnion_card ν ctx A b h0 hrank).trans (by dsimp [h];omega)
  have ho : ∀ b∈T.toFinset,IsOpen (G b) := fun b _=>
    gateOpen_isOpen ν ctx.θ ctx.base L h M ctx.γ (1/(100000*M))
      hM ctx.basebound ctx.basem ctx.θm ctx.θbound hList b
  have hc : ∀ b∈T.toFinset,∀ A,ContinuousOn (v b (kept ν ctx A,kept ν ctx (insert b A))) (G b) :=
      by
    intro b _ A
    by_cases hb:b∈A
    · rw [Finset.insert_eq_of_mem hb]
      have he : v b (kept ν ctx A,kept ν ctx A)=fun _ :ℝ=>0 :=
          funext (fun x=>by simp [v,pairValue])
      rw [he]
      exact continuousOn_const
    · have he : v b (kept ν ctx A,kept ν ctx (insert b A))=fun x=>actualCorrection ν ctx x A b :=
        funext (fun x=>pairValue_actual ν ctx x A b hb)
      rw [he]
      exact hcontinuous A b hb (hlocal A b)
  have hsq : ∀ b∈T.toFinset,∀ c∈T.toFinset,b≠c → ∀ x∈G b∩G c,∀ A⊆(T.toFinset.erase b).erase c,
      v b (kept ν ctx A,kept ν ctx (insert b A)) x+
      v c (kept ν ctx (insert b A),kept ν ctx (insert c (insert b A))) x =
      v c (kept ν ctx A,kept ν ctx (insert c A)) x+
      v b (kept ν ctx (insert c A),kept ν ctx (insert b (insert c A))) x := by
    intro b _ c _ hbc x hx A hA
    have hb : b∉A := fun hh=>(Finset.mem_erase.mp (Finset.mem_erase.mp (hA hh)).2).1 rfl
    have hcA : c∉A := fun hh=>(Finset.mem_erase.mp (hA hh)).1 rfl
    have hcb : c∉insert b A := by simp [Ne.symm hbc,hcA]
    have hbc' : b∉insert c A := by simp [hbc,hb]
    unfold v
    rw [pairValue_actual ν ctx x A b hb,pairValue_actual ν ctx x (insert b A) c hcb,
      pairValue_actual ν ctx x A c hcA,pairValue_actual ν ctx x (insert c A) b hbc']
    exact hcoherent x A b c hbc hb hcA
      (commonUnion_card ν ctx A b c h0 hrank) hx.1 hx.2
  have hm : ∀ b∈T.toFinset,∀ x∈G b,∀ A∈(T.toFinset.erase b).powerset,
      ∃ n:ℤ,p (kept ν ctx A) x-p (kept ν ctx (insert b A)) x-
        v b (kept ν ctx A,kept ν ctx (insert b A)) x=2*Real.pi*(n:ℝ) := by
    intro b _ x hx A hA
    have hb : b∉A := fun hh=>(Finset.mem_erase.mp (Finset.mem_powerset.mp hA hh)).1 rfl
    have hh := hcongruent x A b hb (hlocal A b) hx
    unfold PhaseCong at hh
    obtain ⟨n,hn⟩:=hh
    refine ⟨-n,?_⟩
    unfold v
    rw [pairValue_actual ν ctx x A b hb,Int.cast_neg]
    linarith only [hn]
  have hv : ∀ b∈T.toFinset,∀ x∈G b,∀ A⊆T.toFinset.erase b,
      |v b (kept ν ctx A,kept ν ctx (insert b A)) x|≤D := by
    intro b _ x hx A hA
    have hb : b∉A := fun hh=>(Finset.mem_erase.mp (hA hh)).1 rfl
    unfold v
    rw [pairValue_actual ν ctx x A b hb]
    have HH := hbound x A b hb (hlocal A b) hx
    have hh : ((localUnion ν ctx A b).card:ℝ)≤2*(h0:ℝ)+1 := by
      exact_mod_cast localUnion_card ν ctx A b h0 hrank
    exact HH.trans (mul_le_mul_of_nonneg_right (by linarith only [hh]) hE)
  have hH : concreteHit ν ctx.θ ctx.base L h M=(⋃ b : {b // b∈T.toFinset},G b.val)ᶜ := by
    ext x
    simp [concreteHit,G,T]
  have hB' : (((h0+1)*(T.toFinset.card+1)^h0:ℕ):ℝ)≤B := by rwa [hcount]
  apply grouped_cover_step test T (List.nodup_finRange _) (fun i=>by simp [test,actualTest]) h0
    (fun A _=>hrank A) p hp G ho v hc hsq hm C D b₀ B hC hD hb₀ hB' hv
    (fun A _=>hdef A) _ hH N hNo

/-- Concrete one-step cover bound. The only analytic assumptions are the
literal raw witness/clip budget, continuous normalized phase arguments,
and the inductively supplied nonempty accepted-phase bound. -/
theorem concrete_grouped_step (Cctx : ChainContext L) (h0 : ℕ) (M lam e0 e : ℝ)
    (H : SmallWitnessContext ν Cctx (4 * h0 + 2) M lam e0 e)
    (hrank : ∀ A, (kept ν Cctx A).card ≤ h0)
    (p : Finset (Fin L.length) → ℝ → ℝ) (hp : ∀ V, UniformContinuous (p V))
    (harg : ∀ V, V.card ≤ 4 * h0 + 2 → ∀ x, phaseExp (p V x) = maskedFourier ν Cctx.θ
      (fun y => (rawMask Cctx.base L V y : ℂ)) x /
      (‖maskedFourier ν Cctx.θ (fun y => (rawMask Cctx.base L V y : ℂ)) x‖ : ℂ))
    (C b₀ B : ℝ) (hC : 0 ≤ C) (hb₀ : 0 ≤ b₀)
    (hB : (((h0 + 1) * (L.length + 1) ^ h0 : ℕ) : ℝ) ≤ B)
    (hdef : ∀ A, kept ν Cctx A ≠ ∅ → ∀ t, phaseDefect (p (kept ν Cctx A)) t ≤ C)
    (N : ℕ) (hNo : ¬SeparatedIn (concreteHit ν Cctx.θ Cctx.base L (4*h0+2) M)
      (phaseDefect (p ∅)) b₀ N) :
    ∀ t,phaseDefect (p ∅) t≤(64*((N:ℝ)+2)^2*B^2+B)*(C+(b₀+correctionCost Cctx M h0+1)) := by
  let h := 4 * h0 + 2
  exact concrete_grouped_step_of_corrections ν Cctx h0 M H.M_ge_one H.listGood hrank p hp
    (ctx_continuous ν Cctx h M lam e0 e H)
    (fun x => ctx_correction_coherence ν Cctx h M lam e0 e x H)
    (fun x A b hb hU hg => ctx_congruent ν Cctx h M lam e0 e x H A b hb hU hg
      (fun V => p V x) (fun V hV => harg V hV x))
    (fun x => ctx_bound ν Cctx h M lam e0 e x H)
    C b₀ B hC hb₀ hB hdef N hNo

end FourierConcreteGrouped

end
end FourierBank
