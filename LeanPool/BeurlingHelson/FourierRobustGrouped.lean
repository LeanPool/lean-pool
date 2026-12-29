/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierTerminalGrouped
public import LeanPool.BeurlingHelson.FourierRobustSquare
public import LeanPool.BeurlingHelson.FourierStandardizedStateProducts

/-! # Grouped estimates under near-unimodularity -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierRobustGrouped
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierConcreteGates FourierMaskList
open FourierActualScan FourierActualChains FourierConcreteGrouped FourierCanonicalChains
    FourierGroupedCoverStep FourierStandardizedTerminal
open FourierStandardizedStateProducts FourierDiagonalProducts FourierHitCover FourierTerminalCover
open FourierSmoothGate FourierSmoothSelfCharge FourierListTermination FourierListCompression
    FourierAdaptiveCompression FourierCanonicalEdge FourierSmoothEdges
open FourierStrongComposition WeakMeasureCore FourierNearUnitExpansion FourierRobustSquare
    FourierTerminalGrouped
open scoped BigOperators
variable (ν : Measure ℝ) [IsFiniteMeasure ν]
variable {L : List MaskRow}

/-- A uniform estimate comparing pair tests of smoothed gate kernels, for all admissible unit masks
and exponents. -/
def RobustComparison (θ : ℝ → ℂ) (M : ℝ) : Prop :=
  ∀ (U w z : ℝ→ℝ) (r s x : ℝ),
   Measurable U → Measurable w → Measurable z →
   unitBound U → unitBound w → unitBound z →
   U 0=1 → w 0=1 → z 0=1 →
   ExpBound (fun x=>(U x:ℂ)) 1 → ExpBound (fun x=>(w x:ℂ)) 1 →
   ExpBound (fun x=>(z x:ℂ)) 1 →
   0≤r → r≤1 → 0≤s → s≤1 →
   ‖pairTest ν θ x (fun xy=>U (difference xy)*smoothPow w (m8delta M) r (difference xy)*smoothPow z
       (m8delta M) s (difference xy))-1‖≤1/1000

theorem robust_gateOpen_square (θ : ℝ → ℂ) (t : ℝ) (base : ℝ → ℝ) (L : List MaskRow) (h : ℕ)
    (M γ η : ℝ)
    (A : SmallSubsets L.length h) (i j : Fin L.length) (r s : ℝ)
    {τ : Type*} [Fintype τ] (p : τ → ℝ) (shift : τ → ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hcmp : RobustComparison ν θ M)
    (hUE : ExpBound (fun x => (rawMask base L A.val x : ℂ)) 1)
    (hiE : ExpBound (fun x => ((L.get i).mask x : ℂ)) 1)
        (hjE : ExpBound (fun x => ((L.get j).mask x : ℂ)) 1)
    (hb : unitBound base) (hbm : Measurable base) (hL : MaskListGood ν base M γ η L)
    (hUmean : ∀ y, witnessMean p shift y = (rawMask base L A.val y : ℂ))
    (hp : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1)
    (hweak : WeakMeasureCore.mweak ν p (fun t => χ (shift t)) (1 / 1000))
    (hU0 : rawMask base L A.val 0 = 1)
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hseam : 2 * M * m8delta M ≤ 1 / 50)
    (hi : t ∈ gateOpen ν θ base L h M i) (hj : t ∈ gateOpen ν θ base L h M j) :
    9/10 < ‖maskedFourier ν θ (fun x=>(rawMask base L A.val x *
      smoothPath (L.get i).mask (m8delta M) r x * smoothPath (L.get j).mask (m8delta M) s x:ℝ))
          t‖ := by
  have hm (k : Fin L.length) := (hL.each _ (List.get_mem L k)).cont.measurable
  have hu (k : Fin L.length) := (hL.each _ (List.get_mem L k)).bounds
  have hMp : 0<M := by linarith
  have hd : 0<m8delta M := by unfold m8delta; positivity
  apply smoothFullSquare_from_mesh_error ν θ t (rawMask base L A.val) (L.get i).mask (L.get j).mask
      p shift
    (m8delta M) M r s hM hν hθm hθ
      (rawMask_measurable base L _ hbm hm) (hm i) (hm j)
      (rawMask_bounds base L _ hb hu) (hu i) (hu j) hUmean hp hp1 hweak hd hr0 hr2 hs0 hs2 hseam
  · exact hcmp _ _ _ _ _ t (rawMask_measurable base L _ hbm hm) (hm i) (hm j)
      (rawMask_bounds base L _ hb hu) (hu i) (hu j) hU0
      (hL.each _ (List.get_mem L i)).atzero (hL.each _ (List.get_mem L j)).atzero hUE hiE hjE
      (le_min hr0 (by norm_num)) (min_le_right _ _) (le_min hs0 (by norm_num)) (min_le_right _ _)
  · intro a b
    exact (hi (A,some j,false,a,b)).le
  · intro a b
    exact (hj (A,some i,true,a,b)).le

/-- Hypotheses on a chain context for the robust argument: mass, error budgets, near-unimodularity
and witnesses. -/
structure RobustWitnessContext (C : ChainContext L) (h : ℕ) (M lam e0 e ω : ℝ) : Prop where
  M_ge_one : 1≤M
  mass_le : ν.real Set.univ≤M
  lam_nonneg : 0≤lam
  lam_small : 2*lam≤1/1000
  e0_nonneg : 0≤e0
  e_nonneg : 0≤e
  e_budget : e0+(h:ℝ)*e≤1
  δ_eq : C.δ=m8delta M
  seam : 2*M*m8delta M≤1/50
  listGood : MaskListGood ν C.base M C.γ (1/(100000*M)) L
  omega_nonneg : 0≤ω
  omega_small : ω≤1/1000
  nearunit : ∀ x,|‖maskedFourier ν C.θ (fun _=>1) x‖-1|≤ω
  comparison : RobustComparison ν C.θ M
  base0 : C.base 0=1
  rawBase : StdRawWitness ν (lam/M) e0 (fun x=>(C.base x:ℂ))
  rawMasks : ∀ i,StdRawWitness ν (lam/M) e (fun x=>((L.get i).mask x:ℂ))

theorem robust_ctx_goodBase (C : ChainContext L) (h : ℕ) (M lam e0 e ω x : ℝ)
    (H : RobustWitnessContext ν C h M lam e0 e ω) (K : Finset (Fin L.length)) (hK : K.card ≤ h) :
    goodBase ν C x K := by
  have hh : (K.card:ℝ)≤h := by exact_mod_cast hK
  have hbudget := (add_le_add (le_refl e0) (mul_le_mul_of_nonneg_right hh H.e_nonneg)).trans
      H.e_budget
  have hRaw := rawStdWitness ν C (lam/M) e0 e K
      (div_nonneg H.lam_nonneg (by linarith [H.M_ge_one])) H.e0_nonneg H.e_nonneg H.rawBase
          H.rawMasks
  have hn := std_raw_nearunit ν C.θ M lam (e0+(K.card:ℝ)*e) ω (by linarith [H.M_ge_one])
    H.lam_nonneg (by positivity [H.e0_nonneg,H.e_nonneg]) H.omega_nonneg
        (by linarith [H.omega_small]) H.mass_le C.θm C.θbound H.nearunit _ hRaw x
  have hl := H.lam_nonneg
  have hle := H.lam_small
  have ho := H.omega_small
  have hp : lam*(1+(e0+(K.card:ℝ)*e))≤2*lam := by nlinarith [mul_nonneg hl (sub_nonneg.mpr hbudget)]
  unfold goodBase
  by_contra! hbad
  have hn' := (abs_le.mp hn).1
  nlinarith [norm_nonneg (maskedFourier ν C.θ (fun y=>(rawMask C.base L K y:ℂ)) x)]

theorem robust_ctx_square_margin (C : ChainContext L) (h : ℕ) (M lam e0 e ω x : ℝ)
    (H : RobustWitnessContext ν C h M lam e0 e ω) (K : Finset (Fin L.length)) (hK : K.card ≤ h)
    (i j : Fin L.length) (hi : x ∈ gateOpen ν C.θ C.base L h M i)
        (hj : x ∈ gateOpen ν C.θ C.base L h M j) :
    ∀ r∈Set.Icc (0:ℝ) 2,∀ t∈Set.Icc (0:ℝ) 2,
      9/10<‖maskedFourier ν C.θ (fun y=>(rawMask C.base L K y*
        smoothPath (L.get i).mask C.δ r y*smoothPath (L.get j).mask C.δ t y:ℝ)) x‖ := by
  have hh : (K.card:ℝ)≤h := by exact_mod_cast hK
  have hbudget := (add_le_add (le_refl e0) (mul_le_mul_of_nonneg_right hh H.e_nonneg)).trans
      H.e_budget
  have hRaw := rawStdWitness ν C (lam/M) e0 e K
      (div_nonneg H.lam_nonneg (by linarith [H.M_ge_one])) H.e0_nonneg H.e_nonneg H.rawBase
          H.rawMasks
  obtain ⟨τ,hτ,p,s,hp,hp1,hm,hStrong⟩:=std_raw_two_budget ν M lam (e0+(K.card:ℝ)*e)
      (by linarith [H.M_ge_one]) H.lam_nonneg
    (by positivity [H.e0_nonneg,H.e_nonneg]) hbudget _ hRaw
  let : Fintype τ := hτ
  have hWeak := strongWeak_to_mweak ν p (fun t=>χ (s t)) M (2*lam) H.mass_le hStrong
  have hWeak' : mweak ν p (fun t=>χ (s t)) (1/1000) :=
      fun f hf hb=>(hWeak f hf hb).trans H.lam_small
  let A : SmallSubsets L.length h := ⟨K,by simp [hK]⟩
  intro r hr t ht
  rw [H.δ_eq]
  exact robust_gateOpen_square ν C.θ x C.base L h M C.γ (1/(100000*M)) A i j r t p s H.M_ge_one
      H.mass_le C.θm C.θbound
    H.comparison (exp_raw ν _ _ _ hRaw) (exp_raw ν _ _ _ (H.rawMasks i))
        (exp_raw ν _ _ _ (H.rawMasks j))
    C.basebound C.basem H.listGood (fun y=>congrFun hm y) hp hp1 hWeak'
    (rawMask_atzero C K H.base0 (fun i=>(H.listGood.each _ (List.get_mem L i)).atzero))
    hr.1 hr.2 ht.1 ht.2 H.seam hi hj

theorem robust_ctx_goodGate (C : ChainContext L) (h : ℕ) (M lam e0 e ω x : ℝ)
    (H : RobustWitnessContext ν C h M lam e0 e ω) (K : Finset (Fin L.length)) (hK : K.card ≤ h)
    (i : Fin L.length) (hi : x ∈ gateOpen ν C.θ C.base L h M i) : goodGate ν C x K i := by
  intro t ht
  have hh := robust_ctx_square_margin ν C h M lam e0 e ω x H K hK i i hi hi t ht 0 (by norm_num)
  simpa only [edgeSignal,smoothPath_zero,mul_one] using hh

theorem robust_ctx_goodSquare (C : ChainContext L) (h : ℕ) (M lam e0 e ω x : ℝ)
    (H : RobustWitnessContext ν C h M lam e0 e ω) (K : Finset (Fin L.length)) (hK : K.card ≤ h)
    (i j : Fin L.length) (hi : x ∈ gateOpen ν C.θ C.base L h M i)
        (hj : x ∈ gateOpen ν C.θ C.base L h M j) :
    goodSquare ν C x K i j := by
  intro r hr s hs
  exact norm_pos_iff.mp
      (lt_trans (by norm_num)
          (robust_ctx_square_margin ν C h M lam e0 e ω x H K hK i j hi hj r hr s hs))

/-- No abstract gate, square or raw-good hypothesis remains in this
actual correction coherence result; only the literal standardized witness
budget, actual gate eligibility and finite rank bound. -/
theorem robust_ctx_correction_coherence (C : ChainContext L) (h : ℕ) (M lam e0 e ω x : ℝ)
    (H : RobustWitnessContext ν C h M lam e0 e ω)
    (A : Finset (Fin L.length)) (b c : Fin L.length) (hbc : b ≠ c) (hb : b ∉ A) (hc : c ∉ A)
    (hU : (commonUnion ν C A b c).card ≤ h)
    (hgb : x ∈ gateOpen ν C.θ C.base L h M b) (hgc : x ∈ gateOpen ν C.θ C.base L h M c) :
    actualCorrection ν C x A b + actualCorrection ν C x (insert b A) c =
      actualCorrection ν C x A c + actualCorrection ν C x (insert c A) b :=
  actualCorrection_coherence ν C x A b c hbc hb hc
    (fun V hV=>robust_ctx_goodBase ν C h M lam e0 e ω x H V ((Finset.card_le_card hV).trans hU))
    (fun V hV=>robust_ctx_goodGate ν C h M lam e0 e ω x H V
        ((Finset.card_le_card (hV.trans (Finset.erase_subset _ _))).trans hU) b hgb)
    (fun V hV=>robust_ctx_goodGate ν C h M lam e0 e ω x H V
        ((Finset.card_le_card (hV.trans (Finset.erase_subset _ _))).trans hU) c hgc)
    (robust_ctx_goodSquare ν C h M lam e0 e ω x H _ ((Finset.card_le_card
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).trans hU) b c hgb hgc)

theorem robust_ctx_congruent (C : ChainContext L) (h : ℕ) (M lam e0 e ω x : ℝ)
    (H : RobustWitnessContext ν C h M lam e0 e ω)
    (A : Finset (Fin L.length)) (b : Fin L.length) (hb : b ∉ A)
    (hU : (localUnion ν C A b).card ≤ h)
    (hg : x ∈ gateOpen ν C.θ C.base L h M b) (p : Finset (Fin L.length) → ℝ)
    (harg : ∀ V, V.card ≤ h → phaseExp (p V) = maskedFourier ν C.θ
      (fun y => (rawMask C.base L V y : ℂ)) x /
      (‖maskedFourier ν C.θ (fun y => (rawMask C.base L V y : ℂ)) x‖ : ℂ)) :
    PhaseCong (actualCorrection ν C x A b) (p (kept ν C A)-p (kept ν C (insert b A))) :=
  actualCorrection_congruent ν C x A b hb p
    (fun V hV=>robust_ctx_goodBase ν C h M lam e0 e ω x H V ((Finset.card_le_card hV).trans hU))
    (robust_ctx_goodGate ν C h M lam e0 e ω x H _
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans hU) b hg)
    (fun V hV=>harg V ((Finset.card_le_card hV).trans hU))

theorem robust_ctx_continuous (C : ChainContext L) (h : ℕ) (M lam e0 e ω : ℝ)
    (H : RobustWitnessContext ν C h M lam e0 e ω)
    (A : Finset (Fin L.length)) (b : Fin L.length) (hb : b ∉ A)
    (hU : (localUnion ν C A b).card ≤ h) :
    ContinuousOn (fun x=>actualCorrection ν C x A b) (gateOpen ν C.θ C.base L h M b) :=
  actualCorrection_continuousOn ν C _ (gateOpen_isOpen ν C.θ C.base L h M C.γ (1/(100000*M))
    H.M_ge_one C.basebound C.basem C.θm C.θbound H.listGood b) A b hb
    (fun x _ V hV=>robust_ctx_goodBase ν C h M lam e0 e ω x H V ((Finset.card_le_card hV).trans hU))
    (fun x hx=>robust_ctx_goodGate ν C h M lam e0 e ω x H _
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans hU) b hx)

theorem robust_ctx_bound (C : ChainContext L) (h : ℕ) (M lam e0 e ω x : ℝ)
    (H : RobustWitnessContext ν C h M lam e0 e ω)
    (A : Finset (Fin L.length)) (b : Fin L.length) (hb : b ∉ A)
    (hU : (localUnion ν C A b).card ≤ h)
    (hg : x ∈ gateOpen ν C.θ C.base L h M b) :
    |actualCorrection ν C x A b|≤ (2*((localUnion ν C A b).card:ℝ)+1)*edgeCost C M :=
  actualCorrection_bound ν C M x A b hb (by linarith [H.M_ge_one]) H.mass_le
    (fun V hV=>robust_ctx_goodBase ν C h M lam e0 e ω x H V ((Finset.card_le_card hV).trans hU))
    (robust_ctx_goodGate ν C h M lam e0 e ω x H _
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans hU) b hg)

/-- Concrete one-step cover bound. The only analytic assumptions are the
literal raw witness/clip budget, continuous normalized phase arguments,
and the inductively supplied nonempty accepted-phase bound. -/
theorem robust_concrete_grouped_step (Cctx : ChainContext L) (h0 : ℕ) (M lam e0 e ω : ℝ)
    (H : RobustWitnessContext ν Cctx (4 * h0 + 2) M lam e0 e ω)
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
  let h := 4*h0+2
  let G := fun b=>gateOpen ν Cctx.θ Cctx.base L h M b
  let T := List.finRange L.length
  let test := actualTest ν Cctx.base L Cctx.γ
  let v := pairValue ν Cctx
  let D := correctionCost Cctx M h0
  have hM : 0≤M := by linarith [H.M_ge_one]
  have hE : 0≤edgeCost Cctx M := edgeCost_nonnegative Cctx M hM
  have hD : 0≤D := by unfold D correctionCost;positivity
  have hcount : T.toFinset.card=L.length := by
    have ht : T.toFinset=(Finset.univ : Finset (Fin L.length)) := by ext i;simp [T]
    rw [ht,Finset.card_univ,Fintype.card_fin]
  have hlocal (A : Finset (Fin L.length)) (b : Fin L.length) : (localUnion ν Cctx A b).card≤h :=
    (localUnion_card ν Cctx A b h0 hrank).trans (by dsimp [h];omega)
  have ho : ∀ b∈T.toFinset,IsOpen (G b) := fun b _=>
    gateOpen_isOpen ν Cctx.θ Cctx.base L h M Cctx.γ (1/(100000*M))
      H.M_ge_one Cctx.basebound Cctx.basem Cctx.θm Cctx.θbound H.listGood b
  have hc : ∀ b∈T.toFinset,∀ A,ContinuousOn (v b (kept ν Cctx A,kept ν Cctx (insert b A))) (G b) :=
      by
    intro b _ A
    by_cases hb:b∈A
    · rw [Finset.insert_eq_of_mem hb]
      have he : v b (kept ν Cctx A,kept ν Cctx A)=fun _ :ℝ=>0 :=
          funext (fun x=>by simp [v,pairValue])
      rw [he]
      exact continuousOn_const
    · have he : v b (kept ν Cctx A,kept ν Cctx (insert b A))=fun x=>actualCorrection ν Cctx x A b :=
        funext (fun x=>pairValue_actual ν Cctx x A b hb)
      rw [he]
      exact robust_ctx_continuous ν Cctx h M lam e0 e ω H A b hb (hlocal A b)
  have hsq : ∀ b∈T.toFinset,∀ c∈T.toFinset,b≠c → ∀ x∈G b∩G c,∀ A⊆(T.toFinset.erase b).erase c,
      v b (kept ν Cctx A,kept ν Cctx (insert b A)) x+
      v c (kept ν Cctx (insert b A),kept ν Cctx (insert c (insert b A))) x =
      v c (kept ν Cctx A,kept ν Cctx (insert c A)) x+
      v b (kept ν Cctx (insert c A),kept ν Cctx (insert b (insert c A))) x := by
    intro b _ c _ hbc x hx A hA
    have hb : b∉A := fun hh=>(Finset.mem_erase.mp (Finset.mem_erase.mp (hA hh)).2).1 rfl
    have hcA : c∉A := fun hh=>(Finset.mem_erase.mp (hA hh)).1 rfl
    have hcb : c∉insert b A := by simp [Ne.symm hbc,hcA]
    have hbc' : b∉insert c A := by simp [hbc,hb]
    unfold v
    rw [pairValue_actual ν Cctx x A b hb,pairValue_actual ν Cctx x (insert b A) c hcb,
      pairValue_actual ν Cctx x A c hcA,pairValue_actual ν Cctx x (insert c A) b hbc']
    exact robust_ctx_correction_coherence ν Cctx h M lam e0 e ω x H A b c hbc hb hcA
      (commonUnion_card ν Cctx A b c h0 hrank) hx.1 hx.2
  have hm : ∀ b∈T.toFinset,∀ x∈G b,∀ A∈(T.toFinset.erase b).powerset,
      ∃ n:ℤ,p (kept ν Cctx A) x-p (kept ν Cctx (insert b A)) x-
        v b (kept ν Cctx A,kept ν Cctx (insert b A)) x=2*Real.pi*(n:ℝ) := by
    intro b _ x hx A hA
    have hb : b∉A := fun hh=>(Finset.mem_erase.mp (Finset.mem_powerset.mp hA hh)).1 rfl
    have hh := robust_ctx_congruent ν Cctx h M lam e0 e ω x H A b hb (hlocal A b) hx (fun K=>p K x)
      (fun V hV=>harg V hV x)
    unfold PhaseCong at hh
    obtain ⟨n,hn⟩:=hh
    refine ⟨-n,?_⟩
    unfold v
    rw [pairValue_actual ν Cctx x A b hb,Int.cast_neg]
    linarith only [hn]
  have hv : ∀ b∈T.toFinset,∀ x∈G b,∀ A⊆T.toFinset.erase b,
      |v b (kept ν Cctx A,kept ν Cctx (insert b A)) x|≤D := by
    intro b _ x hx A hA
    have hb : b∉A := fun hh=>(Finset.mem_erase.mp (hA hh)).1 rfl
    unfold v
    rw [pairValue_actual ν Cctx x A b hb]
    have HH := robust_ctx_bound ν Cctx h M lam e0 e ω x H A b hb (hlocal A b) hx
    have hh : ((localUnion ν Cctx A b).card:ℝ)≤2*(h0:ℝ)+1 := by
      exact_mod_cast localUnion_card ν Cctx A b h0 hrank
    exact HH.trans (mul_le_mul_of_nonneg_right (by linarith only [hh]) hE)
  have hH : concreteHit ν Cctx.θ Cctx.base L h M=(⋃ b : {b // b∈T.toFinset},G b.val)ᶜ := by
    ext x
    simp [concreteHit,G,T]
  have hB' : (((h0+1)*(T.toFinset.card+1)^h0:ℕ):ℝ)≤B := by rwa [hcount]
  apply grouped_cover_step test T (List.nodup_finRange _) (fun i=>by simp [test,actualTest]) h0
    (fun A _=>hrank A) p hp G ho v hc hsq hm C D b₀ B hC hD hb₀ hB' hv
    (fun A _=>hdef A) _ hH N hNo

theorem robust_terminalContext_good (θ : ℝ → ℂ) (base : ℝ → ℝ) (M lam ε γ F : ℝ) (R h : ℕ)
    (L : List MaskRow) (hM : 1 ≤ M) (hγ : γ ≤ 1 / 20)
    (hν : ν.real Set.univ ≤ M) (hlam : 0 ≤ lam) (hlam1 : 2 * lam ≤ 1 / 1000)
    (hε : 0 ≤ ε) (hF : 0 ≤ F) (hclip : F + (h : ℝ) * (((levelCap M : ℝ) + 1) * ε) ≤ 1)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hbm : Measurable base) (hb : unitBound base)
    (hL : StdStateGood ν base M lam ε γ R L)
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 1000)
    (hne : ∀ x, |‖maskedFourier ν θ (fun _ => 1) x‖ - 1| ≤ ω)
    (hcmp : RobustComparison ν θ M)
    (hBase0 : base 0 = 1)
    (hBase : StdRawWitness ν (lam / M) F (fun x => (base x : ℂ))) :
    RobustWitnessContext ν (terminalContext ν θ base M lam ε γ R L hM hγ hθm hθ hbm hb hL)
      h M lam F (((levelCap M:ℝ)+1)*ε) ω := by
  refine ⟨hM,hν,hlam,hlam1,hF,by positivity,hclip,rfl,?_,hL.masks,hω,hω1,hne,hcmp,hBase0,hBase,?_⟩
  · unfold m8delta
    have hM0 : 0<M:=by linarith
    have hpow : (1:ℝ)≤M^3 := one_le_pow₀ hM
    rw [←mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : 0<10^12*M^4)).2
    -- rewrite with positive M and M³, used to avoid any floating calculation
    have hM4 : M≤M^4 := by nlinarith [mul_le_mul_of_nonneg_right hpow hM0.le]
    nlinarith
  · exact fun i=>std_state_row_raw ν M lam ε γ (by linarith) hlam hε base R L hL i

theorem robust_terminal_grouped_step (θ : ℝ → ℂ) (base : ℝ → ℝ) (M lam ε γ F : ℝ) (R h0 : ℕ)
    (L : List MaskRow) (hM : 1 ≤ M) (hγ : γ ≤ 1 / 20) (hγ0 : 0 < γ) (hr : M / γ ≤ h0)
    (hν : ν.real Set.univ ≤ M) (hlam : 0 ≤ lam) (hlam1 : 2 * lam ≤ 1 / 1000)
    (hε : 0 ≤ ε) (hF : 0 ≤ F)
        (hclip : F + ((4 * h0 + 2 : ℕ) : ℝ) * (((levelCap M : ℝ) + 1) * ε) ≤ 1)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1) (hbm : Measurable base) (hb : unitBound base)
    (hL : StdStateGood ν base M lam ε γ R L)
    (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 1000)
    (hne : ∀ x, |‖maskedFourier ν θ (fun _ => 1) x‖ - 1| ≤ ω)
    (hcmp : RobustComparison ν θ M)
    (hBase0 : base 0 = 1)
    (hBase : StdRawWitness ν (lam / M) F (fun x => (base x : ℂ)))
    (p : Finset (Fin L.length) → ℝ → ℝ) (hp : ∀ V, UniformContinuous (p V))
    (harg : ∀ V, V.card ≤ 4 * h0 + 2 → ∀ x, phaseExp (p V x) = maskedFourier ν θ
      (fun y => (rawMask base L V y : ℂ)) x /
      (‖maskedFourier ν θ (fun y => (rawMask base L V y : ℂ)) x‖ : ℂ))
    (C b₀ B : ℝ) (hC : 0 ≤ C) (hb₀ : 0 ≤ b₀)
    (hB : (((h0 + 1) * (levelCap M * R + 1) ^ h0 : ℕ) : ℝ) ≤ B)
    (hdef : ∀ A, accepted ν base L γ A ≠ ∅ → ∀ t, phaseDefect (p (accepted ν base L γ A)) t ≤ C)
    (N : ℕ) (hNo : ¬SeparatedIn (concreteHit ν θ base L (4*h0+2) M) (phaseDefect (p ∅)) b₀ N) :
    ∀ t,phaseDefect (p ∅) t≤(64*((N:ℝ)+2)^2*B^2+B)*(C+(b₀+
      (4*(h0:ℝ)+3)*(4*Real.pi*M*(1-Real.log (smoothEps (m8delta M))))+1)) := by
  let ctx := terminalContext ν θ base M lam ε γ R L hM hγ hθm hθ hbm hb hL
  have hc := robust_terminalContext_good ν θ base M lam ε γ F R (4*h0+2) L hM hγ hν hlam hlam1 hε
      hF hclip
    hθm hθ hbm hb hL ω hω hω1 hne hcmp hBase0 hBase
  have hRank := terminalContext_rank ν θ base M lam ε γ R h0 L hM hγ hγ0 hr hν hθm hθ hbm hb hL
  have hLen := std_state_length_bound ν base M lam ε γ R L hL
  have hB' : (((h0+1)*(L.length+1)^h0:ℕ):ℝ)≤B := by
    apply le_trans _ hB
    exact_mod_cast
        (Nat.mul_le_mul_left (h0+1) (Nat.pow_le_pow_left (by omega : L.length+1≤levelCap M*R+1) h0))
  exact robust_concrete_grouped_step ν ctx h0 M lam F (((levelCap M:ℝ)+1)*ε) ω hc hRank p hp harg C
      b₀ B hC hb₀ hB' hdef N hNo

end FourierRobustGrouped

end
end FourierBank
