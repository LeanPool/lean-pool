/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierStandardizedHistory
public import LeanPool.BeurlingHelson.FourierStandardizedDiagonal
public import LeanPool.BeurlingHelson.FourierStandardizedSelfCharge
public import LeanPool.BeurlingHelson.FourierDiagonalCapacityCore

/-! # List compression with standardized witnesses -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierStandardizedCompression
open MeasureTheory WeakVarianceCore WeakMeasureCore WeakSelectionCore StrongEntropySelector
open FourierStandardizedSelector FourierStandardizedDiagonal
open FourierDiagonalCapacity FourierStandardizedSelfCharge FourierDiagonalSelfCharge
    FourierSmoothSelfCharge
open FourierDiagonalCovariance FourierDiagonalMixture FourierStandardizedHistory
    FourierDiagonalProducts
open FourierActualM10 FourierActualHierarchy FourierMeasureTransfer FourierMaskList
    FourierListCompression
open FourierAdaptiveCompression FourierMeasureEntropy FourierMeasureSelfCharge FourierWitnessPadding
open AdaptivePromotion RelativeSelector RelativeMeasureEntropy
open scoped BigOperators

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

theorem primitiveValues_outer_mean (p : α → ℝ) (q : α → β → ℝ) (s : α → β → ℝ) (x : ℝ) :
    vecMean p (primitiveValues q s) x=(primitiveMask p q s x:ℂ) := by
  unfold primitiveValues primitiveMask vecMean cmean rmean weightedMaskMean
  push_cast
  rfl

theorem selected_history_promotion [DecidableEq ι] (ν : Measure ℝ) [IsFiniteMeasure ν] (M lam ε : ℝ)
    (hM : 0 < M) (hlam : 0 ≤ lam) (hε : 0 < ε)
    (old : ℕ) (w : ι → MaskRow) (T : Finset ι) (hT : T.Nonempty)
    (p : ι → α → ℝ) (q : ι → α → β → ℝ) (s : ι → α → β → ℝ)
    (hlevel : ∀ j, (w j).level = old)
    (hRows : ∀ j, StdRowWitness ν M lam ε (w j) (p j) (q j) (s j))
    (hwm : ∀ j, Measurable ((w j).mask)) (hwb : ∀ j x, 0 ≤ (w j).mask x ∧ (w j).mask x ≤ 1)
    (hstd : standardized ν (uniformOn T) (fun j x => ((w j).mask x : ℂ)) M lam ε) :
    let e : MaskRow:=⟨old+1,rmean (uniformOn T) (fun j=>(w j).mask)⟩
    let P:=joint (uniformOn T) p
    let Q:=fun jt:ι×α=>q jt.1 jt.2
    let Z:=fun jt:ι×α=>s jt.1 jt.2
    StdRowWitness ν M lam ε e P Q Z := by
  classical
  let k:=lam/M
  let e : MaskRow:=⟨old+1,rmean (uniformOn T) (fun j=>(w j).mask)⟩
  let P:=joint (uniformOn T) p
  let Q:=fun jt:ι×α=>q jt.1 jt.2
  let Z:=fun jt:ι×α=>s jt.1 jt.2
  let A : ι→α→ℝ→ℂ:=fun j=>primitiveValues (q j) (s j)
  have hAm (j : ι) (t : α):Measurable (A j t):=primitiveValues_measurable _ _ _
  have hAb (j : ι) (t : α) (x : ℝ):‖A j t x‖≤1:=by
    have hm:=vecMean_bound (q j t) (fun i=>χ (s j t i)) ((hRows j).qnon t) ((hRows j).qsum t)
        (fun _ _=>(χ_norm _ _).le) x
    unfold A primitiveValues
    simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) hm
  have hc : (fun j=>vecMean (p j) (A j))=fun j x=>((w j).mask x:ℂ):=by
    funext j x
    rw [show vecMean (p j) (A j) x=(primitiveMask (p j) (q j) (s j) x:ℂ)
        from primitiveValues_outer_mean _ _ _ _,(hRows j).mask]
  have hBetween := (standardized_diagBound_iff ν _ _ M lam ε hM hlam hε
    (uniformOn_nonneg _) (uniformOn_sum _ hT)
    (fun j=>Complex.continuous_ofReal.measurable.comp (hwm j))
    (fun j x=>by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
        (hwb j x).1,(hwb j x).2])).1 hstd
  change diagBound ν (uniformOn T) (fun j x=>((w j).mask x:ℂ))
    (varianceWeight (uniformOn T) (fun j x=>((w j).mask x:ℂ)) k ε) at hBetween
  rw [←hc] at hBetween
  have hParent := standardized_variance_mixture ν (uniformOn T) p A k ((old:ℝ)*ε) ε
    (div_nonneg hlam hM.le) (by positivity) hε.le (uniformOn_nonneg _) (uniformOn_sum _ hT)
    (fun j=>(hRows j).pnon) (fun j=>(hRows j).psum) hAm hAb
    (fun j=>by have hh:=(hRows j).diag; rw [hlevel j] at hh; exact hh) hBetween
  have he : (old:ℝ)*ε+ε=((old+1:ℕ):ℝ)*ε:=by push_cast;ring
  rw [he] at hParent
  refine ⟨fun jt=>mul_nonneg (uniformOn_nonneg _ _) ((hRows jt.1).pnon _),
    joint_sum_one _ _ (uniformOn_sum _ hT) (fun j=>(hRows j).psum),
    fun jt=>(hRows jt.1).qnon jt.2,fun jt=>(hRows jt.1).qsum jt.2,
    fun jt=>(hRows jt.1).primitive jt.2,hParent,?_⟩
  funext x
  change rmean (joint (uniformOn T) p) (fun jt x=>‖witnessMean (q jt.1 jt.2) (s jt.1 jt.2) x‖^2) x=
    rmean (uniformOn T) (fun j=>(w j).mask) x
  have hFlatten := flattened_mean (uniformOn T) p (fun j t x=>‖witnessMean (q j t) (s j t) x‖^2) x
  rw [hFlatten]
  have hEq : (fun j=>rmean (p j) (fun t x=>‖witnessMean (q j t) (s j t) x‖^2))=fun j=>(w j).mask:=
    funext (fun j=>(hRows j).mask)
  rw [hEq]

theorem actual_std_list_compression (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℝ)
    (M c lam ε γ : ℝ) (L : List MaskRow) (old R : ℕ)
    (p : LevelIndex L old → α → ℝ) (q : LevelIndex L old → α → β → ℝ)
        (s : LevelIndex L old → α → β → ℝ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hlam : 0 < lam) (hε : 0 < ε) (hε1 : ε ≤ 1) (hlamC : lam ≤ c ^ 2 / M ^ 2)
    (hclip : (⌊M / m8eta M⌋₊ : ℝ) * ε ≤ m8delta M)
    (hUm : Measurable U) (hUb : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hL : MaskListGood ν U M γ (m8eta M) L)
    (hsize : (20 : ℝ) ≤ (levelCount L old : ℝ) * stdCompressFrac M lam ε)
    (hCounts : ∀ j < ⌊M / m8eta M⌋₊ + 1, levelCount L j ≤ R)
    (hRoom : ∀ j, old < j → j < ⌊M / m8eta M⌋₊ + 1 → levelCount L j < R)
    (hRows : ∀ j, StdRowWitness ν M lam ε (L.get j.val) (p j) (q j) (s j)) :
    ∃ T : Finset (LevelIndex L old),T.Nonempty ∧ 20≤T.card ∧
      let e : MaskRow:=⟨old+1,selectedMask L old T⟩
      let P:=joint (uniformOn T) p
      let Q:=fun jt:LevelIndex L old×α=>q jt.1 jt.2
      let Z:=fun jt:LevelIndex L old×α=>s jt.1 jt.2
      MaskListGood ν U M γ (m8eta M) (compressAt L e) ∧
      StdRowWitness ν M lam ε e P Q Z ∧
      (∀ j<⌊M/m8eta M⌋₊+1,levelCount (compressAt L e) j≤R) ∧
      encodedCount R (⌊M/m8eta M⌋₊+1) (levelCount L)<
        encodedCount R (⌊M/m8eta M⌋₊+1) (levelCount (compressAt L e)) := by
  classical
  let A:=LevelIndex L old
  let η:=m8eta M
  have hm : 0<M:=by linarith
  have hη : 0<η:=by unfold η m8eta;positivity
  have hd : 0<m8delta M:=by unfold m8delta;positivity
  have hnon : 0<Fintype.card A:=by
    by_contra! h
    have hzero : Fintype.card A=0:=by omega
    have hcount : levelCount L old=0:=(levelIndex_card L old).symm.trans hzero
    rw [hcount,Nat.cast_zero,zero_mul] at hsize
    linarith
  let _ : Nonempty A:=Fintype.card_pos_iff.mp hnon
  let w : A→ℝ→ℝ:=fun i=>(L.get i.val).mask
  let Rw : A→ℝ×ℝ→ℝ:=fun i=>rowResidual M (L.get i.val)
  have hrow (i : A) : MaskGood ν U M γ η (L.get i.val):=hL.each _ (List.get_mem _ _)
  have hwm (i : A) : Measurable (w i):=(hrow i).cont.measurable
  have hwb (i : A) (x : ℝ):0≤w i x ∧ w i x≤1:=(hrow i).bounds x
  have hR (i : A):Continuous (Rw i) ∧ (∀ xy,0≤Rw i xy ∧ Rw i xy≤1):=
    maskResidual_properties M (L.get i.val) hm (hrow i).cont (hrow i).bounds
  have hself (i : A) : rootNovelty ν (Rw i) (fun x=>Real.sqrt (w i x))≤1/10000:=(hrow i).self
  have hnew (i j : A) (hij : i<j):1/1000≤rootNovelty ν (Rw i) (fun x=>Real.sqrt (w j x)):=
    hL.novelty.rel_get_of_lt hij
  have hpot (i : A):(old:ℝ)*η≤rootPotential ν (w i):=by
    have h:((L.get i.val).level:ℝ)*η≤rootPotential ν (w i):=(hrow i).potential
    rw [i.property] at h
    exact h
  obtain ⟨T,hT,hTsub,hStd,hfrac⟩:=standardized_entropy_selection ν
    (fun i x=>(w i x:ℂ)) (Finset.univ : Finset A) Finset.univ_nonempty M lam ε
    hm hlam hε hν (fun i=>Complex.continuous_ofReal.measurable.comp (hwm i))
    (fun i x=>by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hwb i x).1,(hwb i x).2])
  have hfrac' : stdCompressFrac M lam ε≤(T.card:ℝ)/(levelCount L old:ℝ):=by
    unfold stdCompressFrac stdCompressPrice
    rw [show 16*M/lam*(M*Real.log ((1+ε)/ε))=16*M^2/lam*Real.log ((1+ε)/ε) by ring]
    simpa only [←neg_mul,Finset.card_univ,show Fintype.card A=levelCount L old from levelIndex_card
        L old] using hfrac
  have hcountPos : 0<(levelCount L old:ℝ):=by
      exact_mod_cast
        (show 0<levelCount L old from (levelIndex_card L old) ▸ hnon)
  have hT20 : 20≤T.card:=by
    have hh : (levelCount L old:ℝ)*stdCompressFrac M lam ε≤(T.card:ℝ):=by
      rw [mul_comm]
      exact (le_div_iff₀ hcountPos).1 hfrac'
    exact_mod_cast hsize.trans hh
  let W:=selectedMask L old T
  let e : MaskRow:=⟨old+1,W⟩
  let P:=joint (uniformOn T) p
  let Q:=fun jt:A×α=>q jt.1 jt.2
  let Z:=fun jt:A×α=>s jt.1 jt.2
  have hWm : Measurable W:=rmean_measurable (uniformOn T) w hwm
  have hWb (x : ℝ):0≤W x ∧ W x≤1:=rmean_bounds (uniformOn T) w (uniformOn_nonneg _)
      (uniformOn_sum _ hT) hwb x
  have hJ:=m14_level_promotion ν (uniformOn T) w Rw M hm hν (uniformOn_nonneg _)
      (uniformOn_sum _ hT)
    (uniformOn_square_bound T hT hT20) hwm (fun t x=>(hwb t x).1) (fun t x=>(hwb t x).2)
    (fun t=>(hR t).1.measurable) (fun t xy=>(hR t).2 xy |>.1) (fun t xy=>(hR t).2 xy |>.2) hself
        hnew
  change η≤rootPotential ν W-∑ t,uniformOn T t*rootPotential ν (w t) at hJ
  have hsum : (old:ℝ)*η≤∑ t,uniformOn T t*rootPotential ν (w t):=by
    calc
      _=∑ t,uniformOn T t*((old:ℝ)*η):=by rw [←Finset.sum_mul,uniformOn_sum _ hT,one_mul]
      _≤_:=Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left (hpot t) (uniformOn_nonneg _ _))
  have hpotNew : ((old+1:ℕ):ℝ)*η≤rootPotential ν W:=by push_cast;linarith
  have hcapReal := hpotNew.trans (rootPotential_bounds ν W M hν hWm hWb).2
  have hCapNat : old+1≤⌊M/η⌋₊:= Nat.le_floor ((le_div_iff₀ hη).mpr hcapReal)
  have hHistory : StdRowWitness ν M lam ε e P Q Z:=
    selected_history_promotion ν M lam ε hm hlam.le hε old (fun i:A=>L.get i.val) T hT p q s
        (fun i=>i.property) hRows hwm hwb hStd
  have hclip' : (e.level:ℝ)*ε≤m8delta M:=by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hCapNat) hε.le).trans hclip
  have hselfNew:=std_row_self_charge ν M lam ε hm hlam.le hε.le hε1 hν e P Q Z hd hclip' hHistory
  have hselfMargin:=explicit_self_charge_margin M c hM hc.le hc1
  have hSelfLe : rowNovelty ν M e e≤1/10000:=by
    apply hselfNew.trans
    have hroot : Real.sqrt (2*lam)≤Real.sqrt (2*(c^2/M^2)):=Real.sqrt_le_sqrt (by linarith)
    have hh : 4*M*Real.sqrt (2*lam)≤4*M*Real.sqrt (2*(c^2/M^2)):=mul_le_mul_of_nonneg_left hroot
        (by positivity)
    exact (add_le_add (le_refl (3*M^2*Real.sqrt (m8delta M))) hh).trans
        (by simpa [m8delta] using hselfMargin.le)
  have hWc : Continuous W:=by
    change Continuous e.mask
    rw [←hHistory.mask]
    exact primitive_mask_continuous P Q Z
  have hW0 : W 0=1:=by
    change e.mask 0=1
    rw [←hHistory.mask]
    exact primitive_mask_zero P Q Z hHistory.psum hHistory.qsum
  have hdrop : γ≤massDrop ν U W:=compressed_row_drop ν U M γ η L hL T hT (fun i:A=>i.val) hUm hUb
  have heGood : MaskGood ν U M γ η e:=⟨hWc,hWb,hW0,hpotNew,hSelfLe,hdrop,hCapNat⟩
  have hjump : old<e.level:=by change old<old+1;omega
  have hlist:=compressAt_preserves ν U M γ η hm L hL e heGood old hjump T hT (fun i:A=>i.val)
    (fun i _=>i.property) rfl
  have htarget : e.level<⌊M/η⌋₊+1:=by change old+1<_;omega
  obtain ⟨hcount',hmono⟩:=compressAt_count_mono L e R (⌊M/η⌋₊+1) htarget hCounts
      (hRoom _ hjump htarget)
  exact ⟨T,hT,hT20,hlist,hHistory,hcount',hmono⟩

theorem complete_std_compression_step (ν : Measure ℝ) [IsFiniteMeasure ν] (U : ℝ → ℝ)
    (M c lam ε γ : ℝ) (L : List MaskRow) (R : ℕ)
    (hM : 1 ≤ M) (hν : ν.real Set.univ ≤ M) (hc : 0 < c) (hc1 : c ≤ 1 / 10 ^ 6)
    (hlam : 0 < lam) (hε : 0 < ε) (hε1 : ε ≤ 1) (hlamC : lam ≤ c ^ 2 / M ^ 2)
    (hclip : (⌊M / m8eta M⌋₊ : ℝ) * ε ≤ m8delta M)
    (hUm : Measurable U) (hUb : ∀ x, 0 ≤ U x ∧ U x ≤ 1)
    (hL : MaskListGood ν U M γ (m8eta M) L)
    (hWitness : StdCommonWitnessed ν M lam ε L)
    (hR : stdCompressCapacity M lam ε ≤ R)
    (hFull : ∃ j < ⌊M / m8eta M⌋₊ + 1, R ≤ levelCount L j)
    (hCount : ∀ j < ⌊M / m8eta M⌋₊ + 1, levelCount L j ≤ R) :
    ∃ e : MaskRow,
      MaskListGood ν U M γ (m8eta M) (compressAt L e) ∧
      StdCommonWitnessed ν M lam ε (compressAt L e) ∧
      (∀ j<⌊M/m8eta M⌋₊+1,levelCount (compressAt L e) j≤R) ∧
      encodedCount R (⌊M/m8eta M⌋₊+1) (levelCount L)<
        encodedCount R (⌊M/m8eta M⌋₊+1) (levelCount (compressAt L e)) := by
  classical
  obtain ⟨old,hold,holdFull,hRoom⟩:=highest_full_level L R _ hFull hCount
  have hsize : (20:ℝ)≤(levelCount L old:ℝ)*stdCompressFrac M lam ε:=by
    apply (stdCompressCapacity_size M lam ε).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact_mod_cast hR.trans holdFull.ge
  obtain ⟨α,β,fα,fβ,hRows⟩:=hWitness
  let _ : Fintype α:=fα
  let _ : Fintype β:=fβ
  let A:=LevelIndex L old
  have hall (j : A):∃ (p : α→ℝ) (q : α→β→ℝ) (s : α→β→ℝ),
      StdRowWitness ν M lam ε (L.get j.val) p q s :=
    hRows _ (List.get_mem _ _)
  choose p q s hRow using hall
  obtain ⟨T,hT,hT20,hLG,hNew,hCounts,hmono⟩:=
    actual_std_list_compression ν U M c lam ε γ L old R p q s hM hν hc hc1
      hlam hε hε1 hlamC hclip hUm hUb hL hsize hCount hRoom hRow
  let e : MaskRow:=⟨old+1,selectedMask L old T⟩
  let P:=joint (uniformOn T) p
  let Q:=fun jt:A×α=>q jt.1 jt.2
  let Z:=fun jt:A×α=>s jt.1 jt.2
  have hOldWitness : StdCommonWitnessed ν M lam ε L:=⟨α,β,fα,fβ,hRows⟩
  have hNewWitness:=std_common_extend ν M lam ε L (compressAt L e) e P Q Z hOldWitness hNew
      (fun a ha=>by
    unfold compressAt at ha
    rw [List.mem_append,List.mem_singleton] at ha
    rcases ha with ha|ha
    · exact Or.inl ((retainAt_mem _ _ _).mp ha).1
    · exact Or.inr ha)
  exact ⟨e,hLG,hNewWitness,hCounts,hmono⟩


end FourierStandardizedCompression

end
end FourierBank
