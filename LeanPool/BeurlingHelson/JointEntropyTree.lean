/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.StrongEntropySelector

/-! # Entropy accounting for covers by finite sets -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace JointEntropyTree
open scoped BigOperators
open MeasureTheory BinaryEntropy WeakSelectionCore WeakVarianceCore WeakMeasureCore
    WeakMeasureSelection EntropyMeasureSelection StrongEntropySelector
variable {τ : Type*} [DecidableEq τ]

/-- The sum of the cardinalities of the sets in the list. -/
def massCard (L : List (Finset τ)) : ℝ := (L.map fun U=>(U.card:ℝ)).sum
/-- The sum over the sets `U` in the list of `|U| * log (|S| / |U|)`. -/
def spent (S : Finset τ) (L : List (Finset τ)) : ℝ :=
  (L.map fun U=>(U.card:ℝ)*Real.log ((S.card:ℝ)/(U.card:ℝ))).sum
/-- The sum over the sets `U` in the list of `|U| * E U`. -/
def leafValue (E : Finset τ → ℝ) (L : List (Finset τ)) : ℝ :=
  (L.map fun U=>(U.card:ℝ)*E U).sum

omit [DecidableEq τ] in
theorem mass_append (L K : List (Finset τ)) : massCard (L++K)=massCard L+massCard K := by
  simp [massCard,List.sum_append]
omit [DecidableEq τ] in
theorem spent_append (S : Finset τ) (L K : List (Finset τ)) :
    spent S (L++K)=spent S L+spent S K := by simp [spent,List.sum_append]
omit [DecidableEq τ] in
theorem leafValue_append (E : Finset τ → ℝ) (L K : List (Finset τ)) :
    leafValue E (L++K)=leafValue E L+leafValue E K := by simp [leafValue,List.sum_append]

omit [DecidableEq τ] in
theorem spent_rebase (S V : Finset τ) (L : List (Finset τ))
    (hS : S.Nonempty) (hV : V.Nonempty) (hL : ∀ U ∈ L, U.Nonempty) :
    spent S L=spent V L+massCard L*Real.log ((S.card:ℝ)/(V.card:ℝ)) := by
  induction L with
  | nil => simp [spent,massCard]
  | cons U L ih =>
    have hU := hL U (by simp)
    have hL' : ∀ W∈L,W.Nonempty := fun W hW=>hL W (by simp [hW])
    have hS0 : 0<(S.card:ℝ) := by exact_mod_cast hS.card_pos
    have hV0 : 0<(V.card:ℝ) := by exact_mod_cast hV.card_pos
    have hU0 : 0<(U.card:ℝ) := by exact_mod_cast hU.card_pos
    have he : Real.log ((S.card:ℝ)/(U.card:ℝ))=
        Real.log ((S.card:ℝ)/(V.card:ℝ))+Real.log ((V.card:ℝ)/(U.card:ℝ)) := by
      rw [Real.log_div hS0.ne' hU0.ne',Real.log_div hS0.ne' hV0.ne',Real.log_div hV0.ne' hU0.ne']
      ring
    simp only [spent,massCard,List.map_cons,List.sum_cons] at *
    rw [he,ih hL']
    ring

/-- Summing any function over all sets of the list, with multiplicity, gives its sum over `S`. -/
def coverLinear (S : Finset τ) (L : List (Finset τ)) : Prop :=
  ∀ f : τ→ℝ, (L.map fun U=>∑ t∈U,f t).sum=∑ t∈S,f t

omit [DecidableEq τ] in
theorem coverLinear_single (S : Finset τ) : coverLinear S [S] := by intro f; simp

theorem coverLinear_append (S V W : Finset τ) (L K : List (Finset τ))
    (hD : Disjoint V W) (hU : V ∪ W = S)
    (hL : coverLinear V L) (hK : coverLinear W K) : coverLinear S (L++K) := by
  intro f
  rw [List.map_append,List.sum_append,hL f,hK f,←Finset.sum_union hD,hU]

omit [DecidableEq τ] in
theorem coverLinear_mass (S : Finset τ) (L : List (Finset τ)) (h : coverLinear S L) :
    massCard L=(S.card:ℝ) := by
  have hh := h (fun _=>1)
  simpa [massCard] using hh

/-- Exact complete refinement: no selected branch is lost. All terminal
cells are good, cover the initial set linearly, and their cardinal-weighted
logarithmic entropy is paid for by the total terminal energy gain. -/
theorem full_binary_refinement (good : Finset τ → Prop) (E : Finset τ → ℝ) (C : ℝ)
    (step : ∀ S : Finset τ,S.Nonempty→¬good S→
      ∃ V W : Finset τ,V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧ V∪W=S ∧
        (V.card:ℝ)*Real.log ((S.card:ℝ)/(V.card:ℝ))+
        (W.card:ℝ)*Real.log ((S.card:ℝ)/(W.card:ℝ)) ≤
        C*((V.card:ℝ)*E V+(W.card:ℝ)*E W-(S.card:ℝ)*E S))
    (S : Finset τ) (hS : S.Nonempty) :
    ∃ L : List (Finset τ), (∀ U∈L,U.Nonempty ∧ U⊆S ∧ good U) ∧ coverLinear S L ∧
      spent S L≤C*(leafValue E L-(S.card:ℝ)*E S) := by
  classical
  revert hS
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    by_cases hg : good S
    · refine ⟨[S],?_,coverLinear_single _,?_⟩
      · intro U hU; have he : U=S := by simpa using hU
        subst U; exact ⟨hS,Finset.Subset.rfl,hg⟩
      · simp [spent,leafValue,div_self (show (S.card:ℝ)≠0 by exact_mod_cast hS.card_ne_zero)]
    · obtain ⟨V,W,hV,hW,hD,hU,hprice⟩ := step S hS hg
      have hVS : V⊆S := by rw [←hU]; exact Finset.subset_union_left
      have hWS : W⊆S := by rw [←hU]; exact Finset.subset_union_right
      have hVs : V⊂S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hVS,?_⟩
        intro he
        obtain ⟨t,ht⟩ := hW
        exact Finset.disjoint_left.mp hD (by rw [he]; exact hWS ht) ht
      have hWs : W⊂S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hWS,?_⟩
        intro he
        obtain ⟨t,ht⟩ := hV
        exact Finset.disjoint_left.mp hD ht (by rw [he]; exact hVS ht)
      obtain ⟨L,hL,hLc,hLp⟩ := ih V hVs hV
      obtain ⟨K,hK,hKc,hKp⟩ := ih W hWs hW
      refine ⟨L++K,?_,coverLinear_append S V W L K hD hU hLc hKc,?_⟩
      · intro U hU'
        rcases List.mem_append.mp hU' with hUL|hUK
        · obtain ⟨hne,hsub,hg'⟩ := hL U hUL; exact ⟨hne,hsub.trans hVS,hg'⟩
        · obtain ⟨hne,hsub,hg'⟩ := hK U hUK; exact ⟨hne,hsub.trans hWS,hg'⟩
      · rw [spent_append,leafValue_append,
          spent_rebase S V L hS hV (fun U hU=>(hL U hU).1),
          spent_rebase S W K hS hW (fun U hU=>(hK U hU).1),
          coverLinear_mass V L hLc,coverLinear_mass W K hKc]
        linarith

omit [DecidableEq τ] in
theorem coverLinear_refined (S : Finset τ) (B : List (Finset τ)) (C : ℝ)
    (good : Finset τ → Prop) (E : Finset τ → ℝ)
    (hS : S.Nonempty)
    (hB : ∀ V ∈ B, V.Nonempty ∧ V ⊆ S)
    (step : ∀ V : Finset τ,V.Nonempty→
      ∃ L : List (Finset τ), (∀ U∈L,U.Nonempty ∧ U⊆V ∧ good U) ∧ coverLinear V L ∧
        spent V L≤C*(leafValue E L-(V.card:ℝ)*E V)) :
    ∃ L : List (Finset τ),
      (∀ U∈L,U.Nonempty ∧ U⊆S ∧ good U ∧ ∃ V∈B,U⊆V) ∧
      (∀ f : τ→ℝ,(L.map fun U=>∑ t∈U,f t).sum=(B.map fun V=>∑ t∈V,f t).sum) ∧
      spent S L≤spent S B+C*(leafValue E L-leafValue E B) := by
  classical
  induction B with
  | nil =>
    refine ⟨[],?_,?_,?_⟩
    · simp
    · simp
    · simp [spent,leafValue]
  | cons V B ih =>
    have hV := hB V (by simp)
    have hB' : ∀ W∈B,W.Nonempty ∧ W⊆S := fun W hW=>hB W (by simp [hW])
    obtain ⟨L,hL,hLc,hLp⟩ := step V hV.1
    obtain ⟨K,hK,hKc,hKp⟩ := ih hB'
    refine ⟨L++K,?_,?_,?_⟩
    · intro U hU
      rcases List.mem_append.mp hU with hUL|hUK
      · obtain ⟨hne,hsub,hgood⟩ := hL U hUL
        exact ⟨hne,hsub.trans hV.2,hgood,V,by simp,hsub⟩
      · obtain ⟨hne,hsub,hgood, W,hWB,hUW⟩ := hK U hUK
        exact ⟨hne,hsub,hgood,W,by simp [hWB],hUW⟩
    · intro f
      rw [List.map_append,List.sum_append,hLc f,hKc f,List.map_cons,List.sum_cons]
    · rw [spent_append,leafValue_append,spent_rebase S V L hS hV.1 (fun U hU=>(hL U hU).1),
          coverLinear_mass V L hLc]
      simp only [spent,leafValue,List.map_cons,List.sum_cons] at *
      linarith

omit [DecidableEq τ] in
theorem sum_list_mono (L : List (Finset τ)) (f g : Finset τ → ℝ)
    (h : ∀ U ∈ L, f U ≤ g U) : (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => simp
  | cons U L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h U (by simp)) (ih (fun W hW=>h W (by simp [hW])))

omit [DecidableEq τ] in
theorem spent_bound_by_count (S : Finset τ) (B : List (Finset τ)) (K : ℝ)
    (hS : S.Nonempty) (hK : 0 < K) (hcount : (B.length : ℝ) ≤ K)
    (hB : ∀ V ∈ B, V.Nonempty) (hcover : coverLinear S B) :
    spent S B≤(S.card:ℝ)*Real.log K := by
  have hS0 : 0<(S.card:ℝ) := by exact_mod_cast hS.card_pos
  have hterm (V : Finset τ) (hV : V∈B) :
      (V.card:ℝ)*Real.log ((S.card:ℝ)/(V.card:ℝ)) ≤
      (V.card:ℝ)*Real.log K+(S.card:ℝ)/K-(V.card:ℝ) := by
    have hV0 : 0<(V.card:ℝ) := by exact_mod_cast (hB V hV).card_pos
    have hh := Real.log_le_sub_one_of_pos (div_pos hS0 (mul_pos hK hV0))
    rw [Real.log_div hS0.ne' (mul_pos hK hV0).ne',Real.log_mul hK.ne' hV0.ne'] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hV0.le
    have he : (V.card:ℝ)*((S.card:ℝ)/(K*(V.card:ℝ))-1)=(S.card:ℝ)/K-(V.card:ℝ) := by field_simp
    rw [he] at hh'
    rw [Real.log_div hS0.ne' hV0.ne']
    linarith
  have hsum := sum_list_mono B _ _ hterm
  have he : (B.map fun V=>(V.card:ℝ)*Real.log K+(S.card:ℝ)/K-(V.card:ℝ)).sum=
      massCard B*Real.log K+(B.length:ℝ)*((S.card:ℝ)/K)-massCard B := by
    clear hcount hB hcover hterm hsum
    induction B with
    | nil => simp [massCard]
    | cons V B ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,massCard]
          at *
      rw [ih]
      ring
  rw [he,coverLinear_mass S B hcover] at hsum
  have hlen := mul_le_mul_of_nonneg_right hcount (div_nonneg hS0.le hK.le)
  have hmul : K*((S.card:ℝ)/K)=(S.card:ℝ) := by field_simp
  rw [hmul] at hlen
  exact hsum.trans (by linarith)

omit [DecidableEq τ] in
theorem leaf_price_exists (S : Finset τ) (L : List (Finset τ)) (E : Finset τ → ℝ)
    (hS : S.Nonempty) (hL : ∀ U ∈ L, U.Nonempty)
    (hcover : coverLinear S L)
    (hprice : spent S L ≤ leafValue E L - (S.card : ℝ) * E S) :
    ∃ U∈L,Real.log ((S.card:ℝ)/(U.card:ℝ))≤E U-E S := by
  classical
  by_contra! hbad
  have hne : L≠[] := by
    intro he
    have hmass := coverLinear_mass S L hcover
    simp [he,massCard] at hmass
    exact hS.card_ne_zero (by exact_mod_cast hmass.symm)
  have hsum : (L.map fun U=>(U.card:ℝ)*(E U-E S)).sum<spent S L := by
    have hl (L' : List (Finset τ)) (hsub : ∀ U∈L',U∈L) :
        (L'.map fun U=>(U.card:ℝ)*(E U-E S)).sum≤spent S L' := by
      apply sum_list_mono
      intro U hU
      exact mul_le_mul_of_nonneg_left (hbad U (hsub U hU)).le (Nat.cast_nonneg _)
    cases L with
    | nil => contradiction
    | cons U L' =>
      simp only [List.map_cons,List.sum_cons,spent]
      have hU : U∈U::L' := by simp
      have hU0 : 0<(U.card:ℝ) := by exact_mod_cast (hL U hU).card_pos
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hbad U hU) hU0)
        (hl L' (fun W hW=>by simp [hW]))
  have he : (L.map fun U=>(U.card:ℝ)*(E U-E S)).sum=leafValue E L-massCard L*E S := by
    clear hL hcover hprice hbad hne hsum
    induction L with
    | nil => simp [leafValue,massCard]
    | cons U L' ih =>
      simp only [List.map_cons,List.sum_cons,leafValue,massCard] at *
      rw [ih]
      ring
  rw [he,coverLinear_mass S L hcover] at hsum
  exact not_lt_of_ge hprice hsum

omit [DecidableEq τ] in
theorem leafValue_combination (L : List (Finset τ)) (E P : Finset τ → ℝ) (C D : ℝ) :
    leafValue (fun U=>C*E U+D*P U) L=C*leafValue E L+D*leafValue P L := by
  induction L with
  | nil => simp [leafValue]
  | cons U L ih =>
    simp only [leafValue,List.map_cons,List.sum_cons] at *
    rw [ih]
    ring

omit [DecidableEq τ] in
/-- Every macro bin has been refined, so its descendant means collectively
preserve the parent. If the full refinement has a weighted convex potential
gain, one descendant pays its complete logarithmic probability price using
the same combined energy/power potential. -/
theorem macro_priced_descendant (S : Finset τ) (L B : List (Finset τ))
    (E P : Finset τ → ℝ) (C K δ : ℝ)
    (hS : S.Nonempty) (hL : ∀ U ∈ L, U.Nonempty) (hcover : coverLinear S L)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hδ : 0 < δ)
    (hspent : spent S L ≤ spent S B + C * (leafValue E L - leafValue E B))
    (hBcap : spent S B ≤ (S.card : ℝ) * Real.log K)
    (hEB : (S.card : ℝ) * E S ≤ leafValue E B)
    (hP : (S.card : ℝ) * δ ≤ leafValue P L - (S.card : ℝ) * P S) :
    ∃ U∈L,Real.log ((S.card:ℝ)/(U.card:ℝ))≤
      C*(E U-E S)+(Real.log K/δ)*(P U-P S) := by
  let D := Real.log K/δ
  have hD : 0≤D := div_nonneg (Real.log_nonneg hK) hδ.le
  have hPe := mul_le_mul_of_nonneg_left hP hD
  have hE := mul_le_mul_of_nonneg_left hEB hC
  have he : D*((S.card:ℝ)*δ)=(S.card:ℝ)*Real.log K := by dsimp [D]; field_simp
  rw [he] at hPe
  have hcharge : spent S L≤
      leafValue (fun U=>C*E U+D*P U) L-(S.card:ℝ)*(C*E S+D*P S) := by
    rw [leafValue_combination]
    linarith
  obtain ⟨U,hU,hprice⟩ := leaf_price_exists S L (fun U=>C*E U+D*P U) hS hL hcover hcharge
  exact ⟨U,hU,by dsimp [D] at *; linarith⟩

variable {β : Type*} [DecidableEq β]

omit [DecidableEq τ] in
/-- Actual fibers of an observed finite label map give a list of macro bins,
with exact cardinal/linear-cover identity and no more than the number of
distinct observed labels. -/
theorem label_bins (S : Finset τ) (bin : τ → β) :
    let B := (S.image bin).toList.map (fun b=>child S bin b)
    (∀ V∈B,V.Nonempty ∧ V⊆S ∧ ∃ b∈S.image bin,V=child S bin b) ∧
    coverLinear S B ∧ B.length=(S.image bin).card := by
  classical
  let B := (S.image bin).toList.map (fun b=>child S bin b)
  refine ⟨?_,?_,?_⟩
  · intro V hV
    obtain ⟨b,hb,hbV⟩ := List.mem_map.mp hV
    have hb' : b∈S.image bin := Finset.mem_toList.mp hb
    subst V
    obtain ⟨t,ht,hbin⟩ := Finset.mem_image.mp hb'
    exact ⟨⟨t,Finset.mem_filter.mpr ⟨ht,hbin⟩⟩,Finset.filter_subset _ _,b,hb',rfl⟩
  · intro f
    change (((S.image bin).toList.map (fun b=>child S bin b)).map (fun V=>∑ t∈V,f t)).sum=_
    rw [List.map_map]
    rw [Finset.sum_map_toList]
    exact Finset.sum_fiberwise_of_maps_to (fun t ht=>Finset.mem_image.mpr ⟨t,ht,rfl⟩) f
  · simp

variable {X : Type*} [MeasurableSpace X] [Fintype τ] (μ : Measure X) [IsFiniteMeasure μ]

theorem actual_full_strong_refinement (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (M α : ℝ) (hM : 0 < M) (hα : 0 < α)
    (hμ : μ.real Set.univ ≤ M) (ham : ∀ i, Measurable (a i)) (ha : ∀ i x, ‖a i x‖ ≤ 1) :
    ∃ L : List (Finset τ),
      (∀ U∈L,U.Nonempty ∧ U⊆S ∧ strongWeak μ (uniformOn U) a M (α^2)) ∧
      coverLinear S L ∧ spent S L≤(16*M/α^2)*
        (leafValue (fun U=>menergy μ (vecMean (uniformOn U) a)) L-
          (S.card:ℝ)*menergy μ (vecMean (uniformOn S) a)) := by
  classical
  let good := fun U : Finset τ=>strongWeak μ (uniformOn U) a M (α^2)
  let E := fun U : Finset τ=>menergy μ (vecMean (uniformOn U) a)
  let C := 16*M/α^2
  have step (F : Finset τ) (hF : F.Nonempty) (hbad : ¬good F) :
      ∃ V W : Finset τ,V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧ V∪W=F ∧
        (V.card:ℝ)*Real.log ((F.card:ℝ)/(V.card:ℝ))+
        (W.card:ℝ)*Real.log ((F.card:ℝ)/(W.card:ℝ)) ≤
        C*((V.card:ℝ)*E V+(W.card:ℝ)*E W-(F.card:ℝ)*E F) := by
    obtain ⟨A,hfull,hprice⟩ := actual_strong_entropy_split_all μ a F hF M α hM hα hμ ham ha hbad
    let bin : τ→Bool := fun i=>decide (i∈A)
    let bt : ↥(F.image bin) := ⟨true,by rw [hfull]; simp⟩
    let bf : ↥(F.image bin) := ⟨false,by rw [hfull]; simp⟩
    let V := child F bin true
    let W := child F bin false
    have hV : V.Nonempty := child_nonempty F bin bt
    have hW : W.Nonempty := child_nonempty F bin bf
    have hD : Disjoint V W := by
      rw [Finset.disjoint_left]
      intro t htV htW
      have h1 : bin t=true := (Finset.mem_filter.mp htV).2
      have h2 : bin t=false := (Finset.mem_filter.mp htW).2
      rw [h1] at h2
      contradiction
    have hU : V∪W=F := by
      ext t
      change t∈(F.filter (fun i=>bin i=true))∪(F.filter (fun i=>bin i=false)) ↔ t∈F
      simp only [Finset.mem_union,Finset.mem_filter]
      constructor
      · rintro (⟨ht,_⟩|⟨ht,_⟩) <;> exact ht
      · intro ht
        cases h : bin t
        · exact Or.inr ⟨ht,rfl⟩
        · exact Or.inl ⟨ht,rfl⟩
    have hF0 : 0<(F.card:ℝ) := by exact_mod_cast hF.card_pos
    have hV0 : 0<(V.card:ℝ) := by exact_mod_cast hV.card_pos
    have hW0 : 0<(W.card:ℝ) := by exact_mod_cast hW.card_pos
    let Q := childProb F bin
    change (∑ j,Q j*(-Real.log (Q j)))≤C*((∑ j,Q j*E (child F bin j.val))-E F) at hprice
    rw [image_bool_sum F A hfull _ bt bf rfl rfl,image_bool_sum F A hfull _ bt bf rfl rfl] at hprice
    change ((V.card:ℝ)/(F.card:ℝ))*(-Real.log ((V.card:ℝ)/(F.card:ℝ)))+
       ((W.card:ℝ)/(F.card:ℝ))*(-Real.log ((W.card:ℝ)/(F.card:ℝ)))≤
       C*((((V.card:ℝ)/(F.card:ℝ))*E V+((W.card:ℝ)/(F.card:ℝ))*E W)-E F) at hprice
    have hh := mul_le_mul_of_nonneg_right hprice hF0.le
    have hv : -Real.log ((V.card:ℝ)/(F.card:ℝ))=Real.log ((F.card:ℝ)/(V.card:ℝ)) := by
      rw [Real.log_div hV0.ne' hF0.ne',Real.log_div hF0.ne' hV0.ne']; ring
    have hw : -Real.log ((W.card:ℝ)/(F.card:ℝ))=Real.log ((F.card:ℝ)/(W.card:ℝ)) := by
      rw [Real.log_div hW0.ne' hF0.ne',Real.log_div hF0.ne' hW0.ne']; ring
    rw [hv,hw] at hh
    have hleft : (((V.card:ℝ)/(F.card:ℝ))*Real.log ((F.card:ℝ)/(V.card:ℝ))+
       ((W.card:ℝ)/(F.card:ℝ))*Real.log ((F.card:ℝ)/(W.card:ℝ)))*(F.card:ℝ)=
       (V.card:ℝ)*Real.log ((F.card:ℝ)/(V.card:ℝ))+
       (W.card:ℝ)*Real.log ((F.card:ℝ)/(W.card:ℝ)) := by
      field_simp
    have hright : C*((((V.card:ℝ)/(F.card:ℝ))*E V+((W.card:ℝ)/(F.card:ℝ))*E W)-E F)*(F.card:ℝ)=
       C*((V.card:ℝ)*E V+(W.card:ℝ)*E W-(F.card:ℝ)*E F) := by
      field_simp
    rw [hleft,hright] at hh
    exact ⟨V,W,hV,hW,hD,hU,hh⟩
  exact full_binary_refinement good E C step S hS

theorem actual_macro_refinement [Finite β] (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (bin : τ → β) (K M α : ℝ) (hK : 0 < K) (hcount : ((S.image bin).card : ℝ) ≤ K)
    (hM : 0 < M) (hα : 0 < α) (hμ : μ.real Set.univ ≤ M)
    (ham : ∀ i, Measurable (a i)) (ha : ∀ i x, ‖a i x‖ ≤ 1) :
    ∃ L : List (Finset τ),
      (∀ U∈L,U.Nonempty ∧ U⊆S ∧ strongWeak μ (uniformOn U) a M (α^2) ∧
        ∃ b∈S.image bin,U⊆child S bin b) ∧
      coverLinear S L ∧
      spent S L≤(S.card:ℝ)*Real.log K+(16*M/α^2)*
       (leafValue (fun U=>menergy μ (vecMean (uniformOn U) a)) L-
        leafValue (fun U=>menergy μ (vecMean (uniformOn U) a))
            ((S.image bin).toList.map fun b=>child S bin b)) := by
  cases nonempty_fintype β
  classical
  let B := (S.image bin).toList.map (fun b=>child S bin b)
  let E := fun U : Finset τ=>menergy μ (vecMean (uniformOn U) a)
  let good := fun U=>strongWeak μ (uniformOn U) a M (α^2)
  have hb := label_bins S bin
  change (∀ V∈B,V.Nonempty ∧ V⊆S ∧ ∃ b∈S.image bin,V=child S bin b) ∧ coverLinear S B ∧
      B.length=(S.image bin).card at hb
  obtain ⟨hB,hcover,hBcount⟩ := hb
  obtain ⟨L,hL,hLc,hLp⟩ := coverLinear_refined S B (16*M/α^2) good E hS
    (fun V hV=>⟨(hB V hV).1,(hB V hV).2.1⟩)
    (fun V hV=>actual_full_strong_refinement μ a V hV M α hM hα hμ ham ha)
  have cap := spent_bound_by_count S B K hS hK (by rw [hBcount]; exact hcount)
    (fun V hV=>(hB V hV).1) hcover
  refine ⟨L,?_,?_,?_⟩
  · intro U hU
    obtain ⟨hn,hs,hg,V,hVB,hUV⟩ := hL U hU
    obtain ⟨b,hb,he⟩ := (hB V hVB).2.2
    exact ⟨hn,hs,hg,b,hb,he ▸ hUV⟩
  · intro f
    rw [hLc f,hcover f]
  · change spent S L≤(S.card:ℝ)*Real.log K+(16*M/α^2)*(leafValue E L-leafValue E B)
    exact hLp.trans (by linarith)

omit [MeasurableSpace X] in
theorem uniform_mean_card (a : τ → X → ℂ) (U : Finset τ) (hU : U.Nonempty) (x : X) :
    (U.card:ℂ)*vecMean (uniformOn U) a x=∑ i∈U,a i x := by
  classical
  have hU0 : (U.card:ℂ)≠0 := by exact_mod_cast hU.card_ne_zero
  unfold vecMean cmean
  rw [Finset.mul_sum]
  have he (i : τ) : (U.card:ℂ)*((uniformOn U i:ℂ)*a i x)=if i∈U then a i x else 0 := by
    by_cases hi : i∈U
    · simp [uniformOn,hi,hU0]
    · simp [uniformOn,hi]
  simp_rw [he]
  rw [←Finset.sum_filter]
  congr
  ext i
  simp

omit [DecidableEq τ] [Fintype τ] in
theorem complex_linear_cover (S : Finset τ) (L : List (Finset τ)) (hcover : coverLinear S L)
    (f : τ → ℂ) : (L.map fun U=>∑ i∈U,f i).sum=∑ i∈S,f i := by
  have hR := hcover (fun i=>(f i).re)
  have hI := hcover (fun i=>(f i).im)
  have hRl (K : List (Finset τ)) :
      ((K.map fun U=>∑ i∈U,f i).sum).re=(K.map fun U=>∑ i∈U,(f i).re).sum := by
    induction K with
    | nil => simp
    | cons U K ih => simp [Complex.add_re,Complex.re_sum,ih]
  have hIl (K : List (Finset τ)) :
      ((K.map fun U=>∑ i∈U,f i).sum).im=(K.map fun U=>∑ i∈U,(f i).im).sum := by
    induction K with
    | nil => simp
    | cons U K ih => simp [Complex.add_im,Complex.im_sum,ih]
  apply Complex.ext
  · rw [hRl,Complex.re_sum]; exact hR
  · rw [hIl,Complex.im_sum]; exact hI

omit [MeasurableSpace X] in
theorem cover_barycenter (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (L : List (Finset τ)) (hL : ∀ U ∈ L, U.Nonempty) (hcover : coverLinear S L) (x : X) :
    (L.map fun U=>(U.card:ℂ)*vecMean (uniformOn U) a x).sum=
      (S.card:ℂ)*vecMean (uniformOn S) a x := by
  rw [uniform_mean_card a S hS x,←complex_linear_cover S L hcover (fun i=>a i x)]
  congr 1
  apply List.map_congr_left
  intro U hU
  exact uniform_mean_card a U (hL U hU) x

end JointEntropyTree


end
end FourierBank
