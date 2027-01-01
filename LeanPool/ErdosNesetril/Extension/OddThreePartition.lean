/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Extension.PairCapacity

/-! Combining the exterior and class budgets in Section 7.3. -/

@[expose] public section

/- EN.Extension.AdditionalPairs -/
section
/- EN.Extension.GeneralClassBudget -/
section


namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The singleton and forbidden-colour contributions in Sections 7.3–7.4. -/
theorem classAndColour_cost_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    let E := Finset.univ \ enlargedRegionVertices G r
    let A : ℝ := internalExtraCount G r
    let σ (x : V) : ℝ := (unpairedOriginalNeighbors G r x).card
    let f (x : V) : ℝ := (G.neighborFinset x ∩ enlargedRegionVertices G r).card
    A + (∑ x ∈ E, (σ x + f x * ((D : ℝ) - f x) / ((149 / 100 : ℝ) * D))) ≤
      (675 / 1000 : ℝ) * coreCharge G r ∧
    A + (∑ x ∈ E, σ x) ≤ (5 / 8 : ℝ) * coreCharge G r := by
  intro E A σ f
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hV (x : V) (hx : x ∈ E) :
      σ x + f x * ((D : ℝ) - f x) / ((149 / 100 : ℝ) * D) ≤ (675 / 1000 : ℝ) * f x ∧
      σ x ≤ (5 / 8 : ℝ) * f x := by
    have hfx : f x ≤ D := by
      dsimp [f]
      exact_mod_cast (Finset.card_le_card (Finset.inter_subset_left :
        G.neighborFinset x ∩ enlargedRegionVertices G r ⊆ G.neighborFinset x)).trans
        ((G.degree_le_maxDegree x).trans hmax)
    have hσ : σ x = 0 ∨ σ x ≤ f x - (494 / 1000 : ℝ) * D := by
      rcases unpairedOriginalNeighbors_card_bound G r hD hmax (Finset.mem_sdiff.mp hx).2 with h | h
      · exact Or.inl (by dsimp [σ]; exact_mod_cast h)
      · exact Or.inr h
    exact boundary_cover_budget D (f x) (σ x) hd (Nat.cast_nonneg _) hfx hσ
  change _ ≤ (675 / 1000 : ℝ) * (2 * A + ∑ x ∈ E, f x) ∧
    _ ≤ (5 / 8 : ℝ) * (2 * A + ∑ x ∈ E, f x)
  constructor
  · rw [mul_add, Finset.mul_sum]
    exact add_le_add (by linarith only [hA]) (Finset.sum_le_sum fun x hx => (hV x hx).1)
  · rw [mul_add, Finset.mul_sum]
    exact add_le_add (by linarith only [hA]) (Finset.sum_le_sum fun x hx => (hV x hx).2)

/-- The core identity and degree budget leave 0.16DT⁺+m+b* colours. -/
theorem generalClassBudget_le_palette (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (q : ℝ) (extraPairs : ℕ) :
    let T := totalDeficit (enlargedSize G r) D
    let m := missingPrescribed G (enlargedPart G r)
    let E := ∑ i : Fin 5, enlargedSize G r i * enlargedSize G r (i + 1)
    (D % 2 = 0 ∨ 5 ≤ T ∨ (0 < m ∧ (36 / 100 : ℝ) * D - 1 ≤ extraPairs)) →
    q ≤ E - 4 * (m : ℝ) - extraPairs + (675 / 1000 : ℝ) * coreCharge G r +
      (newVertices G r).card * positiveDeficit G r →
    q ≤ paletteSize D := by
  intro T m E hcase hq
  have hd : 0 < D := by omega
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have hb : (0 : ℝ) ≤ extraPairs := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hP : 0 ≤ positiveDeficit G r := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hN : 0 ≤ negativeDeficit G r := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hbal : T = positiveDeficit G r - negativeDeficit G r :=
    totalDeficit_eq_positive_sub_negative G r
  have hNeg : (D : ℝ) * negativeDeficit G r ≤ (401 / 100 : ℝ) * m := by
    linarith only [(le_div_iff₀ hd').mp (negativeDeficit_le G r hd hmax)]
  have hCore : E = 5 / 4 * (D : ℝ) ^ 2 - D * T / 4 - weightedDeficit G r / 2 :=
    core_identity (enlargedSize G r) D
  have hNew : ((newVertices G r).card : ℝ) ≤ (1 / 10 ^ 7 : ℝ) * D := by
    have h := newVertices_card_lt G r hd hmax
    norm_num [u₀] at h ⊢
    linarith only [h]
  have hDP := mul_nonneg hd'.le hP
  have hs : q ≤ 5 / 4 * (D : ℝ) ^ 2 - (16 / 100 : ℝ) * D * positiveDeficit G r -
      m - extraPairs := by
    have hw : coreCharge G r ≤ weightedDeficit G r + 2 * m := core_budget G r hd hmax
    linarith only [hq, hw, hCore, hNeg, weightedDeficit_upper G r hd hmax,
      mul_le_mul_of_nonneg_right hNew hP, congrArg ((D : ℝ) * ·) hbal, hm, hDP]
  by_cases hEven : D % 2 = 0
  · rw [paletteSize_even D hEven]
    linarith only [hs, hDP, hm, hb]
  let t : ℤ := ∑ i : Fin 5, ((D : ℤ) - ((enlargedPart G r (i - 1)).card : ℤ) -
    (enlargedPart G r (i + 1)).card)
  have ht : (t : ℝ) = T := by
    simp only [t, T, Int.cast_sum, Int.cast_sub, Int.cast_natCast, totalDeficit, partDeficit,
      enlargedSize]
  have htmod : t % 2 = (D : ℤ) % 2 :=
    totalDeficit_parity (fun i => (enlargedPart G r i).card) D
  have hPar : (D : ℤ) % 2 = 1 := by omega
  by_cases hT : 0 ≤ T
  · have htn : 0 ≤ t := by exact_mod_cast (ht.symm ▸ hT)
    have htpos : 1 ≤ T := by
      rw [← ht]
      exact_mod_cast (show 1 ≤ t by omega)
    have hchoice := hcase.resolve_left hEven
    have hchoice' : 5 ≤ T ∨ (1 ≤ (m : ℝ) ∧ (36 / 100 : ℝ) * D - 1 ≤ extraPairs) := by
      rcases hchoice with h | ⟨hm', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨by exact_mod_cast hm', h⟩
    apply palette_le_of_general_case D T m q extraPairs hD hm hb htpos hchoice'
    have hle : T ≤ positiveDeficit G r := by linarith only [hbal, hN]
    linarith only [hs, mul_le_mul_of_nonneg_left hle hd'.le]
  · have htn : t < 0 := by exact_mod_cast (ht.symm ▸ lt_of_not_ge hT)
    have htm : T ≤ -1 := by rw [← ht]; exact_mod_cast (show t ≤ -1 by omega)
    have hn : 1 ≤ negativeDeficit G r := by linarith only [hbal, hP, htm]
    have hm' : (D : ℝ) ≤ (401 / 100 : ℝ) * m := by
      linarith only [hNeg, mul_le_mul_of_nonneg_left hn hd'.le]
    rcases hcase.resolve_left hEven with ht' | ⟨_, he⟩
    · linarith only [htm, ht']
    apply le_trans _ (paletteSize_lower D)
    linarith only [hs, hDP, hm', he, show (10 : ℝ)^12 ≤ D by exact_mod_cast hD]

/-- Given the class count (26) and the first-stage bound, every family of
prescribed singleton classes satisfies Hall's inequality in the general case. -/
theorem generalHall_of_class_count {C : Type*} [DecidableEq C]
    (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) (colour : Edge G → C) (unused : Finset C)
    (ν used extraPairs : ℕ) (hused : (used : ℝ) ≤ (3 / 10 : ℝ) * u₀ D * D)
    (S : Finset (Edge G)) (hS : ∀ e ∈ S, e.val ∈ prescribedFamily G r)
    (hSn : S.Nonempty) (hSν : used + S.card ≤ ν) :
    let T := totalDeficit (enlargedSize G r) D
    let m := missingPrescribed G (enlargedPart G r)
    let E := Finset.univ \ enlargedRegionVertices G r
    let E₁ := ∑ i : Fin 5, enlargedSize G r i * enlargedSize G r (i + 1)
    let σ (x : V) : ℝ := (unpairedOriginalNeighbors G r x).card
    let forbidden (e : Edge G) := forbiddenPalette G E colour {e}
    (D % 2 = 0 ∨ 5 ≤ T ∨ (0 < m ∧ (36 / 100 : ℝ) * D - 1 ≤ extraPairs)) →
    (ν : ℝ) ≤ E₁ - 4 * (m : ℝ) - extraPairs + (internalExtraCount G r : ℝ) +
      (∑ x ∈ E, σ x) + (newVertices G r).card * positiveDeficit G r →
    used + S.card + (commonForbidden unused forbidden S).card ≤ paletteSize D := by
  intro T m E E₁ σ forbidden hcase hcount
  let B := commonForbidden unused forbidden S
  by_cases hsize : (S.card : ℝ) ≤ (paletteSize D : ℝ) - used - 2 * s₀ D * D
  · obtain ⟨e, he⟩ := hSn
    have hSub : B ⊆ forbidden e :=
      fun _ hc => (mem_commonForbidden.mp hc).2 e he
    have hb : (B.card : ℝ) ≤ 2 * s₀ D * D :=
      (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans
        (prescribedSingleton_forbidden_le G r hmax colour (hS e he))
    have h : (used : ℝ) + S.card + B.card ≤ paletteSize D := by linarith only [hsize, hb]
    exact_mod_cast h
  · have hlarge := lt_of_not_ge hsize
    have hb := largeFamily_commonForbidden_le G r hD hmax S hS used hused hlarge unused colour
    let f (x : V) : ℝ := (G.neighborFinset x ∩ enlargedRegionVertices G r).card
    let p (x : V) := f x * ((D : ℝ) - f x) / ((149 / 100 : ℝ) * D)
    change (B.card : ℝ) ≤ ∑ x ∈ E, p x at hb
    have hd : 0 < D := by omega
    have hcost : (internalExtraCount G r : ℝ) + (∑ x ∈ E, (σ x + p x)) ≤
        (675 / 1000 : ℝ) * coreCharge G r := (classAndColour_cost_le G r hd hmax).1
    rw [Finset.sum_add_distrib] at hcost
    have hq : (ν : ℝ) + B.card ≤ E₁ - 4 * (m : ℝ) - extraPairs +
        (675 / 1000 : ℝ) * coreCharge G r + (newVertices G r).card * positiveDeficit G r := by
      linarith only [hcount, hb, hcost]
    have h := generalClassBudget_le_palette G r hD hmax ((ν : ℝ) + B.card) extraPairs hcase hq
    have hν : ν + B.card ≤ paletteSize D := by exact_mod_cast h
    exact (Nat.add_le_add_right hSν _).trans hν

end EN.Extension
end

/- EN.Extension.ChooseBoundaryPair -/
section
/- The local boundary-edge merger in Section 7.3. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The boundary edge xz can be merged when both opposite parts are light at x.
The excluded endpoints record the capacity and availability conditions. -/
theorem merge_boundary_edge_of_blocked (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {S : Finset (Edge G)} (p : InducedClassPartition G S) {i : Fin 5} {x z : V}
    (hx : x ∉ enlargedRegionVertices G r) (hz : z ∈ r.part i) (hxz : G.Adj x z)
    (hSingle : ({⟨s(x, z), G.mem_edgeSet.mpr hxz⟩} : Finset (Edge G)) ∈ p.classes)
    (hL : ¬HeavyPart G r x (i - 2)) (hR : ¬HeavyPart G r x (i + 2))
    (blockedL : Finset V) (blockedR : V → Finset V)
    (hBlockL : (blockedL.card : ℝ) ≤ (16 / 100000 : ℝ) * D)
    (hBlockR : ∀ a ∈ r.part (i - 2), ((blockedR a).card : ℝ) ≤ (13 / 10000 : ℝ) * D)
    (hAvail : ∀ a ∈ r.part (i - 2), a ∉ blockedL →
      ∀ b ∈ r.part (i + 2), b ∉ blockedR a →
        ∃ hab : G.Adj a b, ({⟨s(a, b), G.mem_edgeSet.mpr hab⟩} : Finset (Edge G)) ∈ p.classes) :
    ∃ a ∈ r.part (i - 2), ∃ b ∈ r.part (i + 2), a ∉ blockedL ∧ b ∉ blockedR a ∧
      ∃ hab : G.Adj a b, ∃ q : InducedClassPartition G S,
        q.classes =
          insert {⟨s(x, z), G.mem_edgeSet.mpr hxz⟩, ⟨s(a, b), G.mem_edgeSet.mpr hab⟩}
            ((p.classes.erase {⟨s(x, z), G.mem_edgeSet.mpr hxz⟩}).erase
              {⟨s(a, b), G.mem_edgeSet.mpr hab⟩}) ∧ q.classes.card + 1 = p.classes.card := by
  have hIndices : ∀ j : Fin 5, j - 2 ∉ cycleSides j ∧ j + 2 ∉ cycleSides j ∧
      j ≠ j - 2 ∧ j ≠ j + 2 := by decide
  obtain ⟨hiL, hiR, hzL, hzR⟩ := hIndices i
  let A := (r.part (i - 2) \ G.neighborFinset x) \ G.neighborFinset z
  let B := (r.part (i + 2) \ G.neighborFinset x) \ G.neighborFinset z
  have haLower : (24 / 10000 : ℝ) * D < A.card :=
    boundaryPair_candidates_lower G r hD hmax hz hiL hL
  have hbLower : (24 / 10000 : ℝ) * D < B.card :=
    boundaryPair_candidates_lower G r hD hmax hz hiR hR
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hCardA : blockedL.card < A.card := by
    have h : (blockedL.card : ℝ) < A.card := by linarith only [haLower, hBlockL, hd]
    exact_mod_cast h
  obtain ⟨a, ha, haFree⟩ := Finset.exists_mem_notMem_of_card_lt_card hCardA
  have haP : a ∈ r.part (i - 2) := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
  have hCardB : (blockedR a).card < B.card := by
    have h : ((blockedR a).card : ℝ) < B.card := by linarith only [hbLower, hBlockR a haP, hd]
    exact_mod_cast h
  obtain ⟨b, hb, hbFree⟩ := Finset.exists_mem_notMem_of_card_lt_card hCardB
  have hbP : b ∈ r.part (i + 2) := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1
  obtain ⟨hab, hHab⟩ := hAvail a haP haFree b hbP hbFree
  have hxP : x ∉ regionVertices G r := fun h => hx (regionVertices_subset_enlarged G r h)
  have hxne {j : Fin 5} {v : V} (hv : v ∈ r.part j) : x ≠ v :=
    fun h => hxP (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h.symm ▸ hv⟩)
  have hzna : z ≠ a := fun e => Finset.disjoint_left.mp (r.disjoint hzL) hz (e ▸ haP)
  have hznb : z ≠ b := fun e => Finset.disjoint_left.mp (r.disjoint hzR) hz (e ▸ hbP)
  have hxa : ¬G.Adj x a := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).2
    ((G.mem_neighborFinset x a).mpr h)
  have hxb : ¬G.Adj x b := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
    ((G.mem_neighborFinset x b).mpr h)
  have hza : ¬G.Adj z a := fun h => (Finset.mem_sdiff.mp ha).2 ((G.mem_neighborFinset z a).mpr h)
  have hzb : ¬G.Adj z b := fun h => (Finset.mem_sdiff.mp hb).2 ((G.mem_neighborFinset z b).mpr h)
  have hConf := not_conflict_of_separated G hxz hab
    ⟨hxne haP, hxa⟩ ⟨hxne hbP, hxb⟩ ⟨hzna, hza⟩ ⟨hznb, hzb⟩
  have hne : (⟨s(x, z), G.mem_edgeSet.mpr hxz⟩ : Edge G) ≠ ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ := by
    intro e
    exact (Sym2.eq_iff.mp (congrArg Subtype.val e)).elim (fun h => hxne haP h.1) (fun h => hxne
      hbP h.1)
  exact ⟨a, haP, b, hbP, haFree, hbFree, hab, p.merge G hSingle hHab hne hConf, rfl,
    p.merge_card G hSingle hHab hne hConf⟩

end EN.Extension
end

/- EN.Extension.ChooseMissingPair -/
section
/- Choosing the two edges at a missing prescribed pair in Section 7.3. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- When each original side has at most 0.063D blocked choices, one
missing-pair merger is possible. -/
theorem merge_at_missing_pair_with_blocked (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {S : Finset (Edge G)} (p : InducedClassPartition G S) {i : Fin 5} {x y : V}
    (hx : x ∈ enlargedPart G r i) (hy : y ∈ enlargedPart G r (i + 1)) (hxy : ¬G.Adj x y)
    (BL BR : Finset V)
    (hBL : (BL.card : ℝ) ≤ (63 / 1000 : ℝ) * D)
    (hBR : (BR.card : ℝ) ≤ (63 / 1000 : ℝ) * D)
    (hleft : ∀ a ∉ BL, ∀ (ha : G.Adj x a), a ∈ r.part (i - 1) →
      ({⟨s(x, a), G.mem_edgeSet.mpr ha⟩} : Finset (Edge G)) ∈ p.classes)
    (hright : ∀ b ∉ BR, ∀ (hb : G.Adj y b), b ∈ r.part (i + 2) →
      ({⟨s(y, b), G.mem_edgeSet.mpr hb⟩} : Finset (Edge G)) ∈ p.classes) :
    ∃ a ∈ r.part (i - 1), ∃ b ∈ r.part (i + 2), a ∉ BL ∧ b ∉ BR ∧
      ∃ (ha : G.Adj x a) (hb : G.Adj y b), ∃ q : InducedClassPartition G S,
        q.classes =
          insert {⟨s(x, a), G.mem_edgeSet.mpr ha⟩, ⟨s(y, b), G.mem_edgeSet.mpr hb⟩}
            ((p.classes.erase {⟨s(x, a), G.mem_edgeSet.mpr ha⟩}).erase
              {⟨s(y, b), G.mem_edgeSet.mpr hb⟩}) ∧ q.classes.card + 1 = p.classes.card := by
  let A := (originalPartNeighbors G r x (i - 1) \ G.neighborFinset y) \ BL
  let B := (originalPartNeighbors G r y (i + 2) \ G.neighborFinset x) \ BR
  have hindices : ∀ j : Fin 5, j ≠ j + 1 ∧ j - 1 ≠ j + 1 ∧ j ≠ j + 2 ∧
      j - 1 ≠ j + 2 ∧ j - 1 ∉ cycleSides (j + 1) ∧ j + 2 ∉ cycleSides j ∧
      j + 2 ∈ cycleSides (j + 1) ∧ j + 2 ∉ cycleSides (j - 1) := by decide
  obtain ⟨hij, hAy, hBx, hAB, hL, hR, hBside, hABside⟩ := hindices i
  have hAL : (42 / 100 : ℝ) * D < A.card :=
    missingPair_candidates_lower G r hD hmax hx hy (by simp [cycleSides]) hL BL hBL
  have hBLow : (42 / 100 : ℝ) * D < B.card :=
    missingPair_candidates_lower G r hD hmax hy hx hBside hR BR hBR
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hAn : A.Nonempty := by
    apply Finset.card_pos.mp
    exact Nat.cast_pos.mp ((mul_pos (by norm_num : (0 : ℝ) < 42 / 100) hD').trans hAL)
  have hAm (a : V) (ha : a ∈ A) :
      a ∈ r.part (i - 1) ∧ a ∉ BL ∧ G.Adj x a ∧ ¬G.Adj a y := by
    have h := Finset.mem_sdiff.mp ha
    have h' := Finset.mem_sdiff.mp h.1
    have h'' := Finset.mem_inter.mp h'.1
    exact ⟨h''.2, h.2, (G.mem_neighborFinset _ _).mp h''.1,
      fun hAy' => h'.2 ((G.mem_neighborFinset _ _).mpr hAy'.symm)⟩
  have hBm (b : V) (hb : b ∈ B) :
      b ∈ r.part (i + 2) ∧ b ∉ BR ∧ G.Adj y b ∧ ¬G.Adj x b := by
    have h := Finset.mem_sdiff.mp hb
    have h' := Finset.mem_sdiff.mp h.1
    have h'' := Finset.mem_inter.mp h'.1
    exact ⟨h''.2, h.2, (G.mem_neighborFinset _ _).mp h''.1,
      fun hXb => h'.2 ((G.mem_neighborFinset _ _).mpr hXb)⟩
  have hne : x ≠ y := fun h => Finset.disjoint_left.mp
    (enlargedPart_disjoint G r hD hmax hij) hx (h ▸ hy)
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    exact fun v hv hw => Finset.disjoint_left.mp (r.disjoint hAB) (hAm v hv).1 (hBm v hw).1
  have hl (a : V) (ha : a ∈ A) : ∃ ha' : G.Adj x a, a ≠ y ∧ ¬G.Adj a y ∧
      ({⟨s(x, a), G.mem_edgeSet.mpr ha'⟩} : Finset (Edge G)) ∈ p.classes := by
    obtain ⟨hp, hbl, ha', hna⟩ := hAm a ha
    have hne' : a ≠ y := fun h => Finset.disjoint_left.mp
      (enlargedPart_disjoint G r hD hmax hAy) (Finset.mem_union_left _ hp) (h ▸ hy)
    exact ⟨ha', hne', hna, hleft a hbl ha' hp⟩
  have hr (b : V) (hb : b ∈ B) : ∃ hb' : G.Adj y b, x ≠ b ∧ ¬G.Adj x b ∧
      ({⟨s(y, b), G.mem_edgeSet.mpr hb'⟩} : Finset (Edge G)) ∈ p.classes := by
    obtain ⟨hp, hbr, hb', hna⟩ := hBm b hb
    have hne' : x ≠ b := fun h => Finset.disjoint_left.mp
      (enlargedPart_disjoint G r hD hmax hBx) (h ▸ hx) (Finset.mem_union_left _ hp)
    exact ⟨hb', hne', hna, hright b hbr hb' hp⟩
  have hs (a : V) (ha : a ∈ A) : (G.neighborFinset a ∩ B).card < B.card := by
    have hsub : (G.neighborFinset a ∩ B) ⊆ G.neighborFinset a \ prescribedParts r.part (i - 1) := by
      intro b hb
      obtain ⟨hbN, hbB⟩ := Finset.mem_inter.mp hb
      have hbP := (hBm b hbB).1
      refine Finset.mem_sdiff.mpr ⟨hbN, fun h => ?_⟩
      rcases Finset.mem_union.mp h with h | h
      · have hn : i + 2 ≠ (i - 1) - 1 := fun e => hABside (by rw [e]; simp [cycleSides])
        exact Finset.disjoint_left.mp (r.disjoint hn) hbP h
      · have hn : i + 2 ≠ (i - 1) + 1 := fun e => hABside (by rw [e]; simp [cycleSides])
        exact Finset.disjoint_left.mp (r.disjoint hn) hbP h
    have hdeg : ((G.neighborFinset a ∩ B).card : ℝ) ≤ s₀ D := by
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (outside_prescribed_degree_le G r hmax (i - 1) (hAm a ha).1)
    have hnum : s₀ D ≤ (42 / 100 : ℝ) * D := by
      norm_num [s₀]
      linarith only [hD']
    exact Nat.cast_lt.mp (hdeg.trans_lt (hnum.trans_lt hBLow))
  obtain ⟨a, ha, b, hb, ha', hb', q, hq, hqcard⟩ :=
    merge_at_missing_pair G p hne hxy A B hAn hdis hl hr hs
  exact ⟨a, (hAm a ha).1, b, (hBm b hb).1, (hAm a ha).2.1, (hBm b hb).2.1,
    ha', hb', q, hq, hqcard⟩

end EN.Extension
end

/- EN.Extension.NoMissing -/
section
/- Missing-pair-free cores and the deficit profiles for Section 7.4. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- In a missing-pair-free core, every prescribed pair is an edge. -/
theorem adj_of_noMissing (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} {x y : V} (hx : x ∈ enlargedPart G r i) (hy : y ∈ enlargedPart G r (i + 1)) :
    G.Adj x y := by
  by_contra hn
  have hxy : (x, y) ∈ missingBetween G (enlargedPart G r i) (enlargedPart G r (i + 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hn⟩
  have hpos := Finset.card_pos.mpr ⟨_, hxy⟩
  have hle : (missingBetween G (enlargedPart G r i) (enlargedPart G r (i + 1))).card ≤
      missingPrescribed G (enlargedPart G r) :=
    Finset.single_le_sum (f := fun j => (missingBetween G (enlargedPart G r j)
      (enlargedPart G r (j + 1))).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- An endpoint in a core with no missing pairs has at most δᵢ extra neighbours. -/
theorem extraDegree_le_of_noMissing (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} {v : V} (hv : v ∈ enlargedPart G r i) :
    ((G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card : ℝ) ≤
      partDeficit (enlargedSize G r) D i := by
  have h := extraDegree_vertex_le G r hD hmax i v
  have hn : prescribedParts (enlargedPart G r) i ⊆ G.neighborFinset v := by
    intro u hu
    apply (G.mem_neighborFinset _ _).mpr
    rcases Finset.mem_union.mp hu with hL | hR
    · have hv' : v ∈ enlargedPart G r ((i - 1) + 1) := by simpa using hv
      exact (adj_of_noMissing G r hm hL hv').symm
    · exact adj_of_noMissing G r hm hv hR
  simpa [Finset.sdiff_eq_empty_iff_subset.mpr hn] using h

/-- All five deficits are nonnegative in the cases with no missing pair. -/
theorem deficit_nonnegative_of_noMissing (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0) (i : Fin 5) :
    0 ≤ partDeficit (enlargedSize G r) D i := by
  have hpos : (0 : ℝ) < (enlargedPart G r i).card :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 10 ^ 8) (Nat.cast_pos.mpr hD)).trans_le
      (enlargedPart_card_lower G r i)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact (Nat.cast_nonneg _).trans (extraDegree_le_of_noMissing G r hD hmax hm hv)

/-- A part of deficit zero in a core with no missing pair is saturated and
has no neighbours outside its prescribed parts. -/
theorem neighbors_subset_prescribed_of_zeroDeficit (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} (hi : partDeficit (enlargedSize G r) D i = 0)
    {v : V} (hv : v ∈ enlargedPart G r i) :
    G.neighborFinset v ⊆ prescribedParts (enlargedPart G r) i := by
  have h := extraDegree_le_of_noMissing G r hD hmax hm hv
  rw [hi] at h
  have h' : (G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card ≤ 0 := by
    exact_mod_cast h
  exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp h'))

/-- The degree bound minus the total size of the two neighbouring enlarged parts. -/
noncomputable def naturalDeficit (i : Fin 5) : ℕ :=
  D - ((enlargedPart G r (i - 1)).card + (enlargedPart G r (i + 1)).card)

private theorem naturalDeficit_cast (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0) (i : Fin 5) :
    (naturalDeficit G r i : ℝ) = partDeficit (enlargedSize G r) D i := by
  have h := deficit_nonnegative_of_noMissing G r hD hmax hm i
  simp only [partDeficit, enlargedSize] at h ⊢
  have h' : (enlargedPart G r (i - 1)).card + (enlargedPart G r (i + 1)).card ≤ D := by
    exact_mod_cast (show ((enlargedPart G r (i - 1)).card : ℝ) +
      (enlargedPart G r (i + 1)).card ≤ D by linarith only [h])
  unfold naturalDeficit
  rw [Nat.cast_sub h', Nat.cast_add]
  ring

/-- For total deficit one, a unique part has deficit one and the other four
parts have deficit zero. -/
theorem deficit_one_profile (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 1) :
    ∃ i : Fin 5, partDeficit (enlargedSize G r) D i = 1 ∧
      ∀ j : Fin 5, j ≠ i → partDeficit (enlargedSize G r) D j = 0 := by
  let δ := naturalDeficit G r
  have hcast (j : Fin 5) : (δ j : ℝ) = partDeficit (enlargedSize G r) D j :=
    naturalDeficit_cast G r hD hmax hm j
  have hsum : ∑ j : Fin 5, δ j = 1 := by
    have hs : (∑ j : Fin 5, (δ j : ℝ)) = 1 := by simpa only [hcast, totalDeficit] using hT
    exact_mod_cast hs
  have hex : ∃ i, 0 < δ i := by
    by_contra h
    push Not at h
    have hzero : ∀ i, δ i = 0 := fun i => Nat.le_zero.mp (h i)
    simp [hzero] at hsum
  obtain ⟨i, hi⟩ := hex
  have hle : δ i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h₁ : δ i = 1 := by omega
  refine ⟨i, by rw [← hcast, h₁]; norm_num, fun j hj => ?_⟩
  have hj₁ := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 5))) δ (Finset.mem_univ i)
  rw [hsum, h₁] at hj₁
  have hj₂ : δ j ≤ ∑ a ∈ (Finset.univ : Finset (Fin 5)).erase i, δ a :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  have hzero : δ j = 0 := by omega
  rw [← hcast, hzero, Nat.cast_zero]

/-- In the odd case T=1, the prescribed pairs themselves use the full palette. -/
theorem prescribedCount_eq_palette_of_deficit_one (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hOdd : D % 2 = 1) (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 1) :
    (∑ i : Fin 5, enlargedSize G r i * enlargedSize G r (i + 1)) = paletteSize D := by
  obtain ⟨i, _, hZero⟩ := deficit_one_profile G r hD hmax hm hT
  have hne : ∀ j : Fin 5, j + 2 ≠ j := by decide
  have hsum : (∑ j : Fin 5, partDeficit (enlargedSize G r) D j *
      partDeficit (enlargedSize G r) D (j + 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j = i
    · subst j
      rw [hZero _ (hne i), mul_zero]
    · rw [hZero _ h, zero_mul]
  rw [prescribedPairs_identity (enlargedSize G r) D, paletteSize_odd D hOdd, hT, hsum]
  ring

private theorem five_natural_deficits (a b c d e : ℕ) (h : a + b + c + d + e = 3)
    (h₀ : a ≠ 0 ∨ b ≠ 0) (h₁ : b ≠ 0 ∨ c ≠ 0) (h₂ : c ≠ 0 ∨ d ≠ 0)
    (h₃ : d ≠ 0 ∨ e ≠ 0) (h₄ : e ≠ 0 ∨ a ≠ 0) :
    (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 ∧ e = 0) ∨
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1 ∧ e = 1) ∨
    (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 1) ∨
    (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1 ∧ e = 0) ∨
    (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0 ∧ e = 1) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    by_cases hd : d = 0 <;> by_cases he : e = 0 <;>
    simp_all only [ne_eq, not_true_eq_false, not_false_eq_true, or_true,
      false_or, or_false, and_true, true_and, and_false, false_and, Nat.zero_ne_one] <;> omega

/-- With total deficit three and no consecutive zero deficits, a rotation
puts the marked parts at positions zero, two, and three. -/
theorem deficit_three_marked_rotation (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3)
    (hn : ∀ i : Fin 5, partDeficit (enlargedSize G r) D i ≠ 0 ∨
      partDeficit (enlargedSize G r) D (i + 1) ≠ 0) :
    ∃ i : Fin 5, let δ := partDeficit (enlargedSize G r) D
      δ i = 1 ∧ δ (i + 1) = 0 ∧ δ (i + 2) = 1 ∧ δ (i + 3) = 1 ∧ δ (i + 4) = 0 := by
  let n := naturalDeficit G r
  let δ := partDeficit (enlargedSize G r) D
  have hnCast (i : Fin 5) : (n i : ℝ) = δ i := naturalDeficit_cast G r hD hmax hm i
  have hsum : ∑ i : Fin 5, n i = 3 := by
    have h : (∑ i : Fin 5, (n i : ℝ)) = 3 := by simpa only [hnCast, δ, totalDeficit] using hT
    exact_mod_cast h
  have hsum' : n 0 + n 1 + n 2 + n 3 + n 4 = 3 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
    change n 0 + (n 1 + (n 2 + (n 3 + n 4))) = 3 at hsum
    simpa only [add_assoc] using hsum
  have hn' (i : Fin 5) : n i ≠ 0 ∨ n (i + 1) ≠ 0 := by
    have hi : δ i ≠ 0 ∨ δ (i + 1) ≠ 0 := hn i
    simpa only [← hnCast, Nat.cast_ne_zero] using hi
  have h := five_natural_deficits (n 0) (n 1) (n 2) (n 3) (n 4) hsum'
    (hn' 0) (hn' 1) (hn' 2) (hn' 3) (hn' 4)
  have rot : ∃ i : Fin 5, n i = 1 ∧ n (i + 1) = 0 ∧ n (i + 2) = 1 ∧
      n (i + 3) = 1 ∧ n (i + 4) = 0 := by
    rcases h with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.1⟩
    · exact ⟨2, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.1, h.2.1⟩
    · exact ⟨3, h.2.2.2.1, h.2.2.2.2, h.1, h.2.1, h.2.2.1⟩
    · exact ⟨4, h.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨i, hi⟩ := rot
  refine ⟨i, ?_⟩
  change δ i = 1 ∧ δ (i + 1) = 0 ∧ δ (i + 2) = 1 ∧ δ (i + 3) = 1 ∧ δ (i + 4) = 0
  simp only [← hnCast, Nat.cast_eq_one, Nat.cast_eq_zero]
  exact hi

/-- For T=3 with no consecutive zeros, the three marked parts have deficit one.
Each marked part touches an unmarked part, and there are two opposite pairs of
marked parts counted as in the prescribed-pair identity. -/
theorem deficit_three_profile_of_no_consecutive_zeros (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3)
    (hn : ∀ i : Fin 5, partDeficit (enlargedSize G r) D i ≠ 0 ∨
      partDeficit (enlargedSize G r) D (i + 1) ≠ 0) :
    let δ := partDeficit (enlargedSize G r) D
    (∀ i, δ i = 0 ∨ (δ i = 1 ∧ (δ (i - 1) = 0 ∨ δ (i + 1) = 0))) ∧
    (∑ i : Fin 5, δ i * δ (i + 2)) = 2 := by
  intro δ
  let n := naturalDeficit G r
  have hCast (i : Fin 5) : (n i : ℝ) = δ i := naturalDeficit_cast G r hD hmax hm i
  have hsum : ∑ i : Fin 5, n i = 3 := by
    have h : (∑ i : Fin 5, (n i : ℝ)) = 3 := by simpa only [hCast, δ, totalDeficit] using hT
    exact_mod_cast h
  have hsum' : n 0 + n 1 + n 2 + n 3 + n 4 = 3 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
    change n 0 + (n 1 + (n 2 + (n 3 + n 4))) = 3 at hsum
    simpa only [add_assoc] using hsum
  have hn' (i : Fin 5) : n i ≠ 0 ∨ n (i + 1) ≠ 0 := by
    have hi : δ i ≠ 0 ∨ δ (i + 1) ≠ 0 := hn i
    simpa only [← hCast, Nat.cast_ne_zero] using hi
  have h := five_natural_deficits (n 0) (n 1) (n 2) (n 3) (n 4) hsum'
    (hn' 0) (hn' 1) (hn' 2) (hn' 3) (hn' 4)
  have hlocal : ∀ i : Fin 5, n i = 0 ∨ (n i = 1 ∧ (n (i - 1) = 0 ∨ n (i + 1) = 0)) := by
    intro i
    fin_cases i
    all_goals
      first
        | change n 0 = 0 ∨ (n 0 = 1 ∧ (n 4 = 0 ∨ n 1 = 0))
        | change n 1 = 0 ∨ (n 1 = 1 ∧ (n 0 = 0 ∨ n 2 = 0))
        | change n 2 = 0 ∨ (n 2 = 1 ∧ (n 1 = 0 ∨ n 3 = 0))
        | change n 3 = 0 ∨ (n 3 = 1 ∧ (n 2 = 0 ∨ n 4 = 0))
        | change n 4 = 0 ∨ (n 4 = 1 ∧ (n 3 = 0 ∨ n 0 = 0))
      rcases h with h | h | h | h | h <;> obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h <;>
        simp [h₀, h₁, h₂, h₃, h₄]
  have hopposite : n 0 * n 2 + n 1 * n 3 + n 2 * n 4 + n 3 * n 0 + n 4 * n 1 = 2 := by
    rcases h with h | h | h | h | h <;> obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h <;>
      simp [h₀, h₁, h₂, h₃, h₄]
  refine ⟨?_, ?_⟩
  · intro i
    rcases hlocal i with h | ⟨h, h'⟩
    · exact Or.inl (by rw [← hCast, h, Nat.cast_zero])
    · refine Or.inr ⟨by rw [← hCast, h, Nat.cast_one], ?_⟩
      simpa only [← hCast, Nat.cast_eq_zero] using h'
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change δ 0 * δ 2 + (δ 1 * δ 3 + (δ 2 * δ 4 + (δ 3 * δ 0 + δ 4 * δ 1))) = 2
    simp only [← add_assoc, ← hCast]
    exact_mod_cast hopposite

/-- In the remaining odd case T=3, the prescribed pairs leave D colours. -/
theorem prescribedCount_eq_palette_sub_of_deficit_three (hD : 0 < D)
    (hmax : G.maxDegree ≤ D) (hOdd : D % 2 = 1)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3)
    (hn : ∀ i : Fin 5, partDeficit (enlargedSize G r) D i ≠ 0 ∨
      partDeficit (enlargedSize G r) D (i + 1) ≠ 0) :
    (∑ i : Fin 5, enlargedSize G r i * enlargedSize G r (i + 1)) = (paletteSize D : ℝ) - D := by
  have h := (deficit_three_profile_of_no_consecutive_zeros G r hD hmax hm hT hn).2
  rw [prescribedPairs_identity (enlargedSize G r) D, paletteSize_odd D hOdd, hT, h]
  ring

/-- The cases left after Section 7.3 have odd degree, no missing pair, and
total deficit either one or three. -/
theorem general_or_small_odd_deficit (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    (D % 2 = 0 ∨ 5 ≤ totalDeficit (enlargedSize G r) D ∨
      0 < missingPrescribed G (enlargedPart G r)) ∨
    (D % 2 = 1 ∧ missingPrescribed G (enlargedPart G r) = 0 ∧
      (totalDeficit (enlargedSize G r) D = 1 ∨ totalDeficit (enlargedSize G r) D = 3)) := by
  by_cases heven : D % 2 = 0
  · exact Or.inl (Or.inl heven)
  by_cases hlarge : 5 ≤ totalDeficit (enlargedSize G r) D
  · exact Or.inl (Or.inr (Or.inl hlarge))
  by_cases hMiss : 0 < missingPrescribed G (enlargedPart G r)
  · exact Or.inl (Or.inr (Or.inr hMiss))
  have hm : missingPrescribed G (enlargedPart G r) = 0 := by omega
  have hOdd : D % 2 = 1 := by omega
  let t : ℤ := ∑ i : Fin 5, ((D : ℤ) - ((enlargedPart G r (i - 1)).card : ℤ) -
    (enlargedPart G r (i + 1)).card)
  have ht : (t : ℝ) = totalDeficit (enlargedSize G r) D := by
    simp only [t, Int.cast_sum, Int.cast_sub, Int.cast_natCast, totalDeficit, partDeficit,
      enlargedSize]
  have hPar : t % 2 = (D : ℤ) % 2 :=
    totalDeficit_parity (fun i => (enlargedPart G r i).card) D
  have hPar' : (D : ℤ) % 2 = 1 := by omega
  have hn : 0 ≤ totalDeficit (enlargedSize G r) D :=
    Finset.sum_nonneg fun i _ => deficit_nonnegative_of_noMissing G r hD hmax hm i
  have htn : 0 ≤ t := by exact_mod_cast (ht.symm ▸ hn)
  have htlt : t < 5 := by
    have h : (t : ℝ) < 5 := by rw [ht]; exact lt_of_not_ge hlarge
    exact_mod_cast h
  refine Or.inr ⟨hOdd, hm, ?_⟩
  rcases (show t = 1 ∨ t = 3 by omega) with h | h
  · exact Or.inl (by rw [← ht, h]; norm_num)
  · exact Or.inr (by rw [← ht, h]; norm_num)

end EN.Extension
end

/- EN.Extension.MissingAvailability -/
section
/- Charging used edges and saturated endpoint choices during the missing-pair phase. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

variable (done : Finset (MissingRequest G r)) (left right : MissingRequest G r → V)

/-- The old choices that can prevent a new choice on the first endpoint's side. -/
def firstBlocked (i : Fin 5) (x : V) : Finset V :=
  ((Finset.univ.filter fun v => D / 6000 ≤ pairEndpointUses done left right v) ∪
    ((done.filter fun j => j.part = i ∧ j.first = x).image left)) ∪
  (((done.filter fun j => left j = x).image MissingRequest.first) ∪
    ((done.filter fun j => right j = x).image MissingRequest.last))

/-- The old choices that can prevent a new choice on the last endpoint's side. -/
def lastBlocked (i : Fin 5) (y : V) : Finset V :=
  ((Finset.univ.filter fun v => D / 6000 ≤ pairEndpointUses done left right v) ∪
    ((done.filter fun j => j.part = i ∧ j.last = y).image right)) ∪
  (((done.filter fun j => left j = y).image MissingRequest.first) ∪
    ((done.filter fun j => right j = y).image MissingRequest.last))

private theorem cap_cast_le (D : ℕ) : ((D / 6000 : ℕ) : ℝ) ≤ (D : ℝ) / 6000 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 6000)).mpr
  exact_mod_cast Nat.div_mul_le_self D 6000

omit [Fintype V] in
private theorem card_union_union_le (A B C F : Finset V) :
    ((A ∪ B) ∪ (C ∪ F)).card ≤ A.card + B.card + (C.card + F.card) :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
    (Finset.card_union_le _ _))

/-- At most 0.027D choices are blocked on the first endpoint's side of the current request. -/
theorem firstBlocked_card_lt (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hcap : ∀ v, pairEndpointUses done left right v ≤ D / 6000)
    {i : Fin 5} {x : V} (hx : x ∈ enlargedPart G r i) :
    ((firstBlocked G r done left right i x).card : ℝ) < (27 / 1000 : ℝ) * D := by
  have hr : ((done.filter fun j => j.part = i ∧ j.first = x).card : ℝ) ≤
      5 * (51 / 10000 : ℝ) * D := by
    have hs : (done.filter fun j => j.part = i ∧ j.first = x) ⊆
        (Finset.univ.filter fun j => j.part = i ∧ j.first = x) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have h := (Finset.card_le_card hs).trans (missingRequest_firstEndpoint_card_le G r i x)
    have h' : ((done.filter fun j => j.part = i ∧ j.first = x).card : ℝ) ≤
        5 * (enlargedPart G r (i + 1) \ G.neighborFinset x).card := by exact_mod_cast h
    have hmiss := enlargedPart_missing_one_side_le G r (by omega) hmax
      (show i + 1 ∈ cycleSides i by simp [cycleSides]) hx
    linarith only [h', hmiss]
  have hFull := missingRequest_fullEndpoints_lt G r hD hmax done left right
  have hUsed : (pairEndpointUses done left right x : ℝ) ≤ (D : ℝ) / 6000 :=
    (Nat.cast_le.mpr (hcap x)).trans (cap_cast_le D)
  have h := (card_union_union_le
    (Finset.univ.filter fun v => D / 6000 ≤ pairEndpointUses done left right v)
    ((done.filter fun j => j.part = i ∧ j.first = x).image left)
    ((done.filter fun j => left j = x).image MissingRequest.first)
    ((done.filter fun j => right j = x).image MissingRequest.last)).trans
      (Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le _)
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have h' : ((firstBlocked G r done left right i x).card : ℝ) ≤
      (Finset.univ.filter fun v => D / 6000 ≤ pairEndpointUses done left right v).card +
        (done.filter fun j => j.part = i ∧ j.first = x).card + pairEndpointUses done left right x
          := by
    exact_mod_cast h
  linarith only [h', hFull, hr, hUsed]

/-- At most 0.027D choices are blocked on the last endpoint's side of the current request. -/
theorem lastBlocked_card_lt (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hcap : ∀ v, pairEndpointUses done left right v ≤ D / 6000)
    {i : Fin 5} {y : V} (hy : y ∈ enlargedPart G r (i + 1)) :
    ((lastBlocked G r done left right i y).card : ℝ) < (27 / 1000 : ℝ) * D := by
  have hr : ((done.filter fun j => j.part = i ∧ j.last = y).card : ℝ) ≤
      5 * (51 / 10000 : ℝ) * D := by
    have hs : (done.filter fun j => j.part = i ∧ j.last = y) ⊆
        (Finset.univ.filter fun j => j.part = i ∧ j.last = y) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have h := (Finset.card_le_card hs).trans (missingRequest_lastEndpoint_card_le G r i y)
    have h' : ((done.filter fun j => j.part = i ∧ j.last = y).card : ℝ) ≤
        5 * (enlargedPart G r i \ G.neighborFinset y).card := by exact_mod_cast h
    have hmiss := enlargedPart_missing_one_side_le G r (by omega) hmax
      (show i ∈ cycleSides (i + 1) by simp [cycleSides]) hy
    linarith only [h', hmiss]
  have hFull := missingRequest_fullEndpoints_lt G r hD hmax done left right
  have hUsed : (pairEndpointUses done left right y : ℝ) ≤ (D : ℝ) / 6000 :=
    (Nat.cast_le.mpr (hcap y)).trans (cap_cast_le D)
  have h := (card_union_union_le
    (Finset.univ.filter fun v => D / 6000 ≤ pairEndpointUses done left right v)
    ((done.filter fun j => j.part = i ∧ j.last = y).image right)
    ((done.filter fun j => left j = y).image MissingRequest.first)
    ((done.filter fun j => right j = y).image MissingRequest.last)).trans
      (Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le _)
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have h' : ((lastBlocked G r done left right i y).card : ℝ) ≤
      (Finset.univ.filter fun v => D / 6000 ≤ pairEndpointUses done left right v).card +
        (done.filter fun j => j.part = i ∧ j.last = y).card + pairEndpointUses done left right y
          := by
    exact_mod_cast h
  linarith only [h', hFull, hr, hUsed]

private theorem same_enlargedPart_index (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {x : V} {i j : Fin 5} (hi : x ∈ enlargedPart G r i) (hj : x ∈ enlargedPart G r j) :
    i = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hn) hi hj

private theorem originalOppositeSides_disjoint (i : Fin 5) :
    Disjoint (r.part (i - 1)) (r.part (i + 1)) :=
  r.disjoint ((by decide : ∀ j : Fin 5, j - 1 ≠ j + 1) i)

/-- The first-side exclusions prevent using an edge picked by an earlier request. -/
theorem firstBlocked_avoids_previous (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {i : Fin 5} {x a : V} (hx : x ∈ enlargedPart G r i)
    (ha : a ∈ r.part (i - 1)) (hf : a ∉ firstBlocked G r done left right i x)
    (j : MissingRequest G r) (hj : j ∈ done) (hR : right j ∈ r.part (j.part + 2)) :
    s(x, a) ≠ s(j.first, left j) ∧ s(x, a) ≠ s(j.last, right j) := by
  constructor
  · intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hxe, hae⟩ | ⟨hxe, hae⟩
    · have hi := same_enlargedPart_index G r hD hmax hx (hxe.symm ▸ j.first_mem)
      exact hf (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, hi.symm, hxe.symm⟩, hae.symm⟩)))
    · exact hf (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, hxe.symm⟩, hae.symm⟩)))
  · intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hxe, hae⟩ | ⟨hxe, hae⟩
    · have hi := same_enlargedPart_index G r hD hmax hx (hxe.symm ▸ j.last_mem)
      have hR' : a ∈ r.part (i + 1) := by
        rw [hi, add_assoc, show (1 : Fin 5) + 1 = 2 by decide]
        exact hae.symm ▸ hR
      exact Finset.disjoint_left.mp (originalOppositeSides_disjoint G r i) ha hR'
    · exact hf (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, hxe.symm⟩, hae.symm⟩)))

/-- The last-side exclusions prevent using an edge picked by an earlier request. -/
theorem lastBlocked_avoids_previous (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {i : Fin 5} {y b : V} (hy : y ∈ enlargedPart G r (i + 1))
    (hb : b ∈ r.part (i + 2)) (hf : b ∉ lastBlocked G r done left right i y)
    (j : MissingRequest G r) (hj : j ∈ done) (hL : left j ∈ r.part (j.part - 1)) :
    s(y, b) ≠ s(j.first, left j) ∧ s(y, b) ≠ s(j.last, right j) := by
  constructor
  · intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hye, hbe⟩ | ⟨hye, hbe⟩
    · have hi := same_enlargedPart_index G r hD hmax hy (hye.symm ▸ j.first_mem)
      have hL' : b ∈ r.part ((i + 1) - 1) := by rw [hi]; exact hbe.symm ▸ hL
      have hR' : b ∈ r.part ((i + 1) + 1) := by simpa [add_assoc] using hb
      exact Finset.disjoint_left.mp (originalOppositeSides_disjoint G r (i + 1)) hL' hR'
    · exact hf (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, hye.symm⟩, hbe.symm⟩)))
  · intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hye, hbe⟩ | ⟨hye, hbe⟩
    · have hi := same_enlargedPart_index G r hD hmax hy (hye.symm ▸ j.last_mem)
      have hpart : j.part = i := by simpa using hi.symm
      exact hf (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, hpart, hye.symm⟩, hbe.symm⟩)))
    · exact hf (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hj, hye.symm⟩, hbe.symm⟩)))

end EN.Extension
end

/- EN.Extension.ProcessMissing -/
section
/- Performing all five mergers per missing prescribed pair in Section 7.3. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The interior edge family consisting of the edges that meet the enlarged core. -/
noncomputable def interiorEdges : Finset (Edge G) := by
  classical
  exact Finset.univ.filter (MeetsVertexSet G (enlargedRegionVertices G r : Set V))

/-- An edge is in the interior family if one endpoint lies in the enlarged core. -/
theorem edge_mem_interior_of_endpoint {e : Edge G} {v : V}
    (hv : v ∈ e.val) (hR : v ∈ enlargedRegionVertices G r) :
    e ∈ interiorEdges G r := by
  classical
  unfold interiorEdges
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hR⟩

/-- Process any collection of requests, recording the surviving singleton classes
and preserving the cap on uses in the two selected endpoint roles. -/
theorem process_missing_requests_with_shape (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (p₀ : InducedClassPartition G (interiorEdges G r))
    (hShape₀ : ∀ κ ∈ p₀.classes, GeneralClassShape G r κ)
    (blocked : V → Finset V) (hBlocked : ∀ v, ((blocked v).card : ℝ) ≤ (D : ℝ) / 1000)
    (hStart : ∀ {x a : V} (ha : G.Adj x a), x ∈ enlargedRegionVertices G r →
      a ∈ enlargedRegionVertices G r → a ∉ blocked x →
      ({⟨s(x, a), G.mem_edgeSet.mpr ha⟩} : Finset (Edge G)) ∈ p₀.classes)
    (J : Finset (MissingRequest G r)) :
    ∃ q : InducedClassPartition G (interiorEdges G r),
      ∃ left right : MissingRequest G r → V,
        (∀ j ∈ J, left j ∈ r.part (j.part - 1) ∧ right j ∈ r.part (j.part + 2)) ∧
        (∀ v, pairEndpointUses J left right v ≤ D / 6000) ∧
        q.classes.card + J.card = p₀.classes.card ∧
        (∀ e : Edge G, ({e} : Finset (Edge G)) ∈ q.classes ↔
          ({e} : Finset (Edge G)) ∈ p₀.classes ∧
            ∀ j ∈ J, e.val ≠ s(j.first, left j) ∧ e.val ≠ s(j.last, right j)) ∧
        ∀ κ ∈ q.classes, GeneralClassShape G r κ := by
  classical
  have hd : 0 < D := by omega
  induction J using Finset.induction_on with
  | empty =>
    have hnon : (r.part 0).Nonempty := by
      have h := r.size_bound 0
      have hPos : (0 : ℝ) < (1 / 2 - 1 / 10 ^ 8) * D :=
        mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
      exact Finset.card_pos.mp (Nat.cast_pos.mp (hPos.trans_le h))
    obtain ⟨v, _⟩ := hnon
    exact ⟨p₀, fun _ => v, fun _ => v, by simp, by simp [pairEndpointUses], by simp, by simp,
      hShape₀⟩
  | @insert j J hj ih =>
    obtain ⟨p, left, right, hloc, hcap, hcount, hSingles, hShape⟩ := ih
    let BL := firstBlocked G r J left right j.part j.first ∪ blocked j.first
    let BR := lastBlocked G r J left right j.part j.last ∪ blocked j.last
    have hboundL : (BL.card : ℝ) ≤ (63 / 1000 : ℝ) * D := by
      have h := firstBlocked_card_lt G r J left right hD hmax hcap j.first_mem
      have h' : (BL.card : ℝ) ≤ (firstBlocked G r J left right j.part j.first).card +
          (blocked j.first).card := by exact_mod_cast Finset.card_union_le _ _
      linarith only [h, h', hBlocked j.first]
    have hboundR : (BR.card : ℝ) ≤ (63 / 1000 : ℝ) * D := by
      have h := lastBlocked_card_lt G r J left right hD hmax hcap j.last_mem
      have h' : (BR.card : ℝ) ≤ (lastBlocked G r J left right j.part j.last).card +
          (blocked j.last).card := by exact_mod_cast Finset.card_union_le _ _
      linarith only [h, h', hBlocked j.last]
    have hInter (i : Fin 5) {x : V} (hx : x ∈ enlargedPart G r i) :
        x ∈ enlargedRegionVertices G r := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    have hL (a : V) (ha : a ∉ BL) (hadj : G.Adj j.first a) (hp : a ∈ r.part (j.part - 1)) :
        ({⟨s(j.first, a), G.mem_edgeSet.mpr hadj⟩} : Finset (Edge G)) ∈ p.classes := by
      apply (hSingles _).mpr
      refine ⟨hStart hadj (hInter _ j.first_mem)
        (hInter _ (Finset.mem_union_left _ hp)) (fun h => ha (Finset.mem_union_right _ h)),
        fun k hk => ?_⟩
      exact firstBlocked_avoids_previous G r J left right hd hmax j.first_mem hp
        (fun h => ha (Finset.mem_union_left _ h)) k hk (hloc k hk).2
    have hR (b : V) (hb : b ∉ BR) (hadj : G.Adj j.last b) (hp : b ∈ r.part (j.part + 2)) :
        ({⟨s(j.last, b), G.mem_edgeSet.mpr hadj⟩} : Finset (Edge G)) ∈ p.classes := by
      apply (hSingles _).mpr
      refine ⟨hStart hadj (hInter _ j.last_mem)
        (hInter _ (Finset.mem_union_left _ hp)) (fun h => hb (Finset.mem_union_right _ h)),
        fun k hk => ?_⟩
      exact lastBlocked_avoids_previous G r J left right hd hmax j.last_mem hp
        (fun h => hb (Finset.mem_union_left _ h)) k hk (hloc k hk).1
    obtain ⟨a, ha, b, hb, haFree, hbFree, haAdj, hbAdj, q, hq, hqcount⟩ :=
      merge_at_missing_pair_with_blocked G r hd hmax p j.first_mem j.last_mem
        j.nonadjacent BL BR hboundL hboundR hL hR
    let l := Function.update left j a
    let t := Function.update right j b
    have hdiff : ∀ k : Fin 5, k - 1 ≠ k + 2 ∧ k ≠ k + 1 ∧ k ≠ k + 2 := by decide
    have hab : a ≠ b := fun he => Finset.disjoint_left.mp (r.disjoint (hdiff j.part).1) ha (he ▸ hb)
    have hloc' : ∀ k ∈ insert j J, l k ∈ r.part (k.part - 1) ∧ t k ∈ r.part (k.part + 2) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa only [l, t, Function.update_self] using And.intro ha hb
      · have hn : k ≠ j := fun h => hj (h ▸ hk)
        simpa only [l, t, Function.update_of_ne hn] using hloc k hk
    have hcapL : pairEndpointUses J left right a < D / 6000 := by
      apply lt_of_not_ge
      intro h
      exact haFree (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))))
    have hcapR : pairEndpointUses J left right b < D / 6000 := by
      apply lt_of_not_ge
      intro h
      exact hbFree (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩))))
    have hcap' (v : V) : pairEndpointUses (insert j J) l t v ≤ D / 6000 :=
      pairEndpointUses_update_insert_le J hj left right _ hcap hab hcapL hcapR v
    let e := (⟨s(j.first, a), G.mem_edgeSet.mpr haAdj⟩ : Edge G)
    let f := (⟨s(j.last, b), G.mem_edgeSet.mpr hbAdj⟩ : Edge G)
    have hne : e ≠ f := by
      intro heq
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with h | h
      · exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hd hmax (hdiff j.part).2.1)
          j.first_mem (h.1.symm ▸ j.last_mem)
      · exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hd hmax (hdiff j.part).2.2)
          j.first_mem (Finset.mem_union_left _ (h.1.symm ▸ hb))
    have hnc : ¬Conflict G e f := by
      have hpair : ({e, f} : Finset (Edge G)) ∈ q.classes := by
        rw [hq]
        exact Finset.mem_insert_self _ _
      exact q.matching _ hpair e (Finset.mem_insert_self _ _) f
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hq' : q.classes = (p.merge G (hL a haFree haAdj ha) (hR b hbFree hbAdj hb) hne
      hnc).classes :=
      hq
    refine ⟨q, l, t, hloc', hcap', ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hj]
      omega
    · intro g
      rw [hq', p.mem_singleton_merge, hSingles]
      simp only [Finset.forall_mem_insert, l, t, Function.update_self]
      have hprev : (∀ k ∈ J, g.val ≠ s(k.first, Function.update left j a k) ∧
          g.val ≠ s(k.last, Function.update right j b k)) ↔
          ∀ k ∈ J, g.val ≠ s(k.first, left k) ∧ g.val ≠ s(k.last, right k) := by
        apply forall_congr'
        intro k
        by_cases hk : k ∈ J
        · simp only [Function.update_of_ne (fun h : k = j => hj (h ▸ hk))]
        · simp [hk]
      rw [hprev]
      have hE : g ≠ e ↔ g.val ≠ s(j.first, a) := not_congr Subtype.ext_iff
      have hF : g ≠ f ↔ g.val ≠ s(j.last, b) := not_congr Subtype.ext_iff
      rw [hE, hF]
      tauto
    · apply generalClassShape_after_merge G r p q hq hShape
      apply pair_inside_generalClassShape G r
      · exact pair_toFinset_subset (hInter _ j.first_mem)
          (hInter (j.part - 1) (Finset.mem_union_left _ ha))
      · exact pair_toFinset_subset (hInter _ j.last_mem)
          (hInter (j.part + 2) (Finset.mem_union_left _ hb))

end EN.Extension
end

/- EN.Extension.BoundaryRequests -/
section
/- The boundary requests and their count in Section 7.3. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- One request is an exterior vertex, its original-part neighbour, and the
original part, when both opposite parts are light at the exterior vertex. -/
noncomputable def boundaryRequestsAt (i : Fin 5) : Finset (V × V) := by
  classical
  exact ((Finset.univ \ enlargedRegionVertices G r) ×ˢ r.part i).filter fun p =>
    G.Adj p.1 p.2 ∧ ¬HeavyPart G r p.1 (i - 2) ∧ ¬HeavyPart G r p.1 (i + 2)

/-- The finite type of boundary requests that are to be paired. -/
abbrev BoundaryRequest := (i : Fin 5) × ↥(boundaryRequestsAt G r i)

namespace BoundaryRequest

variable {G r}

/-- The part of the original endpoint of the boundary edge. -/
abbrev part (j : BoundaryRequest G r) : Fin 5 := j.1

/-- The exterior endpoint of the boundary edge. -/
abbrev outside (j : BoundaryRequest G r) : V := j.2.val.1

/-- The original endpoint of the boundary edge. -/
abbrev inside (j : BoundaryRequest G r) : V := j.2.val.2

private theorem spec (j : BoundaryRequest G r) :
    (j.outside ∉ enlargedRegionVertices G r ∧ j.inside ∈ r.part j.part) ∧
      (G.Adj j.outside j.inside ∧ ¬HeavyPart G r j.outside (j.part - 2) ∧
        ¬HeavyPart G r j.outside (j.part + 2)) := by
  have h := j.2.property
  unfold boundaryRequestsAt at h
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
    at h
  exact h

theorem outside_not_mem (j : BoundaryRequest G r) : j.outside ∉ enlargedRegionVertices G r :=
  (spec j).1.1

theorem inside_mem (j : BoundaryRequest G r) : j.inside ∈ r.part j.part :=
  (spec j).1.2

theorem adjacent (j : BoundaryRequest G r) : G.Adj j.outside j.inside := (spec j).2.1

theorem lightLeft (j : BoundaryRequest G r) : ¬HeavyPart G r j.outside (j.part - 2) := (spec
  j).2.2.1

theorem lightRight (j : BoundaryRequest G r) : ¬HeavyPart G r j.outside (j.part + 2) := (spec
  j).2.2.2

/-- The boundary edge associated to the request. -/
def edge (j : BoundaryRequest G r) : Edge G :=
  ⟨s(j.outside, j.inside), G.mem_edgeSet.mpr j.adjacent⟩

theorem edge_injective : Function.Injective (edge (G := G) (r := r)) := by
  have hc (j : BoundaryRequest G r) : j.inside ∈ enlargedRegionVertices G r :=
    Finset.mem_biUnion.mpr ⟨j.part, Finset.mem_univ _, Finset.mem_union_left _ j.inside_mem⟩
  intro a b h
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hx, hz⟩ | ⟨hx, _⟩
  · have hp : a.part = b.part := by
      by_contra hn
      exact Finset.disjoint_left.mp (r.disjoint hn) a.inside_mem (hz.symm ▸ b.inside_mem)
    rcases a with ⟨i, a⟩
    rcases b with ⟨j, b⟩
    change i = j at hp
    change a.val.1 = b.val.1 at hx
    change a.val.2 = b.val.2 at hz
    subst j
    have he : a = b := Subtype.ext (Prod.ext hx hz)
    rw [he]
  · exact (a.outside_not_mem (hx.symm ▸ hc b)).elim

/-- Each request is one of the extra edges counted by (C6). -/
theorem edge_mem_extraEdges (j : BoundaryRequest G r) : j.edge ∈ extraEdges G r := by
  have hz : j.inside ∈ enlargedPart G r j.part := Finset.mem_union_left _ j.inside_mem
  refine Finset.mem_biUnion.mpr ⟨j.part, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j.inside, hz,
    ?_⟩⟩
  have hx : j.outside ∈ G.neighborFinset j.inside \ prescribedParts (enlargedPart G r) j.part := by
    refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr j.adjacent.symm, fun h => ?_⟩
    apply j.outside_not_mem
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_biUnion.mpr ⟨j.part - 1, Finset.mem_univ _, h⟩
    · exact Finset.mem_biUnion.mpr ⟨j.part + 1, Finset.mem_univ _, h⟩
  refine Finset.mem_map.mpr ⟨⟨j.outside, hx⟩, Finset.mem_attach _ _, ?_⟩
  exact Subtype.ext (Sym2.eq_swap (a := j.inside) (b := j.outside))

end BoundaryRequest

/-- Fewer than 0.055u₀D boundary requests can be paired. -/
theorem boundaryRequest_card_lt (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    (Fintype.card (BoundaryRequest G r) : ℝ) < (55 / 1000 : ℝ) * u₀ D * D := by
  have h : Fintype.card (BoundaryRequest G r) ≤ (extraEdges G r).card := by
    have hb := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (BoundaryRequest G r)))
      (t := extraEdges G r) BoundaryRequest.edge (fun a _ => a.edge_mem_extraEdges)
      BoundaryRequest.edge_injective.injOn
    simpa only [Finset.card_univ] using hb
  exact (Nat.cast_le.mpr h).trans_lt (extraEdges_card_lt G r hD hmax)

/-- Only a small set of vertices can reach the boundary reuse capacity. -/
theorem boundaryRequest_fullEndpoints_lt (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (done : Finset (BoundaryRequest G r)) (left right : BoundaryRequest G r → V) :
    ((Finset.univ.filter fun v => D / 1250 ≤ pairEndpointUses done left right v).card : ℝ) <
      (16 / 100000 : ℝ) * D := by
  apply boundaryPair_fullEndpoints_lt D hD done left right
  exact (Nat.cast_le.mpr (Finset.card_le_univ done)).trans (boundaryRequest_card_lt G r (by omega)
    hmax).le

end EN.Extension
end

/- EN.Extension.BoundaryAvailability -/
section
/- The capacity and edge exclusions in the boundary reuse phase of Section 7.3. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

variable {K : Type*}

/-- The vertices joined to a by a prescribed edge already reused at a boundary edge. -/
def reusedNeighbors (done : Finset K) (left right : K → V) (a : V) : Finset V :=
  ((done.filter fun i => left i = a).image right) ∪ ((done.filter fun i => right i = a).image left)

omit [Fintype V] in
theorem reusedNeighbors_card_le (done : Finset K) (left right : K → V) (a : V) :
    (reusedNeighbors done left right a).card ≤ pairEndpointUses done left right a :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

omit [Fintype V] in
theorem mem_reusedNeighbors_of_eq (done : Finset K) (left right : K → V) {j : K} (hj : j ∈ done)
    {a b : V} (h : s(a, b) = s(left j, right j)) :
    b ∈ reusedNeighbors done left right a := by
  rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ha.symm⟩,
    hb.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ha.symm⟩,
    hb.symm⟩)

/-- The second reuse endpoint must avoid missing edges, earlier pairs,
earlier reused edges, and vertices whose reuse capacity is full. -/
noncomputable def blockedBoundaryRight (done : Finset (BoundaryRequest G r))
    (left right : BoundaryRequest G r → V) (missingPairedNeighbors : V → Finset V)
    (j : Fin 5) (a : V) : Finset V :=
  (((r.part j \ G.neighborFinset a) ∪ missingPairedNeighbors a) ∪ reusedNeighbors done left right
    a) ∪
    (Finset.univ.filter fun b => D / 1250 ≤ pairEndpointUses done left right b)

/-- Given the first endpoint a, fewer than 0.0013D vertices are blocked as
choices for the other endpoint. -/
theorem blockedBoundaryRight_card_lt (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (done : Finset (BoundaryRequest G r)) (left right : BoundaryRequest G r → V)
    (hCap : ∀ a, pairEndpointUses done left right a ≤ D / 1250)
    (missingPairedNeighbors : V → Finset V)
    {i j : Fin 5} {a : V} (ha : a ∈ r.part i) (hij : j ∈ cycleSides i)
    (hPrev : ((missingPairedNeighbors a).card : ℝ) ≤ (103 / (10 : ℝ) ^ 6) * D) :
    ((blockedBoundaryRight G r done left right missingPairedNeighbors j a).card : ℝ) <
      (13 / 10000 : ℝ) * D := by
  have hd : 0 < D := by omega
  have hd' : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hmiss := originalPart_missing_enlarged_lt G r hd hmax ha
  have hsub : r.part j ⊆ prescribedParts (enlargedPart G r) i := by
    simp only [cycleSides, Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with rfl | rfl
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_left.trans Finset.subset_union_right
  have hmiss' : ((r.part j \ G.neighborFinset a).card : ℝ) < (11 / (10 : ℝ) ^ 8) * D :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ hsub))).trans_lt hmiss
  have cCast : ((D / 1250 : ℕ) : ℝ) ≤ (D : ℝ) / 1250 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1250)).mpr
    exact_mod_cast Nat.div_mul_le_self D 1250
  have hreuse : ((reusedNeighbors done left right a).card : ℝ) ≤ (D : ℝ) / 1250 :=
    (Nat.cast_le.mpr ((reusedNeighbors_card_le done left right a).trans (hCap a))).trans cCast
  have hFull := boundaryRequest_fullEndpoints_lt G r hD hmax done left right
  let A := r.part j \ G.neighborFinset a
  let B := missingPairedNeighbors a
  let C := reusedNeighbors done left right a
  let F := Finset.univ.filter fun b => D / 1250 ≤ pairEndpointUses done left right b
  have hcard : (((A ∪ B) ∪ C) ∪ F).card ≤ A.card + B.card + C.card + F.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  have h' : ((blockedBoundaryRight G r done left right missingPairedNeighbors j a).card : ℝ) ≤
      A.card + B.card + C.card + F.card := by exact_mod_cast hcard
  change (A.card : ℝ) < _ at hmiss'
  change (B.card : ℝ) ≤ _ at hPrev
  change (C.card : ℝ) ≤ _ at hreuse
  change (F.card : ℝ) < _ at hFull
  norm_num at hPrev hmiss' ⊢
  linarith only [h', hmiss', hPrev, hreuse, hFull, hd']

end EN.Extension
end

/- EN.Extension.ProcessBoundary -/
section
/- Performing the boundary mergers in the general construction. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

theorem enlarged_mem_core {i : Fin 5} {x : V} (hx : x ∈ enlargedPart G r i) :
    x ∈ enlargedRegionVertices G r := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩

theorem original_mem_core {i : Fin 5} {x : V} (hx : x ∈ r.part i) :
    x ∈ enlargedRegionVertices G r :=
  enlarged_mem_core G r (i := i) (Finset.mem_union_left _ hx)

theorem boundary_edge_ne_inside (j : BoundaryRequest G r) {a b : V}
    (ha : a ∈ enlargedRegionVertices G r) (hb : b ∈ enlargedRegionVertices G r) :
    j.edge.val ≠ s(a, b) := by
  intro he
  rcases Sym2.eq_iff.mp he with h | h
  · exact j.outside_not_mem (h.1.symm ▸ ha)
  · exact j.outside_not_mem (h.1.symm ▸ hb)

/-- Process boundary requests first, leaving a record of the used neighbours. -/
theorem process_boundary_requests_preserving (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (p₀ : InducedClassPartition G (interiorEdges G r))
    (hStart : ∀ e : Edge G, ({e} : Finset (Edge G)) ∈ p₀.classes ↔ e ∈ interiorEdges G r)
    (F : Finset (Edge G) → Prop) (hInitial : ∀ κ ∈ p₀.classes, F κ)
    (hPair : ∀ (j : BoundaryRequest G r) (a b : V),
      a ∈ r.part (j.part - 2) → b ∈ r.part (j.part + 2) → ∀ hab : G.Adj a b,
        F {j.edge, ⟨s(a, b), G.mem_edgeSet.mpr hab⟩})
    (J : Finset (BoundaryRequest G r)) :
    ∃ q : InducedClassPartition G (interiorEdges G r),
      ∃ left right : BoundaryRequest G r → V,
        (∀ j ∈ J, left j ∈ r.part (j.part - 2) ∧ right j ∈ r.part (j.part + 2)) ∧
        (∀ v, pairEndpointUses J left right v ≤ D / 1250) ∧
        q.classes.card + J.card = p₀.classes.card ∧
        (∀ e : Edge G, ({e} : Finset (Edge G)) ∈ q.classes ↔
          ({e} : Finset (Edge G)) ∈ p₀.classes ∧
          ∀ j ∈ J, e ≠ j.edge ∧ e.val ≠ s(left j, right j)) ∧ ∀ κ ∈ q.classes, F κ := by
  classical
  have hd : 0 < D := by omega
  induction J using Finset.induction_on with
  | empty =>
    have h₀ := r.size_bound 0
    have hpos : (0 : ℝ) < (r.part 0).card :=
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 10 ^ 8) (Nat.cast_pos.mpr hd)).trans_le h₀
    obtain ⟨a, _⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    exact ⟨p₀, fun _ => a, fun _ => a, by simp, by simp [pairEndpointUses], by simp, by simp,
      hInitial⟩
  | @insert j J hj ih =>
    obtain ⟨p, left, right, hLocB, hCapB, hCount, hSingleton, hBefore⟩ := ih
    let BL := Finset.univ.filter fun v => D / 1250 ≤ pairEndpointUses J left right v
    let BR := blockedBoundaryRight G r J left right (fun _ => ∅) (j.part + 2)
    have hBL : (BL.card : ℝ) ≤ (16 / 100000 : ℝ) * D :=
      (boundaryRequest_fullEndpoints_lt G r hD hmax J left right).le
    have hidx : ∀ i : Fin 5, i + 2 ∈ cycleSides (i - 2) ∧ i - 2 ≠ i + 2 := by decide
    have hBR (a : V) (ha : a ∈ r.part (j.part - 2)) :
        ((BR a).card : ℝ) ≤ (13 / 10000 : ℝ) * D :=
      (blockedBoundaryRight_card_lt G r hD hmax J left right hCapB
        (fun _ => ∅) ha (hidx _).1 (by simp)).le
    have hEdge : ({j.edge} : Finset (Edge G)) ∈ p.classes := by
      apply (hSingleton _).mpr
      constructor
      · apply (hStart _).mpr
        exact edge_mem_interior_of_endpoint G r (Sym2.mem_mk_right _ _) (original_mem_core G r
          j.inside_mem)
      · intro k hk
        refine ⟨fun h => hj (BoundaryRequest.edge_injective h ▸ hk), ?_⟩
        exact boundary_edge_ne_inside G r j
          (original_mem_core G r (hLocB k hk).1) (original_mem_core G r (hLocB k hk).2)
    have hAvail (a : V) (ha : a ∈ r.part (j.part - 2)) (_haFree : a ∉ BL)
        (b : V) (hb : b ∈ r.part (j.part + 2)) (hbFree : b ∉ BR a) :
        ∃ hab : G.Adj a b, ({⟨s(a, b), G.mem_edgeSet.mpr hab⟩} : Finset (Edge G)) ∈ p.classes := by
      have hab : G.Adj a b := by
        by_contra hn
        exact hbFree (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hb, fun h => hn ((G.mem_neighborFinset _ _).mp h)⟩))))
      refine ⟨hab, (hSingleton _).mpr ⟨?_, ?_⟩⟩
      · apply (hStart _).mpr
        exact edge_mem_interior_of_endpoint G r (Sym2.mem_mk_left _ _) (original_mem_core G r ha)
      · intro k hk
        refine ⟨fun heq => boundary_edge_ne_inside G r k (original_mem_core G r ha)
          (original_mem_core G r hb) (congrArg Subtype.val heq).symm, ?_⟩
        intro heq
        exact hbFree (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_reusedNeighbors_of_eq J left right hk heq)))
    obtain ⟨a, ha, b, hb, haFree, hbFree, hab, q, hq, hqCount⟩ :=
      merge_boundary_edge_of_blocked G r hd hmax p j.outside_not_mem j.inside_mem
        j.adjacent hEdge j.lightLeft j.lightRight BL BR hBL hBR hAvail
    let l := Function.update left j a
    let t := Function.update right j b
    have hLoc' : ∀ k ∈ insert j J, l k ∈ r.part (k.part - 2) ∧ t k ∈ r.part (k.part + 2) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa only [l, t, Function.update_self] using And.intro ha hb
      · have hn : k ≠ j := fun h => hj (h ▸ hk)
        simpa only [l, t, Function.update_of_ne hn] using hLocB k hk
    have haCap : pairEndpointUses J left right a < D / 1250 := by
      apply lt_of_not_ge
      exact fun h => haFree (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hbCap : pairEndpointUses J left right b < D / 1250 := by
      apply lt_of_not_ge
      exact fun h => hbFree (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        h⟩))
    have hne : a ≠ b := fun h => Finset.disjoint_left.mp (r.disjoint (hidx _).2) ha (h ▸ hb)
    have hCap' := pairEndpointUses_update_insert_le J hj left right _ hCapB hne haCap hbCap
    let f := (⟨s(a, b), G.mem_edgeSet.mpr hab⟩ : Edge G)
    have hEdgeNe : j.edge ≠ f := fun h => boundary_edge_ne_inside G r j
      (original_mem_core G r ha) (original_mem_core G r hb) (congrArg Subtype.val h)
    have hnc : ¬Conflict G j.edge f := by
      have hPair : ({j.edge, f} : Finset (Edge G)) ∈ q.classes := by
        rw [hq]
        exact Finset.mem_insert_self _ _
      exact q.matching _ hPair _ (Finset.mem_insert_self _ _) _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hq' : q.classes =
        (p.merge G hEdge ((hAvail a ha haFree b hb hbFree).choose_spec) hEdgeNe hnc).classes := hq
    refine ⟨q, l, t, hLoc', hCap', ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hj]
      omega
    · intro e
      rw [hq', p.mem_singleton_merge, hSingleton]
      simp only [Finset.forall_mem_insert, l, t, Function.update_self]
      have hPrev : (∀ k ∈ J, e ≠ k.edge ∧
          e.val ≠ s(Function.update left j a k, Function.update right j b k)) ↔
          ∀ k ∈ J, e ≠ k.edge ∧ e.val ≠ s(left k, right k) := by
        apply forall_congr'
        intro k
        by_cases hk : k ∈ J
        · simp only [Function.update_of_ne (fun h : k = j => hj (h ▸ hk))]
        · simp [hk]
      rw [hPrev, show e ≠ f ↔ e.val ≠ s(a, b) from not_congr Subtype.ext_iff]
      tauto
    · intro κ hκ
      rw [hq] at hκ
      rcases Finset.mem_insert.mp hκ with rfl | hk
      · exact hPair j a b ha hb hab
      · exact hBefore κ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2

end EN.Extension
end

/- EN.Extension.AdditionalPairs -/
section
/- Choosing the additional pairs at a fixed missing pair in Section 7.3. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A sufficiently large pair of candidate sets allows a sequence of
mergers, with no repeated choice on either side. -/
theorem merge_additional_pairs_preserving {S : Finset (Edge G)} (n : ℕ) {x y : V}
    (hxy : x ≠ y) (hmiss : ¬G.Adj x y) (p : InducedClassPartition G S)
    (A B : Finset V) (hAB : Disjoint A B)
    (hsizeA : n ≤ A.card) (hsizeB : ∀ a ∈ A, n + (G.neighborFinset a ∩ B).card ≤ B.card)
    (hleft : ∀ a ∈ A, ∃ ha : G.Adj x a, a ≠ y ∧ ¬G.Adj a y ∧
      ({⟨s(x, a), G.mem_edgeSet.mpr ha⟩} : Finset (Edge G)) ∈ p.classes)
    (hright : ∀ b ∈ B, ∃ hb : G.Adj y b, x ≠ b ∧ ¬G.Adj x b ∧
      ({⟨s(y, b), G.mem_edgeSet.mpr hb⟩} : Finset (Edge G)) ∈ p.classes)
    (F : Finset (Edge G) → Prop) (hInitial : ∀ κ ∈ p.classes, F κ)
    (hPair : ∀ a ∈ A, ∀ b ∈ B, ∀ (ha : G.Adj x a) (hb : G.Adj y b),
      F {⟨s(x, a), G.mem_edgeSet.mpr ha⟩, ⟨s(y, b), G.mem_edgeSet.mpr hb⟩}) :
    ∃ q : InducedClassPartition G S, q.classes.card + n = p.classes.card ∧ ∀ κ ∈ q.classes, F κ
      := by
  classical
  induction n generalizing p A B with
  | zero => exact ⟨p, Nat.add_zero _, hInitial⟩
  | succ n ih =>
    have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, b, hb, haAdj, hbAdj, q, hq, hqCard⟩ :=
      merge_at_missing_pair G p hxy hmiss A B hAn hAB hleft hright
        (fun a ha => by have h := hsizeB a ha; omega)
    let e := (⟨s(x, a), G.mem_edgeSet.mpr haAdj⟩ : Edge G)
    let f := (⟨s(y, b), G.mem_edgeSet.mpr hbAdj⟩ : Edge G)
    have hex : ∀ a' ∈ A, ∀ b' ∈ B, ∀ (ha' : G.Adj x a') (hb' : G.Adj y b'),
        (⟨s(x, a'), G.mem_edgeSet.mpr ha'⟩ : Edge G) ≠
        ⟨s(y, b'), G.mem_edgeSet.mpr hb'⟩ := by
      intro a' _ b' hb' _ _ he
      obtain ⟨_, hxb', _, _⟩ := hright b' hb'
      exact (Sym2.eq_iff.mp (congrArg Subtype.val he)).elim
        (fun h => hxy h.1) (fun h => hxb' h.1)
    have hne : e ≠ f := hex _ ha _ hb haAdj hbAdj
    have hnc : ¬Conflict G e f := by
      have hPair : ({e, f} : Finset (Edge G)) ∈ q.classes := by
        rw [hq]
        exact Finset.mem_insert_self _ _
      exact q.matching _ hPair e (Finset.mem_insert_self _ _) f
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨_, _, _, hSingletonE⟩ := hleft a ha
    obtain ⟨_, _, _, hSingletonF⟩ := hright b hb
    have hq' : q.classes = (p.merge G hSingletonE hSingletonF hne hnc).classes := hq
    have hSingleton (g : Edge G) (hg : ({g} : Finset (Edge G)) ∈ p.classes)
        (hge : g ≠ e) (hgf : g ≠ f) : ({g} : Finset (Edge G)) ∈ q.classes := by
      rw [hq', p.mem_singleton_merge]
      exact ⟨hg, hge, hgf⟩
    have hAnew : n ≤ (A.erase a).card := by
      have h := Finset.card_erase_add_one ha
      omega
    have hBnew (a' : V) (ha' : a' ∈ A.erase a) :
        n + (G.neighborFinset a' ∩ B.erase b).card ≤ (B.erase b).card := by
      have h := hsizeB a' (Finset.mem_erase.mp ha').2
      have h' := Finset.card_erase_add_one hb
      have hsub : G.neighborFinset a' ∩ B.erase b ⊆ G.neighborFinset a' ∩ B := fun v hv =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
          Finset.erase_subset b B (Finset.mem_inter.mp hv).2⟩
      have hj := Finset.card_le_card hsub
      omega
    have hLnew (a' : V) (ha' : a' ∈ A.erase a) :
        ∃ ha'Adj : G.Adj x a', a' ≠ y ∧ ¬G.Adj a' y ∧
          ({⟨s(x, a'), G.mem_edgeSet.mpr ha'Adj⟩} : Finset (Edge G)) ∈ q.classes := by
      obtain ⟨hDiff, haOrig⟩ := Finset.mem_erase.mp ha'
      obtain ⟨haAdj', hn, hna, hsing⟩ := hleft a' haOrig
      refine ⟨haAdj', hn, hna, hSingleton _ hsing ?_ (hex _ haOrig _ hb haAdj' hbAdj)⟩
      intro he
      apply hDiff
      rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with h | h
      · exact h.2
      · exact h.2.trans h.1
    have hRnew (b' : V) (hb' : b' ∈ B.erase b) :
        ∃ hb'Adj : G.Adj y b', x ≠ b' ∧ ¬G.Adj x b' ∧
          ({⟨s(y, b'), G.mem_edgeSet.mpr hb'Adj⟩} : Finset (Edge G)) ∈ q.classes := by
      obtain ⟨hDiff, hbOrig⟩ := Finset.mem_erase.mp hb'
      obtain ⟨hbAdj', hn, hna, hsing⟩ := hright b' hbOrig
      refine ⟨hbAdj', hn, hna, hSingleton _ hsing (hex _ ha _ hbOrig haAdj hbAdj').symm ?_⟩
      intro he
      apply hDiff
      rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with h | h
      · exact h.2
      · exact h.2.trans h.1
    have hBefore : ∀ κ ∈ q.classes, F κ := by
      rw [hq]
      intro κ hκ
      rcases Finset.mem_insert.mp hκ with rfl | hk
      · exact hPair a ha b hb haAdj hbAdj
      · exact hInitial κ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
    obtain ⟨q', hq'card, hF⟩ := ih q (A.erase a) (B.erase b)
      (hAB.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hAnew hBnew hLnew hRnew
      hBefore (fun a ha b hb hAdjA hAdjB => hPair a (Finset.mem_erase.mp ha).2 b
        (Finset.mem_erase.mp hb).2 hAdjA hAdjB)
    exact ⟨q', by omega, hF⟩

/-- Choose a batch of additional pairs from two sufficiently large candidate sets. -/
theorem merge_additional_pairs {S : Finset (Edge G)} (n : ℕ) {x y : V}
    (hxy : x ≠ y) (hmiss : ¬G.Adj x y) (p : InducedClassPartition G S)
    (A B : Finset V) (hAB : Disjoint A B)
    (hsizeA : n ≤ A.card) (hsizeB : ∀ a ∈ A, n + (G.neighborFinset a ∩ B).card ≤ B.card)
    (hleft : ∀ a ∈ A, ∃ ha : G.Adj x a, a ≠ y ∧ ¬G.Adj a y ∧
      ({⟨s(x, a), G.mem_edgeSet.mpr ha⟩} : Finset (Edge G)) ∈ p.classes)
    (hright : ∀ b ∈ B, ∃ hb : G.Adj y b, x ≠ b ∧ ¬G.Adj x b ∧
      ({⟨s(y, b), G.mem_edgeSet.mpr hb⟩} : Finset (Edge G)) ∈ p.classes) :
    ∃ q : InducedClassPartition G S, q.classes.card + n = p.classes.card := by
  obtain ⟨q, h, _⟩ := merge_additional_pairs_preserving G n hxy hmiss p A B hAB hsizeA hsizeB
    hleft hright (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
  exact ⟨q, h⟩

variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- With at most 0.063D blocked vertices on either side, the fixed missing
pair supports the additional floor(0.36D) mergers. -/
theorem merge_additional_at_request_preserving (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {S : Finset (Edge G)} (p : InducedClassPartition G S)
    (j : MissingRequest G r) (BL BR : Finset V)
    (hBL : (BL.card : ℝ) ≤ (63 / 1000 : ℝ) * D)
    (hBR : (BR.card : ℝ) ≤ (63 / 1000 : ℝ) * D)
    (hleft : ∀ a ∉ BL, ∀ (ha : G.Adj j.first a), a ∈ r.part (j.part - 1) →
      ({⟨s(j.first, a), G.mem_edgeSet.mpr ha⟩} : Finset (Edge G)) ∈ p.classes)
    (hright : ∀ b ∉ BR, ∀ (hb : G.Adj j.last b), b ∈ r.part (j.part + 2) →
      ({⟨s(j.last, b), G.mem_edgeSet.mpr hb⟩} : Finset (Edge G)) ∈ p.classes)
    (F : Finset (Edge G) → Prop) (hInitial : ∀ κ ∈ p.classes, F κ)
    (hPair : ∀ a ∈ r.part (j.part - 1), ∀ b ∈ r.part (j.part + 2),
      ∀ (ha : G.Adj j.first a) (hb : G.Adj j.last b),
        F {⟨s(j.first, a), G.mem_edgeSet.mpr ha⟩, ⟨s(j.last, b), G.mem_edgeSet.mpr hb⟩}) :
    ∃ q : InducedClassPartition G S, q.classes.card + (36 * D / 100) = p.classes.card ∧
      ∀ κ ∈ q.classes, F κ := by
  let i := j.part
  let A := (originalPartNeighbors G r j.first (i - 1) \ G.neighborFinset j.last) \ BL
  let B := (originalPartNeighbors G r j.last (i + 2) \ G.neighborFinset j.first) \ BR
  have hindices : ∀ j : Fin 5, j ≠ j + 1 ∧ j - 1 ≠ j + 1 ∧ j ≠ j + 2 ∧
      j - 1 ≠ j + 2 ∧ j - 1 ∉ cycleSides (j + 1) ∧ j + 2 ∉ cycleSides j ∧
      j + 2 ∈ cycleSides (j + 1) ∧ j + 2 ∉ cycleSides (j - 1) := by decide
  obtain ⟨hij, hAy, hBx, hAB, hL, hR, hBside, hABside⟩ := hindices i
  have hAL : (42 / 100 : ℝ) * D < A.card :=
    missingPair_candidates_lower G r hD hmax j.first_mem j.last_mem (by simp [cycleSides, i]) hL
      BL hBL
  have hBR' : (42 / 100 : ℝ) * D < B.card :=
    missingPair_candidates_lower G r hD hmax j.last_mem j.first_mem hBside hR BR hBR
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hfloor : ((36 * D / 100 : ℕ) : ℝ) ≤ (36 / 100 : ℝ) * D := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
    exact_mod_cast Nat.div_mul_le_self (36 * D) 100
  have hAm (a : V) (ha : a ∈ A) :
      a ∈ r.part (i - 1) ∧ a ∉ BL ∧ G.Adj j.first a ∧ ¬G.Adj a j.last := by
    have h := Finset.mem_sdiff.mp ha
    have h' := Finset.mem_sdiff.mp h.1
    have h'' := Finset.mem_inter.mp h'.1
    exact ⟨h''.2, h.2, (G.mem_neighborFinset _ _).mp h''.1,
      fun hAy' => h'.2 ((G.mem_neighborFinset _ _).mpr hAy'.symm)⟩
  have hBm (b : V) (hb : b ∈ B) :
      b ∈ r.part (i + 2) ∧ b ∉ BR ∧ G.Adj j.last b ∧ ¬G.Adj j.first b := by
    have h := Finset.mem_sdiff.mp hb
    have h' := Finset.mem_sdiff.mp h.1
    have h'' := Finset.mem_inter.mp h'.1
    exact ⟨h''.2, h.2, (G.mem_neighborFinset _ _).mp h''.1,
      fun hXb => h'.2 ((G.mem_neighborFinset _ _).mpr hXb)⟩
  have hne : j.first ≠ j.last := fun h => Finset.disjoint_left.mp
    (enlargedPart_disjoint G r hD hmax hij) j.first_mem (h ▸ j.last_mem)
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    exact fun v hv hw => Finset.disjoint_left.mp (r.disjoint hAB) (hAm v hv).1 (hBm v hw).1
  refine merge_additional_pairs_preserving G (36 * D / 100) hne j.nonadjacent p A B hdis
    ?_ ?_ ?_ ?_ F hInitial ?_
  · have h : ((36 * D / 100 : ℕ) : ℝ) ≤ A.card := by linarith only [hAL, hfloor, hD']
    exact_mod_cast h
  · intro a ha
    have hsub : (G.neighborFinset a ∩ B) ⊆ G.neighborFinset a \ prescribedParts r.part (i - 1) := by
      intro b hb
      obtain ⟨hbN, hbB⟩ := Finset.mem_inter.mp hb
      have hbP := (hBm b hbB).1
      refine Finset.mem_sdiff.mpr ⟨hbN, fun h => ?_⟩
      rcases Finset.mem_union.mp h with h | h
      · have hn : i + 2 ≠ (i - 1) - 1 := fun e => hABside (by rw [e]; simp [cycleSides])
        exact Finset.disjoint_left.mp (r.disjoint hn) hbP h
      · have hn : i + 2 ≠ (i - 1) + 1 := fun e => hABside (by rw [e]; simp [cycleSides])
        exact Finset.disjoint_left.mp (r.disjoint hn) hbP h
    have hdeg : ((G.neighborFinset a ∩ B).card : ℝ) ≤ s₀ D :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (outside_prescribed_degree_le G r hmax (i - 1) (hAm a ha).1)
    have h : ((36 * D / 100 : ℕ) : ℝ) + (G.neighborFinset a ∩ B).card ≤ B.card := by
      norm_num [s₀] at hdeg
      linarith only [hBR', hfloor, hdeg, hD']
    exact_mod_cast h
  · intro a ha
    obtain ⟨hp, hbl, ha', hna⟩ := hAm a ha
    have hne' : a ≠ j.last := fun h => Finset.disjoint_left.mp
      (enlargedPart_disjoint G r hD hmax hAy) (Finset.mem_union_left _ hp) (h ▸ j.last_mem)
    exact ⟨ha', hne', hna, hleft a hbl ha' hp⟩
  · intro b hb
    obtain ⟨hp, hbr, hb', hna⟩ := hBm b hb
    have hne' : j.first ≠ b := fun h => Finset.disjoint_left.mp
      (enlargedPart_disjoint G r hD hmax hBx) (h ▸ j.first_mem) (Finset.mem_union_left _ hp)
    exact ⟨hb', hne', hna, hright b hbr hb' hp⟩
  · exact fun a ha b hb hAdjA hAdjB => hPair a (hAm a ha).1 b (hBm b hb).1 hAdjA hAdjB

/-- At a fixed missing pair with few blocked choices, all additional mergers can be made. -/
theorem merge_additional_at_request (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {S : Finset (Edge G)} (p : InducedClassPartition G S)
    (j : MissingRequest G r) (BL BR : Finset V)
    (hBL : (BL.card : ℝ) ≤ (63 / 1000 : ℝ) * D)
    (hBR : (BR.card : ℝ) ≤ (63 / 1000 : ℝ) * D)
    (hleft : ∀ a ∉ BL, ∀ (ha : G.Adj j.first a), a ∈ r.part (j.part - 1) →
      ({⟨s(j.first, a), G.mem_edgeSet.mpr ha⟩} : Finset (Edge G)) ∈ p.classes)
    (hright : ∀ b ∉ BR, ∀ (hb : G.Adj j.last b), b ∈ r.part (j.part + 2) →
      ({⟨s(j.last, b), G.mem_edgeSet.mpr hb⟩} : Finset (Edge G)) ∈ p.classes) :
    ∃ q : InducedClassPartition G S, q.classes.card + (36 * D / 100) = p.classes.card := by
  obtain ⟨q, h, _⟩ := merge_additional_at_request_preserving G r hD hmax p j BL BR hBL hBR
    hleft hright (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
  exact ⟨q, h⟩

end EN.Extension
end
end

/- EN.Extension.OddOneColouring -/
section
/- EN.Extension.GeneralPairing -/
section
/- The number of classes saved by the general construction in Section 7.3. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The number b* of additional pairs. -/
noncomputable def additionalPairCount : ℕ :=
  if missingPrescribed G (enlargedPart G r) = 0 then 0 else 36 * D / 100

/-- The two stages reserve separate parts of the auxiliary budget. In the
additional batch at a fixed pair each auxiliary can be selected at most once. -/
theorem auxiliary_capacity (hD : 10 ^ 12 ≤ D) :
    D / 1250 + D / 6000 + 1 ≤ D / 1000 := by omega

/-- The general constructions save one class for each merger, including the
five requests per missing pair, the reused boundary edges, and b*. -/
theorem generalPairing_savings_with_shape (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) :
    ∃ p : InducedClassPartition G (interiorEdges G r),
      (p.classes.card + 5 * missingPrescribed G (enlargedPart G r) +
        Fintype.card (BoundaryRequest G r) + additionalPairCount G r = (interiorEdges G r).card) ∧
      ∀ κ ∈ p.classes, GeneralClassShape G r κ := by
  classical
  let M : Finset (MissingRequest G r) := Finset.univ
  let J : Finset (BoundaryRequest G r) := Finset.univ
  have hd : 0 < D := by omega
  let q₀ := InducedClassPartition.singletons G (interiorEdges G r)
  have hShape₀ : ∀ κ ∈ q₀.classes, GeneralClassShape G r κ := by
    intro κ hκ
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hκ
    exact singleton_generalClassShape G r e
  have h₀ (e : Edge G) : ({e} : Finset (Edge G)) ∈ q₀.classes ↔ e ∈ interiorEdges G r := by
    simp [q₀, InducedClassPartition.singletons]
  have hInit : q₀.classes.card = (interiorEdges G r).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.mp h)
  have hBoundaryPair (j : BoundaryRequest G r) (a b : V) (ha : a ∈ r.part (j.part - 2))
      (hb : b ∈ r.part (j.part + 2)) (hab : G.Adj a b) :
      GeneralClassShape G r {j.edge, ⟨s(a, b), G.mem_edgeSet.mpr hab⟩} := by
    refine pair_boundary_generalClassShape G r (pair_toFinset_subset ?_ ?_)
    · exact Finset.mem_biUnion.mpr ⟨j.part - 2, Finset.mem_univ _, ha⟩
    · exact Finset.mem_biUnion.mpr ⟨j.part + 2, Finset.mem_univ _, hb⟩
  obtain ⟨p₀, left, right, _, hcapB, hcountB, hstart, hShapeB⟩ :=
    process_boundary_requests_preserving G r hD hmax q₀ h₀
      (GeneralClassShape G r) hShape₀ hBoundaryPair J
  have hreuse (v : V) : ((reusedNeighbors J left right v).card : ℝ) ≤ (D : ℝ) / 1000 := by
    have h : ((D / 1250 : ℕ) : ℝ) ≤ (D : ℝ) / 1250 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1250)).mpr
      exact_mod_cast Nat.div_mul_le_self D 1250
    exact (Nat.cast_le.mpr ((reusedNeighbors_card_le J left right v).trans (hcapB v))).trans
      (h.trans (by linarith only [Nat.cast_nonneg D (α := ℝ)]))
  have hReady {x a : V} (ha : G.Adj x a) (hxR : x ∈ enlargedRegionVertices G r)
      (haR : a ∈ enlargedRegionVertices G r) (hn : a ∉ reusedNeighbors J left right x) :
      ({⟨s(x, a), G.mem_edgeSet.mpr ha⟩} : Finset (Edge G)) ∈ p₀.classes := by
    apply (hstart _).mpr
    refine ⟨(h₀ _).mpr (edge_mem_interior_of_endpoint G r (Sym2.mem_mk_left _ _) hxR),
      fun k hk => ⟨?_, ?_⟩⟩
    · intro he
      exact boundary_edge_ne_inside G r k hxR haR (congrArg Subtype.val he).symm
    · exact fun he => hn (mem_reusedNeighbors_of_eq J left right hk he)
  obtain ⟨p, L, R, hloc, hcap, hcount, hSin, hShape⟩ :=
    process_missing_requests_with_shape G r hD hmax p₀ hShapeB
      (reusedNeighbors J left right) hreuse hReady M
  have hM : M.card = 5 * missingPrescribed G (enlargedPart G r) := by
    change (Finset.univ : Finset (MissingRequest G r)).card = _
    rw [Finset.card_univ, missingRequest_card G r]
  have hJ : J.card = Fintype.card (BoundaryRequest G r) := Finset.card_univ
  by_cases hmissing : missingPrescribed G (enlargedPart G r) = 0
  · refine ⟨p, ?_, hShape⟩
    rw [additionalPairCount, ite_eq_left hmissing, ← hM, ← hJ]
    omega
  have hnon : 0 < M.card := by omega
  obtain ⟨j, _⟩ := Finset.card_pos.mp hnon
  let BL := firstBlocked G r M L R j.part j.first ∪ reusedNeighbors J left right j.first
  let BR := lastBlocked G r M L R j.part j.last ∪ reusedNeighbors J left right j.last
  have hBL : (BL.card : ℝ) ≤ (63 / 1000 : ℝ) * D := by
    have h := firstBlocked_card_lt G r M L R hD hmax hcap j.first_mem
    have h' : (BL.card : ℝ) ≤ (firstBlocked G r M L R j.part j.first).card +
        (reusedNeighbors J left right j.first).card := by
      exact_mod_cast Finset.card_union_le (firstBlocked G r M L R j.part j.first)
        (reusedNeighbors J left right j.first)
    linarith only [h, h', hreuse j.first]
  have hBR : (BR.card : ℝ) ≤ (63 / 1000 : ℝ) * D := by
    have h := lastBlocked_card_lt G r M L R hD hmax hcap j.last_mem
    have h' : (BR.card : ℝ) ≤ (lastBlocked G r M L R j.part j.last).card +
        (reusedNeighbors J left right j.last).card := by
      exact_mod_cast Finset.card_union_le (lastBlocked G r M L R j.part j.last)
        (reusedNeighbors J left right j.last)
    linarith only [h, h', hreuse j.last]
  have hAvailable {x a : V} (ha : G.Adj x a) (hxR : x ∈ enlargedRegionVertices G r)
      (haR : a ∈ enlargedRegionVertices G r)
      (hOld : ∀ k ∈ M, s(x, a) ≠ s(k.first, L k) ∧ s(x, a) ≠ s(k.last, R k))
      (hNoReuse : a ∉ reusedNeighbors J left right x) :
      ({⟨s(x, a), G.mem_edgeSet.mpr ha⟩} : Finset (Edge G)) ∈ p.classes := by
    exact (hSin _).mpr ⟨hReady ha hxR haR hNoReuse, hOld⟩
  have hleft (a : V) (hFree : a ∉ BL) (ha : G.Adj j.first a) (haP : a ∈ r.part (j.part - 1)) :
      ({⟨s(j.first, a), G.mem_edgeSet.mpr ha⟩} : Finset (Edge G)) ∈ p.classes := by
    apply hAvailable ha (enlarged_mem_core G r j.first_mem) (original_mem_core G r haP) _
      (fun h => hFree (Finset.mem_union_right _ h))
    intro k hk
    exact firstBlocked_avoids_previous G r M L R hd hmax j.first_mem haP
      (fun h => hFree (Finset.mem_union_left _ h)) k hk (hloc k hk).2
  have hright (b : V) (hFree : b ∉ BR) (hb : G.Adj j.last b) (hbP : b ∈ r.part (j.part + 2)) :
      ({⟨s(j.last, b), G.mem_edgeSet.mpr hb⟩} : Finset (Edge G)) ∈ p.classes := by
    apply hAvailable hb (enlarged_mem_core G r j.last_mem) (original_mem_core G r hbP) _
      (fun h => hFree (Finset.mem_union_right _ h))
    intro k hk
    exact lastBlocked_avoids_previous G r M L R hd hmax j.last_mem hbP
      (fun h => hFree (Finset.mem_union_left _ h)) k hk (hloc k hk).1
  have hAdditionalPair (a : V) (ha : a ∈ r.part (j.part - 1))
      (b : V) (hb : b ∈ r.part (j.part + 2)) (haAdj : G.Adj j.first a) (hbAdj : G.Adj j.last b) :
      GeneralClassShape G r {⟨s(j.first, a), G.mem_edgeSet.mpr haAdj⟩,
        ⟨s(j.last, b), G.mem_edgeSet.mpr hbAdj⟩} := by
    exact pair_inside_generalClassShape G r
      (pair_toFinset_subset (enlarged_mem_core G r j.first_mem) (original_mem_core G r ha))
      (pair_toFinset_subset (enlarged_mem_core G r j.last_mem) (original_mem_core G r hb))
  obtain ⟨p', hp', hShape'⟩ := merge_additional_at_request_preserving G r hd hmax p j BL BR
    hBL hBR hleft hright (GeneralClassShape G r) hShape hAdditionalPair
  refine ⟨p', ?_, hShape'⟩
  rw [additionalPairCount, ite_eq_right hmissing, ← hM, ← hJ]
  omega

/-- The total savings from the three pairing phases. -/
theorem generalPairing_savings (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) :
    ∃ p : InducedClassPartition G (interiorEdges G r),
      p.classes.card + 5 * missingPrescribed G (enlargedPart G r) +
        Fintype.card (BoundaryRequest G r) + additionalPairCount G r = (interiorEdges G r).card
          := by
  obtain ⟨p, h, _⟩ := generalPairing_savings_with_shape G r hD hmax
  exact ⟨p, h⟩

end EN.Extension
end

/- EN.Extension.CoreEdgeCount -/
section
/- Counting the prescribed and extra edges in the enlarged core. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The labelled present prescribed pairs between two consecutive parts. -/
noncomputable def presentPairsAt (i : Fin 5) : Finset (V × V) :=
  ((enlargedPart G r i) ×ˢ enlargedPart G r (i + 1)).filter fun p => G.Adj p.1 p.2

/-- The host edge represented by a present pair assigned to this part. -/
def presentPairEdge (i : Fin 5) (p : presentPairsAt G r i) : Edge G :=
  ⟨s(p.val.1, p.val.2), G.mem_edgeSet.mpr (by
    have hp := p.property
    unfold presentPairsAt at hp
    exact (Finset.mem_filter.mp hp).2)⟩

/-- The present prescribed pairs, as edges of the original graph. -/
noncomputable def presentPrescribedEdges : Finset (Edge G) :=
  Finset.univ.biUnion fun i => (presentPairsAt G r i).attach.image (presentPairEdge G r i)

/-- A prescribed edge in the enlarged core belongs to the present pair family. -/
theorem prescribed_edge_mem_present {x y : V} (hxy : G.Adj x y) (hP : PrescribedPair G r x y) :
    (⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ : Edge G) ∈ presentPrescribedEdges G r := by
  obtain ⟨i, hx, hy⟩ := hP
  rcases Finset.mem_union.mp hy with hL | hR
  · have hx' : x ∈ enlargedPart G r (i - 1 + 1) := by simpa using hx
    have h : (y, x) ∈ presentPairsAt G r (i - 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hL, hx'⟩, hxy.symm⟩
    exact Finset.mem_biUnion.mpr ⟨i - 1, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨⟨(y, x), h⟩, Finset.mem_attach _ _, Subtype.ext Sym2.eq_swap⟩⟩
  · have h : (x, y) ∈ presentPairsAt G r i :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hR⟩, hxy⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨⟨(x, y), h⟩, Finset.mem_attach _ _, rfl⟩⟩

/-- The present prescribed pairs and the missing pairs together use at most E*. -/
theorem presentPrescribedEdges_add_missing_le :
    ((presentPrescribedEdges G r).card : ℝ) + missingPrescribed G (enlargedPart G r) ≤
      ∑ i : Fin 5, enlargedSize G r i * enlargedSize G r (i + 1) := by
  have h : (presentPrescribedEdges G r).card ≤ ∑ i, (presentPairsAt G r i).card := by
    unfold presentPrescribedEdges
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => ?_)
    exact Finset.card_image_le.trans_eq Finset.card_attach
  have h' : ((presentPrescribedEdges G r).card : ℝ) ≤
      ∑ i, ((presentPairsAt G r i).card : ℝ) := by exact_mod_cast h
  apply (add_le_add h' (le_refl ((missingPrescribed G (enlargedPart G r) : ℕ) : ℝ))).trans
  unfold missingPrescribed
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hsum :
      (presentPairsAt G r i).card + (missingBetween G (enlargedPart G r i) (enlargedPart G r (i +
        1))).card =
        (enlargedPart G r i).card * (enlargedPart G r (i + 1)).card := by
    rw [presentPairsAt, missingBetween, Finset.card_filter_add_card_filter_not, Finset.card_product]
  unfold enlargedSize
  exact_mod_cast hsum.le

/-- The enlarged interior consists of prescribed edges and extra edges. -/
theorem interiorEdges_subset_present_union_extra :
    interiorEdges G r ⊆ presentPrescribedEdges G r ∪ extraEdges G r := by
  classical
  intro e he
  unfold interiorEdges at he
  obtain ⟨x, hx, hxR⟩ := (Finset.mem_filter.mp he).2
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hxR
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
  have hAdj : G.Adj x y := G.mem_edgeSet.mp (hy ▸ e.property)
  have heq : (⟨s(x, y), G.mem_edgeSet.mpr hAdj⟩ : Edge G) = e := Subtype.ext hy.symm
  by_cases hSide : y ∈ prescribedParts (enlargedPart G r) i
  · exact Finset.mem_union_left _ (heq ▸ prescribed_edge_mem_present G r hAdj ⟨i, hi, hSide⟩)
  · have h : y ∈ G.neighborFinset x \ prescribedParts (enlargedPart G r) i :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hAdj, hSide⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨x, hi, Finset.mem_map.mpr ⟨⟨y, h⟩, Finset.mem_attach _ _, heq⟩⟩⟩)

/-- The set of ordered boundary edges, with the exterior vertex first. -/
noncomputable def allBoundaryPairs : Finset (V × V) := by
  classical
  exact ((Finset.univ \ enlargedRegionVertices G r) ×ˢ enlargedRegionVertices G r).filter
    fun p => G.Adj p.1 p.2

/-- The host edge represented by a pair at the boundary of the enlarged region. -/
def toBoundaryEdge (p : allBoundaryPairs G r) : Edge G :=
  ⟨s(p.val.1, p.val.2), G.mem_edgeSet.mpr (by
    have hp := p.property
    unfold allBoundaryPairs at hp
    exact (Finset.mem_filter.mp hp).2)⟩

/-- Embed an internal extra edge into the host graph. -/
def internalEdgeMap : Edge (internalExtraGraph G r) → Edge G := fun e =>
  ⟨e.val.map Subtype.val, by
    have hrep : ∃ v w : CoreVertex G r, e.val = s(v, w) :=
      Sym2.inductionOn e.val (fun v w => ⟨v, w, rfl⟩)
    obtain ⟨v, w, h⟩ := hrep
    have he := (internalExtraGraph G r).mem_edgeSet.mp (h ▸ e.property)
    rw [h]
    exact G.mem_edgeSet.mpr he.1⟩

/-- Counting the edges that meet the core by prescribed pairs, internal extra
edges, and boundary edges. -/
theorem interiorEdges_add_missing_le :
    ((interiorEdges G r).card : ℝ) + missingPrescribed G (enlargedPart G r) ≤
      (∑ i : Fin 5, enlargedSize G r i * enlargedSize G r (i + 1)) +
        internalExtraCount G r + (allBoundaryPairs G r).card := by
  classical
  let P := presentPrescribedEdges G r
  let I := (Finset.univ : Finset (Edge (internalExtraGraph G r))).image (internalEdgeMap G r)
  let B := (allBoundaryPairs G r).attach.image (toBoundaryEdge G r)
  have cover : interiorEdges G r ⊆ P ∪ I ∪ B := by
    intro e he
    have hmeet : MeetsVertexSet G (enlargedRegionVertices G r : Set V) e := by
      unfold interiorEdges at he
      exact (Finset.mem_filter.mp he).2
    obtain ⟨v, hv, hV⟩ := hmeet
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
    have hAdj : G.Adj v w := G.mem_edgeSet.mp (hw ▸ e.property)
    by_cases hW : w ∈ enlargedRegionVertices G r
    · apply Finset.mem_union_left
      by_cases hP : PrescribedPair G r v w
      · have h := prescribed_edge_mem_present G r hAdj hP
        exact Finset.mem_union_left _ ((Subtype.ext hw.symm : ⟨s(v, w), _⟩ = e) ▸ h)
      · let v' : CoreVertex G r := ⟨v, hV⟩
        let w' : CoreVertex G r := ⟨w, hW⟩
        have hAdj' : (internalExtraGraph G r).Adj v' w' := ⟨hAdj, hP⟩
        let g : Edge (internalExtraGraph G r) := ⟨s(v', w'), (internalExtraGraph G
          r).mem_edgeSet.mpr hAdj'⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, Subtype.ext
          hw.symm⟩)
    · have hb : (w, v) ∈ allBoundaryPairs G r := by
        unfold allBoundaryPairs
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hW⟩, hV⟩, hAdj.symm⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨(w, v), hb⟩, Finset.mem_attach _ _, Subtype.ext (Sym2.eq_swap.trans hw.symm)⟩)
  have htotal := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hI : I.card ≤ internalExtraCount G r := by
    simpa only [I, internalExtraCount, Finset.card_univ] using (Finset.card_image_le
      (s := (Finset.univ : Finset (Edge (internalExtraGraph G r)))) (f := internalEdgeMap G r))
  have hB : B.card ≤ (allBoundaryPairs G r).card :=
    Finset.card_image_le.trans_eq Finset.card_attach
  have hcount := htotal.trans (Nat.add_le_add (Nat.add_le_add_left hI P.card) hB)
  have hcount' : ((interiorEdges G r).card : ℝ) ≤ P.card +
      internalExtraCount G r + (allBoundaryPairs G r).card := by exact_mod_cast hcount
  have h := presentPrescribedEdges_add_missing_le G r
  change (P.card : ℝ) + _ ≤ _ at h
  linarith only [hcount', h]

end EN.Extension
end

/- EN.Extension.BoundaryCount -/
section
/- Counting unpaired boundary edges and the classes of the general construction. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

private theorem newBoundary_count_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    (∑ i : Fin 5, ∑ v ∈ newPart G r i,
      ((G.neighborFinset v \ enlargedRegionVertices G r).card : ℝ)) ≤
        (newVertices G r).card * positiveDeficit G r +
          2 * (missingPrescribed G (enlargedPart G r) : ℝ) := by
  let d := partDeficit (enlargedSize G r) D
  let μ (i : Fin 5) (v : V) := (prescribedParts (enlargedPart G r) i \ G.neighborFinset v).card
  let s (i : Fin 5) := (newPart G r i).card
  have hC (i : Fin 5) : (s i : ℝ) ≤ (newVertices G r).card := by
    exact_mod_cast Finset.card_le_card (show newPart G r i ⊆ newVertices G r from fun v hv =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)
  have hV (i : Fin 5) (v : V) :
      ((G.neighborFinset v \ enlargedRegionVertices G r).card : ℝ) ≤ max 0 (d i) + μ i v := by
    have hsub : prescribedParts (enlargedPart G r) i ⊆ enlargedRegionVertices G r := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact enlarged_mem_core G r hx
      · exact enlarged_mem_core G r hx
    have hc : ((G.neighborFinset v \ enlargedRegionVertices G r).card : ℝ) ≤
        (G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset_sdiff_right _ hsub))
    exact hc.trans ((extraDegree_vertex_le G r hD hmax i v).trans
      (add_le_add (le_max_right _ _) le_rfl))
  have hμ : (∑ i : Fin 5, ∑ v ∈ newPart G r i, (μ i v : ℝ)) ≤
      2 * (missingPrescribed G (enlargedPart G r) : ℝ) := by
    have h := missingPrescribed_double G (enlargedPart G r) (enlargedPart_disjoint G r hD hmax)
    have h' : 2 * (missingPrescribed G (enlargedPart G r) : ℝ) =
        ∑ i : Fin 5, ∑ v ∈ enlargedPart G r i, (μ i v : ℝ) := by exact_mod_cast h
    rw [h']
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun _ _ _ => Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i : Fin 5, ∑ v ∈ newPart G r i, (max 0 (d i) + (μ i v : ℝ)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => hV i v
    _ = (∑ i : Fin 5, (s i : ℝ) * max 0 (d i)) +
        ∑ i : Fin 5, ∑ v ∈ newPart G r i, (μ i v : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, s]
    _ ≤ _ := by
      apply add_le_add _ hμ
      unfold positiveDeficit
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hC i) (le_max_left _ _)

/-- Every boundary edge either gives a reuse request, is counted by σ,
or has an endpoint in C and is paid for by the excess-degree budget. -/
theorem allBoundaryPairs_card_le (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    ((allBoundaryPairs G r).card : ℝ) ≤ Fintype.card (BoundaryRequest G r) +
      (∑ x ∈ Finset.univ \ enlargedRegionVertices G r, ((unpairedOriginalNeighbors G r x).card :
        ℝ)) +
      (newVertices G r).card * positiveDeficit G r + 2 * (missingPrescribed G (enlargedPart G r) :
        ℝ) := by
  classical
  let E := Finset.univ \ enlargedRegionVertices G r
  let J := (Finset.univ : Finset (BoundaryRequest G r)).image (fun j => (j.outside, j.inside))
  let F := E.biUnion fun x => (unpairedOriginalNeighbors G r x).image (fun z => (x, z))
  let C := Finset.univ.biUnion fun i => (newPart G r i).biUnion fun z =>
    (G.neighborFinset z \ enlargedRegionVertices G r).image fun x => (x, z)
  have hcover : allBoundaryPairs G r ⊆ J ∪ F ∪ C := by
    rintro ⟨x, z⟩ h
    unfold allBoundaryPairs at h
    have hx := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    have hz := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
    have ha := (Finset.mem_filter.mp h).2
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_union.mp hi with hi | hi
    · by_cases hH : HeavyPart G r x (i - 2) ∨ HeavyPart G r x (i + 2)
      · apply Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha, hi⟩, hH⟩⟩
      · apply Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        have hreq : (x, z) ∈ boundaryRequestsAt G r i := by
          unfold boundaryRequestsAt
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hi⟩,
            ha, fun h => hH (Or.inl h), fun h => hH (Or.inr h)⟩
        exact Finset.mem_image.mpr ⟨⟨i, ⟨(x, z), hreq⟩⟩, Finset.mem_univ _, rfl⟩
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨z, hi,
        Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ha.symm, (Finset.mem_sdiff.mp hx).2⟩, rfl⟩⟩⟩
  have hJ : J.card ≤ Fintype.card (BoundaryRequest G r) := by
    simpa only [J, Finset.card_univ] using (Finset.card_image_le
      (s := (Finset.univ : Finset (BoundaryRequest G r))) (f := fun j => (j.outside, j.inside)))
  have hF : F.card ≤ ∑ x ∈ E, (unpairedOriginalNeighbors G r x).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hC : C.card ≤ ∑ i : Fin 5, ∑ z ∈ newPart G r i,
      (G.neighborFinset z \ enlargedRegionVertices G r).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  have hCard := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hCard' : ((allBoundaryPairs G r).card : ℝ) ≤ Fintype.card (BoundaryRequest G r) +
      (∑ x ∈ E, ((unpairedOriginalNeighbors G r x).card : ℝ)) +
      ∑ i : Fin 5, ∑ z ∈ newPart G r i, ((G.neighborFinset z \ enlargedRegionVertices G r).card : ℝ)
        := by
    exact_mod_cast hCard.trans (Nat.add_le_add (Nat.add_le_add hJ hF) hC)
  have h := newBoundary_count_le G r hD hmax
  change _ ≤ (Fintype.card (BoundaryRequest G r) : ℝ) +
    (∑ x ∈ E, ((unpairedOriginalNeighbors G r x).card : ℝ)) + _ + _
  linarith only [hCard', h]

/-- The partition constructed in Section 7.3 satisfies the class-count bound (26). -/
theorem generalPairing_class_count_with_shape (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) :
    ∃ p : InducedClassPartition G (interiorEdges G r),
      (p.classes.card + 5 * missingPrescribed G (enlargedPart G r) +
        Fintype.card (BoundaryRequest G r) + additionalPairCount G r = (interiorEdges G r).card) ∧
      (∀ κ ∈ p.classes, GeneralClassShape G r κ) ∧
      ((p.classes.card : ℝ) ≤ (∑ i : Fin 5, enlargedSize G r i * enlargedSize G r (i + 1)) -
        4 * (missingPrescribed G (enlargedPart G r) : ℝ) - additionalPairCount G r +
        internalExtraCount G r +
        (∑ x ∈ Finset.univ \ enlargedRegionVertices G r, ((unpairedOriginalNeighbors G r x).card :
          ℝ)) +
        (newVertices G r).card * positiveDeficit G r) := by
  obtain ⟨p, hp, hShape⟩ := generalPairing_savings_with_shape G r hD hmax
  refine ⟨p, hp, hShape, ?_⟩
  have hp' : (p.classes.card : ℝ) + 5 * (missingPrescribed G (enlargedPart G r) : ℝ) +
      Fintype.card (BoundaryRequest G r) + additionalPairCount G r = (interiorEdges G r).card := by
    exact_mod_cast hp
  have h := interiorEdges_add_missing_le G r
  have hb := allBoundaryPairs_card_le G r (by omega) hmax
  linarith only [hp', h, hb]

/-- The partition of Section 7.3 satisfies the class-count bound (26). -/
theorem generalPairing_class_count (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) :
    ∃ p : InducedClassPartition G (interiorEdges G r),
      (p.classes.card : ℝ) ≤ (∑ i : Fin 5, enlargedSize G r i * enlargedSize G r (i + 1)) -
        4 * (missingPrescribed G (enlargedPart G r) : ℝ) - additionalPairCount G r +
        internalExtraCount G r +
        (∑ x ∈ Finset.univ \ enlargedRegionVertices G r, ((unpairedOriginalNeighbors G r x).card :
          ℝ)) +
        (newVertices G r).card * positiveDeficit G r := by
  obtain ⟨p, _, _, h⟩ := generalPairing_class_count_with_shape G r hD hmax
  exact ⟨p, h⟩

end EN.Extension
end

/- EN.Extension.PrecolourBudget -/
section
/- Bounds for forbidden palettes in the first stage of Section 7.3. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

variable {C : Type*} [DecidableEq C]

private theorem exteriorAdj_in_prescribed_compl {i : Fin 5} {v : V} :
    G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r) ⊆
      G.neighborFinset v \ prescribedParts (enlargedPart G r) i := by
  intro x hx
  obtain ⟨hn, he⟩ := Finset.mem_inter.mp hx
  refine Finset.mem_sdiff.mpr ⟨hn, fun h => (Finset.mem_sdiff.mp he).2 ?_⟩
  rcases Finset.mem_union.mp h with h | h <;> exact enlarged_mem_core G r h

private theorem exteriorAdj_card_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {v : V} (hv : v ∈ enlargedRegionVertices G r) :
    ((G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r)).card : ℝ) ≤
      (101 / 10000 : ℝ) * D := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
  exact ((Nat.cast_le.mpr (Finset.card_le_card (exteriorAdj_in_prescribed_compl G r (i :=
    i)))).trans_lt
    (enlargedPart_outside_prescribed_lt G r hD hmax hi)).le

private theorem original_exteriorAdj_card_le (hmax : G.maxDegree ≤ D)
    {i : Fin 5} {v : V} (hv : v ∈ r.part i) :
    ((G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r)).card : ℝ) ≤ s₀ D := by
  have hsub : G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r) ⊆
      G.neighborFinset v \ prescribedParts r.part i := by
    refine (exteriorAdj_in_prescribed_compl G r (i := i)).trans ?_
    exact Finset.sdiff_subset_sdiff_right _ (Finset.union_subset_union
      Finset.subset_union_left Finset.subset_union_left)
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (outside_prescribed_degree_le G r hmax i hv)

/-- An internal class of at most two edges forbids at most 4·0.0101D² colours. -/
theorem internal_precolour_forbidden_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (colour : Edge G → C) (κ : Finset (Edge G)) (hκ : κ.card ≤ 2)
    (hInside : ∀ e ∈ κ, e.val.toFinset ⊆ enlargedRegionVertices G r) :
    ((forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) colour κ).card : ℝ) ≤
      4 * (101 / 10000 : ℝ) * (D : ℝ) ^ 2 := by
  let I := enlargedRegionVertices G r
  let E := Finset.univ \ I
  have hIE : Disjoint I E := Finset.disjoint_sdiff
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h := forbiddenPalette_card_le_of_inside G I E hIE colour κ hInside D hmax
  calc
    _ ≤ ∑ e ∈ κ, ∑ v ∈ e.val.toFinset, ((G.neighborFinset v ∩ E).card : ℝ) * D := by
      exact_mod_cast h
    _ ≤ ∑ _e ∈ κ, 2 * (101 / 10000 : ℝ) * (D : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun e he => ?_
      calc
        _ ≤ ∑ _v ∈ e.val.toFinset, (101 / 10000 : ℝ) * D * D :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right
            (exteriorAdj_card_le G r hD hmax (hInside e he hv)) hd
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul,
            Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)]
          push_cast
          ring
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hh : (κ.card : ℝ) ≤ 2 := by exact_mod_cast hκ
      have h₂ : (0 : ℝ) ≤ (2 * (101 / 10000 : ℝ) * (D : ℝ) ^ 2) := by positivity
      linarith only [mul_le_mul_of_nonneg_right hh h₂]

/-- The exterior neighbourhood including x itself has size at most D
when x is the exterior endpoint of a boundary edge. -/
theorem boundary_selfNeighbors_card_le (hmax : G.maxDegree ≤ D)
    {x z : V} (hxz : G.Adj x z) (hz : z ∈ enlargedRegionVertices G r) :
    (insert x (G.neighborFinset x) ∩ (Finset.univ \ enlargedRegionVertices G r)).card ≤ D := by
  let E := Finset.univ \ enlargedRegionVertices G r
  let A := insert x (G.neighborFinset x)
  have hzA : z ∈ A := Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hxz)
  have hzE : z ∉ E := fun h => (Finset.mem_sdiff.mp h).2 hz
  have hsub : A ∩ E ⊆ A.erase z := fun v hv =>
    Finset.mem_erase.mpr ⟨fun h => hzE (h ▸ (Finset.mem_inter.mp hv).2), (Finset.mem_inter.mp hv).1⟩
  have hx : x ∉ G.neighborFinset x := fun h => G.irrefl ((G.mem_neighborFinset _ _).mp h)
  have h := Finset.card_erase_add_one hzA
  have h' : A.card = G.degree x + 1 := Finset.card_insert_of_notMem hx
  have hc := Finset.card_le_card hsub
  have hmax' := (G.degree_le_maxDegree x).trans hmax
  change (A ∩ E).card ≤ D
  omega

/-- A boundary class has one exterior endpoint, one enlarged-core endpoint,
and at most two further endpoints in the original parts. -/
theorem boundary_precolour_forbidden_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (colour : Edge G → C) (κ : Finset (Edge G)) {x z : V}
    (hxz : G.Adj x z) (hz : z ∈ enlargedRegionVertices G r)
    (P : Finset V) (hP : P ⊆ regionVertices G r) (hPcard : P.card ≤ 2)
    (hEnds : ∀ e ∈ κ, e.val.toFinset ⊆ insert x (insert z P)) :
    ((forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) colour κ).card : ℝ) ≤
      ((D : ℝ) + (101 / 10000 : ℝ) * D + 2 * s₀ D) * D := by
  let E := Finset.univ \ enlargedRegionVertices G r
  let N (v : V) := insert v (G.neighborFinset v) ∩ E
  have hz' (v : V) (hv : v ∈ enlargedRegionVertices G r) : N v = G.neighborFinset v ∩ E := by
    ext w
    simp only [N, Finset.mem_inter, Finset.mem_insert]
    refine ⟨fun ⟨h, he⟩ => ⟨h.resolve_left (fun hh => (Finset.mem_sdiff.mp he).2 (hh.symm ▸ hv)),
      he⟩,
      fun ⟨hn, he⟩ => ⟨Or.inr hn, he⟩⟩
  have hU : exteriorConflictVertices G E κ ⊆ (N x ∪ N z) ∪ P.biUnion N := by
    intro w hw
    obtain ⟨e, he, h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨v, hv, hvN⟩ := Finset.mem_biUnion.mp h
    rcases Finset.mem_insert.mp (hEnds e he hv) with rfl | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvN)
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvN)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, h, hvN⟩)
  have hxBound : ((N x).card : ℝ) ≤ D := by
    exact_mod_cast boundary_selfNeighbors_card_le G r hmax hxz hz
  have hzBound : ((N z).card : ℝ) ≤ (101 / 10000 : ℝ) * D := by
    rw [hz' z hz]
    exact exteriorAdj_card_le G r hD hmax hz
  have hPBound : ((P.biUnion N).card : ℝ) ≤ 2 * s₀ D := by
    calc
      _ ≤ ∑ v ∈ P, ((N v).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ P, s₀ D := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hP' := hP hv
        rw [hz' v (regionVertices_subset_enlarged G r hP')]
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hP'
        exact original_exteriorAdj_card_le G r hmax hi
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hPcard) (by unfold s₀; positivity)
  have hcard : ((exteriorConflictVertices G E κ).card : ℝ) ≤
      (N x).card + (N z).card + (P.biUnion N).card := by
    exact_mod_cast (Finset.card_le_card hU).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hCU : ((exteriorConflictVertices G E κ).card : ℝ) ≤
      (D : ℝ) + (101 / 10000 : ℝ) * D + 2 * s₀ D := by
    linarith only [hcard, hxBound, hzBound, hPBound]
  have h := forbiddenPalette_card_le_conflictVertices G E colour κ D hmax
  exact (show ((forbiddenPalette G E colour κ).card : ℝ) ≤
    (exteriorConflictVertices G E κ).card * D by exact_mod_cast h).trans
    (mul_le_mul_of_nonneg_right hCU (Nat.cast_nonneg _))

/-- The numeric bounds in the first stage suffice to give distinct available
colours to all the exceptional classes. -/
theorem assign_exceptional_classes {K : Type*}
    (hD : 10 ^ 12 ≤ D) (T : Finset K) (forbidden : K → Finset (Fin (paletteSize D)))
    (hT : (T.card : ℝ) ≤ (3 / 10 : ℝ) * u₀ D * D)
    (hF : ∀ k ∈ T, ((forbidden k).card : ℝ) ≤ (102 / 100 : ℝ) * (D : ℝ) ^ 2) :
    ∃ assign : T → Fin (paletteSize D), Function.Injective assign ∧
      ∀ k, assign k ∉ forbidden k.val := by
  classical
  let allowed (k : K) := Finset.univ \ forbidden k
  have hCards (k : K) (hk : k ∈ T \ (∅ : Finset K)) : T.card ≤ (allowed k).card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (forbidden k))
    have he : (allowed k).card + (forbidden k).card = paletteSize D := by simpa [allowed] using h
    have hE : ((allowed k).card : ℝ) + (forbidden k).card = paletteSize D := by exact_mod_cast he
    have hD' : (10 : ℝ) ^ 12 ≤ D := by exact_mod_cast hD
    have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hD' hd
    have hcols := paletteSize_lower D
    have hbound := hF k (Finset.mem_sdiff.mp hk).1
    have h' : (T.card : ℝ) ≤ (allowed k).card := by
      norm_num [u₀] at hT
      nlinarith only [hE, hT, hcols, hbound, hmul, hd]
    exact_mod_cast h'
  let a (k : ↥(∅ : Finset K)) : Fin (paletteSize D) := (Finset.notMem_empty _ k.property).elim
  obtain ⟨b, hInj, hb, _⟩ := extendListAssignment (Finset.empty_subset T) allowed a
    (fun k _ _ => (Finset.notMem_empty _ k.property).elim)
    (fun k => (Finset.notMem_empty _ k.property).elim) hCards
  exact ⟨b, hInj, fun k => (Finset.mem_sdiff.mp (hb k)).2⟩

/-- A list assignment to the classes yields a strong colouring of all edges,
extending the prescribed exterior colouring. -/
theorem colour_from_class_assignment
    (p : InducedClassPartition G (interiorEdges G r)) (exterior : Edge G → C)
    (hExterior : ∀ e f, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e →
      ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) f →
      Conflict G e f → exterior e ≠ exterior f)
    (assign : p.classes → C) (hInj : Function.Injective assign)
    (hAvoid : ∀ κ, assign κ ∉ forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r)
      exterior κ.val) :
    ∃ colour : Edge G → C, IsStrongEdgeColouring G colour ∧
      ∀ e, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e → colour e = exterior e := by
  classical
  let R : Set V := enlargedRegionVertices G r
  let E := Finset.univ \ enlargedRegionVertices G r
  let IntEdge := {e : Edge G // MeetsVertexSet G R e}
  have hCover (e : IntEdge) : ∃ κ ∈ p.classes, e.val ∈ κ := by
    apply p.cover e.val
    unfold interiorEdges
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩
  let classOf (e : IntEdge) : p.classes := ⟨(hCover e).choose, (hCover e).choose_spec.1⟩
  have hClassMem (e : IntEdge) : e.val ∈ (classOf e).val := (hCover e).choose_spec.2
  have hMatch (e f : IntEdge) (h : classOf e = classOf f) : ¬Conflict G e.val f.val := by
    refine p.matching _ (classOf e).property e.val (hClassMem e) f.val ?_
    exact h.symm ▸ hClassMem f
  let ext (e : {e : Edge G // ¬MeetsVertexSet G R e}) := exterior e.val
  have hForb (e : IntEdge) (f : {e : Edge G // ¬MeetsVertexSet G R e})
      (h : Conflict G e.val f.val) : assign (classOf e) ≠ ext f := by
    intro he
    apply hAvoid (classOf e)
    rw [he]
    have hExt : f.val.val.toFinset ⊆ E := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx' =>
        f.property ⟨x, Sym2.mem_toFinset.mp hx, hx'⟩⟩
    unfold forbiddenPalette
    exact Finset.mem_image.mpr ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hExt, e.val, hClassMem e, h⟩, rfl⟩
  obtain ⟨result, hresult, hkeep⟩ := colouring_of_classes G R classOf ext assign hInj hMatch
    (fun e f h => hExterior e.val f.val e.property f.property h) hForb
  exact ⟨result, hresult, fun e he => hkeep ⟨e, he⟩⟩

end EN.Extension
end

/- EN.Extension.ClassShapeBudget -/
section
/- A uniform forbidden-colour bound for the classes in the general construction. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The general classes all satisfy the forbidden-colour bound needed for
the first list assignment. -/
theorem generalClassShape_forbidden_le {C : Type*} [DecidableEq C]
    (hD : 0 < D) (hmax : G.maxDegree ≤ D) (exterior : Edge G → C)
    (κ : Finset (Edge G)) (hκ : κ ⊆ interiorEdges G r) (hShape : GeneralClassShape G r κ) :
    ((forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) exterior κ).card : ℝ) ≤
      (102 / 100 : ℝ) * (D : ℝ) ^ 2 := by
  classical
  let R := enlargedRegionVertices G r
  by_cases hInside : ∀ e ∈ κ, e.val.toFinset ⊆ R
  · have h := internal_precolour_forbidden_le G r hD hmax exterior κ hShape.1 hInside
    have hn := sq_nonneg (D : ℝ)
    linarith only [h, hn]
  push Not at hInside
  obtain ⟨e, he, hn⟩ := hInside
  have hMeet := hκ he
  unfold interiorEdges at hMeet
  obtain ⟨z, hz, hzR⟩ := (Finset.mem_filter.mp hMeet).2
  have hOutside : ∃ x ∈ e.val.toFinset, x ∉ R := by
    by_contra hh
    apply hn
    intro v hv
    by_contra hv'
    exact hh ⟨v, hv, hv'⟩
  obtain ⟨x, hx, hxR⟩ := hOutside
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hx)
  have hz' : z ∈ s(x, y) := hy ▸ hz
  have hzEq : z = y := (Sym2.mem_iff.mp hz').resolve_left (fun h => hxR (h ▸ hzR))
  subst y
  have hxz : G.Adj x z := G.mem_edgeSet.mp (hy ▸ e.property)
  let P := (κ.erase e).biUnion (fun f => f.val.toFinset)
  have hP : P ⊆ regionVertices G r := by
    intro v hv
    obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hne, hfk⟩ := Finset.mem_erase.mp hf
    exact hShape.2 e he f hfk hne.symm hn hvf
  have hPcard : P.card ≤ 2 := by
    have herr := Finset.card_erase_add_one he
    have her : (κ.erase e).card ≤ 1 := by have h := hShape.1; omega
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ = ∑ _f ∈ κ.erase e, (2 : ℕ) := by
        exact Finset.sum_congr rfl fun f _ =>
          Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet f.property)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right 2 her
  have hEnds (f : Edge G) (hf : f ∈ κ) : f.val.toFinset ⊆ insert x (insert z P) := by
    intro v hv
    by_cases hfe : f = e
    · subst f
      rw [hy] at hv
      exact (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv)).elim
        (fun h => Finset.mem_insert.mpr (Or.inl h))
        (fun h => Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨f, Finset.mem_erase.mpr ⟨hfe, hf⟩, hv⟩))
  have h := boundary_precolour_forbidden_le G r hD hmax exterior κ hxz hzR P hP hPcard hEnds
  norm_num [s₀] at h
  nlinarith only [h, sq_nonneg (D : ℝ)]

end EN.Extension
end

/- EN.Extension.GeneralColouring -/
section
/- Applying the first-stage assignment and Hall's inequality in the general case. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- Given the class-count and first-stage estimates of Section 7.3, the
general-case colouring extends the exterior colouring. -/
theorem colouring_of_partition_with_Hall_bound (hD : 10 ^ 12 ≤ D)
    (p : InducedClassPartition G (interiorEdges G r))
    (T : Finset (Finset (Edge G))) (hT : T ⊆ p.classes)
    (hTcard : (T.card : ℝ) ≤ (3 / 10 : ℝ) * u₀ D * D)
    (exterior : Edge G → Fin (paletteSize D))
    (hExterior : ∀ e f, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e →
      ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) f →
      Conflict G e f → exterior e ≠ exterior f)
    (hSingleton : ∀ κ ∈ p.classes \ T, ∃ e : Edge G, κ = {e} ∧ e.val ∈ prescribedFamily G r)
    (hForbidden : ∀ κ ∈ T,
      ((forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) exterior κ).card : ℝ) ≤
        (102 / 100 : ℝ) * (D : ℝ) ^ 2)
    (hBound : ∀ (S : Finset (Edge G)), (∀ e ∈ S, e.val ∈ prescribedFamily G r) →
      S.Nonempty → T.card + S.card ≤ p.classes.card →
      ∀ unused : Finset (Fin (paletteSize D)),
        T.card + S.card +
          (commonForbidden unused
            (fun e => forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) exterior {e})
              S).card ≤
          paletteSize D) :
    ∃ colour : Edge G → Fin (paletteSize D), IsStrongEdgeColouring G colour ∧
      ∀ e, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e → colour e = exterior e := by
  classical
  let C := Fin (paletteSize D)
  let palette : Finset C := Finset.univ
  let E := Finset.univ \ enlargedRegionVertices G r
  let forbidden := forbiddenPalette G E exterior
  let U := p.classes \ T
  obtain ⟨assign, haInj, ha⟩ :=
    assign_exceptional_classes (D := D) hD T forbidden hTcard hForbidden
  let unused := palette \ T.attach.image assign
  let edgeOf (κ : U) : Edge G := (hSingleton κ.val κ.property).choose
  have hs (κ : U) : κ.val = {edgeOf κ} := (hSingleton κ.val κ.property).choose_spec.1
  have hp (κ : U) : (edgeOf κ).val ∈ prescribedFamily G r :=
    (hSingleton κ.val κ.property).choose_spec.2
  have heInj : Function.Injective edgeOf := by
    intro κ κ' h
    apply Subtype.ext
    rw [hs, hs, h]
  have hHall (Q : Finset U) (hQ : Q.Nonempty) :
      T.card + Q.card + (commonForbidden unused (fun κ : U => forbidden κ.val) Q).card ≤
        palette.card := by
    let S := Q.image edgeOf
    have hS : ∀ e ∈ S, e.val ∈ prescribedFamily G r := by
      intro e he
      obtain ⟨κ, _, rfl⟩ := Finset.mem_image.mp he
      exact hp κ
    have hCard : S.card = Q.card := Finset.card_image_of_injective Q heInj
    have hSn : S.Nonempty := hQ.image _
    have hNum : T.card + S.card ≤ p.classes.card := by
      rw [hCard]
      have hFull : U.card + T.card = p.classes.card := Finset.card_sdiff_add_card_eq_card hT
      have hLe : Q.card ≤ U.card := by simpa using Finset.card_le_univ Q
      omega
    have hB : commonForbidden unused (fun κ : U => forbidden κ.val) Q =
        commonForbidden unused (fun e : Edge G => forbidden {e}) S := by
      ext c
      simp only [mem_commonForbidden]
      constructor
      · rintro ⟨hUnused, h⟩
        refine ⟨hUnused, fun e he => ?_⟩
        obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp he
        rw [← hs]
        exact h κ hκ
      · rintro ⟨hUnused, h⟩
        exact ⟨hUnused, fun κ hκ => hs κ ▸ h (edgeOf κ) (Finset.mem_image_of_mem _ hκ)⟩
    have h := hBound S hS hSn hNum unused
    rw [hB]
    simpa only [hCard, palette, Finset.card_univ, Fintype.card_fin, C, forbidden, E] using h
  obtain ⟨b, hbInj, hb, _⟩ := assignClassesAfterPrecolouring hT palette forbidden assign haInj
    (fun κ => ⟨Finset.mem_univ _, ha κ⟩) hHall
  exact colour_from_class_assignment G r p exterior hExterior b hbInj (fun κ => (hb κ).2)

/-- Finish the general-case colouring using the class count and the Hall estimate. -/
theorem general_colouring_of_partition (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (p : InducedClassPartition G (interiorEdges G r))
    (T : Finset (Finset (Edge G))) (hT : T ⊆ p.classes)
    (hTcard : (T.card : ℝ) ≤ (3 / 10 : ℝ) * u₀ D * D)
    (exterior : Edge G → Fin (paletteSize D))
    (hExterior : ∀ e f, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e →
      ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) f →
      Conflict G e f → exterior e ≠ exterior f)
    (hSingleton : ∀ κ ∈ p.classes \ T, ∃ e : Edge G, κ = {e} ∧ e.val ∈ prescribedFamily G r)
    (hForbidden : ∀ κ ∈ T,
      ((forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) exterior κ).card : ℝ) ≤
        (102 / 100 : ℝ) * (D : ℝ) ^ 2)
    (extraPairs : ℕ) :
    let m := missingPrescribed G (enlargedPart G r)
    (D % 2 = 0 ∨ 5 ≤ totalDeficit (enlargedSize G r) D ∨
      (0 < m ∧ (36 / 100 : ℝ) * D - 1 ≤ extraPairs)) →
    (p.classes.card : ℝ) ≤ (∑ i : Fin 5, enlargedSize G r i * enlargedSize G r (i + 1)) -
        4 * (m : ℝ) - extraPairs + internalExtraCount G r +
        (∑ x ∈ Finset.univ \ enlargedRegionVertices G r, ((unpairedOriginalNeighbors G r x).card :
          ℝ)) +
        (newVertices G r).card * positiveDeficit G r →
    ∃ colour : Edge G → Fin (paletteSize D), IsStrongEdgeColouring G colour ∧
      ∀ e, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e → colour e = exterior e := by
  intro m hcase hCount
  apply colouring_of_partition_with_Hall_bound G r hD p T hT hTcard exterior hExterior
    hSingleton hForbidden
  intro S hS hSn hNum unused
  exact generalHall_of_class_count G r hD hmax exterior unused p.classes.card T.card
    extraPairs hTcard S hS hSn hNum hcase hCount

end EN.Extension
end

/- EN.Extension.ExceptionalCount -/
section
/- Counting the classes to be coloured in the first stage of Section 7.3. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The classes other than a singleton prescribed edge on original vertices. -/
noncomputable def exceptionalClasses (p : InducedClassPartition G (interiorEdges G r)) :
    Finset (Finset (Edge G)) := by
  classical
  exact p.classes.filter fun κ => ¬∃ e : Edge G, κ = {e} ∧ e.val ∈ prescribedFamily G r

private theorem edge_mem_extraEdges_of_adj {i : Fin 5} {x y : V} (hx : x ∈ enlargedPart G r i)
    (ha : G.Adj x y) (hn : y ∉ prescribedParts (enlargedPart G r) i) :
    (⟨s(x, y), G.mem_edgeSet.mpr ha⟩ : Edge G) ∈ extraEdges G r := by
  have hy : y ∈ G.neighborFinset x \ prescribedParts (enlargedPart G r) i :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr ha, hn⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨x, hx,
    Finset.mem_map.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩⟩⟩

/-- An interior edge outside the extra family and with neither endpoint in
C belongs to the original prescribed family. -/
theorem prescribedFamily_of_not_extra {e : Edge G} (he : e ∈ interiorEdges G r)
    (hne : e ∉ extraEdges G r) (hC : ∀ x ∈ e.val, x ∉ newVertices G r) :
    e.val ∈ prescribedFamily G r := by
  classical
  have h := he
  unfold interiorEdges at h
  obtain ⟨v, hv, hV⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hV
  have hP (j : Fin 5) (x : V) (hx : x ∈ e.val) (hxR : x ∈ enlargedPart G r j) :
      x ∈ r.part j := (Finset.mem_union.mp hxR).resolve_right
    (fun h => hC x hx (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩))
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
  have hw' : w ∈ e.val := hw.symm ▸ Sym2.mem_mk_right _ _
  have hAdj : G.Adj v w := G.mem_edgeSet.mp (hw ▸ e.property)
  have hSide : w ∈ prescribedParts (enlargedPart G r) i := by
    by_contra hh
    have hEdge : (⟨s(v, w), G.mem_edgeSet.mpr hAdj⟩ : Edge G) = e := Subtype.ext hw.symm
    exact hne (hEdge ▸ edge_mem_extraEdges_of_adj G r hi hAdj hh)
  rw [hw]
  rcases Finset.mem_union.mp hSide with hwL | hwR
  · have hvP : v ∈ r.part (i - 1 + 1) := by simpa using hP i v hv hi
    exact Finset.mem_biUnion.mpr ⟨i - 1, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(w, v), Finset.mem_product.mpr ⟨hP _ w hw' hwL, hvP⟩, Sym2.eq_swap⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(v, w), Finset.mem_product.mpr ⟨hP _ v hv hi, hP _ w hw' hwR⟩, rfl⟩⟩

/-- The first-stage class count follows from the number of merges, the
extra edge count, and the degree bound at the vertices of C. -/
theorem exceptionalClasses_card_le (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (p : InducedClassPartition G (interiorEdges G r))
    (hPairing : p.classes.card + 5 * missingPrescribed G (enlargedPart G r) +
      Fintype.card (BoundaryRequest G r) + additionalPairCount G r = (interiorEdges G r).card) :
    ((exceptionalClasses G r p).card : ℝ) ≤ (3 / 10 : ℝ) * u₀ D * D := by
  classical
  let T := exceptionalClasses G r p
  let T₁ := T.filter fun c => c.card = 1
  let T₂ := T.filter fun c => c.card ≠ 1
  let B := (extraEdges G r).image Subtype.val ∪
    (newVertices G r).biUnion (fun v => G.incidenceFinset v)
  have hCard : T.card = T₁.card + T₂.card :=
    (Finset.card_filter_add_card_filter_not (s := T) (fun c => c.card = 1)).symm
  have h₂ : T₂.card ≤ (p.classes.filter fun c => 1 < c.card).card := by
    apply Finset.card_le_card
    intro c hc
    obtain ⟨hcT, hne⟩ := Finset.mem_filter.mp hc
    have hMem := (Finset.mem_filter.mp hcT).1
    have hPos := Finset.card_pos.mpr (p.nonempty c hMem)
    exact Finset.mem_filter.mpr ⟨hMem, by omega⟩
  have h₁ : T₁.card ≤ B.card := by
    have he (c : T₁) : ∃ e : Edge G, c.val = {e} :=
      Finset.card_eq_one.mp (Finset.mem_filter.mp c.property).2
    let f (c : T₁) : Sym2 V := (he c).choose.val
    have hInj : Function.Injective f := by
      intro c c' hh
      have heq : (he c).choose = (he c').choose := Subtype.ext hh
      exact Subtype.ext ((he c).choose_spec.trans (heq ▸ (he c').choose_spec.symm))
    have hM (c : T₁) : f c ∈ B := by
      let e := (he c).choose
      have hEq := (he c).choose_spec
      have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp c.property).1).1
      have hInterior : e ∈ interiorEdges G r := p.subset c.val hm
        (hEq.symm ▸ Finset.mem_singleton_self e)
      by_cases hex : e ∈ extraEdges G r
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, hex, rfl⟩)
      by_cases hC : ∃ x ∈ e.val, x ∈ newVertices G r
      · obtain ⟨x, hx, hxC⟩ := hC
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxC,
          G.mem_incidenceFinset.mpr ⟨e.property, hx⟩⟩)
      have hP := prescribedFamily_of_not_extra G r hInterior hex (fun x hx h => hC ⟨x, hx, h⟩)
      exact ((Finset.mem_filter.mp (Finset.mem_filter.mp c.property).1).2 ⟨e, hEq, hP⟩).elim
    have hh := Finset.card_le_card_of_injOn
      (s := (Finset.univ : Finset T₁)) (t := B) f (fun c _ => hM c) hInj.injOn
    simpa using hh
  have hB : B.card ≤ (extraEdges G r).card + (newVertices G r).card * D := by
    have hInc : (∑ v ∈ newVertices G r, (G.incidenceFinset v).card) ≤
        (newVertices G r).card * D := by
      calc
        _ ≤ ∑ _v ∈ newVertices G r, D := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [G.card_incidenceFinset_eq_degree]
          exact (G.degree_le_maxDegree v).trans hmax
        _ = _ := by simp
    apply (Finset.card_union_le _ _).trans
    exact Nat.add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans hInc)
  have hSaved := p.nonSingleton_card_le G
  rw [← hPairing] at hSaved
  have hCount : T.card ≤ (extraEdges G r).card + (newVertices G r).card * D +
      5 * missingPrescribed G (enlargedPart G r) + Fintype.card (BoundaryRequest G r) +
      additionalPairCount G r := by omega
  have hTotal : (T.card : ℝ) ≤ (extraEdges G r).card + (newVertices G r).card * D +
      5 * (missingPrescribed G (enlargedPart G r) : ℝ) + Fintype.card (BoundaryRequest G r) +
      additionalPairCount G r := by exact_mod_cast hCount
  have hd : 0 < D := by omega
  have hm := missing_enlarged_lt G r hd hmax
  have hExtra := extraEdges_card_lt G r hd hmax
  have hBoundary := boundaryRequest_card_lt G r hd hmax
  have hC := mul_le_mul_of_nonneg_right (newVertices_card_lt G r hd hmax).le (Nat.cast_nonneg D :
    (0 : ℝ) ≤ D)
  have hAdd : (additionalPairCount G r : ℝ) ≤ (D : ℝ) := by
    unfold additionalPairCount
    split
    · simpa only [Nat.cast_zero] using (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    · exact_mod_cast (show 36 * D / 100 ≤ D by omega)
  have hD' : (10 : ℝ) ^ 12 ≤ D := by exact_mod_cast hD
  have hPro := mul_le_mul_of_nonneg_right hD' (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  norm_num [u₀] at hTotal hm hExtra hBoundary hC hPro ⊢
  nlinarith only [hTotal, hm, hExtra, hBoundary, hC, hAdd, hPro, sq_nonneg (D : ℝ)]

/-- The general case of the extension theorem, with the exterior already coloured. -/
theorem general_extension_from_exterior (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (exterior : Edge G → Fin (paletteSize D))
    (hExterior : ∀ e f, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e →
      ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) f →
      Conflict G e f → exterior e ≠ exterior f)
    (hCase : D % 2 = 0 ∨ 5 ≤ totalDeficit (enlargedSize G r) D ∨
        0 < missingPrescribed G (enlargedPart G r)) :
    ∃ colour : Edge G → Fin (paletteSize D), IsStrongEdgeColouring G colour ∧
      ∀ e, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e → colour e = exterior e := by
  classical
  obtain ⟨p, hPairing, hShape, hCount⟩ := generalPairing_class_count_with_shape G r hD hmax
  let T := exceptionalClasses G r p
  have hT : T ⊆ p.classes := by
    intro κ hκ
    exact (Finset.mem_filter.mp hκ).1
  have hS (κ : Finset (Edge G)) (hκ : κ ∈ p.classes \ T) :
      ∃ e : Edge G, κ = {e} ∧ e.val ∈ prescribedFamily G r := by
    obtain ⟨hκP, hκT⟩ := Finset.mem_sdiff.mp hκ
    by_contra hn
    exact hκT (Finset.mem_filter.mpr ⟨hκP, hn⟩)
  have hF (κ : Finset (Edge G)) (hκ : κ ∈ T) :
      ((forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) exterior κ).card : ℝ) ≤
        (102 / 100 : ℝ) * (D : ℝ) ^ 2 :=
    generalClassShape_forbidden_le G r (by omega) hmax exterior κ
      (p.subset κ (hT hκ)) (hShape κ (hT hκ))
  have hCases : D % 2 = 0 ∨ 5 ≤ totalDeficit (enlargedSize G r) D ∨
      (0 < missingPrescribed G (enlargedPart G r) ∧ (36 / 100 : ℝ) * D - 1 ≤ additionalPairCount G
        r) := by
    rcases hCase with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      rw [additionalPairCount, ite_eq_right (Nat.ne_of_gt h)]
      have hn : 36 * D ≤ 100 * (36 * D / 100) + 100 := by omega
      have hn' : (36 : ℝ) * D ≤ 100 * ((36 * D / 100 : ℕ) : ℝ) + 100 := by exact_mod_cast hn
      linarith only [hn']
  exact general_colouring_of_partition G r hD hmax p T hT
    (exceptionalClasses_card_le G r hD hmax p hPairing) exterior hExterior hS hF
    (additionalPairCount G r) hCases hCount

end EN.Extension
end

/- EN.Extension.OddThreeAdjacent -/
section
/- The odd-degree case of total deficit three with consecutive zero deficits. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- A zero-deficit vertex in a core with no missing pairs has no exterior neighbours. -/
theorem zeroDeficit_exteriorNeighbors_empty (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} (hi : partDeficit (enlargedSize G r) D i = 0)
    {v : V} (hv : v ∈ enlargedPart G r i) :
    G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hN, hE⟩ := Finset.mem_inter.mp hx
  have h := neighbors_subset_prescribed_of_zeroDeficit G r hD hmax hm hi hv hN
  apply (Finset.mem_sdiff.mp hE).2
  rcases Finset.mem_union.mp h with h | h <;> exact enlarged_mem_core G r h

/-- A pair with both endpoints in zero-deficit parts forbids no exterior colours. -/
theorem zeroDeficit_pair_forbidden_empty {C : Type*} [DecidableEq C]
    (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0) (colour : Edge G → C)
    {i j : Fin 5} (hi : partDeficit (enlargedSize G r) D i = 0)
    (hj : partDeficit (enlargedSize G r) D j = 0)
    {e : Edge G} {x y : V} (he : e.val = s(x, y))
    (hx : x ∈ enlargedPart G r i) (hy : y ∈ enlargedPart G r j) :
    forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) colour {e} = ∅ := by
  let R := enlargedRegionVertices G r
  let E := Finset.univ \ R
  have hDis : Disjoint R E := Finset.disjoint_sdiff
  have he' : e.val.toFinset ⊆ R := by
    rw [he]
    exact pair_toFinset_subset (enlarged_mem_core G r hx) (enlarged_mem_core G r hy)
  have h := forbiddenPalette_card_le_of_inside G R E hDis colour {e}
    (fun f hf => (Finset.mem_singleton.mp hf).symm ▸ he') D hmax
  rw [Finset.sum_singleton] at h
  have hZ : (∑ v ∈ e.val.toFinset, (G.neighborFinset v ∩ E).card * D) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have hv' := Sym2.mem_toFinset.mp hv
    rw [he] at hv'
    rcases Sym2.mem_iff.mp hv' with rfl | rfl
    · simp [E, R, zeroDeficit_exteriorNeighbors_empty G r hD hmax hm hi hx]
    · simp [E, R, zeroDeficit_exteriorNeighbors_empty G r hD hmax hm hj hy]
  rw [hZ] at h
  exact Finset.card_eq_zero.mp (Nat.le_zero.mp h)

private theorem class_count_le_palette_of_deficit_three (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3) (ν : ℕ)
    (hCount : (ν : ℝ) ≤ (∑ i : Fin 5, enlargedSize G r i * enlargedSize G r (i + 1)) -
        4 * (missingPrescribed G (enlargedPart G r) : ℝ) - additionalPairCount G r +
        internalExtraCount G r +
        (∑ x ∈ Finset.univ \ enlargedRegionVertices G r, ((unpairedOriginalNeighbors G r x).card :
          ℝ)) +
        (newVertices G r).card * positiveDeficit G r) :
    ν ≤ paletteSize D := by
  have hd : 0 < D := by omega
  have hd' : (10 : ℝ) ^ 12 ≤ D := by exact_mod_cast hD
  let δ := partDeficit (enlargedSize G r) D
  have hδ (i) : 0 ≤ δ i := deficit_nonnegative_of_noMissing G r hd hmax hm i
  have hPos : positiveDeficit G r = 3 := by
    unfold positiveDeficit
    change (∑ i, max 0 (δ i)) = 3
    simp_rw [max_eq_right (hδ _)]
    exact hT
  have hE := core_identity (enlargedSize G r) D
  rw [hT] at hE
  change _ = _ - weightedDeficit G r / 2 at hE
  have hW : coreCharge G r ≤ weightedDeficit G r := by
    simpa only [hm, Nat.cast_zero, mul_zero, add_zero] using core_budget G r hd hmax
  have hUpper := weightedDeficit_upper G r hd hmax
  rw [hPos] at hUpper
  have hCost : (internalExtraCount G r : ℝ) +
      (∑ x ∈ Finset.univ \ enlargedRegionVertices G r, ((unpairedOriginalNeighbors G r x).card :
        ℝ)) ≤
        (5 / 8 : ℝ) * coreCharge G r := (classAndColour_cost_le G r hd hmax).2
  have hC := newVertices_card_lt G r hd hmax
  have hk := paletteSize_lower D
  simp only [hm, Nat.cast_zero, mul_zero, sub_zero, additionalPairCount, ite_true, hPos] at hCount
  have hTotal : (ν : ℝ) ≤ paletteSize D := by
    norm_num only [u₀] at hC
    linarith only [hCount, hC, hE, hW, hCost, hUpper, hk, hd']
  exact_mod_cast hTotal

/-- Section 7.5, total deficit three with consecutive zero deficits. -/
theorem oddThreeAdjacent_extension_from_exterior (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3)
    (i : Fin 5) (hi : partDeficit (enlargedSize G r) D i = 0)
    (hj : partDeficit (enlargedSize G r) D (i + 1) = 0)
    (exterior : Edge G → Fin (paletteSize D))
    (hExterior : ∀ e f, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e →
      ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) f →
      Conflict G e f → exterior e ≠ exterior f) :
    ∃ colour : Edge G → Fin (paletteSize D), IsStrongEdgeColouring G colour ∧
      ∀ e, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e → colour e = exterior e := by
  classical
  obtain ⟨p, hPair, hShape, hCount⟩ := generalPairing_class_count_with_shape G r hD hmax
  let T := exceptionalClasses G r p
  have hT' : T ⊆ p.classes := fun κ hκ => (Finset.mem_filter.mp hκ).1
  have hS (κ : Finset (Edge G)) (hκ : κ ∈ p.classes \ T) :
      ∃ e : Edge G, κ = {e} ∧ e.val ∈ prescribedFamily G r := by
    obtain ⟨hκP, hκT⟩ := Finset.mem_sdiff.mp hκ
    by_contra hn
    exact hκT (Finset.mem_filter.mpr ⟨hκP, hn⟩)
  have hF (κ : Finset (Edge G)) (hκ : κ ∈ T) :
      ((forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) exterior κ).card : ℝ) ≤
        (102 / 100 : ℝ) * (D : ℝ) ^ 2 :=
    generalClassShape_forbidden_le G r (by omega) hmax exterior κ
      (p.subset κ (hT' hκ)) (hShape κ (hT' hκ))
  have hTCard := exceptionalClasses_card_le G r hD hmax p hPair
  have hν := class_count_le_palette_of_deficit_three G r hD hmax hm hT p.classes.card hCount
  apply colouring_of_partition_with_Hall_bound G r hD p T hT' hTCard exterior hExterior hS hF
  intro S hS' hSn hNum unused
  let forbidden (e : Edge G) := forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r)
    exterior {e}
  let B := commonForbidden unused forbidden S
  by_cases hsize : (S.card : ℝ) ≤ (paletteSize D : ℝ) - T.card - 2 * s₀ D * D
  · obtain ⟨e, he⟩ := hSn
    have hSub : B ⊆ forbidden e := fun _ hc => (mem_commonForbidden.mp hc).2 e he
    have hb : (B.card : ℝ) ≤ 2 * s₀ D * D :=
      (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans
        (prescribedSingleton_forbidden_le G r hmax exterior (hS' e he))
    have h : (T.card : ℝ) + S.card + B.card ≤ paletteSize D := by linarith only [hsize, hb]
    exact_mod_cast h
  · obtain ⟨e, he, x, hx, y, hy, heq⟩ :=
      largeFamily_mem_each_side G r hD hmax S hS' T.card hTCard (lt_of_not_ge hsize) i
    have hF₀ : forbidden e = ∅ := zeroDeficit_pair_forbidden_empty G r (by omega) hmax hm
      exterior hi hj heq (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy)
    have hB₀ : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc => by
      have h := (mem_commonForbidden.mp hc).2 e he
      simp [hF₀] at h
    change T.card + S.card + B.card ≤ paletteSize D
    simpa only [hB₀, Finset.card_empty, Nat.add_zero] using hNum.trans hν

end EN.Extension
end

/- EN.Extension.OddOnePairing -/
section
/- The pairing construction for total deficit one. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- Every extra edge for T=1 lies within the marked part or runs from it to
the exterior. -/
theorem extra_edge_at_unique_deficit (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} (hZero : ∀ j : Fin 5, j ≠ i → partDeficit (enlargedSize G r) D j = 0)
    {e : Edge G} (he : e ∈ extraEdges G r) :
    ∃ x ∈ enlargedPart G r i, ∃ y, e.val = s(x, y) ∧
      (y ∈ enlargedPart G r i ∨ y ∉ enlargedRegionVertices G r) := by
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
  obtain ⟨x, hx, hxE⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨y, _, heq⟩ := Finset.mem_map.mp hxE
  have ⟨hyN, hyNot⟩ := Finset.mem_sdiff.mp y.property
  have hei : s(x, y.val) = e.val := congrArg Subtype.val heq
  have hjEq : j = i := by
    by_contra hn
    exact hyNot (neighbors_subset_prescribed_of_zeroDeficit G r hD hmax hm (hZero j hn) hx hyN)
  subst j
  refine ⟨x, hx, y.val, hei.symm, ?_⟩
  by_cases hy : y.val ∈ enlargedRegionVertices G r
  · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hy
    have hjEq : j = i := by
      by_contra hn
      have ha := (G.mem_neighborFinset _ _).mp hyN
      have hPres := neighbors_subset_prescribed_of_zeroDeficit G r hD hmax hm
        (hZero j hn) hj ((G.mem_neighborFinset _ _).mpr ha.symm)
      exact hyNot ((prescribedPair_iff_of_mem G r hD hmax i hx).mp
        ((prescribedPair_comm G r _ _).mp ⟨j, hj, hPres⟩))
    exact Or.inl (hjEq ▸ hj)
  · exact Or.inr hy

private theorem oppPart_separated (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i j : Fin 5} (hne : j ≠ i) (hop : i ∉ cycleSides j)
    (hZero : partDeficit (enlargedSize G r) D j = 0)
    {a v : V} (ha : a ∈ enlargedPart G r j)
    (hv : v ∈ enlargedPart G r i ∨ v ∉ enlargedRegionVertices G r) :
    v ≠ a ∧ ¬G.Adj v a := by
  have haR := enlarged_mem_core G r ha
  have hSep : v ∉ prescribedParts (enlargedPart G r) j := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases hv with hi | hOut
      · have hneq : i ≠ j - 1 := fun e => hop (by rw [e]; simp [cycleSides])
        exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hneq) hi h
      · exact hOut (enlarged_mem_core G r h)
    · rcases hv with hi | hOut
      · have hneq : i ≠ j + 1 := fun e => hop (by rw [e]; simp [cycleSides])
        exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hneq) hi h
      · exact hOut (enlarged_mem_core G r h)
  refine ⟨?_, fun h => hSep (neighbors_subset_prescribed_of_zeroDeficit G r hD hmax hm
    hZero ha ((G.mem_neighborFinset _ _).mpr h.symm))⟩
  intro h
  rcases hv with hi | hOut
  · exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hne.symm) hi (h ▸ ha)
  · exact hOut (h ▸ haR)

/-- Any extra edge for T=1 can be paired with any edge joining the two
opposite parts. -/
theorem extra_edge_compatible_with_opposite_pair (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} (hZero : ∀ j : Fin 5, j ≠ i → partDeficit (enlargedSize G r) D j = 0)
    {e f : Edge G} (he : e ∈ extraEdges G r) {a b : V}
    (ha : a ∈ enlargedPart G r (i + 2)) (hb : b ∈ enlargedPart G r (i - 2))
    (hf : f.val = s(a, b)) : e ≠ f ∧ ¬Conflict G e f := by
  obtain ⟨x, hx, y, heq, hy⟩ := extra_edge_at_unique_deficit G r hD hmax hm hZero he
  have hindices : ∀ j : Fin 5, j + 2 ≠ j ∧ j - 2 ≠ j ∧
      j ∉ cycleSides (j + 2) ∧ j ∉ cycleSides (j - 2) := by decide
  obtain ⟨hA, hB, hAN, hBN⟩ := hindices i
  have hXA := oppPart_separated G r hD hmax hm hA hAN (hZero _ hA) ha (Or.inl hx)
  have hXB := oppPart_separated G r hD hmax hm hB hBN (hZero _ hB) hb (Or.inl hx)
  have hYA := oppPart_separated G r hD hmax hm hA hAN (hZero _ hA) ha hy
  have hYB := oppPart_separated G r hD hmax hm hB hBN (hZero _ hB) hb hy
  have hxAdj := G.mem_edgeSet.mp (heq ▸ e.property)
  have haAdj := G.mem_edgeSet.mp (hf ▸ f.property)
  have hE : e = ⟨s(x, y), G.mem_edgeSet.mpr hxAdj⟩ := Subtype.ext heq
  have hF : f = ⟨s(a, b), G.mem_edgeSet.mpr haAdj⟩ := Subtype.ext hf
  refine ⟨?_, ?_⟩
  · intro h
    have hh : s(x, y) = s(a, b) := heq.symm.trans ((congrArg Subtype.val h).trans hf)
    exact (Sym2.eq_iff.mp hh).elim (fun h => hXA.1 h.1) (fun h => hXB.1 h.1)
  · rw [hE, hF]
    exact not_conflict_of_separated G hxAdj haAdj hXA hXB hYA hYB

/-- Pairs of original vertices in the two parts opposite the marked part. -/
def oppositePairCandidates (i : Fin 5) : Finset (V × V) :=
  r.part (i + 2) ×ˢ r.part (i - 2)

theorem oppositeIndex (i : Fin 5) : i + 2 + 1 = i - 2 :=
  (by decide : ∀ j : Fin 5, j + 2 + 1 = j - 2) i

/-- Every candidate pair is a prescribed edge when no pair is missing. -/
def oppositeCandidateEdge (hm : missingPrescribed G (enlargedPart G r) = 0)
    (i : Fin 5) (p : oppositePairCandidates G r i) : Edge G := by
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp p.property
  have hx' : p.val.1 ∈ enlargedPart G r (i + 2) := Finset.mem_union_left _ hx
  have hy' : p.val.2 ∈ enlargedPart G r (i + 2 + 1) := by
    rw [oppositeIndex i]
    exact Finset.mem_union_left _ hy
  exact ⟨s(p.val.1, p.val.2), G.mem_edgeSet.mpr (adj_of_noMissing G r hm hx' hy')⟩

theorem oppositeCandidateEdge_injective (hm : missingPrescribed G (enlargedPart G r) = 0) (i : Fin
  5) :
    Function.Injective (oppositeCandidateEdge G r hm i) := by
  intro a b h
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hA, hB⟩ | ⟨hA, _⟩
  · exact Subtype.ext (Prod.ext hA hB)
  · have hne : ∀ j : Fin 5, j + 2 ≠ j - 2 := by decide
    exact (Finset.disjoint_left.mp (r.disjoint (hne i)) (Finset.mem_product.mp a.property).1
      (hA.symm ▸ (Finset.mem_product.mp b.property).2)).elim

/-- There are more than 0.24D² candidates between the opposite parts. -/
theorem oppositePairCandidates_card_lower (hD : 0 < D) (i : Fin 5) :
    (24 / 100 : ℝ) * (D : ℝ) ^ 2 < ((oppositePairCandidates G r i).card : ℝ) := by
  have hL := r.size_bound (i + 2)
  have hR := r.size_bound (i - 2)
  have hp := mul_le_mul hL hR (by positivity : 0 ≤ (1 / 2 - 1 / (10 : ℝ)^8) * D)
    (Nat.cast_nonneg _)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  rw [oppositePairCandidates, Finset.card_product, Nat.cast_mul]
  norm_num at hp ⊢
  nlinarith only [hp, sq_pos_of_pos hd]

/-- Reserve a distinct opposite prescribed pair for each extra edge, leaving
at most the palette size in classes. -/
theorem oddOne_pairing (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D) (hOdd : D % 2 = 1)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 1)
    {i : Fin 5} (hZero : ∀ j : Fin 5, j ≠ i → partDeficit (enlargedSize G r) D j = 0) :
    ∃ p : InducedClassPartition G (interiorEdges G r),
      ∃ f : (extraEdges G r) ↪ (oppositePairCandidates G r i),
        p.classes.card ≤ paletteSize D ∧
        (∀ e : extraEdges G r, ({e.val, oppositeCandidateEdge G r hm i (f e)} : Finset (Edge G)) ∈
          p.classes) ∧
        ∀ g : Edge G, ({g} : Finset (Edge G)) ∈ p.classes ↔
          g ∈ interiorEdges G r ∧
          ∀ e : extraEdges G r, g ≠ e.val ∧ g ≠ oppositeCandidateEdge G r hm i (f e) := by
  classical
  have hd : 0 < D := by omega
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have hCard : (extraEdges G r).card ≤ (oppositePairCandidates G r i).card := by
    have he := extraEdges_card_lt G r hd hmax
    have hc := oppositePairCandidates_card_lower G r hd i
    have h : ((extraEdges G r).card : ℝ) ≤ (oppositePairCandidates G r i).card := by
      norm_num [u₀] at he hc
      nlinarith only [he, hc, sq_nonneg (D : ℝ)]
    exact_mod_cast h
  have hTypes : Fintype.card (extraEdges G r) ≤ Fintype.card (oppositePairCandidates G r i) := by
    simpa only [Fintype.card_coe] using hCard
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hTypes
  let g := oppositeCandidateEdge G r hm i ∘ f
  have hInj : Function.Injective g := (oppositeCandidateEdge_injective G r hm i).comp f.injective
  have hSafe (e e' : extraEdges G r) : e.val ≠ g e' ∧ ¬Conflict G e.val (g e') := by
    obtain ⟨hL, hR⟩ := Finset.mem_product.mp (f e').property
    exact extra_edge_compatible_with_opposite_pair G r hd hmax hm hZero e.property
      (Finset.mem_union_left _ hL) (Finset.mem_union_left _ hR) rfl
  let p₀ := InducedClassPartition.singletons G (interiorEdges G r)
  have hp₀ (e : Edge G) : ({e} : Finset (Edge G)) ∈ p₀.classes ↔ e ∈ interiorEdges G r := by
    simp [p₀, InducedClassPartition.singletons]
  have hleft (e : extraEdges G r) : ({e.val} : Finset (Edge G)) ∈ p₀.classes := by
    apply (hp₀ _).mpr
    obtain ⟨v, hv, y, he, _⟩ := extra_edge_at_unique_deficit G r hd hmax hm hZero e.property
    exact edge_mem_interior_of_endpoint G r (he.symm ▸ Sym2.mem_mk_left v y) (enlarged_mem_core G
      r hv)
  have hright (e : extraEdges G r) : ({g e} : Finset (Edge G)) ∈ p₀.classes := by
    apply (hp₀ _).mpr
    exact edge_mem_interior_of_endpoint G r (Sym2.mem_mk_left _ _)
      (original_mem_core G r (Finset.mem_product.mp (f e).property).1)
  have hDis : ((Finset.univ : Finset (extraEdges G r)) : Set (extraEdges G r)).PairwiseDisjoint
      (fun e => ({e.val, g e} : Finset (Edge G))) := by
    intro e _ e' _ hne
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hu'
    rcases hu with h | h <;> rcases hu' with h' | h'
    · exact hne (Subtype.ext (h.symm.trans h'))
    · exact (hSafe e e').1 (h.symm.trans h')
    · exact (hSafe e' e).1 (h'.symm.trans h)
    · exact hne (hInj (h.symm.trans h'))
  obtain ⟨p, hCount, hS, hP⟩ := p₀.mergeDisjointPairs G Finset.univ Subtype.val g
    (fun e _ => hleft e) (fun e _ => hright e) (fun e _ => (hSafe e e).1)
    (fun e _ => (hSafe e e).2) hDis
  have hInit : p₀.classes.card = (interiorEdges G r).card := by
    exact Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.mp h)
  simp only [hInit, Finset.card_univ, Fintype.card_coe] at hCount
  have hPre := presentPrescribedEdges_add_missing_le G r
  simp only [hm, Nat.cast_zero, add_zero] at hPre
  rw [prescribedCount_eq_palette_of_deficit_one G r hd hmax hOdd hm hT] at hPre
  have hPre' : (presentPrescribedEdges G r).card ≤ paletteSize D := by exact_mod_cast hPre
  have hInt := (Finset.card_le_card (interiorEdges_subset_present_union_extra G r)).trans
    (Finset.card_union_le _ _)
  have hν : p.classes.card ≤ paletteSize D := by omega
  refine ⟨p, f, hν, fun e => hP e (Finset.mem_univ _), ?_⟩
  intro e
  simpa only [p₀, hp₀, Finset.mem_univ, true_implies, g, Function.comp_apply] using hS e

end EN.Extension
end

/- EN.Extension.OddOneColouring -/
section
/- Completing the colouring for total deficit one. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

private theorem prescribed_edge_endpoints {e : Edge G} (he : e ∈ interiorEdges G r)
    (hn : e ∉ extraEdges G r) :
    ∃ i : Fin 5, ∃ x ∈ enlargedPart G r i, ∃ j ∈ cycleSides i,
      ∃ y ∈ enlargedPart G r j, e.val = s(x, y) := by
  classical
  unfold interiorEdges at he
  obtain ⟨x, hx, hxR⟩ := (Finset.mem_filter.mp he).2
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hxR
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
  have hxy : G.Adj x y := G.mem_edgeSet.mp (hy ▸ e.property)
  have hySide : y ∈ prescribedParts (enlargedPart G r) i := by
    by_contra h
    have hyN : y ∈ G.neighborFinset x \ prescribedParts (enlargedPart G r) i :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy, h⟩
    apply hn
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨x, hi,
      Finset.mem_map.mpr ⟨⟨y, hyN⟩, Finset.mem_attach _ _, Subtype.ext hy.symm⟩⟩⟩
  rcases Finset.mem_union.mp hySide with h | h
  · exact ⟨i, x, hi, i - 1, by simp [cycleSides], y, h, hy⟩
  · exact ⟨i, x, hi, i + 1, by simp [cycleSides], y, h, hy⟩

/-- One endpoint of a prescribed edge is saturated, and the other has at
most one exterior neighbour, so the singleton forbids at most D colours. -/
theorem oddOne_forbidden_prescribed_le {C : Type*} [DecidableEq C]
    (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} (hi : partDeficit (enlargedSize G r) D i = 1)
    (hZero : ∀ j : Fin 5, j ≠ i → partDeficit (enlargedSize G r) D j = 0)
    (colour : Edge G → C) {e : Edge G} (he : e ∈ interiorEdges G r) (hne : e ∉ extraEdges G r) :
    (forbiddenPalette G (Finset.univ \ enlargedRegionVertices G r) colour {e}).card ≤ D := by
  obtain ⟨j, x, hx, k, hk, y, hy, heq⟩ := prescribed_edge_endpoints G r he hne
  let R := enlargedRegionVertices G r
  let E := Finset.univ \ R
  have hv (j : Fin 5) {v : V} (hv' : v ∈ enlargedPart G r j) :
      ((G.neighborFinset v ∩ E).card : ℝ) ≤ partDeficit (enlargedSize G r) D j := by
    have hsub : G.neighborFinset v ∩ E ⊆ G.neighborFinset v \ prescribedParts (enlargedPart G r) j
      := by
      intro u hu
      obtain ⟨hN, hE⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_sdiff.mpr ⟨hN, fun h => (Finset.mem_sdiff.mp hE).2 ?_⟩
      rcases Finset.mem_union.mp h with h | h <;> exact enlarged_mem_core G r h
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (extraDegree_le_of_noMissing G r hD hmax hm hv')
  have hSide_ne : ∀ j k : Fin 5, k ∈ cycleSides j → k ≠ j := by decide
  have hsum : ((G.neighborFinset x ∩ E).card : ℝ) + (G.neighborFinset y ∩ E).card ≤ 1 := by
    have hX := hv j hx
    have hY := hv k hy
    by_cases hji : j = i
    · rw [hji, hi] at hX
      rw [hZero k (fun h => hSide_ne j k hk (h.trans hji.symm))] at hY
      linarith only [hX, hY]
    · rw [hZero j hji] at hX
      have h : partDeficit (enlargedSize G r) D k ≤ 1 := by
        by_cases hki : k = i
        · simp [hki, hi]
        · rw [hZero k hki]; norm_num
      linarith only [hX, hY, h]
  have hxy : x ≠ y := (G.mem_edgeSet.mp (heq ▸ e.property)).ne
  have hInside : e.val.toFinset ⊆ R := heq.symm ▸
    pair_toFinset_subset (enlarged_mem_core G r hx) (enlarged_mem_core G r hy)
  have h := forbiddenPalette_card_le_of_inside G R E Finset.disjoint_sdiff colour {e}
    (fun f hf => (Finset.mem_singleton.mp hf).symm ▸ hInside) D hmax
  have hpair : s(x, y).toFinset = ({x, y} : Finset V) := by
    ext v
    simp [Sym2.mem_toFinset, Sym2.mem_iff]
  rw [Finset.sum_singleton, heq, hpair, Finset.sum_pair hxy] at h
  have hsum' : (G.neighborFinset x ∩ E).card + (G.neighborFinset y ∩ E).card ≤ 1 := by
    exact_mod_cast hsum
  exact h.trans (by simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right D hsum')

/-- Section 7.4, the case of total deficit one. -/
theorem oddOne_extension_from_exterior (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hOdd : D % 2 = 1) (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 1)
    (exterior : Edge G → Fin (paletteSize D))
    (hExterior : ∀ e f, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e →
      ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) f →
      Conflict G e f → exterior e ≠ exterior f) :
    ∃ colour : Edge G → Fin (paletteSize D), IsStrongEdgeColouring G colour ∧
      ∀ e, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e → colour e = exterior e := by
  classical
  have hd : 0 < D := by omega
  have hd' : (10 : ℝ) ^ 12 ≤ D := by exact_mod_cast hD
  obtain ⟨i, hi, hZero⟩ := deficit_one_profile G r hd hmax hm hT
  obtain ⟨p, f, hCount, hPairs, hS⟩ := oddOne_pairing G r hD hmax hOdd hm hT hZero
  let A := extraEdges G r
  let K := oppositePairCandidates G r i
  let g := oppositeCandidateEdge G r hm i
  let pair (e : A) : Finset (Edge G) := {e.val, g (f e)}
  let T := (Finset.univ : Finset A).image pair
  let U := p.classes \ T
  let E := Finset.univ \ enlargedRegionVertices G r
  let forbidden := forbiddenPalette G E exterior
  have hIndices : ∀ j : Fin 5, j + 2 ≠ j ∧ j - 2 ≠ j := by decide
  have hSafe (e : A) (a : K) : e.val ≠ g a := (extra_edge_compatible_with_opposite_pair G r hd hmax
    hm hZero e.property (Finset.mem_union_left _ (Finset.mem_product.mp a.property).1)
    (Finset.mem_union_left _ (Finset.mem_product.mp a.property).2) rfl).1
  have hTsub : T ⊆ p.classes := by
    intro κ hκ
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hκ
    exact hPairs e
  have hTCount : (T.card : ℝ) ≤ (3 / 10 : ℝ) * u₀ D * D := by
    have h := extraEdges_card_lt G r hd hmax
    have h' : (T.card : ℝ) ≤ A.card := by
      have hh : T.card ≤ Fintype.card A := Finset.card_image_le.trans_eq Finset.card_univ
      simpa only [Fintype.card_coe] using (show (T.card : ℝ) ≤ Fintype.card A by exact_mod_cast hh)
    have hNonneg : 0 ≤ u₀ D * D := by unfold u₀; positivity
    nlinarith only [h, h', hNonneg]
  have hForbidden (κ : Finset (Edge G)) (hκ : κ ∈ T) :
      ((forbidden κ).card : ℝ) ≤ (102 / 100 : ℝ) * (D : ℝ) ^ 2 := by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hκ
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (f e).property
    have hOrig : (g (f e)).val.toFinset ⊆ regionVertices G r :=
      pair_toFinset_subset (Finset.mem_biUnion.mpr ⟨i + 2, Finset.mem_univ _, ha⟩)
        (Finset.mem_biUnion.mpr ⟨i - 2, Finset.mem_univ _, hb⟩)
    exact generalClassShape_forbidden_le G r hd hmax exterior (pair e)
      (p.subset _ (hPairs e)) (pair_boundary_generalClassShape G r hOrig)
  obtain ⟨pre, hpreInj, hpre⟩ := assign_exceptional_classes hD T forbidden hTCount hForbidden
  have hNotPair (κ : U) (e : Edge G) (he : e ∈ κ.val) :
      ∀ g : A, e ≠ g.val ∧ e ≠ oppositeCandidateEdge G r hm i (f g) := by
    intro a
    have hq := (Finset.mem_sdiff.mp κ.property).1
    have hTmp : pair a ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hne : κ.val ≠ pair a := fun h => (Finset.mem_sdiff.mp κ.property).2 (h.symm ▸ hTmp)
    have hDis := Finset.disjoint_left.mp (p.disjoint hq (hPairs a) hne) he
    exact ⟨fun h => hDis (h.symm ▸ Finset.mem_insert_self _ _),
      fun h => hDis (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hSmall (κ : U) : (forbidden κ.val).card ≤ D := by
    have hκ := (Finset.mem_sdiff.mp κ.property).1
    obtain ⟨e, he⟩ := p.nonempty _ hκ
    have heI := p.subset _ hκ he
    have hn := hNotPair κ e he
    have heS := (hS e).mpr ⟨heI, hn⟩
    have he' : κ.val = ({e} : Finset (Edge G)) := by
      by_contra hh
      exact Finset.disjoint_left.mp (p.disjoint hκ heS hh) he (Finset.mem_singleton_self _)
    have hne : e ∉ A := fun h => (hn ⟨e, h⟩).1 rfl
    rw [he']
    exact oddOne_forbidden_prescribed_le G r hd hmax hm hi hZero exterior heI hne
  let used := (Finset.univ : Finset A).image f
  let unusedCandidates := (Finset.univ : Finset K) \ used
  have hUnusedCard : D ≤ unusedCandidates.card := by
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
    have hA := extraEdges_card_lt G r hd hmax
    have hK := oppositePairCandidates_card_lower G r hd i
    have hused : used.card ≤ A.card := Finset.card_image_le.trans_eq (by simp)
    have hEq : (unusedCandidates.card : ℝ) + used.card = (oppositePairCandidates G r i).card := by
      have he' : unusedCandidates.card + used.card = (oppositePairCandidates G r i).card := by
        simpa only [Finset.card_univ, Fintype.card_coe] using hcard
      exact_mod_cast he'
    have hused' : (used.card : ℝ) ≤ (extraEdges G r).card := by exact_mod_cast hused
    have hmul := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    have hR : (D : ℝ) ≤ unusedCandidates.card := by
      norm_num [u₀] at hA hmul
      nlinarith only [hA, hK, hEq, hused', hmul, sq_nonneg (D : ℝ)]
    exact_mod_cast hR
  have hZmember (a : unusedCandidates) : ({g a.val} : Finset (Edge G)) ∈ U := by
    apply Finset.mem_sdiff.mpr
    constructor
    · apply (hS _).mpr
      refine ⟨edge_mem_interior_of_endpoint G r (Sym2.mem_mk_left _ _)
        (original_mem_core G r (Finset.mem_product.mp a.val.property).1), fun e => ⟨?_, ?_⟩⟩
      · exact (hSafe e a.val).symm
      · intro he
        have he' := oppositeCandidateEdge_injective G r hm i he
        exact (Finset.mem_sdiff.mp a.property).2
          (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, he'.symm⟩)
    · intro h
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
      have hne := hSafe e (f e)
      have h₂ : (pair e).card = 2 := Finset.card_pair hne
      rw [he, Finset.card_singleton] at h₂
      omega
  let zOf (a : unusedCandidates) : U := ⟨{g a.val}, hZmember a⟩
  let Z := unusedCandidates.attach.image zOf
  have hZinj : Function.Injective zOf := by
    intro a b h
    have hEdge : g a.val = g b.val := Finset.singleton_inj.mp (congrArg Subtype.val h)
    exact Subtype.ext (oppositeCandidateEdge_injective G r hm i hEdge)
  have hZCard : D ≤ Z.card := by
    change D ≤ (unusedCandidates.attach.image zOf).card
    rw [Finset.card_image_of_injective _ hZinj, Finset.card_attach]
    exact hUnusedCard
  have hZ (κ : U) (hκ : κ ∈ Z) : forbidden κ.val = ∅ := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hκ
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp a.val.property
    exact zeroDeficit_pair_forbidden_empty G r hd hmax hm exterior
      (hZero _ (hIndices i).1) (hZero _ (hIndices i).2) rfl
      (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb)
  let palette : Finset (Fin (paletteSize D)) := Finset.univ
  let unused := palette \ T.attach.image pre
  have hHall (Q : Finset U) (hQ : Q.Nonempty) :
      T.card + Q.card + (commonForbidden unused (fun κ : U => forbidden κ.val) Q).card ≤
        palette.card := by
    let B := commonForbidden unused (fun κ : U => forbidden κ.val) Q
    have hCards : U.card + T.card = p.classes.card := Finset.card_sdiff_add_card_eq_card hTsub
    have hQCard : Q.card ≤ U.card := by simpa using Finset.card_le_univ Q
    have hPal : palette.card = paletteSize D := by simp [palette]
    change T.card + Q.card + B.card ≤ palette.card
    by_cases hHit : (Q ∩ Z).Nonempty
    · obtain ⟨κ, hκ⟩ := hHit
      obtain ⟨hκQ, hκZ⟩ := Finset.mem_inter.mp hκ
      have hB : B = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        have h := (mem_commonForbidden.mp hc).2 κ hκQ
        simp [hZ κ hκZ] at h
      rw [hB, Finset.card_empty]
      omega
    · have hDis : Disjoint Q Z := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hHit)
      have hQZ : Q.card + Z.card ≤ U.card := by
        rw [← Finset.card_union_of_disjoint hDis]
        simpa using Finset.card_le_univ (Q ∪ Z)
      obtain ⟨κ, hκ⟩ := hQ
      have hsub : B ⊆ forbidden κ.val := fun c hc => (mem_commonForbidden.mp hc).2 κ hκ
      have hB := (Finset.card_le_card hsub).trans (hSmall κ)
      omega
  obtain ⟨assign, hInj, hAvoid, _⟩ := assignClassesAfterPrecolouring hTsub palette forbidden pre
    hpreInj (fun κ => ⟨Finset.mem_univ _, hpre κ⟩) hHall
  exact colour_from_class_assignment G r p exterior hExterior assign hInj (fun κ => (hAvoid κ).2)

end EN.Extension
end
end

/- EN.Extension.OddThreePartition -/
section
/- EN.Extension.ExteriorLift -/
section
/- Transporting the partial colouring through the induced exterior graphs. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} (G : SimpleGraph V)

/-- An edge whose endpoints are in S has a unique lift to the induced graph. -/
theorem exists_induced_edge_lift (S : Set V) (e : Edge G) (he : ∀ v ∈ e.val, v ∈ S) :
    ∃ f : Edge (G.induce S), (SimpleGraph.Embedding.induce (G := G) S).mapEdgeSet f = e := by
  obtain ⟨⟨x, y⟩, hxy⟩ := e
  let x' : S := ⟨x, he _ (Sym2.mem_mk_left _ _)⟩
  let y' : S := ⟨y, he _ (Sym2.mem_mk_right _ _)⟩
  have h : (G.induce S).Adj x' y' := G.mem_edgeSet.mp hxy
  exact ⟨⟨s(x', y'), (G.induce S).mem_edgeSet.mpr h⟩, rfl⟩

/-- Lift a host edge with both endpoints in the induced vertex set. -/
noncomputable def inducedEdgeLift (S : Set V) (e : Edge G) (he : ∀ v ∈ e.val, v ∈ S) :
    Edge (G.induce S) := (exists_induced_edge_lift G S e he).choose

theorem map_inducedEdgeLift (S : Set V) (e : Edge G) (he : ∀ v ∈ e.val, v ∈ S) :
    (SimpleGraph.Embedding.induce (G := G) S).mapEdgeSet (inducedEdgeLift G S e he) = e :=
  (exists_induced_edge_lift G S e he).choose_spec

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The vertex set of the graph precoloured before any enlargement. -/
def initialExteriorSet : Set V := {v | v ∉ regionVertices G r ∧ v ∉ nearRegionVertices G r}

/-- Every vertex of the initially coloured graph lies outside the enlarged core. -/
theorem initialExteriorSet_subset (x : V) (hx : x ∈ initialExteriorSet G r) :
    x ∉ enlargedRegionVertices G r := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
  rcases Finset.mem_union.mp hi with hp | hC
  · exact hx.1 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩)
  · exact hx.2 (newVertices_subset_nearRegion G r (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    hC⟩))

/-- Extend the colouring of G − (P ∪ U) to a strong colouring of G − R,
viewed as a partial colouring on edges of the host graph. -/
theorem exterior_colouring_of_initial (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (colour : Edge (G.induce (initialExteriorSet G r)) → Fin (paletteSize D))
    (hColour : IsStrongEdgeColouring (G.induce (initialExteriorSet G r)) colour) :
    ∃ exterior : Edge G → Fin (paletteSize D),
      (∀ e f, ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e →
        ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) f →
        Conflict G e f → exterior e ≠ exterior f) ∧
      ∀ e, exterior ((SimpleGraph.Embedding.induce (G := G) (initialExteriorSet G r)).mapEdgeSet
        e) =
        colour e := by
  classical
  let P := initialExteriorSet G r
  let S : Set V := {v | v ∉ enlargedRegionVertices G r}
  let J := G.induce S
  let jmap := (SimpleGraph.Embedding.induce (G := G) S).mapEdgeSet
  let pmap := (SimpleGraph.Embedding.induce (G := G) P).mapEdgeSet
  let New (e : Edge J) := ∃ v ∈ e.val, v.val ∈ nearRegionVertices G r
  have hPos : 0 < paletteSize D := by
    have h : 0 < D := by omega
    unfold paletteSize
    positivity
  let default : Fin (paletteSize D) := ⟨0, hPos⟩
  have hcut (e : Edge J) (h : ¬New e) : ∀ v ∈ (jmap e).val, v ∈ P := by
    intro v hv
    have hv' : v ∈ e.val.map Subtype.val := hv
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hv'
    exact ⟨fun hP => w.property (regionVertices_subset_enlarged G r hP),
      fun hU => h ⟨w, hw, hU⟩⟩
  let d (e : Edge J) := if h : ¬New e then
    colour (inducedEdgeLift G P (jmap e) (hcut e h)) else default
  have hPartial (e f : Edge J) (he : ¬New e) (hf : ¬New f) (h : Conflict J e f) :
      d e ≠ d f := by
    have hG := (conflict_mapEdgeSet_iff G J (SimpleGraph.Embedding.induce (G := G) S) e f).mpr h
    let e₀ := inducedEdgeLift G P (jmap e) (hcut e he)
    let f₀ := inducedEdgeLift G P (jmap f) (hcut f hf)
    have he₀ : pmap e₀ = jmap e := map_inducedEdgeLift G P _ _
    have hf₀ : pmap f₀ = jmap f := map_inducedEdgeLift G P _ _
    have hP := (conflict_mapEdgeSet_iff G (G.induce P)
      (SimpleGraph.Embedding.induce (G := G) P) e₀ f₀).mp (by rwa [he₀, hf₀])
    simpa only [d, dite_eq_left he, dite_eq_left hf] using hColour e₀ f₀ hP
  obtain ⟨c, hc, hkeep⟩ := colour_exterior G r hD hmax d hPartial
  have hOutside (e : Edge G) (h : ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e) :
      ∀ v ∈ e.val, v ∈ S := fun v hv hvR => h ⟨v, hv, hvR⟩
  let exterior (e : Edge G) := if h : ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) e
    then c (inducedEdgeLift G S e (hOutside e h)) else default
  refine ⟨exterior, ?_, ?_⟩
  · intro e f he hf h
    let e' := inducedEdgeLift G S e (hOutside e he)
    let f' := inducedEdgeLift G S f (hOutside f hf)
    have hE : jmap e' = e := map_inducedEdgeLift G S _ _
    have hF : jmap f' = f := map_inducedEdgeLift G S _ _
    have hJ := (conflict_mapEdgeSet_iff G J (SimpleGraph.Embedding.induce (G := G) S) e' f').mp
      (by rwa [hE, hF])
    simpa only [exterior, dite_eq_left he, dite_eq_left hf] using hc e' f' hJ
  · intro e
    have hOut : ¬MeetsVertexSet G (enlargedRegionVertices G r : Set V) (pmap e) := by
      rintro ⟨v, hv, hR⟩
      have hv' : v ∈ e.val.map Subtype.val := hv
      obtain ⟨w, _, rfl⟩ := Sym2.mem_map.mp hv'
      exact initialExteriorSet_subset G r w.val w.property hR
    let e' := inducedEdgeLift G S (pmap e) (hOutside (pmap e) hOut)
    have hLift : jmap e' = pmap e := map_inducedEdgeLift G S _ _
    have hNew : ¬New e' := by
      rintro ⟨v, hv, hU⟩
      have h : v.val ∈ (jmap e').val := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
      rw [hLift] at h
      have hv' : v.val ∈ e.val.map Subtype.val := h
      obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp hv'
      exact w.property.2 (hw.symm ▸ hU)
    have hInit : inducedEdgeLift G P (jmap e') (hcut e' hNew) = e := by
      apply (SimpleGraph.Embedding.induce (G := G) P).mapEdgeSet.injective
      exact (map_inducedEdgeLift G P _ _).trans hLift
    change exterior (pmap e) = colour e
    unfold exterior
    rw [dite_eq_left hOut]
    change c e' = colour e
    rw [hkeep e' hNew]
    simp only [d, dite_eq_left hNew, hInit]

end EN.Extension
end

/- EN.Extension.UniqueExtraEdges -/
section
/- Unique neighbours and exterior exclusions for the odd case in Section 7.5. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- A vertex in a part of deficit one has at most one extra neighbour. -/
theorem extraNeighbor_unique_of_deficit_one (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} (hi : partDeficit (enlargedSize G r) D i = 1) {v : V}
    (hv : v ∈ enlargedPart G r i) {x y : V}
    (hx : G.Adj v x) (hy : G.Adj v y)
    (hxP : x ∉ prescribedParts (enlargedPart G r) i)
    (hyP : y ∉ prescribedParts (enlargedPart G r) i) : x = y := by
  have h := extraDegree_le_of_noMissing G r hD hmax hm hv
  rw [hi] at h
  have hcard : (G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card ≤ 1 := by
    exact_mod_cast h
  exact Finset.card_le_one_iff.mp hcard
    (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hx, hxP⟩)
    (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hy, hyP⟩)

/-- Vertices in a part outside the two prescribed sides are outside their union. -/
theorem not_mem_prescribed_of_nonconsecutive (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {i j : Fin 5} (hj : j ∉ cycleSides i) {x : V} (hx : x ∈ enlargedPart G r j) :
    x ∉ prescribedParts (enlargedPart G r) i := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · have hne : j ≠ i - 1 := fun he => hj (by rw [he]; simp [cycleSides])
    exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hne) hx h
  · have hne : j ≠ i + 1 := fun he => hj (by rw [he]; simp [cycleSides])
    exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hne) hx h

/-- A vertex with its only extra neighbour inside the core has no exterior
neighbour. -/
theorem no_exterior_after_unique_extra (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} (hi : partDeficit (enlargedSize G r) D i = 1)
    {x y : V} (hx : x ∈ enlargedPart G r i)
    (hy : y ∈ enlargedRegionVertices G r) (hxy : G.Adj x y)
    (hyP : y ∉ prescribedParts (enlargedPart G r) i) :
    G.neighborFinset x ∩ (Finset.univ \ enlargedRegionVertices G r) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hvN, hvE⟩ := Finset.mem_inter.mp hv
  have hvR := (Finset.mem_sdiff.mp hvE).2
  have hvP : v ∉ prescribedParts (enlargedPart G r) i := by
    intro h
    apply hvR
    rcases Finset.mem_union.mp h with h | h <;> exact enlarged_mem_core G r h
  have he := extraNeighbor_unique_of_deficit_one G r hD hmax hm hi hx
    ((G.mem_neighborFinset _ _).mp hvN) hxy hvP hyP
  exact hvR (he.symm ▸ hy)

end EN.Extension
end

/- EN.Extension.OddThreeHeavy -/
section
/- Heavy parts in the last odd-degree case. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The exterior vertices at which some enlarged part is heavy. -/
noncomputable def heavyExteriorVertices : Finset V := by
  classical
  exact (Finset.univ \ enlargedRegionVertices G r).filter fun x => ∃ i, HeavyPart G r x i

/-- An exterior vertex can be heavy only on a marked part. -/
theorem heavyPart_deficit_one (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i : Fin 5, partDeficit (enlargedSize G r) D i = 0 ∨
      partDeficit (enlargedSize G r) D i = 1)
    {x : V} (hx : x ∉ enlargedRegionVertices G r) {i : Fin 5} (hi : HeavyPart G r x i) :
    partDeficit (enlargedSize G r) D i = 1 := by
  rcases hProfile i with h | h
  · exfalso
    have hp := enlargedPart_card_lower G r i
    have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have hCard : (0 : ℝ) < ((enlargedPart G r i).card : ℝ) :=
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 10 ^ 8) hd).trans_le hp
    have hNbr : (0 : ℝ) < ((G.neighborFinset x ∩ enlargedPart G r i).card : ℝ) :=
      (mul_pos (by norm_num : (0 : ℝ) < 995 / 1000) hCard).trans_le hi
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hNbr)
    obtain ⟨hN, hV⟩ := Finset.mem_inter.mp hv
    have hs := zeroDeficit_exteriorNeighbors_empty G r hD hmax hm h hV
    have hv' : x ∈ G.neighborFinset v ∩ (Finset.univ \ enlargedRegionVertices G r) :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hN).symm,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
    rw [hs] at hv'
    exact Finset.notMem_empty _ hv'
  · exact h

/-- Two distinct exterior vertices cannot both be heavy on the same marked part. -/
theorem heavyPart_exterior_unique (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i : Fin 5} (hδ : partDeficit (enlargedSize G r) D i = 1)
    {x y : V} (hx : x ∉ enlargedRegionVertices G r) (hy : y ∉ enlargedRegionVertices G r)
    (hX : HeavyPart G r x i) (hY : HeavyPart G r y i) : x = y := by
  by_contra hne
  let A := G.neighborFinset x ∩ enlargedPart G r i
  let B := G.neighborFinset y ∩ enlargedPart G r i
  have hSide (v : V) (hv : v ∉ enlargedRegionVertices G r) :
      v ∉ prescribedParts (enlargedPart G r) i := by
    intro h
    apply hv
    rcases Finset.mem_union.mp h with h | h <;> exact enlarged_mem_core G r h
  have hDis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨hN, hV⟩ := Finset.mem_inter.mp hvA
    have hA := ((G.mem_neighborFinset _ _).mp hN).symm
    have hB := ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hvB).1).symm
    exact hne (extraNeighbor_unique_of_deficit_one G r hD hmax hm hδ hV
      hA hB (hSide x hx) (hSide y hy))
  have hc : A.card + B.card ≤ (enlargedPart G r i).card := by
    rw [← Finset.card_union_of_disjoint hDis]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right)
  have hcard : (A.card : ℝ) + B.card ≤ (enlargedPart G r i).card := by exact_mod_cast hc
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hp := enlargedPart_card_lower G r i
  change (995 / 1000 : ℝ) * (enlargedPart G r i).card ≤ A.card at hX
  change (995 / 1000 : ℝ) * (enlargedPart G r i).card ≤ B.card at hY
  norm_num at hp
  linarith only [hX, hY, hcard, hp, hd]

/-- At most three exterior vertices have a heavy part in the remaining T=3 case. -/
theorem heavyExteriorVertices_card_le_three (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3)
    (hProfile : ∀ i : Fin 5, partDeficit (enlargedSize G r) D i = 0 ∨
      partDeficit (enlargedSize G r) D i = 1) :
    (heavyExteriorVertices G r).card ≤ 3 := by
  classical
  let H := heavyExteriorVertices G r
  let δ := partDeficit (enlargedSize G r) D
  let M := Finset.univ.filter fun i : Fin 5 => δ i = 1
  have hM : M.card = 3 := by
    have h : (M.card : ℝ) = ∑ i : Fin 5, δ i := by
      unfold M
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      rcases hProfile i with hi | hi
      · simp [δ, hi]
      · simp [δ, hi]
    exact_mod_cast h.trans hT
  have hx (x : H) : x.val ∉ enlargedRegionVertices G r ∧ ∃ i, HeavyPart G r x.val i := by
    unfold H heavyExteriorVertices at x
    exact ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp x.property).1).2,
      (Finset.mem_filter.mp x.property).2⟩
  let f (x : H) := (hx x).2.choose
  have hF (x : H) : HeavyPart G r x.val (f x) := (hx x).2.choose_spec
  have hδ (x : H) : δ (f x) = 1 := heavyPart_deficit_one G r hD hmax hm hProfile (hx x).1 (hF x)
  have hInj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact heavyPart_exterior_unique G r hD hmax hm (hδ x) (hx x).1 (hx y).1
      (hF x) (h.symm ▸ hF y)
  have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset H)) (t := M)
    f (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ x⟩) hInj.injOn
  simpa only [Finset.card_univ, Fintype.card_coe, hM] using hle

end EN.Extension
end

/- EN.Extension.OddThreeReuse -/
section
/- The capacity-sensitive selection of distinct prescribed edges in Section 7.4. -/

namespace EN.Extension

open scoped BigOperators

/-- Choose an unordered pair for each request, with its endpoints from the two
specified disjoint candidate sets. Each vertex may be used at most cap times. -/
theorem chooseDistinctPairsWithCapacity {V K : Type*} [DecidableEq V]
    [Nonempty V] (requests : Finset K) (left right : K → Finset V)
    (cap budget : ℕ) (hcap : 0 < cap) (hbudget : 2 * requests.card ≤ budget * cap)
    (hd : ∀ j ∈ requests, Disjoint (left j) (right j))
    (hl : ∀ j ∈ requests, budget < (left j).card)
    (hr : ∀ j ∈ requests, budget + cap < (right j).card) :
    ∃ a b : K → V,
      (∀ j ∈ requests, a j ∈ left j ∧ b j ∈ right j) ∧
      Set.InjOn (fun j => s(a j, b j)) (requests : Set K) ∧
      ∀ v, pairEndpointUses requests a b v ≤ cap := by
  classical
  induction requests using Finset.induction_on with
  | empty =>
    let a : K → V := fun _ => Classical.choice ‹Nonempty V›
    exact ⟨a, a, by simp, by simp [Set.InjOn], by simp [pairEndpointUses]⟩
  | @insert j done hj ih =>
    have hsub : done ⊆ insert j done := Finset.subset_insert _ _
    obtain ⟨a, b, hmem, hinj, huses⟩ := ih
      ((Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hbudget)
      (fun i hi => hd i (hsub hi)) (fun i hi => hl i (hsub hi))
      (fun i hi => hr i (hsub hi))
    let used := done.image a ∪ done.image b
    let full := used.filter (fun v => cap ≤ pairEndpointUses done a b v)
    have memFull {v : V} (hv : cap ≤ pairEndpointUses done a b v) : v ∈ full := by
      refine Finset.mem_filter.mpr ⟨?_, hv⟩
      by_contra outside
      have unused (f : K → V) (hf : done.image f ⊆ used) :
          (done.filter fun i => f i = v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hin, rfl⟩ := Finset.mem_filter.mp hi
        exact outside (hf (Finset.mem_image_of_mem f hin))
      rw [pairEndpointUses,
        unused a Finset.subset_union_left, unused b Finset.subset_union_right] at hv
      simp only [Finset.card_empty, Nat.zero_add, Nat.le_zero] at hv
      exact (Nat.ne_of_gt hcap) hv
    have hf₀ : full.card * cap ≤ budget * cap :=
      (fullPairEndpoints_mul_le_of_image_subset done a b used
        Finset.subset_union_left Finset.subset_union_right cap).trans
        ((Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hbudget)
    have hfull : full.card ≤ budget := Nat.le_of_mul_le_mul_right hf₀ hcap
    have hj' : j ∈ insert j done := Finset.mem_insert_self _ _
    obtain ⟨x, hx, hxf⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (hfull.trans_lt (hl j hj'))
    let avoid := full ∪ reusedNeighbors done a b x
    have hav : avoid.card ≤ budget + cap :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add hfull ((reusedNeighbors_card_le done a b x).trans (huses x)))
    obtain ⟨y, hy, hyf⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (hav.trans_lt (hr j hj'))
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hd j hj') hx (h ▸ hy)
    have hltx : pairEndpointUses done a b x < cap := by
      apply lt_of_not_ge
      exact fun h => hxf (memFull h)
    have hlty : pairEndpointUses done a b y < cap := by
      apply lt_of_not_ge
      exact fun h => hyf (Finset.mem_union_left _ (memFull h))
    have hnew (i : K) (hi : i ∈ done) : s(x, y) ≠ s(a i, b i) := fun h =>
      hyf (Finset.mem_union_right _ (mem_reusedNeighbors_of_eq done a b hi h))
    refine ⟨Function.update a j x, Function.update b j y, ?_, ?_,
      pairEndpointUses_update_insert_le done hj a b cap huses hxy hltx hlty⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [Function.update_self] using And.intro hx hy
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      simpa only [Function.update_of_ne hne] using hmem i hi
    · intro i hi i' hi' he
      change i ∈ insert j done at hi
      change i' ∈ insert j done at hi'
      by_cases h : i = j
      · by_cases h' : i' = j
        · exact h.trans h'.symm
        · exfalso
          exact hnew i' ((Finset.mem_insert.mp hi').resolve_left h')
            (by simpa only [h, Function.update_self, Function.update_of_ne h'] using he)
      · by_cases h' : i' = j
        · exfalso
          exact hnew i ((Finset.mem_insert.mp hi).resolve_left h)
            (by simpa only [h', Function.update_self, Function.update_of_ne h] using he.symm)
        · exact hinj ((Finset.mem_insert.mp hi).resolve_left h)
            ((Finset.mem_insert.mp hi').resolve_left h')
            (by simpa only [Function.update_of_ne h, Function.update_of_ne h'] using he)

end EN.Extension
end

/- EN.Extension.OddThreeCore -/
section
/- Edges of a missing-pair-free core with three unit deficits. -/

namespace EN.Extension

open EN.Stability
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

private theorem extraEdgesAt_card' (i : Fin 5) (v : V) :
    (extraEdgesAt G r i v).card = (G.neighborFinset v \ prescribedParts (enlargedPart G r) i).card
      := by
  simp [extraEdgesAt]

/-- In the last odd case there are at most 1.51D extra edges. -/
theorem oddThree_extraEdges_card_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3) :
    ((extraEdges G r).card : ℝ) ≤ (151 / 100 : ℝ) * D := by
  let δ := partDeficit (enlargedSize G r) D
  have hA : (extraEdges G r).card ≤
      ∑ i : Fin 5, ∑ v ∈ enlargedPart G r i, (extraEdgesAt G r i v).card := by
    unfold extraEdges
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
  have hA' : ((extraEdges G r).card : ℝ) ≤
      ∑ i : Fin 5, ∑ v ∈ enlargedPart G r i, ((extraEdgesAt G r i v).card : ℝ) := by
    exact_mod_cast hA
  have hD₀ : (0 : ℝ) ≤ D := by positivity
  calc
    _ ≤ _ := hA'
    _ ≤ ∑ i : Fin 5, ((enlargedPart G r i).card : ℝ) * δ i := by
      apply Finset.sum_le_sum
      intro i _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro v hv
      rw [extraEdgesAt_card' G r]
      exact extraDegree_le_of_noMissing G r hD hmax hm hv
    _ ≤ ∑ i : Fin 5, ((501 / 1000 : ℝ) * D) * δ i := by
      apply Finset.sum_le_sum
      intro i _
      have hsize := enlargedPart_card_upper G r hD hmax i
      have hi : ((enlargedPart G r i).card : ℝ) ≤ (501 / 1000 : ℝ) * D := by
        norm_num at hsize
        linarith
      exact mul_le_mul_of_nonneg_right hi (deficit_nonnegative_of_noMissing G r hD hmax hm i)
    _ ≤ _ := by
      rw [← Finset.mul_sum, show (∑ i, δ i) = 3 from hT]
      linarith

/-- An extra edge has an endpoint in a part of deficit one. -/
theorem oddThree_extra_origin (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i =
      1)
    {e : Edge G} (he : e ∈ extraEdges G r) :
    ∃ i : Fin 5, ∃ v ∈ enlargedPart G r i, ∃ x,
      partDeficit (enlargedSize G r) D i = 1 ∧ e.val = s(v, x) ∧
      G.Adj v x ∧ x ∉ prescribedParts (enlargedPart G r) i := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  obtain ⟨v, hv, he⟩ := Finset.mem_biUnion.mp hi
  unfold extraEdgesAt at he
  obtain ⟨x, _, hx⟩ := Finset.mem_map.mp he
  have hp : x.val ∈ G.neighborFinset v \ prescribedParts (enlargedPart G r) i := x.property
  obtain ⟨hN, hP⟩ := Finset.mem_sdiff.mp hp
  have hδ : partDeficit (enlargedSize G r) D i = 1 := by
    rcases hProfile i with h0 | h1
    · exact (hP (neighbors_subset_prescribed_of_zeroDeficit G r hD hmax hm h0 hv hN)).elim
    · exact h1
  exact ⟨i, v, hv, x.val, hδ, (congrArg Subtype.val hx).symm, (G.mem_neighborFinset _ _).mp hN, hP⟩

/-- The extra edges for which a prescribed edge is to be reused. -/
noncomputable def oddThreeRequests : Finset (Edge G) := by
  classical
  exact (extraEdges G r).filter fun e =>
    ∃ i : Fin 5, ∃ v ∈ enlargedPart G r i, ∃ x,
      e.val = s(v, x) ∧ x ∉ enlargedRegionVertices G r ∧
        ¬HeavyPart G r x (i - 2) ∧ ¬HeavyPart G r x (i + 2)

/-- The witness specifying the two candidate parts for a reuse request. -/
theorem oddThree_request_spec (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i =
      1)
    {e : Edge G} (he : e ∈ oddThreeRequests G r) :
    ∃ i : Fin 5, ∃ v ∈ enlargedPart G r i, ∃ x,
      partDeficit (enlargedSize G r) D i = 1 ∧ e.val = s(v, x) ∧ G.Adj v x ∧
      (x ∈ enlargedPart G r i ∨
        (x ∉ enlargedRegionVertices G r ∧ ¬HeavyPart G r x (i - 2) ∧ ¬HeavyPart G r x (i + 2)))
          := by
  classical
  unfold oddThreeRequests at he
  obtain ⟨_, i, v, hv, x, he, hx⟩ := Finset.mem_filter.mp he
  have ha : G.Adj v x := G.mem_edgeSet.mp (he ▸ e.property)
  have hn : x ∉ prescribedParts (enlargedPart G r) i := by
    intro hP
    exact hx.1 (by
      rcases Finset.mem_union.mp hP with h' | h' <;> exact enlarged_mem_core G r h')
  have hδ : partDeficit (enlargedSize G r) D i = 1 := by
    rcases hProfile i with h0 | h1
    · exact (hn (neighbors_subset_prescribed_of_zeroDeficit G r hD hmax hm h0 hv
        ((G.mem_neighborFinset _ _).mpr ha))).elim
    · exact h1
  exact ⟨i, v, hv, x, hδ, he, ha, Or.inr hx⟩

end EN.Extension
end

/- EN.Extension.OddThreePairing -/
section
/- Pairing an eligible extra edge to a prescribed edge in the last odd case. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- Eligible vertices of one part for completing an odd-case edge request. -/
noncomputable def oddCandidates (x : V) (j : Fin 5) : Finset V := by
  classical
  exact if x ∈ enlargedRegionVertices G r then enlargedPart G r j
    else enlargedPart G r j \ G.neighborFinset x

private theorem oddCandidates_subset (x : V) (j : Fin 5) :
    oddCandidates G r x j ⊆ enlargedPart G r j := by
  classical
  unfold oddCandidates
  split
  · exact le_rfl
  · exact Finset.sdiff_subset

private theorem oddCandidates_card_lower (hD : 0 < D) (x : V) (j : Fin 5)
    (h : x ∈ enlargedRegionVertices G r ∨ ¬HeavyPart G r x j) :
    (24 / 10000 : ℝ) * D < ((oddCandidates G r x j).card : ℝ) := by
  classical
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hsz := enlargedPart_card_lower G r j
  unfold oddCandidates
  split
  · norm_num at hsz
    linarith
  next hn =>
    have hlt := lt_of_not_ge (h.resolve_left hn)
    unfold HeavyPart at *
    have heq := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left (s₁ := enlargedPart G r j) (s₂ := G.neighborFinset x))
    rw [Finset.sdiff_inter_self_left, Finset.inter_comm] at heq
    have heq' : (((enlargedPart G r j \ G.neighborFinset x).card : ℕ) : ℝ) +
      ((G.neighborFinset x ∩ enlargedPart G r j).card : ℝ) = (enlargedPart G r j).card := by
      exact_mod_cast heq
    norm_num at hsz hlt ⊢
    linarith

private theorem oppositeIndices (i : Fin 5) :
    i ≠ i - 2 ∧ i ≠ i + 2 ∧ i - 2 ≠ i + 2 ∧
      i - 2 ∉ cycleSides i ∧ i + 2 ∉ cycleSides i ∧ (i + 2) + 1 = i - 2 :=
  (by decide : ∀ i : Fin 5, i ≠ i - 2 ∧ i ≠ i + 2 ∧ i - 2 ≠ i + 2 ∧
    i - 2 ∉ cycleSides i ∧ i + 2 ∉ cycleSides i ∧ (i + 2) + 1 = i - 2) i

private theorem oddCandidate_separation (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    {i j : Fin 5} (hne : i ≠ j) (hs : j ∉ cycleSides i)
    (hδ : partDeficit (enlargedSize G r) D i = 1)
    {v x a : V} (hv : v ∈ enlargedPart G r i) (hAdj : G.Adj v x)
    (hx : x ∈ enlargedPart G r i ∨ x ∉ enlargedRegionVertices G r)
    (ha : a ∈ oddCandidates G r x j) :
    (v ≠ a ∧ ¬G.Adj v a) ∧ (x ≠ a ∧ ¬G.Adj x a) := by
  classical
  have haR := oddCandidates_subset G r x j ha
  have hva : v ≠ a := fun he => Finset.disjoint_left.mp
    (enlargedPart_disjoint G r hD hmax hne) hv (he.symm ▸ haR)
  have hxa : x ≠ a := by
    intro he
    rcases hx with hxi | hxo
    · exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hne) hxi (he.symm ▸ haR)
    · exact hxo (he.symm ▸ enlarged_mem_core G r haR)
  have haP := not_mem_prescribed_of_nonconsecutive G r hD hmax hs haR
  have hSelf : i ∉ cycleSides i := (by decide : ∀ k : Fin 5, k ∉ cycleSides k) i
  refine ⟨⟨hva, ?_⟩, ⟨hxa, ?_⟩⟩
  · intro h
    have hxP : x ∉ prescribedParts (enlargedPart G r) i := by
      rcases hx with hxi | hxo
      · exact not_mem_prescribed_of_nonconsecutive G r hD hmax hSelf hxi
      · intro hp
        apply hxo
        rcases Finset.mem_union.mp hp with hp | hp <;> exact enlarged_mem_core G r hp
    exact hxa (extraNeighbor_unique_of_deficit_one G r hD hmax hm hδ hv hAdj h hxP haP)
  · intro h
    rcases hx with hxi | hxo
    · exact hva (extraNeighbor_unique_of_deficit_one G r hD hmax hm hδ hxi hAdj.symm h
        (not_mem_prescribed_of_nonconsecutive G r hD hmax hSelf hv) haP)
    · unfold oddCandidates at ha
      rw [ite_eq_right hxo] at ha
      exact (Finset.mem_sdiff.mp ha).2 ((G.mem_neighborFinset _ _).mpr h)

/-- The reuse map is injective and uses each vertex at most 10,000 times. -/
theorem oddThree_choose_reused_edges (hD : 10 ^ 12 ≤ D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hT : totalDeficit (enlargedSize G r) D = 3)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i =
      1) :
    ∃ f : ↥(oddThreeRequests G r) → Edge G,
      Function.Injective f ∧
      (∀ e, f e ∈ presentPrescribedEdges G r ∧ ¬Conflict G e.val (f e)) ∧
      ∀ v, (Finset.univ.filter (fun e : ↥(oddThreeRequests G r) => v ∈ (f e).val)).card ≤ 10000
        := by
  classical
  let Q := ↥(oddThreeRequests G r)
  have hd : 0 < D := by omega
  have hd' : (10 : ℝ) ^ 12 ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hd
  choose i v hv x hδ hed hAdj hx using
    fun e : Q => oddThree_request_spec G r hd hmax hm hProfile e.property
  let A (e : Q) := oddCandidates G r (x e) (i e - 2)
  let B (e : Q) := oddCandidates G r (x e) (i e + 2)
  have hA (e : Q) : (24 / 10000 : ℝ) * D < ((A e).card : ℝ) := by
    apply oddCandidates_card_lower G r hd
    rcases hx e with h | h
    · exact Or.inl (enlarged_mem_core G r h)
    · exact Or.inr h.2.1
  have hB (e : Q) : (24 / 10000 : ℝ) * D < ((B e).card : ℝ) := by
    apply oddCandidates_card_lower G r hd
    rcases hx e with h | h
    · exact Or.inl (enlarged_mem_core G r h)
    · exact Or.inr h.2.2
  have hDis : ∀ e : Q, Disjoint (A e) (B e) := fun e =>
    (enlargedPart_disjoint G r hd hmax (oppositeIndices (i e)).2.2.1).mono
      (oddCandidates_subset G r _ _) (oddCandidates_subset G r _ _)
  have hQ : ((Fintype.card Q : ℕ) : ℝ) ≤ (151 / 100 : ℝ) * D := by
    rw [Fintype.card_coe]
    apply le_trans _ (oddThree_extraEdges_card_le G r hd hmax hm hT)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hb : 2 * Fintype.card Q ≤ D / 3000 * 10000 := by
    have hf : (D : ℝ) ≤ 3000 * ((D / 3000 : ℕ) : ℝ) + 3000 := by
      exact_mod_cast (show D ≤ 3000 * (D / 3000) + 3000 by omega)
    exact_mod_cast (show (2 : ℝ) * Fintype.card Q ≤ ((D / 3000 : ℕ) : ℝ) * 10000 by
      linarith only [hQ, hf, hd'])
  have hb' : ((D / 3000 : ℕ) : ℝ) + 10000 ≤ (24 / 10000 : ℝ) * D := by
    have hf : (3000 : ℝ) * ((D / 3000 : ℕ) : ℝ) ≤ D := by
      exact_mod_cast (show 3000 * (D / 3000) ≤ D by omega)
    linarith only [hf, hd']
  have hsize : (0 : ℝ) < ((enlargedPart G r 0).card : ℝ) :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 10 ^ 8) hDpos).trans_le
      (enlargedPart_card_lower G r 0)
  have hNonempty : Nonempty V := by
    obtain ⟨a, _⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hsize)
    exact ⟨a⟩
  obtain ⟨a, b, hmem, hinj, hcap⟩ :=
    chooseDistinctPairsWithCapacity (Finset.univ : Finset Q) A B 10000 (D / 3000) (by decide)
      (by simpa using hb) (fun e _ => hDis e)
      (fun e _ => by exact_mod_cast (show ((D / 3000 : ℕ) : ℝ) < ((A e).card : ℝ) by
        linarith only [hb', hA e]))
      (fun e _ => by exact_mod_cast (hb'.trans_lt (hB e)))
  have ha (e : Q) : a e ∈ enlargedPart G r (i e - 2) :=
    oddCandidates_subset G r _ _ (hmem e (Finset.mem_univ _)).1
  have hbR (e : Q) : b e ∈ enlargedPart G r (i e + 2) :=
    oddCandidates_subset G r _ _ (hmem e (Finset.mem_univ _)).2
  have hAdj' (e : Q) : G.Adj (a e) (b e) :=
    (adj_of_noMissing G r hm (hbR e) ((oppositeIndices (i e)).2.2.2.2.2 ▸ (ha e))).symm
  let f (e : Q) : Edge G := ⟨s(a e, b e), G.mem_edgeSet.mpr (hAdj' e)⟩
  refine ⟨f, fun _ _ he => hinj (Finset.mem_univ _) (Finset.mem_univ _) (congrArg Subtype.val he),
    ?_, ?_⟩
  · intro e
    constructor
    · exact prescribed_edge_mem_present G r (hAdj' e)
        ⟨i e - 2, ha e, Finset.mem_union_left _ (by
          have h : ∀ k : Fin 5, k - 2 - 1 = k + 2 := by decide
          rw [h]
          exact hbR e)⟩
    · have hx' : x e ∈ enlargedPart G r (i e) ∨ x e ∉ enlargedRegionVertices G r :=
        (hx e).imp id And.left
      have hp := oppositeIndices (i e)
      obtain ⟨hva, hxa⟩ := oddCandidate_separation G r hd hmax hm hp.1 hp.2.2.2.1
        (hδ e) (hv e) (hAdj e) hx' (hmem e (Finset.mem_univ _)).1
      obtain ⟨hvb, hxb⟩ := oddCandidate_separation G r hd hmax hm hp.2.1 hp.2.2.2.2.1
        (hδ e) (hv e) (hAdj e) hx' (hmem e (Finset.mem_univ _)).2
      have he' : e.val = (⟨s(v e, x e), G.mem_edgeSet.mpr (hAdj e)⟩ : Edge G) := Subtype.ext (hed e)
      rw [he']
      exact not_conflict_of_separated G (hAdj e) (hAdj' e) hva hvb hxa hxb
  · intro z
    have heq : (Finset.univ.filter (fun e : Q => z ∈ (f e).val)) =
        Finset.univ.filter (fun e : Q => a e = z) ∪ Finset.univ.filter (fun e : Q => b e = z) := by
      ext e
      simp [f, Sym2.mem_iff, eq_comm]
    rw [heq]
    exact (Finset.card_union_le _ _).trans (hcap z)

end EN.Extension
end

/- EN.Extension.OddThreeClasses -/
section
/- The division of edges into prescribed edges, reuse requests and
boundary singletons in the last odd case of Section 7.4. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

theorem presentPrescribed_origin {e : Edge G} (he : e ∈ presentPrescribedEdges G r) :
    ∃ i : Fin 5, ∃ v ∈ enlargedPart G r i, ∃ w ∈ enlargedPart G r (i + 1), e.val = s(v, w) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hi
  have h := Finset.mem_product.mp (Finset.mem_filter.mp p.property).1
  exact ⟨i, _, h.1, _, h.2, (congrArg Subtype.val hp).symm⟩

theorem prescribed_mem_interior {e : Edge G} (he : e ∈ presentPrescribedEdges G r) :
    e ∈ interiorEdges G r := by
  classical
  obtain ⟨i, v, hv, w, _, heq⟩ := presentPrescribed_origin G r he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, heq ▸ Sym2.mem_mk_left _ _, enlarged_mem_core
    G r hv⟩

theorem extra_mem_interior {e : Edge G} (he : e ∈ extraEdges G r) :
    e ∈ interiorEdges G r := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  obtain ⟨v, hv, hv'⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hv'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, (congrArg Subtype.val hw) ▸
    Sym2.mem_mk_left _ _, enlarged_mem_core G r hv⟩

/-- The prescribed edges and the extra edges are disjoint. -/
theorem prescribed_disjoint_extra (hD : 0 < D) (hmax : G.maxDegree ≤ D) :
    Disjoint (presentPrescribedEdges G r) (extraEdges G r) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨i, v, hv, w, hw, hp⟩ := presentPrescribed_origin G r he
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he'
  obtain ⟨x, hx, hx'⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx'
  have h : s(x, y.val) = s(v, w) := (congrArg Subtype.val hy).trans hp
  have hOut : y.val ∉ prescribedParts (enlargedPart G r) j := (Finset.mem_sdiff.mp y.property).2
  have hIndex : ∀ {a b : Fin 5} {z : V}, z ∈ enlargedPart G r a →
      z ∈ enlargedPart G r b → a = b := by
    intro a b z ha hb
    by_contra hn
    exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hn) ha hb
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain rfl := hIndex hx (h₁.symm ▸ hv)
    exact hOut (Finset.mem_union_right _ (h₂.symm ▸ hw))
  · have heq := hIndex hx (h₁.symm ▸ hw)
    have hji : j - 1 = i := by rw [heq, add_sub_cancel_right]
    have hL : y.val ∈ enlargedPart G r (j - 1) := hji.symm ▸ (h₂.symm ▸ hv)
    exact hOut (Finset.mem_union_left _ hL)

theorem oddThreeRequests_subset_extra : oddThreeRequests G r ⊆ extraEdges G r := by
  classical
  unfold oddThreeRequests
  exact Finset.filter_subset _ _

/-- An extra edge left as a boundary singleton. -/
noncomputable def oddBoundarySingletons : Finset (Edge G) := by
  classical
  exact (extraEdges G r).filter fun e =>
    ∃ i : Fin 5, ∃ v ∈ enlargedPart G r i, ∃ x ∉ enlargedRegionVertices G r,
      e.val = s(v, x) ∧ (HeavyPart G r x (i - 2) ∨ HeavyPart G r x (i + 2))

/-- Only the eligible boundary edges request partners. All remaining extras
will be singleton classes, including every extra edge internal to the core. -/
noncomputable def oddLeftover := extraEdges G r \ oddThreeRequests G r

/-- The leftover edges after removing the odd-case boundary singletons. -/
noncomputable def oddInside := oddLeftover G r \ oddBoundarySingletons G r

theorem oddInside_origin (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i =
      1)
    {e : Edge G} (he : e ∈ oddInside G r) :
    ∃ i : Fin 5, ∃ v ∈ enlargedPart G r i, ∃ x ∈ enlargedRegionVertices G r,
      partDeficit (enlargedSize G r) D i = 1 ∧ e.val = s(v, x) ∧ G.Adj v x ∧
      x ∉ prescribedParts (enlargedPart G r) i := by
  classical
  obtain ⟨hL, hB⟩ := Finset.mem_sdiff.mp he
  obtain ⟨he', hQ⟩ := Finset.mem_sdiff.mp hL
  obtain ⟨i, v, hv, x, hδ, heq, hAdj, hOut⟩ := oddThree_extra_origin G r hD hmax hm hProfile he'
  have hx : x ∈ enlargedRegionVertices G r := by
    by_contra hn
    by_cases h : HeavyPart G r x (i - 2) ∨ HeavyPart G r x (i + 2)
    · exact hB (Finset.mem_filter.mpr ⟨he', i, v, hv, x, hn, heq, h⟩)
    · exact hQ (Finset.mem_filter.mpr ⟨he', i, v, hv, x, heq, hn, not_or.mp h⟩)
  exact ⟨i, v, hv, x, hx, hδ, heq, hAdj, hOut⟩

theorem oddInside_le (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (hm : missingPrescribed G (enlargedPart G r) = 0)
    (hProfile : ∀ i, partDeficit (enlargedSize G r) D i = 0 ∨ partDeficit (enlargedSize G r) D i =
      1) :
    (oddInside G r).card ≤ internalExtraCount G r := by
  classical
  have hsub : oddInside G r ⊆
      (Finset.univ : Finset (Edge (internalExtraGraph G r))).image (internalEdgeMap G r) := by
    intro e he
    obtain ⟨i, v, hv, x, hx, _, heq, hAdj, hOut⟩ := oddInside_origin G r hD hmax hm hProfile he
    let v' : CoreVertex G r := ⟨v, enlarged_mem_core G r hv⟩
    let x' : CoreVertex G r := ⟨x, hx⟩
    have ha : (internalExtraGraph G r).Adj v' x' :=
      ⟨hAdj, fun h => hOut ((prescribedPair_iff_of_mem G r hD hmax i hv).mp h)⟩
    let g : Edge (internalExtraGraph G r) := ⟨s(v', x'), (internalExtraGraph G r).mem_edgeSet.mpr
      ha⟩
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, Subtype.ext heq.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)

theorem oddLeftover_le :
    (oddLeftover G r).card ≤ (oddBoundarySingletons G r).card + (oddInside G r).card := by
  have hsub : oddLeftover G r ⊆ oddBoundarySingletons G r ∪ oddInside G r := by
    intro e he
    by_cases hb : e ∈ oddBoundarySingletons G r
    · exact Finset.mem_union_left _ hb
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, hb⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end EN.Extension
end

/- EN.Extension.OddThreeSeparation -/
section
/- Separation of the four kinds of extra edges in Section 7.4. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

theorem oddBoundarySingletons_subset_extra : oddBoundarySingletons G r ⊆ extraEdges G r := by
  classical
  unfold oddBoundarySingletons
  exact Finset.filter_subset _ _

theorem oddBoundarySingleton_origin {e : Edge G} (he : e ∈ oddBoundarySingletons G r) :
    ∃ i : Fin 5, ∃ v ∈ enlargedPart G r i, ∃ x ∉ enlargedRegionVertices G r,
      e.val = s(v, x) ∧ (HeavyPart G r x (i - 2) ∨ HeavyPart G r x (i + 2)) := by
  classical
  exact (Finset.mem_filter.mp he).2

/-- An endpoint in two enlarged parts determines the same part index. -/
theorem enlargedPart_index_unique (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    {i j : Fin 5} {x : V} (hi : x ∈ enlargedPart G r i) (hj : x ∈ enlargedPart G r j) :
    i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (enlargedPart_disjoint G r hD hmax hne) hi hj

end EN.Extension
end

/- EN.Extension.OddThreePartition -/
section
/- A partition into the classes of the last odd-degree case of Section 7.4. -/

namespace EN.Extension

open EN.Stability

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D : ℕ} (r : NearlySaturatedRegion G D)

/-- The class indexed by a prescribed edge or boundary singleton, with its
reuse request if one was assigned to it. -/
noncomputable def oddThreeBaseClass (f : ↥(oddThreeRequests G r) → Edge G) (e : Edge G) :
    Finset (Edge G) := by
  classical
  exact insert e (((oddThreeRequests G r).attach.filter fun q => f q = e).image Subtype.val)

theorem mem_oddThreeBaseClass {f : ↥(oddThreeRequests G r) → Edge G} {e d : Edge G} :
    d ∈ oddThreeBaseClass G r f e ↔ d = e ∨ ∃ q, q.val = d ∧ f q = e := by
  classical
  simp only [oddThreeBaseClass, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_attach, true_and]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, rfl, hq⟩
  · rintro (h | ⟨q, rfl, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩

/-- A base class is a singleton if its edge was unused, and a pair otherwise. -/
theorem oddThreeBaseClass_shape {f : ↥(oddThreeRequests G r) → Edge G}
    (hinj : Function.Injective f) (e : Edge G) :
    (oddThreeBaseClass G r f e = {e} ∧ e ∉ Set.range f) ∨
      ∃ q, f q = e ∧ oddThreeBaseClass G r f e = {e, q.val} := by
  classical
  by_cases he : e ∈ Set.range f
  · obtain ⟨q, hq⟩ := he
    right
    refine ⟨q, hq, ?_⟩
    ext d
    rw [mem_oddThreeBaseClass, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨q', rfl, h⟩)
      · exact Or.inl rfl
      · exact Or.inr (congrArg Subtype.val (hinj (h.trans hq.symm)))
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨q, rfl, hq⟩
  · left
    refine ⟨?_, he⟩
    ext d
    rw [mem_oddThreeBaseClass, Finset.mem_singleton, or_iff_left]
    rintro ⟨q, _, hq⟩
    exact he ⟨q, hq⟩

/-- Each class has a prescribed representative or is a singleton extra edge. -/
noncomputable def oddThreeClasses (f : ↥(oddThreeRequests G r) → Edge G) :
    Finset (Finset (Edge G)) :=
  (presentPrescribedEdges G r ∪ oddLeftover G r).image (oddThreeBaseClass G r f)

theorem oddThreeClasses_card_le (f : ↥(oddThreeRequests G r) → Edge G) :
    (oddThreeClasses G r f).card ≤ (presentPrescribedEdges G r).card + (oddLeftover G r).card :=
  Finset.card_image_le.trans (Finset.card_union_le _ _)

/-- The induced-matching partition constructed from the odd-three edge choices. -/
noncomputable def oddThreePartition (hD : 0 < D) (hmax : G.maxDegree ≤ D)
    (f : ↥(oddThreeRequests G r) → Edge G) (hinj : Function.Injective f)
    (hf : ∀ q, f q ∈ presentPrescribedEdges G r ∧ ¬Conflict G q.val (f q)) :
    InducedClassPartition G (interiorEdges G r) := by
  classical
  let P := presentPrescribedEdges G r
  let B := oddLeftover G r
  let A := oddThreeBaseClass G r f
  have hP := prescribed_disjoint_extra G r hD hmax
  have hQ : ∀ {e : Edge G}, e ∈ P ∪ B → e ∉ oddThreeRequests G r := by
    intro e he hq
    rcases Finset.mem_union.mp he with he | he
    · exact Finset.disjoint_left.mp hP he (oddThreeRequests_subset_extra G r hq)
    · exact (Finset.mem_sdiff.mp he).2 hq
  have hA_disjoint {e d : Edge G} (he : e ∈ P ∪ B) (hd : d ∈ P ∪ B) (hne : e ≠ d) :
      Disjoint (A e) (A d) := by
    rw [Finset.disjoint_left]
    intro g hg g'
    rcases (mem_oddThreeBaseClass G r).mp hg with rfl | ⟨q, rfl, hqe⟩
    · rcases (mem_oddThreeBaseClass G r).mp g' with rfl | ⟨q, rfl, _⟩
      · exact hne rfl
      · exact hQ he q.property
    · rcases (mem_oddThreeBaseClass G r).mp g' with rfl | ⟨q', hq', hqd⟩
      · exact hQ hd q.property
      · exact hne (hqe.symm.trans ((congrArg f (Subtype.ext hq')).symm.trans hqd))
  refine ⟨oddThreeClasses G r f, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ hκ
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hκ
    exact ⟨e, (mem_oddThreeBaseClass G r).mpr (Or.inl rfl)⟩
  · intro κ hκ e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hκ
    rcases (mem_oddThreeBaseClass G r).mp he with rfl | ⟨q, rfl, _⟩
    · rcases Finset.mem_union.mp hd with hp | hb
      · exact prescribed_mem_interior G r hp
      · exact extra_mem_interior G r (Finset.mem_sdiff.mp hb).1
    · exact extra_mem_interior G r (oddThreeRequests_subset_extra G r q.property)
  · intro e he
    have hBase {d : Edge G} (hd : d ∈ P ∪ B) (ha : e ∈ A d) :
        ∃ κ ∈ oddThreeClasses G r f, e ∈ κ :=
      ⟨A d, Finset.mem_image_of_mem _ hd, ha⟩
    rcases Finset.mem_union.mp (interiorEdges_subset_present_union_extra G r he) with hp | he'
    · exact hBase (Finset.mem_union_left _ hp) ((mem_oddThreeBaseClass G r).mpr (Or.inl rfl))
    by_cases h : e ∈ oddThreeRequests G r
    · let q : ↥(oddThreeRequests G r) := ⟨e, h⟩
      exact hBase (Finset.mem_union_left _ (hf q).1) ((mem_oddThreeBaseClass G r).mpr (Or.inr ⟨q,
        rfl, rfl⟩))
    · exact hBase (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he', h⟩))
        ((mem_oddThreeBaseClass G r).mpr (Or.inl rfl))
  · intro c hc d hd hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    exact hA_disjoint hx hy (fun h => hne (congrArg A h))
  · intro κ hκ e he d hd
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hκ
    rcases oddThreeBaseClass_shape G r hinj a with ⟨ha, _⟩ | ⟨q, hq, ha⟩
    · rw [ha, Finset.mem_singleton] at he hd
      exact fun h => h.1 (he.trans hd.symm)
    · rw [ha, Finset.mem_insert, Finset.mem_singleton] at he hd
      rcases he with rfl | rfl <;> rcases hd with rfl | rfl
      · exact fun h => h.1 rfl
      · exact fun h => (hf q).2 (hq.symm ▸ ((conflictGraph G).adj_comm _ _).mp h)
      · exact fun h => (hf q).2 (hq.symm ▸ h)
      · exact fun h => h.1 rfl

end EN.Extension
end
end
