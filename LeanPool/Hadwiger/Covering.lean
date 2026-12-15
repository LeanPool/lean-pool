/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Greedy
public import LeanPool.Hadwiger.Minimization
public import Mathlib.Analysis.Convex.Body

/-!
# An explicit bound on homothetic covering

The net in Proposition 3 is stated with a common translation, so the net centers lie
in the original body while its covering property may use the recentered dilate.
-/

open Set MeasureTheory ConvexGeom Filter
open scoped ENat ENNReal Pointwise Topology

namespace Hadwiger

public section

/-- Enlarging the tiles of a cover of a net covers the set approximated by the net. -/
theorem translativeCoveringNumber_le_add_tile {E : Type*} [AddCommGroup E]
    {A S T B : Set E} (hNet : A ⊆ S + B) :
    translativeCoveringNumber A (T + B) ≤ translativeCoveringNumber S T := by
  apply le_translativeCoveringNumber_iff.mpr
  intro C hC
  refine translativeCoveringNumber_le_encard ?_
  calc
    A ⊆ S + B := hNet
    _ ⊆ (C + T) + B := add_subset_add_right hC
    _ = C + (T + B) := add_assoc C T B

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Volumes of dilates converge to the original volume at scale one. -/
theorem tendsto_volume_smul_at_one (K : Set E) :
    Tendsto (fun r : ℝ => volume (r • K)) (𝓝 1) (𝓝 (volume K)) := by
  have hCont : Continuous (fun r : ℝ => ENNReal.ofReal |r ^ Module.finrank ℝ E|) :=
    ENNReal.continuous_ofReal.comp ((continuous_id.pow _).abs)
  have hToOne : Tendsto (fun r : ℝ => ENNReal.ofReal |r ^ Module.finrank ℝ E|)
      (𝓝 (1 : ℝ)) (𝓝 1) := by
    simpa using (hCont.continuousAt (x := (1 : ℝ))).tendsto
  simpa [Measure.addHaar_smul] using ENNReal.Tendsto.mul hToOne (Or.inl one_ne_zero)
    (tendsto_const_nhds (x := volume K)) (Or.inr ENNReal.one_ne_top)

/-- The ratio of volumes used when Proposition 1 is applied to homothets of a body. -/
theorem volume_add_smul_div (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty)
    {r : ℝ} (hr : 0 < r) :
    volume ((K : Set E) + r • (K : Set E)) / volume (r • (K : Set E)) =
      ENNReal.ofReal (((1 + r) / r) ^ Module.finrank ℝ E) := by
  have huv : (K : Set E) + r • (K : Set E) = (1 + r) • (K : Set E) := by
    nth_rw 1 [← one_smul ℝ (K : Set E)]
    exact (K.convex.add_smul zero_le_one hr.le).symm
  set d := Module.finrank ℝ E
  have hk0 : volume (K : Set E) ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hK).ne'
  have hkT : volume (K : Set E) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hv : volume (r • (K : Set E)) ≠ 0 := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne' hk0
  have hvT : volume (r • (K : Set E)) ≠ ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkT
  have hprod :
      volume ((1 + r) • (K : Set E)) = ENNReal.ofReal (((1 + r) / r) ^ d) *
        volume (r • (K : Set E)) := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le,
      Measure.addHaar_smul_of_nonneg volume (by positivity : 0 ≤ 1 + r)]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by positivity) d), ← mul_pow]
    rw [div_mul_cancel₀ _ hr.ne']
  rw [huv, hprod, ENNReal.mul_div_cancel_right hv hvT]

/-- The finite net in (9), after applying the inclusion of the symmetric intersection into
the recentered body. The translation is harmless for translative covering numbers. -/
@[expose]
def SmallHomothetNets (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (K : ConvexBody E), (interior (K : Set E)).Nonempty →
    ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ (S : Finset E) (z : E), S.Nonempty ∧ (S : Set E) ⊆ (K : Set E) ∧
        (K : Set E) ⊆ (z +ᵥ (S : Set E)) + δ • (K : Set E) ∧
        (S.card : ℝ) ≤ (4 / δ + 2) ^ Module.finrank ℝ E

/-- A maximal packing chosen inside the target set covers it by the difference tile. -/
private theorem exists_internal_pack_cover {A B : Set E} (hB : MeasurableSet B)
    (hBpos : 0 < volume B) (hBfin : volume B ≠ ⊤) (hfin : volume (A + B) ≠ ⊤) :
    ∃ C : Finset E, (C : Set E) ⊆ A ∧ A ⊆ (C : Set E) + (B - B) ∧
      (C.card : ℝ≥0∞) * volume B ≤ volume (A + B) := by
  let ℱ : Set (Set E) := {C | C ⊆ A ∧ C.PairwiseDisjoint (fun x => x +ᵥ B)}
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · exact Set.sUnion_subset fun s hs => (hc hs).1
    · rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ hxy
      rcases hch.total hs ht with hst | hts
      · exact (hc ht).2 (hst hx) hy hxy
      · exact (hc hs).2 hx (hts hy) hxy
  obtain ⟨C, hC, hMax⟩ := zorn_subset ℱ hchain
  have hFiniteBound (F : Finset E) (hF : (F : Set E) ⊆ C) :
      (F.card : ℝ≥0∞) * volume B ≤ volume (A + B) := by
    have hUnion : (⋃ x ∈ F, x +ᵥ B) ⊆ A + B := by
      intro y hy
      obtain ⟨x, hx, b, hb, rfl⟩ := mem_iUnion₂.mp hy
      exact Set.add_mem_add (hC.1 (hF hx)) hb
    calc
      (F.card : ℝ≥0∞) * volume B = ∑ _x ∈ F, volume B := by simp
      _ = ∑ x ∈ F, volume (x +ᵥ B) := Finset.sum_congr rfl fun x _ => (measure_vadd _ x B).symm
      _ = volume (⋃ x ∈ F, x +ᵥ B) := by
        symm
        exact measure_biUnion_finset (hC.2.subset hF) fun x _ => hB.const_vadd x
      _ ≤ _ := measure_mono hUnion
  have hCfin : C.Finite := by
    by_contra hInf
    let r := volume (A + B) / volume B
    obtain ⟨n, hn⟩ := exists_nat_gt r.toReal
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hInf n
    have hlt : (n : ℝ≥0∞) ≤ r := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl hBpos.ne') (Or.inl hBfin)).mpr
      simpa only [hcard] using hFiniteBound F hF
    have hrT : r ≠ ⊤ := by
      exact ENNReal.mul_ne_top hfin (ENNReal.inv_ne_top.mpr hBpos.ne')
    exact not_le_of_gt hn (by simpa using ENNReal.toReal_mono hrT hlt)
  have hc : A ⊆ C + (B - B) := by
    intro a ha
    by_contra hNot
    have haC : a ∉ C := by
      intro hac
      have hBne : B.Nonempty := by
        by_contra hEmpty
        rw [not_nonempty_iff_eq_empty.mp hEmpty, measure_empty] at hBpos
        exact (lt_irrefl 0) hBpos
      obtain ⟨b, hb⟩ := hBne
      exact hNot (Set.mem_add.mpr ⟨a, hac, b - b, Set.sub_mem_sub hb hb, by simp⟩)
    have hSep (c : E) (hc : c ∈ C) : Disjoint (a +ᵥ B) (c +ᵥ B) := by
      rw [Set.disjoint_left]
      rintro y ⟨u, hu, hEq⟩ ⟨v, hv, hEq'⟩
      change a + u = y at hEq
      change c + v = y at hEq'
      have h : c + (v - u) = a := by rw [← hEq] at hEq'; rw [← add_sub_assoc, hEq']; abel
      exact hNot (Set.mem_add.mpr ⟨c, hc, v - u, Set.sub_mem_sub hv hu, h⟩)
    have hIns : insert a C ∈ ℱ := by
      refine ⟨Set.insert_subset ha hC.1, ?_⟩
      rintro x (rfl | hx) y (rfl | hy) hxy
      · exact False.elim (hxy rfl)
      · exact hSep y hy
      · exact (hSep x hx).symm
      · exact hC.2 hx hy hxy
    exact haC (hMax hIns (Set.subset_insert a C) (Set.mem_insert a C))
  refine ⟨hCfin.toFinset, ?_, ?_, hFiniteBound hCfin.toFinset (by simp)⟩
  · simpa only [hCfin.coe_toFinset] using hC.1
  · simpa only [hCfin.coe_toFinset] using hc

/-- The small net from (9), via the large reflected intersection and maximal packing. -/
theorem smallHomothetNets : SmallHomothetNets E := by
  classical
  intro K hK δ hδ
  let d := Module.finrank ℝ E
  let K₀ := (K : Set E)
  have hK0 : volume K₀ ≠ 0 := (Measure.measure_pos_of_nonempty_interior volume hK).ne'
  have hKfin : volume K₀ ≠ ⊤ := K.isCompact.measure_lt_top.ne
  obtain ⟨x, hx⟩ := exists_reflectedCovariogram_ge volume K.convex
    K.isClosed.measurableSet hKfin
  let c : E := (1 / 2 : ℝ) • x
  let L : Set E := (-c) +ᵥ K₀
  let S : Set E := L ∩ -L
  let b := δ / 2
  let B := b • S
  have hb : 0 < b := half_pos hδ.1
  have hLc : IsCompact L := K.isCompact.vadd (-c)
  have hLconv : Convex ℝ L := K.convex.vadd (-c)
  have hSc : IsCompact S := hLc.inter hLc.neg
  have hSconv : Convex ℝ S := hLconv.inter hLconv.neg
  have hLv : volume L = volume K₀ := measure_vadd _ _ _
  have hx2 : c + c = x := by dsimp [c]; module
  have hTranslate (T : Set E) (y : E) : y ∈ (-c) +ᵥ T ↔ c + y ∈ T := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [vadd_eq_add] using hz
    · intro hy
      exact ⟨c + y, hy, by simp [vadd_eq_add]⟩
  have hmemL (y : E) : y ∈ L ↔ c + y ∈ K₀ := hTranslate K₀ y
  have hS_eq : S = (-c) +ᵥ {y | y ∈ K₀ ∧ x - y ∈ K₀} := by
    ext z
    have hneg : z ∈ -L ↔ -z ∈ L := by simp
    rw [show z ∈ S ↔ z ∈ L ∧ z ∈ -L from Iff.rfl, hneg, hmemL, hmemL]
    rw [hTranslate]
    change (c + z ∈ K₀ ∧ c + -z ∈ K₀) ↔ (c + z ∈ K₀ ∧ x - (c + z) ∈ K₀)
    rw [← hx2, show c + c - (c + z) = c + -z by abel]
  have hSvol : volume S = reflectedCovariogram volume K₀ x := by
    rw [hS_eq, measure_vadd]
    rfl
  have hVS : volume K₀ ≤ (2 : ℝ≥0∞) ^ d * volume S := by simpa [hSvol] using hx
  have hS0 : volume S ≠ 0 := by
    intro hs
    rw [hs, mul_zero, nonpos_iff_eq_zero] at hVS
    exact hK0 hVS
  have hSfin : volume S ≠ ⊤ := hSc.measure_lt_top.ne
  have hBvol : volume B = ENNReal.ofReal (b ^ d) * volume S :=
    Measure.addHaar_smul_of_nonneg volume hb.le S
  have hB0 : 0 < volume B := by
    rw [hBvol]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hb _)).ne' hS0)
  have hBc : IsCompact B := hSc.smul b
  have hPackingRegion : L + B ⊆ (1 + b) • L := by
    have hsubset : L + B ⊆ L + b • L :=
      add_subset_add_left (smul_set_mono inter_subset_left)
    have he : L + b • L = (1 + b) • L := by
      nth_rw 1 [← one_smul ℝ L]
      exact (hLconv.add_smul zero_le_one hb.le).symm
    exact hsubset.trans_eq he
  obtain ⟨C, hCL, hCov, hMass⟩ :=
    exists_internal_pack_cover hBc.isClosed.measurableSet hB0 hBc.measure_lt_top.ne
      (hLc.add hBc).measure_lt_top.ne
  have hSneg : -S = S := by
    ext z
    change (-z ∈ L ∧ -(-z) ∈ L) ↔ (z ∈ L ∧ -z ∈ L)
    simp [and_comm]
  have hTile : B - B = δ • S := by
    have hBneg : -B = B := by rw [show B = b • S from rfl, ← Set.smul_set_neg, hSneg]
    rw [sub_eq_add_neg, hBneg]
    change b • S + b • S = δ • S
    rw [← hSconv.add_smul hb.le hb.le, show b + b = δ by dsimp [b]; ring]
  have hCCov : L ⊆ (C : Set E) + δ • S := hCov.trans_eq (congrArg _ hTile)
  have hCne : C.Nonempty := by
    obtain ⟨p, hp⟩ := K.nonempty
    obtain ⟨a, ha, _, _, _⟩ := Set.mem_add.mp (hCCov ((hmemL (p - c)).mpr (by simpa [add_comm])))
    exact ⟨a, ha⟩
  let Z := C.image (fun a => c + a)
  refine ⟨Z, δ • (-c), hCne.image _, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact (hmemL a).mp (hCL ha)
  · intro y hy
    have hyL : y - c ∈ L := (hmemL _).mpr (by simpa [add_comm])
    obtain ⟨a, ha, w, ⟨s, hs, rfl⟩, he⟩ := Set.mem_add.mp (hCCov hyL)
    obtain ⟨p, hp, hpEq⟩ := Set.mem_vadd_set.mp (show s ∈ L from hs.1)
    refine Set.mem_add.mpr ⟨δ • (-c) + (c + a), ?_, δ • p, Set.smul_mem_smul_set hp, ?_⟩
    · exact Set.mem_vadd_set.mpr ⟨c + a, Finset.mem_image_of_mem _ ha, rfl⟩
    · change -c + p = s at hpEq
      change a + δ • s = y - c at he
      rw [← hpEq, smul_add] at he
      calc
        δ • (-c) + (c + a) + δ • p = c + (a + (δ • (-c) + δ • p)) := by abel
        _ = y := by rw [he]; abel
  · have hMf : volume ((1 + b) • L) ≠ ⊤ :=
      (hLc.smul (1 + b)).measure_lt_top.ne
    have hMassReal := ENNReal.toReal_mono hMf (hMass.trans (measure_mono hPackingRegion))
    have hPow (q : ℝ) (hq : 0 ≤ q) :
        (ENNReal.ofReal (q ^ d)).toReal = q ^ d := ENNReal.toReal_ofReal (pow_nonneg hq _)
    rw [hBvol, Measure.addHaar_smul_of_nonneg volume (by positivity : 0 ≤ 1 + b),
      hLv, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_mul,
      hPow b hb.le, hPow (1 + b) (by positivity)] at hMassReal
    have hVSreal :
        (volume K₀).toReal ≤ (2 : ℝ) ^ d * (volume S).toReal := by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hSfin) hVS
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h
    have hSpos : 0 < (volume S).toReal := ENNReal.toReal_pos hS0 hSfin
    have he :
        ((1 + b) ^ d) * (volume K₀).toReal ≤
          ((4 / δ + 2) ^ d * (b ^ d * (volume S).toReal)) := by
      refine (mul_le_mul_of_nonneg_left hVSreal (by positivity)).trans_eq ?_
      have hfac : (1 + b) * 2 = (4 / δ + 2) * b := by dsimp [b]; field_simp [hδ.1.ne']; ring
      rw [← mul_assoc, ← mul_pow, hfac, mul_pow, mul_assoc]
    have hCcard :=
      (mul_le_mul_iff_of_pos_right (mul_pos (pow_pos hb _) hSpos)).mp (hMassReal.trans he)
    have hZC : (Z.card : ℝ) ≤ C.card := by
      exact_mod_cast (Finset.card_image_le : Z.card ≤ C.card)
    exact hZC.trans hCcard

/-- The natural-number bound in Proposition 3. -/
@[expose]
noncomputable def explicitCoveringBound (d : ℕ) (δ : ℝ) : ℕ :=
  1 + ⌈(d : ℝ) * ((2 - 2 * δ) / (1 - 2 * δ)) ^ d * Real.log (4 / δ + 2)⌉₊

/-- Proposition 3, the explicit homothetic covering bound. -/
theorem translativeCoveringNumber_le_explicit (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (hd : 0 < Module.finrank ℝ E)
    {δ : ℝ} (hδ : δ ∈ Ioo 0 (1 / 2)) :
    translativeCoveringNumber (K : Set E) ((1 - δ) • (K : Set E)) ≤
      (explicitCoveringBound (Module.finrank ℝ E) δ : ℕ∞) := by
  let r : ℝ := 1 - 2 * δ
  let d := Module.finrank ℝ E
  let T := r • (K : Set E)
  let F : ℝ := ((1 + r) / r) ^ d
  have hr : 0 < r := by dsimp [r]; linarith [hδ.2]
  have hF : 1 < F := one_lt_pow₀ (by
    apply (lt_div_iff₀ hr).mpr
    linarith) hd.ne'
  obtain ⟨S, z, hSne, hSK, hNet, hCard⟩ := smallHomothetNets K hK δ hδ
  have hT : IsCompact T := K.isCompact.smul r
  have hT0 : volume T ≠ 0 := by
    dsimp [T]
    rw [Measure.addHaar_smul_of_nonneg volume hr.le]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
      (Measure.measure_pos_of_nonempty_interior _ hK).ne'
  obtain ⟨ν, _, hCover, _, _, _, hMass⟩ :=
    exists_coveringMeasure overlapMinimization S.finite_toSet.isCompact hSne hT hT0
  have hMass' : ν univ ≤ ENNReal.ofReal F := calc
    ν univ ≤ volume ((S : Set E) + T) / volume T := hMass
    _ ≤ volume ((K : Set E) + T) / volume T := by
      exact ENNReal.div_le_div_right (measure_mono (add_subset_add_right hSK)) _
    _ = ENNReal.ofReal F := volume_add_smul_div K hK hr
  have hTile : T + δ • (K : Set E) = (1 - δ) • (K : Set E) := by
    change r • (K : Set E) + δ • (K : Set E) = _
    rw [← K.convex.add_smul hr.le hδ.1.le, show r + δ = 1 - δ by dsimp [r]; ring]
  have hLift :
      translativeCoveringNumber (K : Set E) ((1 - δ) • (K : Set E)) ≤
        translativeCoveringNumber (S : Set E) T := by
    rw [← hTile, ← translativeCoveringNumber_vadd_left z (S : Set E) T]
    exact translativeCoveringNumber_le_add_tile hNet
  have hLog :
      Real.log (S.card : ℝ) ≤ d * Real.log (4 / δ + 2) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hSne.card_pos) hCard
  have hFactor : (1 + r) / r = (2 - 2 * δ) / (1 - 2 * δ) := by
    congr 1
    dsimp [r]
    ring
  have hCeil :
      ⌈F * Real.log (S.card : ℝ)⌉₊ ≤
        ⌈(d : ℝ) * ((2 - 2 * δ) / (1 - 2 * δ)) ^ d * Real.log (4 / δ + 2)⌉₊ := by
    apply Nat.ceil_mono
    calc
      F * Real.log (S.card : ℝ) ≤ F * (d * Real.log (4 / δ + 2)) :=
        mul_le_mul_of_nonneg_left hLog (zero_lt_one.trans hF).le
      _ = _ := by dsimp [F]; rw [hFactor]; ring
  refine hLift.trans ((translativeCoveringNumber_le_greedy S hSne hT.isClosed.measurableSet
    hCover hF hMass').trans ?_)
  exact_mod_cast Nat.add_le_add_left hCeil 1

end

end Hadwiger
