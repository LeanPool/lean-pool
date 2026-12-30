/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryIntervalFactorialTransport
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVJammedClockExact

/-! Deterministic localization for the union bound in DV Proposition 5.9, (49). -/

@[expose] public section

namespace PathLaws.DL

/-- Rank-window power estimate for DV Proposition 5.9; the proof is the
unchanged Kimi Low candidate from `dv-rigidity-rank-window/DraftCheck.lean`. -/
theorem dv_rank_window_width (i j : ℝ) (hi : 0 < i) (hj : 0 ≤ j) (hji : j ≤ i) :
    i ^ ((2 : ℝ) / 3) - j ^ ((2 : ℝ) / 3) ≤
      (i - j) * i ^ (-(1 : ℝ) / 3) := by
  -- Compare the ratio with its two-thirds power on the unit interval.
  have hq0 : 0 ≤ j / i := div_nonneg hj hi.le
  have hq1 : j / i ≤ 1 := (div_le_one hi).2 hji
  have h := Real.self_le_rpow_of_le_one hq0 hq1
    (show (2 : ℝ) / 3 ≤ 1 by norm_num)
  have h' := mul_le_mul_of_nonneg_right h
    (Real.rpow_nonneg hi.le ((2 : ℝ) / 3))
  -- Rewrite the scaled ratio in terms of the original ranks.
  have hneg : i ^ ((2 : ℝ) / 3) / i = i ^ (-(1 : ℝ) / 3) := by
    calc
      i ^ ((2 : ℝ) / 3) / i = i ^ ((2 : ℝ) / 3) / i ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = i ^ ((2 : ℝ) / 3 - 1) := (Real.rpow_sub hi _ _).symm
      _ = i ^ (-(1 : ℝ) / 3) := by
        congr 1
        ring
  have hleft : (j / i) * i ^ ((2 : ℝ) / 3) = j * i ^ (-(1 : ℝ) / 3) := by
    calc
      (j / i) * i ^ ((2 : ℝ) / 3) = j * (i ^ ((2 : ℝ) / 3) / i) := by ring
      _ = j * i ^ (-(1 : ℝ) / 3) := by rw [hneg]
  have hright : (j / i) ^ ((2 : ℝ) / 3) * i ^ ((2 : ℝ) / 3) =
      j ^ ((2 : ℝ) / 3) := by
    rw [Real.div_rpow hj hi.le, div_mul_cancel₀]
    exact (Real.rpow_pos_of_pos hi _).ne'
  rw [hleft, hright] at h'
  -- Factor the difference using the negative one-third power.
  have hi_pow : i ^ ((2 : ℝ) / 3) = i * i ^ (-(1 : ℝ) / 3) := by
    calc
      i ^ ((2 : ℝ) / 3) = i ^ (1 + (-(1 : ℝ) / 3)) := by
        congr 1
        ring
      _ = i ^ (1 : ℝ) * i ^ (-(1 : ℝ) / 3) := Real.rpow_add hi _ _
      _ = i * i ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
  rw [hi_pow]
  linarith

/-- A common clock translation preserves the jammed count, as used in DV
Proposition 5.9 and defined by `coordinateJammed`. -/
theorem coordinateJammed_add_const {m : ℕ} (x : Fin m → ℝ) (δ c : ℝ) :
    coordinateJammed (fun i => x i + c) δ = coordinateJammed x δ := by
  classical
  -- The common translation cancels in each coordinate difference.
  unfold coordinateJammed
  simp only [add_sub_add_right_eq_sub]

/-- Closed rank bounds localize the jammed block of `component_has_jammed_block_exact`
at its endpoint clock with the exact half-block threshold in DV Proposition 5.9, (49). -/
theorem component_jammed_rigidity_window {n ℓ m k : ℕ} {δ b : ℝ}
    (a : PathLaws.LastPassage.AiryBridgeGraph.Vertex n ℓ →
      PathLaws.LastPassage.AiryBridgeGraph.Vertex n ℓ → Bool)
    (x : PathLaws.LastPassage.AiryBridgeRepresentationLaw.LegalFiber δ a)
    (v : PathLaws.LastPassage.AiryBridgeGraph.Vertex n ℓ)
    (clock : Fin (ℓ + 1) → ℝ) (hm : 6 ≤ m)
    (hcard : m ≤ (PathLaws.LastPassage.AiryBridgeRepresentationLaw.componentRows a v).card)
    (hb : 0 ≤ b)
    (hconf : ∀ (q : Fin n) (r : Fin (ℓ + 1)),
      |x.val q r + (clock r) ^ 2 +
        (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * ((q.val + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)| ≤
        b * ((q.val + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (k + 1)) :
    ∃ (s : ℕ) (hs : s + m ≤ n) (r : Fin (ℓ + 1)),
      (r.val = v.2.val ∨ r.val = v.2.val + 1) ∧
      (∀ q : Fin m, (⟨s + q.val, by omega⟩ : Fin n) ∈
        PathLaws.LastPassage.AiryBridgeRepresentationLaw.componentRows a v) ∧
      (∀ q : Fin m,
        let i : ℝ := (s + m : ℕ)
        let j : ℝ := (s + 1 : ℕ)
        let A := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * i ^ ((2 : ℝ) / 3) +
          b * i ^ (-(1 : ℝ) / 3) * Real.log (k + 1)
        let L := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * m * i ^ (-(1 : ℝ) / 3) +
          2 * b * j ^ (-(1 : ℝ) / 3) * Real.log (k + 1)
        x.val ⟨s + q.val, by omega⟩ r + (clock r) ^ 2 ∈ Set.Icc (-A) (-A + L)) ∧
      m ≤ 2 * coordinateJammed
        (fun q : Fin m => x.val ⟨s + q.val, by omega⟩ r + (clock r) ^ 2) δ := by
  -- Select the actual consecutive component rows and one of the cell clocks.
  obtain ⟨s, hs, r, hr, hrows, hjam⟩ := component_has_jammed_block_exact a x v hm hcard
  refine ⟨s, hs, r, hr, hrows, ?_, ?_⟩
  · intro q
    dsimp only
    let i : ℝ := (s + m : ℕ)
    let j : ℝ := (s + 1 : ℕ)
    let K : ℝ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
    let B : ℝ := b * Real.log (k + 1)
    have hi : 0 < i := by dsimp [i]; exact_mod_cast (show 0 < s + m by omega)
    have hj : 0 < j := by dsimp [j]; exact_mod_cast (show 0 < s + 1 by omega)
    have hji : j ≤ i := by dsimp [i, j]; exact_mod_cast (show s + 1 ≤ s + m by omega)
    have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
    have hB : 0 ≤ B := by
      dsimp [B]
      apply mul_nonneg hb
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ k + 1 by omega)
    have hpow : i ^ (-(1 : ℝ) / 3) ≤ j ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hj hji (by norm_num)
    have hw := mul_le_mul_of_nonneg_left (dv_rank_window_width i j hi hj.le hji) hK
    have hwidth : K * (i ^ ((2 : ℝ) / 3) - j ^ ((2 : ℝ) / 3)) ≤
        K * (m : ℝ) * i ^ (-(1 : ℝ) / 3) := by
      have hij : i - j ≤ (m : ℝ) := by dsimp [i, j]; push_cast; linarith
      have hp : 0 ≤ i ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hi.le _
      nlinarith [mul_le_mul_of_nonneg_right hij hp]
    have herr : B * i ^ (-(1 : ℝ) / 3) ≤ B * j ^ (-(1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hpow hB
    let first : Fin n := ⟨s, by omega⟩
    let last : Fin n := ⟨s + m - 1, by omega⟩
    let mid : Fin n := ⟨s + q.val, by omega⟩
    -- The endpoint deviations bracket the block by strict row order.
    have hf := abs_le.mp (hconf first r)
    have hl := abs_le.mp (hconf last r)
    have hfirst : ((first.val + 1 : ℕ) : ℝ) = j := by simp [first, j]
    have hlast : ((last.val + 1 : ℕ) : ℝ) = i := by
      dsimp [last, i]
      congr 1
      omega
    rw [hfirst] at hf
    rw [hlast] at hl
    have hlow : x.val last r ≤ x.val mid r := by
      apply (x.property.2 r).antitone
      apply Fin.le_def.mpr
      dsimp [last, mid]
      omega
    have hupp : x.val mid r ≤ x.val first r := by
      apply (x.property.2 r).antitone
      apply Fin.le_def.mpr
      dsimp [first, mid]
      omega
    change - (K * i ^ ((2 : ℝ) / 3) + b * i ^ (-(1 : ℝ) / 3) * Real.log (k + 1)) ≤
      x.val mid r + (clock r) ^ 2 ∧
      x.val mid r + (clock r) ^ 2 ≤
      -(K * i ^ ((2 : ℝ) / 3) + b * i ^ (-(1 : ℝ) / 3) * Real.log (k + 1)) +
        (K * m * i ^ (-(1 : ℝ) / 3) + 2 * b * j ^ (-(1 : ℝ) / 3) * Real.log (k + 1))
    dsimp [K, B] at hwidth herr
    constructor <;> nlinarith
  · -- Translate all selected coordinates by the same clock square.
    rw [coordinateJammed_add_const]
    exact hjam

open Set
open PathLaws.BrownianBridgeGibbs
open PathLaws.LastPassage
open PathLaws.LastPassage.AiryBridgeGraph (Vertex)
open PathLaws.LastPassage.AiryBridgeRepresentationLaw (LegalFiber componentRows)

/-- The jammed count of selected labels in the interval is bounded by the count
of the full restriction in DV Proposition 5.9, (49). -/
private theorem coordinateJammed_le_intervalConfiguration {m : ℕ} {t lo hi : ℝ}
    (hlohi : lo ≤ hi) (L : AiryIntervalSource t)
    (labels : Fin m ↪ {j : ℕ // L.val j t ∈ Icc lo hi}) (hm : 2 ≤ m) (δ : ℝ) :
    coordinateJammed (fun q => L.val (labels q).val t) δ ≤
      coordinateJammed (intervalConfiguration t lo hi hlohi L).2.val δ := by
  classical
  let E := intervalRankEquiv t lo hi hlohi L
  let C := intervalConfiguration t lo hi hlohi L
  let heights : Fin m → ℝ := fun q => L.val (labels q).val t
  have hinj : Function.Injective heights :=
    L.property.1.injective.comp (Subtype.val_injective.comp labels.injective)
  -- Use the interval rank equivalence to put each selected height in the full restriction.
  have hpoints : Finset.univ.image heights ⊆ Finset.univ.image C.2.val := by
    intro y hy
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    let : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
    obtain ⟨q', hq'⟩ := exists_ne q
    -- A two-label tuple allows the interval height identity to be applied at q.
    let pair : (Fin 2 × Fin 1) ↪ Fin m :=
      ⟨fun p => ![q, q'] p.1, fun p p' h =>
        Prod.ext (Matrix.injective_pair_iff_ne.mpr hq'.symm h)
          (Subsingleton.elim p.2 p'.2)⟩
    let e := (pair.trans labels).trans E.symm.toEmbedding
    have hheight := intervalTupleEquiv_height t lo hi hlohi L 1 e (0, 0)
    change L.val (E (e (0, 0))).val t = C.2.val (e (0, 0)) at hheight
    have hrank : E (e (0, 0)) = labels q := E.apply_symm_apply (labels q)
    rw [hrank] at hheight
    exact Finset.mem_image.mpr ⟨e (0, 0), Finset.mem_univ _, hheight.symm⟩
  -- Each jammed point keeps its distinct close neighbour in the larger set.
  change coordinateJammed heights δ ≤ coordinateJammed C.2.val δ
  rw [coordinateJammed_eq_finset_card heights hinj,
    coordinateJammed_eq_finset_card C.2.val C.2.property.1.injective]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hy', z, hz, hne, hgap⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hpoints hy', z, hpoints hz, hne, hgap⟩

/-- The large-component event of DV Proposition 5.9 is contained in strict
confinement failure together with the union of the full interval-count events
in (49). Each event tests whether twice the centered interval count at its
endpoint clock is at least the block size. -/
theorem component_event_subset_rigidity_windows {Ω : Type*} {ℓ m k : ℕ} {δ b : ℝ}
    (a : Ω → Vertex k ℓ → Vertex k ℓ → Bool)
    (x : ∀ ω, LegalFiber δ (a ω))
    (clock : Fin (ℓ + 1) → ℝ)
    (physical : Ω → LineEnsemble)
    (centered : Ω → (r : Fin (ℓ + 1)) → AiryIntervalSource (clock r))
    (hread : ∀ ω (q : Fin k) r, (x ω).val q r = physical ω q.val (clock r))
    (hcenter : ∀ ω r (j : ℕ),
      (centered ω r).val j (clock r) = physical ω j (clock r) + (clock r) ^ 2)
    (hm : 6 ≤ m) (hb : 0 ≤ b) :
    let κ : ℝ := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
    let A (i : ℕ) := κ * (i : ℝ) ^ ((2 : ℝ) / 3) +
      b * (i : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (k + 1)
    let L (i j : ℕ) := κ * m * (i : ℝ) ^ (-(1 : ℝ) / 3) +
      2 * b * (j : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (k + 1)
    {ω | ∃ v : Vertex k ℓ, m ≤ (componentRows (a ω) v).card} ⊆
    {ω | ∀ (q : Fin k) (r : Fin (ℓ + 1)),
      |(x ω).val q r + (clock r) ^ 2 + κ * ((q.val + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)| <
        b * ((q.val + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (k + 1)}ᶜ ∪
      ⋃ (q : {q : Fin k // m ≤ q.val + 1}) (r : Fin (ℓ + 1)),
        let i := q.val.val + 1
        let j := i - m + 1
        {ω | m ≤ 2 * coordinateJammed
          (intervalConfiguration (clock r) (-A i) (-A i + L i j)
            (le_add_of_nonneg_right (by
              have hlog := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k))
              dsimp [L, κ, i, j]
              positivity)) (centered ω r)).2.val δ} := by
  classical
  intro κ A L ω hcomponent
  obtain ⟨v, hcard⟩ := hcomponent
  -- Keep the strict confinement event for the split and weaken only for localization.
  by_cases hconf : ∀ (q : Fin k) (r : Fin (ℓ + 1)),
      |(x ω).val q r + (clock r) ^ 2 +
        (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * ((q.val + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)| <
        b * ((q.val + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) * Real.log (k + 1)
  · apply Or.inr
    obtain ⟨s, hs, r, _, _, hwindow, hjam⟩ :=
      component_jammed_rigidity_window (k := k) (a ω) (x ω) v clock hm hcard hb
        (fun q r => (hconf q r).le)
    -- Index the union by the last selected rank and the chosen endpoint clock.
    let last : {q : Fin k // m ≤ q.val + 1} :=
      ⟨⟨s + m - 1, by omega⟩, by change m ≤ s + m - 1 + 1; omega⟩
    refine mem_iUnion.mpr ⟨last, mem_iUnion.mpr ⟨r, ?_⟩⟩
    let i := last.val.val + 1
    let j := i - m + 1
    have hi : i = s + m := by dsimp [i, last]; omega
    have hj : j = s + 1 := by dsimp only [j]; omega
    -- Read the selected coordinates as labels of the full centered ensemble.
    have hheight (q : Fin m) :
        (centered ω r).val (s + q.val) (clock r) =
          (x ω).val ⟨s + q.val, by omega⟩ r + (clock r) ^ 2 := by
      rw [hcenter, hread]
    have hmem (q : Fin m) :
        (centered ω r).val (s + q.val) (clock r) ∈ Icc (-A i) (-A i + L i j) := by
      simpa only [A, L, κ, hi, hj, hheight] using hwindow q
    let labels (q : Fin m) :
        {p : ℕ // (centered ω r).val p (clock r) ∈ Icc (-A i) (-A i + L i j)} :=
      ⟨s + q.val, hmem q⟩
    have hinj : Function.Injective labels := by
      intro q q' h
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg Subtype.val h)
    have hjam' : m ≤ 2 * coordinateJammed (fun q : Fin m =>
        (centered ω r).val (s + q.val) (clock r)) δ := by
      simpa only [hheight] using hjam
    -- Transfer the count to the full interval and multiply its bound by two.
    exact hjam'.trans (Nat.mul_le_mul_left 2
      (coordinateJammed_le_intervalConfiguration _ (centered ω r) ⟨labels, hinj⟩ (by omega) δ))
  · exact Or.inl hconf

end PathLaws.DL
