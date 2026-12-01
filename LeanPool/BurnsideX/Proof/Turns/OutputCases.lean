/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProductTriangles
public import LeanPool.BurnsideX.Proof.Turns.TriangleRetention
public import LeanPool.BurnsideX.Proof.Turns.EndpointFreeness
public import LeanPool.BurnsideX.ART.Word.PartialCancellation

/-!
# Literal composition of two turn triangles

These lemmas keep the selected triangles explicit. They classify the second
triangle's position and prove that a long complement leaves a nonempty middle;
they do not postulate the existence of a product decomposition.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A cut of `L ++ D ++ V` is either inside the old left context, inside
the correction side D, or strictly inside the remaining middle V. Endpoints
are included in the first two cases, keeping the last remainder nonempty. -/
theorem three_positions_of_triangle_cut {α : Type*} (L D V P E : List α)
    (hcut : P ++ E = L ++ D ++ V) :
    P <+: L ∨
      (∃ D' : List α, D' ≠ [] ∧ D' <+: D ∧ P = L ++ D' ∧ V <:+ E) ∨
      ∃ v' : List α, v' ≠ [] ∧ P = L ++ D ++ v' ∧ V = v' ++ E := by
  have hcut' : P ++ E = L ++ (D ++ V) := by
    simpa only [List.append_assoc] using hcut
  rcases List.append_eq_append_iff.mp hcut' with
    ⟨J, hL, _⟩ | ⟨J, hP, hrest⟩
  · exact Or.inl ⟨J, hL.symm⟩
  · rcases List.append_eq_append_iff.mp hrest.symm with
      ⟨H, hJ, hE⟩ | ⟨v', hD, hV⟩
    · by_cases hJempty : J = []
      · left
        rw [hP, hJempty, List.append_nil]
      · right
        left
        exact ⟨J, hJempty, ⟨H, hJ.symm⟩, hP, ⟨H, hE.symm⟩⟩
    · by_cases hv : v' = []
      · by_cases hDempty : D = []
        · left
          rw [hP, hD, hv, hDempty, List.nil_append, List.append_nil]
        · right
          left
          refine ⟨D, hDempty, List.prefix_refl _, ?_, ?_⟩
          · simpa only [hv, List.append_nil] using hP.trans (congrArg (L ++ ·) hD)
          · rw [hv, List.nil_append] at hV
            rw [hV]
      · right
        right
        refine ⟨v', hv, ?_, hV⟩
        simpa only [List.append_assoc] using hP.trans (congrArg (L ++ ·) hD)

/-- The cut classification gives the three literal output shapes after the
second triangle: a nonempty middle survives, a nonempty part of the first
correction side survives, or that correction side is completely absorbed. -/
theorem three_outputs_of_triangle_cut {α : Type*} (L D V P E F R B : List α)
    (hcut : P ++ E = L ++ D ++ V) (houtput : B = P ++ F ++ R) :
    (∃ v' : List α, v' ≠ [] ∧ V = v' ++ E ∧ B = L ++ D ++ v' ++ F ++ R) ∨
      (∃ D' : List α, D' ≠ [] ∧ D' <+: D ∧ V <:+ E ∧ B = L ++ D' ++ F ++ R) ∨
      ∃ L' : List α, L' <+: L ∧ B = L' ++ F ++ R := by
  rcases three_positions_of_triangle_cut L D V P E hcut with
    hleft | ⟨D', hnonempty, hprefix, hP, hV⟩ | ⟨v', hnonempty, hP, hV⟩
  · exact Or.inr (Or.inr ⟨P, hleft, houtput⟩)
  · exact Or.inr (Or.inl ⟨D', hnonempty, hprefix, hV, by rw [houtput, hP]⟩)
  · exact Or.inl ⟨v', hnonempty, hV, by rw [houtput, hP]⟩

/-- Once the first triangle has removed D₂ from a complement of length at
least thirty periods, the second triangle cannot cross its remaining middle.
The resulting literal Type 2 decomposition loses strictly less than thirty
periods altogether. -/
theorem two_triangle_middle_retention (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a d₁ d₂ d₃ e₁ e₂ e₃ p q B : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r)
    (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (hE : IsCanonicalTriangle n (r - 1) e₁ e₂ e₃)
    (L L' R v V : List (Fin m × Bool))
    (hleft : L = L' ++ d₁.toWord) (hfirst : v = d₂.toWord ++ V)
    (hsecond : p.toWord ++ e₁.toWord = (L' ++ d₃.toWord) ++ V)
    (hright : e₂.toWord ++ q.toWord = R)
    (houtput : B.toWord = p.toWord ++ e₃.toWord ++ q.toWord)
    (K : ℕ) (hperiod : v <:+: (List.replicate K a.toWord).flatten)
    (hlong : 30 * a.toWord.length ≤ v.length) :
    ∃ v' : List (Fin m × Bool), v' ≠ [] ∧
      L = L' ++ d₁.toWord ∧ R = e₂.toWord ++ q.toWord ∧
      V = v' ++ e₁.toWord ∧ p.toWord = L' ++ d₃.toWord ++ v' ∧
      v = d₂.toWord ++ v' ++ e₁.toWord ∧
      B.toWord = L' ++ d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord ∧
      v.length < v'.length + 30 * a.toWord.length := by
  have hdsub : d₂.toWord <:+: v := by
    rw [hfirst]
    exact List.infix_append_left
  have hdshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev a d₂ ha 15 K hD.free.2.1 d₂.toWord
      (List.infix_refl _) (hdsub.trans hperiod)
  have hVsub : V <:+: v := by
    rw [hfirst]
    exact List.infix_append_right
  have hvlen := congrArg List.length hfirst
  simp only [List.length_append] at hvlen
  have hVlong : 15 * a.toWord.length ≤ V.length := by omega
  obtain ⟨v', hp, hV, hretained⟩ := periodic_suffix_retained_by_triangle
    m n hm hn hbound r hr hprev a p e₁ e₂ e₃ ha hE (L' ++ d₃.toWord) V K
      (hVsub.trans hperiod) hVlong hsecond
  have hbound' : v.length < v'.length + 30 * a.toWord.length := by omega
  have hnonempty : v' ≠ [] := by
    intro hempty
    rw [hempty, List.length_nil, Nat.zero_add] at hbound'
    omega
  refine ⟨v', hnonempty, hleft, hright.symm, hV, hp, ?_, ?_, hbound'⟩
  · rw [hfirst, hV, List.append_assoc]
  · rw [houtput, hp]

/-- A genuine selected product triangle supplies the second witness in the
long-middle regime.  Its cancellation word is the explicitly supplied X,
because the displayed residual seam is reduced. -/
theorem exists_two_triangle_middle_retention (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a d₁ d₂ d₃ A C : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (hA : A ∈ canonicalWords n (r - 1)) (hC : C ∈ canonicalWords n (r - 1))
    (L L' R v V X : List (Fin m × Bool))
    (hleft : L = L' ++ d₁.toWord) (hfirst : v = d₂.toWord ++ V)
    (hAword : A.toWord = (L' ++ d₃.toWord ++ V) ++ X)
    (hCword : C.toWord = FreeGroup.invRev X ++ R)
    (hred : FreeGroup.IsReduced ((L' ++ d₃.toWord ++ V) ++ R))
    (K : ℕ) (hperiod : v <:+: (List.replicate K a.toWord).flatten)
    (hlong : 30 * a.toWord.length ≤ v.length) :
    ∃ p q e₁ e₂ e₃ : FreeGroup (Fin m), ∃ v' : List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) e₁ e₂ e₃ ∧ v' ≠ [] ∧
      L = L' ++ d₁.toWord ∧ R = e₂.toWord ++ q.toWord ∧
      V = v' ++ e₁.toWord ∧ p.toWord = L' ++ d₃.toWord ++ v' ∧
      v = d₂.toWord ++ v' ++ e₁.toWord ∧
      (rankCanonicalForm n (r - 1) (A * C)).toWord =
        L' ++ d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord ∧
      v.length < v'.length + 30 * a.toWord.length := by
  obtain ⟨p, q, e₁, e₂, e₃, hE, hp, hq, houtput⟩ :=
    exists_triangle_after_known_cancellation (hprev (r - 1) le_rfl) A C hA hC
      (L' ++ d₃.toWord ++ V) R X hAword hCword hred
  obtain ⟨v', hnonempty, hL, hR, hV, hp', hv, hB, hbound'⟩ :=
    two_triangle_middle_retention m n hm hn hbound r hr hprev
      a d₁ d₂ d₃ e₁ e₂ e₃ p q (rankCanonicalForm n (r - 1) (A * C))
        ha hD hE L L' R v V hleft hfirst hp hq houtput K hperiod hlong
  exact ⟨p, q, e₁, e₂, e₃, v', hE, hnonempty, hL, hR, hV, hp', hv, hB, hbound'⟩

/-- In the nonempty-complement case, reducedness of the original complement
in its right context already proves that the common cap is the full second
cancellation.  No reduced-seam hypothesis is added to the turn construction. -/
theorem exists_two_triangle_middle_retention_of_reduced_complement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a d₁ d₂ d₃ A C : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (hA : A ∈ canonicalWords n (r - 1)) (hC : C ∈ canonicalWords n (r - 1))
    (L L' R v V X : List (Fin m × Bool))
    (hleft : L = L' ++ d₁.toWord) (hfirst : v = d₂.toWord ++ V)
    (hAword : A.toWord = (L' ++ d₃.toWord ++ V) ++ X)
    (hCword : C.toWord = FreeGroup.invRev X ++ R)
    (hcomplement : FreeGroup.IsReduced (v ++ R))
    (K : ℕ) (hperiod : v <:+: (List.replicate K a.toWord).flatten)
    (hlong : 30 * a.toWord.length ≤ v.length) :
    ∃ p q e₁ e₂ e₃ : FreeGroup (Fin m), ∃ v' : List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) e₁ e₂ e₃ ∧ v' ≠ [] ∧
      L = L' ++ d₁.toWord ∧ R = e₂.toWord ++ q.toWord ∧
      V = v' ++ e₁.toWord ∧ p.toWord = L' ++ d₃.toWord ++ v' ∧
      v = d₂.toWord ++ v' ++ e₁.toWord ∧
      (rankCanonicalForm n (r - 1) (A * C)).toWord =
        L' ++ d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord ∧
      v.length < v'.length + 30 * a.toWord.length := by
  have hdsub : d₂.toWord <:+: v := by
    rw [hfirst]
    exact List.infix_append_left
  have hdshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev a d₂ ha 15 K hD.free.2.1 d₂.toWord
      (List.infix_refl _) (hdsub.trans hperiod)
  have hVne : V ≠ [] := by
    intro hzero
    rw [hzero, List.append_nil] at hfirst
    rw [hfirst] at hlong
    omega
  have hprefix : FreeGroup.IsReduced (L' ++ d₃.toWord ++ V) := by
    have hAred : FreeGroup.IsReduced A.toWord := FreeGroup.isReduced_toWord
    apply hAred.infix
    exact ⟨[], X, by simpa only [List.nil_append] using hAword.symm⟩
  have hVR : FreeGroup.IsReduced (V ++ R) := by
    apply hcomplement.infix
    exact ⟨d₂.toWord, [], by
      simpa only [List.append_nil, List.append_assoc] using
        (congrArg (fun w => w ++ R) hfirst.symm)⟩
  have hred := FreeGroup.IsReduced.append_overlap hprefix hVR hVne
  exact exists_two_triangle_middle_retention m n hm hn hbound r hr hprev
    a d₁ d₂ d₃ A C ha hD hA hC L L' R v V X hleft hfirst hAword hCword
      hred K hperiod hlong

/-- Two actual selected triangles give the Type 2 output once the canonical
three-factor cap formulas have been established.  Both cancellation seams
are proved from the reduced complement and the canonical input words. -/
theorem exists_two_triangle_output_of_three_canonical_factors (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a Z₁ Z₂ Z₃ : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hZ₁ : Z₁ ∈ canonicalWords n (r - 1))
    (hZ₂ : Z₂ ∈ canonicalWords n (r - 1))
    (hZ₃ : Z₃ ∈ canonicalWords n (r - 1))
    (L R v W T : List (Fin m × Bool))
    (hword₁ : Z₁.toWord = L ++ W)
    (hword₂ : Z₂.toWord = FreeGroup.invRev W ++ v ++ T)
    (hword₃ : Z₃.toWord = FreeGroup.invRev T ++ R)
    (hcomplement : FreeGroup.IsReduced (L ++ v ++ R))
    (K : ℕ) (hperiod : v <:+: (List.replicate K a.toWord).flatten)
    (hlong : 30 * a.toWord.length ≤ v.length) :
    ∃ L' R' d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ v' : List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧
      IsCanonicalTriangle n (r - 1) e₁ e₂ e₃ ∧ v' ≠ [] ∧
      L = L'.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ R'.toWord ∧
      v = d₂.toWord ++ v' ++ e₁.toWord ∧
      (rankCanonicalForm n (r - 1) (Z₁ * Z₂ * Z₃)).toWord =
        L'.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ R'.toWord ∧
      v.length < v'.length + 30 * a.toWord.length := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hvne : v ≠ [] := by
    intro hzero
    rw [hzero, List.length_nil] at hlong
    omega
  have hright : FreeGroup.IsReduced (v ++ T) := by
    have hZ₂red : FreeGroup.IsReduced Z₂.toWord := FreeGroup.isReduced_toWord
    apply hZ₂red.infix
    exact ⟨FreeGroup.invRev W, [], by
      simpa only [List.append_nil, List.append_assoc] using hword₂.symm⟩
  have hred : FreeGroup.IsReduced (L ++ (v ++ T)) := by
    simpa only [List.append_assoc] using
      FreeGroup.IsReduced.append_overlap hcomplement.left_of_append hright hvne
  obtain ⟨p₀, q₀, d₁, d₂, d₃, hD, hp₀, hq₀, hfirstoutput⟩ :=
    exists_triangle_after_known_cancellation (hprev (r - 1) le_rfl) Z₁ Z₂ hZ₁ hZ₂
      L (v ++ T) W hword₁ (by simpa only [List.append_assoc] using hword₂) hred
  obtain ⟨V, hqV, hvV, _⟩ := periodic_prefix_retained_by_triangle
    m n hm hn hbound r hr hprev a q₀ d₁ d₂ d₃ ha hD v T K hperiod
      (by omega) hq₀
  have hmiddleword : (rankCanonicalForm n (r - 1) (Z₁ * Z₂)).toWord =
      (p₀.toWord ++ d₃.toWord ++ V) ++ T := by
    simp only [hfirstoutput, hqV, List.append_assoc]
  have hrightcomplement : FreeGroup.IsReduced (v ++ R) := by
    apply hcomplement.infix
    exact ⟨L, [], by simp only [List.append_nil, List.append_assoc]⟩
  obtain ⟨p, q, e₁, e₂, e₃, v', hE, hv', hL, hR, _, _, hv, houtput, hbound'⟩ :=
    exists_two_triangle_middle_retention_of_reduced_complement
      m n hm hn hbound r hr hprev a d₁ d₂ d₃
        (rankCanonicalForm n (r - 1) (Z₁ * Z₂)) Z₃ ha hD
          (rankCanonicalForm_mem (hprev (r - 1) le_rfl) _) hZ₃
          L p₀.toWord R v V T hp₀.symm hvV hmiddleword hword₃
            hrightcomplement K hperiod hlong
  refine ⟨p₀, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hD, hE, hv', hL, hR, hv, ?_, hbound'⟩
  simpa only [rankCanonicalForm_mul_left (hprev (r - 1) le_rfl)] using houtput

/-- The first outer-cap multiplication has its full cancellation at the
displayed cap.  Maximality is used only for the original occurrence, not for
the auxiliary power of exponent N.  The selected triangle leaves the final
inverse cap untouched. -/
theorem exists_first_turn_triangle_from_outer_caps (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a A Z₁ Z₂ : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (L u R X Y : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hZ₁ : Z₁ ∈ canonicalWords n (r - 1))
    (hZ₂ : Z₂ ∈ canonicalWords n (r - 1))
    (N H : ℕ) (hH : N + 15 ≤ H)
    (hword₁ : Z₁.toWord = L ++ (List.replicate N a.toWord).flatten ++ X)
    (hword₂ : Z₂.toWord = FreeGroup.invRev X ++
      (List.replicate H a⁻¹.toWord).flatten ++ FreeGroup.invRev Y) :
    ∃ p q d₁ d₂ d₃ : FreeGroup (Fin m), ∃ V : List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧
      L = p.toWord ++ d₁.toWord ∧
      (List.replicate (H - N) a⁻¹.toWord).flatten = d₂.toWord ++ V ∧
      q.toWord = V ++ FreeGroup.invRev Y ∧
      (rankCanonicalForm n (r - 1) (Z₁ * Z₂)).toWord =
        p.toWord ++ d₃.toWord ++ V ++ FreeGroup.invRev Y ∧
      (List.replicate (H - N) a⁻¹.toWord).flatten.length <
        V.length + 15 * a.toWord.length ∧ V ≠ [] := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    rw [inv_pow]
    exact relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hsplit : (List.replicate H a⁻¹.toWord).flatten =
      (List.replicate N a⁻¹.toWord).flatten ++
        (List.replicate (H - N) a⁻¹.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : N ≤ H)]
  let W := (List.replicate N a.toWord).flatten ++ X
  let U := (List.replicate (H - N) a⁻¹.toWord).flatten
  have hword₁' : Z₁.toWord = L ++ W := by
    simpa only [W, List.append_assoc] using hword₁
  have hword₂' : Z₂.toWord = FreeGroup.invRev W ++ (U ++ FreeGroup.invRev Y) := by
    simp only [W, U, FreeGroup.invRev_append, invRev_flatten_replicate,
      ← FreeGroup.toWord_inv, hword₂, hsplit, List.append_assoc]
  have hUlong : 15 * a.toWord.length ≤ U.length := by
    simp only [U, List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, FreeGroup.toWord_inv, FreeGroup.invRev_length]
    exact Nat.mul_le_mul_right a.toWord.length (by omega : 15 ≤ H - N)
  have hUne : U ≠ [] := by
    intro hzero
    rw [hzero, List.length_nil] at hUlong
    omega
  have hleftred : FreeGroup.IsReduced (L ++ U) :=
    hmax.isReduced_left_inverse_cap m n hm hn hbound r hprev A L u R a ha K hu (H - N)
  have hrightred : FreeGroup.IsReduced (U ++ FreeGroup.invRev Y) := by
    have hZ₂red : FreeGroup.IsReduced Z₂.toWord := FreeGroup.isReduced_toWord
    apply hZ₂red.infix
    exact ⟨FreeGroup.invRev W, [], by
      simpa only [List.append_nil] using hword₂'.symm⟩
  have hred : FreeGroup.IsReduced (L ++ (U ++ FreeGroup.invRev Y)) := by
    simpa only [List.append_assoc] using
      FreeGroup.IsReduced.append_overlap hleftred hrightred hUne
  obtain ⟨p, q, d₁, d₂, d₃, hD, hp, hq, houtput⟩ :=
    exists_triangle_after_known_cancellation (hprev (r - 1) le_rfl)
      Z₁ Z₂ hZ₁ hZ₂ L (U ++ FreeGroup.invRev Y) W hword₁' hword₂' hred
  obtain ⟨V, hqV, hUV, hretained⟩ := periodic_prefix_retained_by_triangle
    m n hm hn hbound r hr hprev a⁻¹ q d₁ d₂ d₃ hainv hD
      U (FreeGroup.invRev Y) (H - N) (List.infix_refl _) (by
        simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
          (show 15 * a.toWord.length ≤ U.length by omega)) hq
  have hretained' : U.length < V.length + 15 * a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hretained
  refine ⟨p, q, d₁, d₂, d₃, V, hD, hp.symm, hUV, hqV, ?_, hretained', ?_⟩
  · simp only [houtput, hqV, List.append_assoc]
  · intro hzero
    rw [hzero, List.length_nil, Nat.zero_add] at hretained'
    omega

/-- The actual selected second triangle has one of the three turn-output
positions. Its full cancellation first absorbs the known common cap; the
remaining cut is then classified against the first correction side D.
The strict-middle case retains its exact central word, whereas equality at
the boundary belongs to the nonempty-side or absorbed-side case. -/
theorem exists_selected_three_turn_output_positions {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n i)
    (hB : B ∈ canonicalWords n i) (L D V Y T : List (Fin m × Bool))
    (hwordA : A.toWord = L ++ D ++ V ++ FreeGroup.invRev Y)
    (hwordB : B.toWord = Y ++ T) :
    ∃ p q c e₁ e₂ e₃ : FreeGroup (Fin m),
      IsCanonicalTriangle n i e₁ e₂ e₃ ∧ TriangleRealizes n i A B p q c e₁ e₂ e₃ ∧
      ∃ X₀ : List (Fin m × Bool), c.toWord = X₀ ++ FreeGroup.invRev Y ∧
        ((∃ v' : List (Fin m × Bool), v' ≠ [] ∧
            V = v' ++ (e₁.toWord ++ X₀) ∧
            (rankCanonicalForm n i (A * B)).toWord = L ++ D ++ v' ++ e₃.toWord ++ q.toWord) ∨
          (∃ D' : List (Fin m × Bool), D' ≠ [] ∧ D' <+: D ∧
            V <:+ e₁.toWord ++ X₀ ∧
            (rankCanonicalForm n i (A * B)).toWord = L ++ D' ++ e₃.toWord ++ q.toWord) ∨
          ∃ L' : List (Fin m × Bool), L' <+: L ∧
            (rankCanonicalForm n i (A * B)).toWord = L' ++ e₃.toWord ++ q.toWord) := by
  have hreal := (hcore.triangle A hA B hB).1
  generalize htuple : triangles i A B = t at hreal
  obtain ⟨p, q, c, e₁, e₂, e₃⟩ := t
  obtain ⟨hE, hleft, hright, hred, houtput⟩ :=
    (triangleRealizes_iff n i A B p q c e₁ e₂ e₃).mp hreal
  have hcapleft : FreeGroup.invRev Y <:+ A.toWord :=
    ⟨L ++ D ++ V, hwordA.symm⟩
  have hcapright : FreeGroup.invRev (FreeGroup.invRev Y) <+: B.toWord := by
    rw [FreeGroup.invRev_invRev]
    exact ⟨T, hwordB.symm⟩
  obtain ⟨X₀, hcancel⟩ := matching_suffix_isSuffix_full_cancellation A B
    (p.toWord ++ e₁.toWord) (e₂.toWord ++ q.toWord) c.toWord (FreeGroup.invRev Y)
      hleft (by simpa only [FreeGroup.toWord_inv, List.append_assoc] using hright)
      (by simpa only [List.append_assoc] using hred) hcapleft hcapright
  have hcut : p.toWord ++ (e₁.toWord ++ X₀) = L ++ D ++ V := by
    apply List.append_cancel_right (bs := FreeGroup.invRev Y)
    simpa only [← hcancel, List.append_assoc] using hleft.symm.trans hwordA
  refine ⟨p, q, c, e₁, e₂, e₃, hE, hreal, X₀, hcancel.symm, ?_⟩
  exact three_outputs_of_triangle_cut L D V p.toWord (e₁.toWord ++ X₀)
    e₃.toWord q.toWord (rankCanonicalForm n i (A * B)).toWord hcut houtput

end BurnsideX.Proof
