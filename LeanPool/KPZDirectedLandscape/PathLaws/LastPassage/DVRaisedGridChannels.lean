/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeSeparatingRank
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeSeparatedEndpoints

/-! Parameter estimates for the raised grid in Dauvergne–Virág Lemma 7.3. -/

@[expose] public section

namespace PathLaws.LastPassage.DVRaisedGridChannels

/-- The time and spacing estimates used in Dauvergne–Virág Lemma 7.3,
Step 2, following the bound on `b`. -/
theorem grid_channel_parameters {k m γ T b : ℝ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hγ : 0 ≤ γ)
    (htime : T ≤ k ^ (-(2 : ℝ) / 3 - γ)) (hb : 0 < b)
    (hbudget : b ≤ k ^ (γ / 4) / m) :
    T ≤ 1 ∧ b * Real.sqrt T ≤ k ^ (-(1 : ℝ) / 3 - γ / 4) ∧
      m * (b * Real.sqrt T) ≤ k ^ (-(1 : ℝ) / 3 - γ / 4) := by
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  -- Bound the time and take its square root.
  have hT_one : T ≤ 1 := by
    refine htime.trans ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos hk (by linarith)
  have hsqrt : Real.sqrt T ≤ k ^ (-(1 : ℝ) / 3 - γ / 2) := by
    calc
      Real.sqrt T ≤ Real.sqrt (k ^ (-(2 : ℝ) / 3 - γ)) :=
        Real.sqrt_le_sqrt htime
      _ = k ^ ((-(2 : ℝ) / 3 - γ) * (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hkpos.le]
      _ = k ^ (-(1 : ℝ) / 3 - γ / 2) := by congr 1; ring
  -- Multiply the budget by the square-root bound and combine powers.
  have hbm : m * b ≤ k ^ (γ / 4) := by
    have h := (le_div_iff₀ hmpos).mp hbudget
    nlinarith
  have hmultiplied :
      m * (b * Real.sqrt T) ≤ k ^ (-(1 : ℝ) / 3 - γ / 4) := by
    calc
      m * (b * Real.sqrt T) = (m * b) * Real.sqrt T := by ring
      _ ≤ k ^ (γ / 4) * k ^ (-(1 : ℝ) / 3 - γ / 2) :=
        mul_le_mul hbm hsqrt (Real.sqrt_nonneg T) (by positivity)
      _ = k ^ (-(1 : ℝ) / 3 - γ / 4) := by
        rw [← Real.rpow_add hkpos]
        congr 1
        ring
  -- The cap parameter is at least one, giving the unmultiplied estimate.
  have hunmultiplied : b * Real.sqrt T ≤ m * (b * Real.sqrt T) := by
    have hnonneg : 0 ≤ b * Real.sqrt T :=
      mul_nonneg hb.le (Real.sqrt_nonneg T)
    nlinarith
  exact ⟨hT_one, hunmultiplied.trans hmultiplied, hmultiplied⟩

/-- The three terms on the left of Dauvergne–Virág Lemma 7.3, (59),
are bounded by three copies of the middle term when `γ ≤ 2`. -/
theorem equation_59_left_bound {k γ : ℝ} (hk : 1 ≤ k) (hγ : γ ≤ 2) :
    k ^ (-(1 : ℝ) / 3 + γ / 4) + k ^ ((2 : ℝ) / 3 - γ / 4) +
      k ^ (γ / 4 - (1 : ℝ) / 3) ≤ 3 * k ^ ((2 : ℝ) / 3 - γ / 4) := by
  -- Compare exponents using the upper bound on γ.
  have h₁ : k ^ (-(1 : ℝ) / 3 + γ / 4) ≤ k ^ ((2 : ℝ) / 3 - γ / 4) :=
    Real.rpow_le_rpow_of_exponent_le hk (by linarith)
  have h₂ : k ^ (γ / 4 - (1 : ℝ) / 3) ≤ k ^ ((2 : ℝ) / 3 - γ / 4) :=
    Real.rpow_le_rpow_of_exponent_le hk (by linarith)
  linarith

/-- The strict form of the estimate in Dauvergne–Virág Lemma 7.3, (59),
with the explicit logarithmic threshold for a positive gap coefficient. -/
theorem equation_59_strict {k γ g : ℝ} (hk : 1 ≤ k) (hγ : γ ≤ 2)
    (hg : 0 < g) (hlog : 4 * Real.log (1 + 3 / g) ≤ γ * Real.log k) :
    k ^ (-(1 : ℝ) / 3 + γ / 4) + k ^ ((2 : ℝ) / 3 - γ / 4) +
      k ^ (γ / 4 - (1 : ℝ) / 3) < g * k ^ ((2 : ℝ) / 3) := by
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hbase : 0 < 1 + 3 / g := by positivity
  -- Exponentiate the logarithmic threshold, keeping its strict slack.
  have hexp : k ^ (-γ / 4) ≤ (1 + 3 / g)⁻¹ := by
    rw [Real.rpow_def_of_pos hkpos, ← Real.exp_log hbase, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hinv : (1 + 3 / g)⁻¹ < g / 3 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hbase (by norm_num : (0 : ℝ) < 3)]
    field_simp
    nlinarith
  have hsmall : 3 * k ^ (-γ / 4) < g := by linarith
  -- Factor the middle power and multiply by its positive leading factor.
  have hfactor : k ^ ((2 : ℝ) / 3 - γ / 4) =
      k ^ ((2 : ℝ) / 3) * k ^ (-γ / 4) := by
    rw [← Real.rpow_add hkpos]
    congr 1
    ring
  have hscale := mul_lt_mul_of_pos_left hsmall (Real.rpow_pos_of_pos hkpos ((2 : ℝ) / 3))
  have hleft := equation_59_left_bound hk hγ
  rw [hfactor] at hleft
  nlinarith

/-- The explicit coefficient in Dauvergne–Virág Lemma 7.3, (59), is
positive because the two ranks are strictly ordered. -/
theorem equation_59_gap_pos :
    0 < (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3)) := by
  -- The coefficient and the difference of the two powers are positive.
  apply mul_pos (Real.rpow_pos_of_pos (by positivity) _)
  apply sub_pos.mpr
  exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

/-- Dauvergne–Virág Lemma 7.3, (59), with strict slack under the explicit
logarithmic threshold stated using its actual gap coefficient. -/
theorem equation_59_source {k γ : ℝ} (hk : 1 ≤ k) (hγ : γ ≤ 2)
    (hlog : 4 * Real.log (1 + 3 / ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3)))) ≤
      γ * Real.log k) :
    k ^ (-(1 : ℝ) / 3 + γ / 4) + k ^ ((2 : ℝ) / 3 - γ / 4) +
      k ^ (γ / 4 - (1 : ℝ) / 3) <
        ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
          ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3))) *
            k ^ ((2 : ℝ) / 3) := by
  -- Insert the positive source coefficient into the strict estimate.
  exact equation_59_strict hk hγ equation_59_gap_pos hlog

/-- The exact midpoint and terminal ranks bound the parabolic height gap in
Dauvergne–Virág Lemma 7.3, equations (58)–(59). -/
theorem midpoint_terminal_power_gap (k : ℕ) :
    ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3)) *
        (k : ℝ) ^ ((2 : ℝ) / 3) ≤
      ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) -
        ((3 * k / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  -- The midpoint is at most 3k/2, and the terminal rank is at least 2k.
  have hmidnat : 3 * k / 2 * 2 ≤ 3 * k := Nat.div_mul_le_self _ _
  have hmidcast : (((3 * k / 2 * 2 : ℕ) : ℝ)) ≤ ((3 * k : ℕ) : ℝ) := by
    exact_mod_cast hmidnat
  have hmid : ((3 * k / 2 : ℕ) : ℝ) ≤ (3 : ℝ) / 2 * k := by
    push_cast at hmidcast
    linarith
  have htop : (2 : ℝ) * k ≤ ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
  -- Monotonicity and the product rule transfer those rank bounds to powers.
  have hm := Real.rpow_le_rpow (Nat.cast_nonneg (3 * k / 2)) hmid (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have ht := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2 * k) htop (by norm_num : (0 : ℝ) ≤ 2 /
    3)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) hk] at hm
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hk] at ht
  nlinarith

/-- Source condition (ii) yields the strict terminal comparison at the exact
midpoint rank in Dauvergne–Virág Lemma 7.3, equations (58)–(59). -/
theorem midpoint_terminal_comparison {k m : ℕ} {γ T b u z : ℝ}
    (hk : 3 ≤ k) (hm : 1 ≤ m) (hγ : 0 ≤ γ) (hγupper : γ ≤ 2)
    (htime : T ≤ (k : ℝ) ^ (-(2 : ℝ) / 3 - γ)) (hb : 0 < b)
    (hbudget : b ≤ (k : ℝ) ^ (γ / 4) / (m : ℝ))
    (hlog : 4 * Real.log (1 + 3 / ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3)))) ≤
      γ * Real.log k)
    (hmid : -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      ((3 * k / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - u ^ 2 -
        b * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ z) :
    (-(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - u ^ 2 +
        b * (k : ℝ) ^ (-(1 : ℝ) / 3)) +
      ((2 * k + 1 - 3 * k / 2 : ℕ) : ℝ) * (b * Real.sqrt T) < z := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0 : ℝ) < k := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- The source budget bounds both the endpoint offset and each spacing.
  have hspace := (grid_channel_parameters hk1 hm1 hγ htime hb hbudget).2.1
  have hmpos : (0 : ℝ) < m := by linarith
  have hbpower : b ≤ (k : ℝ) ^ (γ / 4) := by
    have h := (le_div_iff₀ hmpos).mp hbudget
    nlinarith
  have hoffset : b * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤
      (k : ℝ) ^ (γ / 4 - (1 : ℝ) / 3) := by
    calc
      _ ≤ (k : ℝ) ^ (γ / 4) * (k : ℝ) ^ (-(1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hbpower (Real.rpow_nonneg hkpos.le _)
      _ = _ := by rw [← Real.rpow_add hkpos]; congr 1; ring
  have hrnat : 2 * k + 1 - 3 * k / 2 ≤ k := by omega
  have hr : ((2 * k + 1 - 3 * k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hrnat
  have hsteps : ((2 * k + 1 - 3 * k / 2 : ℕ) : ℝ) * (b * Real.sqrt T) ≤
      (k : ℝ) ^ ((2 : ℝ) / 3 - γ / 4) := by
    calc
      _ ≤ (k : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4) :=
        mul_le_mul hr hspace (mul_nonneg hb.le (Real.sqrt_nonneg T)) hkpos.le
      _ = _ := by
        nth_rewrite 1 [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hkpos]
        congr 1
        ring
  -- The strict (59) estimate is smaller than the actual rank gap.
  have h59 := equation_59_source hk1 hγupper hlog
  have hexponents : (-(1 : ℝ) / 3 + γ / 4) = γ / 4 - 1 / 3 := by ring
  rw [hexponents] at h59
  have hgap := midpoint_terminal_power_gap k
  have hκ : 0 ≤ (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hgap hκ
  nlinarith

/-- On the good grid of Dauvergne–Virág Lemma 7.3, Steps 1–2, the actual
backwards envelope clears the predecessor of the selected cut at both clocks. -/
theorem good_grid_envelope_clearance {k m : ℕ} {γ T b : ℝ}
    (hk : 3 ≤ k) (hm : 1 ≤ m) (hmcap : 4 * m < k)
    (hγ : 0 ≤ γ) (hγupper : γ ≤ 2) (hT : 0 < T)
    (htime : T ≤ (k : ℝ) ^ (-(2 : ℝ) / 3 - γ)) (hb : 0 < b)
    (hbudget : b ≤ (k : ℝ) ^ (γ / 4) / (m : ℝ))
    (hlog : 4 * Real.log (1 + 3 / ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3)))) ≤
      γ * Real.log k)
    (a : AiryBridgeGraph.Vertex (2 * k) 1 → AiryBridgeGraph.Vertex (2 * k) 1 → Bool)
    (x : AiryBridgeRepresentationLaw.LegalFiber
      (5 * (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)) a)
    (hcaps : ∀ v, (AiryBridgeRepresentationLaw.componentRows a v).card ≤ m)
    (u : Fin 2 → ℝ)
    (hmid : ∀ node : Fin 2,
      -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((3 * k / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (u node) ^ 2 -
          b * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤
        x.val ⟨3 * k / 2 - 1, by omega⟩ node) :
    let Δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
    let J := AiryBridgeSeparatingRank.maximalCut Δ x.val (by omega)
    k ≤ J.val ∧ AiryBridgeSeparatingRank.eligibleCut Δ x.val J ∧
      ∀ node : Fin 2,
        AiryBridgeSeparatedEndpoints.envelope x.val node (b * Real.sqrt T)
          (-(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
            ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (u node) ^ 2 +
              b * (k : ℝ) ^ (-(1 : ℝ) / 3)) J ≤
          x.val ⟨J.val - 1, by omega⟩ node - 3 * Δ := by
  let Δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
  let J := AiryBridgeSeparatingRank.maximalCut Δ x.val (by omega)
  let r := 2 * k + 1 - 3 * k / 2
  let q := 2 * k - J.val
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hΔ : 0 < Δ := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < k) _
  -- The component cap produces the measurable cut and both endpoint gaps.
  have hcut := AiryBridgeSeparatingRank.maximalCut_good_grid_of_all_component_caps
    Δ hΔ hk hmcap a x hcaps
  have hJpos : 0 < J.val := by dsimp [J]; omega
  have hJmid : J.val + 1 ≤ 3 * k / 2 := hcut.2.2.1
  have hrpos : 0 < r := by dsimp [r]; omega
  have hrq : r ≤ q := by dsimp [r, q]; omega
  have hqpos : 0 < q := by dsimp [q]; have := J.isLt; omega
  have hq : q < 2 * k := by dsimp [q]; omega
  have hindex : 2 * k - q = J.val := by dsimp [q]; have := J.isLt; omega
  have hspacing : (m : ℝ) * (b * Real.sqrt T) ≤ Δ :=
    (grid_channel_parameters hk1 hm1 hγ htime hb hbudget).2.2
  have hsgap : 0 < b * Real.sqrt T := mul_pos hb (Real.sqrt_pos.2 hT)
  have hgap : ∀ node : Fin 2,
      4 * Δ ≤ x.val ⟨2 * k - q - 1, by omega⟩ node -
        x.val ⟨2 * k - q, by omega⟩ node := by
    intro node
    fin_cases node
    · simpa [hindex, J] using hcut.2.2.2.1
    · simpa [hindex, J] using hcut.2.2.2.2
  -- Condition (ii) and the strict form of (59) give the midpoint comparison.
  have href : ∀ node : Fin 2,
      (-(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (u node) ^ 2 +
          b * (k : ℝ) ^ (-(1 : ℝ) / 3)) + (r : ℝ) * (b * Real.sqrt T) <
        x.val ⟨2 * k - r, by omega⟩ node := by
    intro node
    have h := midpoint_terminal_comparison hk hm hγ hγupper htime hb hbudget hlog (hmid node)
    have hi : 2 * k - r = 3 * k / 2 - 1 := by dsimp [r]; omega
    simpa [r, hi] using h
  -- The envelope theorem turns the comparison and cut gaps into clearance.
  have hclear := AiryBridgeSeparatedEndpoints.separated_endpoints a x
    (fun node => -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (u node) ^ 2 +
        b * (k : ℝ) ^ (-(1 : ℝ) / 3)) q r hqpos hq hrpos hrq hsgap hspacing
    hcaps hgap le_rfl href
  refine ⟨hcut.1, hcut.2, ?_⟩
  intro node
  simpa only [hindex, Fin.eta] using hclear node

/-- The actual backwards envelope dominates every endpoint, has consecutive
spacing, and clears its terminal value, as in Dauvergne–Virág Lemma 7.3,
Step 2. Indices increase downward; reversing them gives increasing heights. -/
theorem envelope_domination_spacing {n : ℕ} (x : Fin n → Fin 2 → ℝ)
    (node : Fin 2) (s terminal : ℝ) :
    (∀ i : Fin n, x i node ≤ AiryBridgeSeparatedEndpoints.envelope x node s terminal i) ∧
    (∀ i : Fin n, ∀ hi : i.val + 1 < n,
      AiryBridgeSeparatedEndpoints.envelope x node s terminal ⟨i.val + 1, hi⟩ + s ≤
        AiryBridgeSeparatedEndpoints.envelope x node s terminal i) ∧
    (∀ hn : 0 < n, terminal + s ≤
      AiryBridgeSeparatedEndpoints.envelope x node s terminal ⟨n - 1, by omega⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Each maximum contains the observed endpoint at that row.
    intro i
    have heq : n - i.val - 1 + 1 = n - i.val := by have := i.isLt; omega
    have hi : n - (n - i.val) = i.val := by have := i.isLt; omega
    have h := AiryBridgeSeparatedEndpoints.envelopeSteps_dominates x node s terminal
      (n - i.val - 1) (by have := i.isLt; omega)
    simpa [AiryBridgeSeparatedEndpoints.envelope, heq, hi] using h
  · -- Adjacent rows are consecutive steps of the backwards recursion.
    intro i hi
    have heq : n - (i.val + 1) + 1 = n - i.val := by omega
    have h := AiryBridgeSeparatedEndpoints.envelopeSteps_spacing x node s terminal
      (n - (i.val + 1)) (by omega)
    simpa [AiryBridgeSeparatedEndpoints.envelope, heq] using h
  · -- The bottom step is at least the terminal wall plus one spacing.
    intro hn
    simp [AiryBridgeSeparatedEndpoints.envelope,
      AiryBridgeSeparatedEndpoints.envelopeSteps, show n - (n - 1) = 1 by omega]

/-- The channel half-width fits inside the clearance in Dauvergne–Virág
Lemma 7.3, Step 3, under the Step 2 spacing estimate. -/
theorem clearance_of_spacing {Δ b T : ℝ} (hΔ : 0 ≤ Δ)
    (hspacing : b * Real.sqrt T ≤ Δ) :
    Δ + b * Real.sqrt T / 2 ≤ 3 * Δ := by
  -- Compare half the channel spacing with the available clearance.
  linarith

/-- The row in the selected suffix indexed from bottom to top, as in the
bridge product of Dauvergne–Virág Lemma 7.3, Step 3. -/
def suffixRow {N : ℕ} (J : Fin N) (i : Fin ((N - J.val - 1) + 1)) : Fin N :=
  ⟨N - 1 - i.val, by have := J.isLt; omega⟩

/-- The selected endpoint after applying the backwards envelope, in the
increasing-height order of Dauvergne–Virág Lemma 7.3, Step 3. -/
noncomputable def suffixEndpoint {N : ℕ} (J : Fin N) (x : Fin N → Fin 2 → ℝ)
    (node : Fin 2) (s terminal : ℝ) (i : Fin ((N - J.val - 1) + 1)) : ℝ :=
  AiryBridgeSeparatedEndpoints.envelope x node s terminal (suffixRow J i)

/-- Reversing the actual envelope gives the endpoint domination, consecutive
spacing and bottom margin used in Dauvergne–Virág Lemma 7.3, Step 3. -/
theorem suffix_envelope_properties {N : ℕ} (J : Fin N) (x : Fin N → Fin 2 → ℝ)
    (node : Fin 2) (s terminal : ℝ) :
    (∀ i, x (suffixRow J i) node ≤ suffixEndpoint J x node s terminal i) ∧
    (∀ i : Fin (N - J.val - 1), s ≤
      suffixEndpoint J x node s terminal i.succ -
        suffixEndpoint J x node s terminal i.castSucc) ∧
    s ≤ suffixEndpoint J x node s terminal 0 - terminal ∧
    suffixEndpoint J x node s terminal (Fin.last (N - J.val - 1)) =
      AiryBridgeSeparatedEndpoints.envelope x node s terminal J := by
  have hN : 0 < N := by have := J.isLt; omega
  obtain ⟨hdom, hspace, hbottom⟩ := envelope_domination_spacing x node s terminal
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Reversal keeps every raw endpoint in the selected suffix.
    intro i
    exact hdom _
  · -- Successive bridge coordinates reverse two adjacent raw rows.
    intro i
    let row : Fin N := suffixRow J i.succ
    have hnext : row.val + 1 < N := by
      dsimp [row, suffixRow]; have := i.isLt; have := J.isLt; omega
    have h := hspace row hnext
    have heq : (⟨row.val + 1, hnext⟩ : Fin N) = suffixRow J i.castSucc := by
      apply Fin.ext
      dsimp [row, suffixRow]
      have := i.isLt
      have := J.isLt
      omega
    rw [heq] at h
    change AiryBridgeSeparatedEndpoints.envelope x node s terminal (suffixRow J i.castSucc) + s ≤
      AiryBridgeSeparatedEndpoints.envelope x node s terminal (suffixRow J i.succ) at h
    change s ≤ AiryBridgeSeparatedEndpoints.envelope x node s terminal (suffixRow J i.succ) -
      AiryBridgeSeparatedEndpoints.envelope x node s terminal (suffixRow J i.castSucc)
    linarith
  · -- Coordinate zero is the bottom row, immediately above the terminal wall.
    have h := hbottom hN
    change s ≤ AiryBridgeSeparatedEndpoints.envelope x node s terminal (suffixRow J 0) - terminal
    have heq : suffixRow J 0 = (⟨N - 1, by omega⟩ : Fin N) := by
      apply Fin.ext; simp [suffixRow]
    rw [heq]
    linarith
  · -- The last bridge coordinate is precisely the selected cut row.
    change AiryBridgeSeparatedEndpoints.envelope x node s terminal
      (suffixRow J (Fin.last (N - J.val - 1))) = _
    congr 1
    apply Fin.ext
    dsimp [suffixRow]
    have := J.isLt
    omega

/-- The actual good grid supplies the reversed bridge endpoints and all the
endpoint margins of `dvBridgeChannels_subset_parabolic` in Dauvergne–Virág
Lemma 7.3, Steps 1–3. The lower-wall premise is the source condition (i),
and the midpoint premise is condition (ii). -/
theorem good_grid_bridge_suffix {k m : ℕ} {γ T b : ℝ}
    (hk : 3 ≤ k) (hm : 1 ≤ m) (hmcap : 4 * m < k)
    (hγ : 0 ≤ γ) (hγupper : γ ≤ 2) (hT : 0 < T)
    (htime : T ≤ (k : ℝ) ^ (-(2 : ℝ) / 3 - γ)) (hb : 0 < b)
    (hbudget : b ≤ (k : ℝ) ^ (γ / 4) / (m : ℝ))
    (hlog : 4 * Real.log (1 + 3 / ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3)))) ≤
      γ * Real.log k)
    (a : AiryBridgeGraph.Vertex (2 * k) 1 → AiryBridgeGraph.Vertex (2 * k) 1 → Bool)
    (z : AiryBridgeRepresentationLaw.LegalFiber
      (5 * (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)) a)
    (hcaps : ∀ v, (AiryBridgeRepresentationLaw.componentRows a v).card ≤ m)
    (L : ℝ → ℝ)
    (hwall : ∀ u ∈ Set.Icc (0 : ℝ) T, L u ≤
      -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - u ^ 2 +
          b * (k : ℝ) ^ (-(1 : ℝ) / 3))
    (hmid : ∀ node : Fin 2,
      -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((3 * k / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) -
          (if node = 0 then 0 else T) ^ 2 - b * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤
        z.val ⟨3 * k / 2 - 1, by omega⟩ node) :
    let Δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
    let J := AiryBridgeSeparatingRank.maximalCut Δ z.val (by omega)
    let n := 2 * k - J.val - 1
    let c := -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
      ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) + b * (k : ℝ) ^ (-(1 : ℝ) / 3)
    let x := suffixEndpoint J z.val 0 (b * Real.sqrt T) c
    let y := suffixEndpoint J z.val 1 (b * Real.sqrt T) (c - T ^ 2)
    n + 1 = 2 * k - J.val ∧ k ≤ J.val ∧
    AiryBridgeSeparatingRank.eligibleCut Δ z.val J ∧
    Measurable (fun w : Fin (2 * k) → Fin 2 → ℝ =>
      AiryBridgeSeparatingRank.maximalCut Δ w (by omega)) ∧ T ≤ 1 ∧
    (∀ u ∈ Set.Icc (0 : ℝ) T, L u ≤ c - u ^ 2) ∧
    (∀ i, x i = AiryBridgeSeparatedEndpoints.envelope z.val 0 (b * Real.sqrt T) c
        ⟨2 * k - 1 - i.val, by have := i.isLt; omega⟩ ∧
      y i = AiryBridgeSeparatedEndpoints.envelope z.val 1 (b * Real.sqrt T) (c - T ^ 2)
        ⟨2 * k - 1 - i.val, by have := i.isLt; omega⟩) ∧
    (∀ i, z.val (suffixRow J i) 0 ≤ x i ∧ z.val (suffixRow J i) 1 ≤ y i) ∧
    (∀ i : Fin n, b * Real.sqrt T ≤ x i.succ - x i.castSucc ∧
      b * Real.sqrt T ≤ y i.succ - y i.castSucc) ∧
    b * Real.sqrt T ≤ x 0 - c ∧ b * Real.sqrt T ≤ y 0 - (c - T ^ 2) ∧
    Δ + b * Real.sqrt T / 2 ≤ z.val ⟨J.val - 1, by omega⟩ 0 - x (Fin.last n) ∧
    Δ + b * Real.sqrt T / 2 ≤ z.val ⟨J.val - 1, by omega⟩ 1 - y (Fin.last n) := by
  let Δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
  let J := AiryBridgeSeparatingRank.maximalCut Δ z.val (by omega)
  let n := 2 * k - J.val - 1
  let c := -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
    ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) + b * (k : ℝ) ^ (-(1 : ℝ) / 3)
  let x := suffixEndpoint J z.val 0 (b * Real.sqrt T) c
  let y := suffixEndpoint J z.val 1 (b * Real.sqrt T) (c - T ^ 2)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hparam := grid_channel_parameters hk1 hm1 hγ htime hb hbudget
  have hΔ : 0 ≤ Δ := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ k) _
  have hmargin := clearance_of_spacing hΔ hparam.2.1
  -- The good-grid theorem supplies the selected cut and its two clearances.
  have hcut := good_grid_envelope_clearance hk hm hmcap hγ hγupper hT htime hb
    hbudget hlog a z hcaps (fun node => if node = 0 then 0 else T) hmid
  -- Reversing both envelopes gives precisely the bridge endpoint coordinates.
  have hx := suffix_envelope_properties J z.val 0 (b * Real.sqrt T) c
  have hy := suffix_envelope_properties J z.val 1 (b * Real.sqrt T) (c - T ^ 2)
  refine ⟨by dsimp [n]; have := J.isLt; omega, hcut.1, hcut.2.1,
    AiryBridgeSeparatingRank.measurable_maximalCut Δ (by omega), hparam.1, ?_, ?_, ?_, ?_,
    hx.2.2.1, hy.2.2.1, ?_, ?_⟩
  · -- The source lower wall is below the literal parabolic wall.
    intro u hu
    have h := hwall u hu
    linarith
  · intro i
    exact ⟨rfl, rfl⟩
  · intro i
    exact ⟨hx.1 i, hy.1 i⟩
  · intro i
    exact ⟨hx.2.1 i, hy.2.1 i⟩
  · -- At the top coordinate the cut clearance dominates the channel margin.
    have h := hcut.2.2 0
    have heq := hx.2.2.2
    simp only [↓reduceIte] at h
    have hz : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hz, sub_zero] at h
    change AiryBridgeSeparatedEndpoints.envelope z.val 0 (b * Real.sqrt T) c J ≤
      z.val ⟨J.val - 1, by omega⟩ 0 - 3 * Δ at h
    change suffixEndpoint J z.val 0 (b * Real.sqrt T) c (Fin.last n) = _ at heq
    change Δ + b * Real.sqrt T / 2 ≤ z.val ⟨J.val - 1, by omega⟩ 0 -
      suffixEndpoint J z.val 0 (b * Real.sqrt T) c (Fin.last n)
    rw [heq]
    linarith
  · have h := hcut.2.2 1
    have heq := hy.2.2.2
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h
    have hc : -(3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((2 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - T ^ 2 +
          b * (k : ℝ) ^ (-(1 : ℝ) / 3) = c - T ^ 2 := by
      dsimp [c]
      ring
    rw [hc] at h
    change AiryBridgeSeparatedEndpoints.envelope z.val 1 (b * Real.sqrt T) (c - T ^ 2) J ≤
      z.val ⟨J.val - 1, by omega⟩ 1 - 3 * Δ at h
    change suffixEndpoint J z.val 1 (b * Real.sqrt T) (c - T ^ 2) (Fin.last n) = _ at heq
    change Δ + b * Real.sqrt T / 2 ≤ z.val ⟨J.val - 1, by omega⟩ 1 -
      suffixEndpoint J z.val 1 (b * Real.sqrt T) (c - T ^ 2) (Fin.last n)
    rw [heq]
    linarith

end PathLaws.LastPassage.DVRaisedGridChannels
