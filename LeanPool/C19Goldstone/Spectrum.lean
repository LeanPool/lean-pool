/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Goldstone.Stability

/-! # Exact sign certificates across the occupied modal symbol interval

The large integers below are rational positivity certificates. They are not
coefficients in the native action or selected physical parameters. For every
case Lean checks the full determinant identity after unfolding V3.7 data.
-/

@[expose] public section
namespace C19Goldstone

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Complex
noncomputable section

theorem sign_left_outer {k : ℝ} (hk : 0 < k) (hmax : k < 48) :
    0 < determinant seed k (-1200) := by
  have hright : 0 < 48 - k := by linarith
  have hc :
      (31313154671224590334471700854370247663333062339528 : ℝ) * (determinant seed k (-1200)) =
      1408038958840197105919072395988366733145771906473601875 * (48 - k) ^ 4 +
      4862005001970137019529106839631506105705412556323078100 * k * (48 - k) ^ 3 +
      6250616899542695480267991428148132714511300072270301258 * k ^ 2 * (48 - k) ^ 2 +
      3541790091749422601872109177115367653323633269733107812 * k ^ 3 * (48 - k) +
      745218953518726720220274073834602636379369048316654747 * k ^ 4 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal,
      phaseDiagonal, carrierCos, carrierSinSq, centeredPhaseRateSq,
      restRate, occupation, calibrationWell, matterSpatial, chiSpatial,
      chiRadial, wellSlope, gamma, timeStep, seed]
    ring
  have hp : 0 <
      1408038958840197105919072395988366733145771906473601875 * (48 - k) ^ 4 +
      4862005001970137019529106839631506105705412556323078100 * k * (48 - k) ^ 3 +
      6250616899542695480267991428148132714511300072270301258 * k ^ 2 * (48 - k) ^ 2 +
      3541790091749422601872109177115367653323633269733107812 * k ^ 3 * (48 - k) +
      745218953518726720220274073834602636379369048316654747 * k ^ 4 := by
    positivity
  nlinarith

theorem sign_right_outer {k : ℝ} (hk : 0 < k) (hmax : k < 48) :
    0 < -determinant seed k (-900) := by
  have hright : 0 < 48 - k := by linarith
  have hc :
      (1002020949479186890703094427339847925226657994864896 : ℝ) * (-determinant seed k (-900)) =
      4432798372561628688875442728367964273213724781245338125 * (48 - k) ^ 4 +
      20742175936848896226977103516720459564742300351277858100 * k * (48 - k) ^ 3 +
      34277165665630755664511528491370193686279825617968374094 * k ^ 2 * (48 - k) ^ 2 +
      24188039995925658672283937934793904920529269618518020916 * k ^ 3 * (48 - k) +
      6217700912756260625678170032600900125541373138442263821 * k ^ 4 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal,
      phaseDiagonal, carrierCos, carrierSinSq, centeredPhaseRateSq,
      restRate, occupation, calibrationWell, matterSpatial, chiSpatial,
      chiRadial, wellSlope, gamma, timeStep, seed]
    ring
  have hp : 0 <
      4432798372561628688875442728367964273213724781245338125 * (48 - k) ^ 4 +
      20742175936848896226977103516720459564742300351277858100 * k * (48 - k) ^ 3 +
      34277165665630755664511528491370193686279825617968374094 * k ^ 2 * (48 - k) ^ 2 +
      24188039995925658672283937934793904920529269618518020916 * k ^ 3 * (48 - k) +
      6217700912756260625678170032600900125541373138442263821 * k ^ 4 := by
    positivity
  nlinarith

theorem sign_left_inner {k : ℝ} (hk : 0 < k) (hmax : k < 48) :
    0 < -determinant seed k (-700) := by
  have hright : 0 < 48 - k := by linarith
  have hc :
      (81163696907814138146950648614527681943359297584056576 : ℝ) * (-determinant seed k (-700)) =
      440747085979433689908474809367442735967604242713353693125 * (48 - k) ^ 4 +
      1612674990207865285484852627428820339889693516314237825300 * k * (48 - k) ^ 3 +
      2165016544194542247237682456450878186325548246065782714014 * k ^ 2 * (48 - k) ^ 2 +
      1262767185086601358283000785518922018079020170851738347796 * k ^ 3 * (48 - k) +
      269471915592592003085828230996221617256392837383507624901 * k ^ 4 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal,
      phaseDiagonal, carrierCos, carrierSinSq, centeredPhaseRateSq,
      restRate, occupation, calibrationWell, matterSpatial, chiSpatial,
      chiRadial, wellSlope, gamma, timeStep, seed]
    ring
  have hp : 0 <
      440747085979433689908474809367442735967604242713353693125 * (48 - k) ^ 4 +
      1612674990207865285484852627428820339889693516314237825300 * k * (48 - k) ^ 3 +
      2165016544194542247237682456450878186325548246065782714014 * k ^ 2 * (48 - k) ^ 2 +
      1262767185086601358283000785518922018079020170851738347796 * k ^ 3 * (48 - k) +
      269471915592592003085828230996221617256392837383507624901 * k ^ 4 := by
    positivity
  nlinarith

theorem sign_right_inner {k : ℝ} (hk : 0 < k) (hmax : k < 48) :
    0 < determinant seed k (-400) := by
  have hright : 0 < 48 - k := by linarith
  have hc :
      (2536365528369191817092207769203990060729978049501768 : ℝ) * (determinant seed k (-400)) =
      3548270395932635824554177454613158288918815385514166875 * (48 - k) ^ 4 +
      17685098214027205875670816010732016523523015506191973700 * k * (48 - k) ^ 3 +
      30776307881938189091177085011364981919409352916168069098 * k ^ 2 * (48 - k) ^ 2 +
      22573275023172807996531863307350295973254256037550963572 * k ^ 3 * (48 - k) +
      5940252132076023441967289231266666614048114523414830707 * k ^ 4 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal,
      phaseDiagonal, carrierCos, carrierSinSq, centeredPhaseRateSq,
      restRate, occupation, calibrationWell, matterSpatial, chiSpatial,
      chiRadial, wellSlope, gamma, timeStep, seed]
    ring
  have hp : 0 <
      3548270395932635824554177454613158288918815385514166875 * (48 - k) ^ 4 +
      17685098214027205875670816010732016523523015506191973700 * k * (48 - k) ^ 3 +
      30776307881938189091177085011364981919409352916168069098 * k ^ 2 * (48 - k) ^ 2 +
      22573275023172807996531863307350295973254256037550963572 * k ^ 3 * (48 - k) +
      5940252132076023441967289231266666614048114523414830707 * k ^ 4 := by
    positivity
  nlinarith

theorem sign_left_acoustic {k : ℝ} (hk : 0 < k) (hmax : k < 48) :
    0 < determinant seed k (-3 * k) := by
  have hright : 0 < 48 - k := by linarith
  have hc :
      (31313154671224590334471700854370247663333062339528 : ℝ) * (determinant seed k (-3 * k)) =
      9560368391346526612277594868921838526403091150039347 * k ^ 2 * (48 - k) ^ 2 +
      17564181704057499783096265653284591769928795273559694 * k ^ 3 * (48 - k) +
      8048488015514031025484259400334859553412043319755555 * k ^ 4 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal,
      phaseDiagonal, carrierCos, carrierSinSq, centeredPhaseRateSq,
      restRate, occupation, calibrationWell, matterSpatial, chiSpatial,
      chiRadial, wellSlope, gamma, timeStep, seed]
    ring
  have hp : 0 <
      9560368391346526612277594868921838526403091150039347 * k ^ 2 * (48 - k) ^ 2 +
      17564181704057499783096265653284591769928795273559694 * k ^ 3 * (48 - k) +
      8048488015514031025484259400334859553412043319755555 * k ^ 4 := by
    positivity
  nlinarith

theorem sign_right_acoustic {k : ℝ} (hk : 0 < k) (hmax : k < 48) :
    0 < -determinant seed k (-2 * k) := by
  have hright : 0 < 48 - k := by linarith
  have hc :
      (7828288667806147583617925213592561915833265584882 : ℝ) * (-determinant seed k (-2 * k)) =
      1493490495838853726011735300925919321085208307734073 * k ^ 2 * (48 - k) ^ 2 +
      2896605037295937317752085797636057042904084848378338 * k ^ 3 * (48 - k) +
      1396171421904182232016030387505507374034193689556873 * k ^ 4 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal,
      phaseDiagonal, carrierCos, carrierSinSq, centeredPhaseRateSq,
      restRate, occupation, calibrationWell, matterSpatial, chiSpatial,
      chiRadial, wellSlope, gamma, timeStep, seed]
    ring
  have hp : 0 <
      1493490495838853726011735300925919321085208307734073 * k ^ 2 * (48 - k) ^ 2 +
      2896605037295937317752085797636057042904084848378338 * k ^ 3 * (48 - k) +
      1396171421904182232016030387505507374034193689556873 * k ^ 4 := by
    positivity
  nlinarith

theorem sign_left_phase {k : ℝ} (hk : 0 < k) (hmax : k < 48) :
    0 < -determinant seed k (-k / 10) := by
  have hright : 0 < 48 - k := by linarith
  have hc :
      (78282886678061475836179252135925619158332655848820000 : ℝ) *
        (-determinant seed k (-k / 10)) =
      1343353311057780170743965460378576271020987253734109925 * k ^ 2 * (48 - k) ^ 2 +
      2182090640516244395198554407617932371729217595072779230 * k ^ 3 * (48 - k) +
      692893109567599450191450481297603806666114300620354503 * k ^ 4 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal,
      phaseDiagonal, carrierCos, carrierSinSq, centeredPhaseRateSq,
      restRate, occupation, calibrationWell, matterSpatial, chiSpatial,
      chiRadial, wellSlope, gamma, timeStep, seed]
    ring
  have hp : 0 <
      1343353311057780170743965460378576271020987253734109925 * k ^ 2 * (48 - k) ^ 2 +
      2182090640516244395198554407617932371729217595072779230 * k ^ 3 * (48 - k) +
      692893109567599450191450481297603806666114300620354503 * k ^ 4 := by
    positivity
  nlinarith

theorem sign_right_phase {k : ℝ} (hk : 0 < k) (hmax : k < 48) :
    0 < determinant seed k (0) := by
  have hright : 0 < 48 - k := by linarith
  have hc :
      (37589973457545958193355601 : ℝ) * (determinant seed k (0)) =
      1221420494255006039781368736 * k ^ 2 * (48 - k) ^ 2 +
      3191008060746453347531800704 * k ^ 3 * (48 - k) +
      2065285504919258388278963424 * k ^ 4 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal,
      phaseDiagonal, carrierCos, carrierSinSq, centeredPhaseRateSq,
      restRate, occupation, calibrationWell, matterSpatial, chiSpatial,
      chiRadial, wellSlope, gamma, timeStep, seed]
    ring
  have hp : 0 <
      1221420494255006039781368736 * k ^ 2 * (48 - k) ^ 2 +
      3191008060746453347531800704 * k ^ 3 * (48 - k) +
      2065285504919258388278963424 * k ^ 4 := by
    positivity
  nlinarith

/-- The determinant has a root between two points with opposite endpoint
signs, with the positive endpoint on the left. -/
theorem reverse_determinant_root (k l r : ℝ) (hlr : l ≤ r)
    (hl : 0 ≤ determinant seed k l) (hr : determinant seed k r ≤ 0) :
    ∃ d ∈ Set.Icc l r, determinant seed k d = 0 := by
  have hroot : ∃ d ∈ Set.Icc l r, (-determinant seed k) d = 0 :=
    intermediate_value_Icc hlr
    ((determinant_continuous seed k).neg).continuousOn
      ⟨by change -determinant seed k l ≤ 0; linarith,
       by change 0 ≤ -determinant seed k r; linarith⟩
  obtain ⟨d, hd, hz⟩ := hroot
  exact ⟨d, hd, neg_eq_zero.mp hz⟩

/-- Four disjoint real roots of the full live two-field determinant remain
within the centered-step unit-multiplier band at every positive symbol below
48. The rational brackets are proof certificates, not physical inputs. -/
theorem four_stable_root_intervals {k : ℝ} (hk : 0 < k) (hmax : k < 48) :
    ∃ d₁ d₂ d₃ d₄ : ℝ,
      determinant seed k d₁ = 0 ∧ d₁ ∈ Set.Icc (-1200) (-900) ∧
      determinant seed k d₂ = 0 ∧ d₂ ∈ Set.Icc (-700) (-400) ∧
      determinant seed k d₃ = 0 ∧ d₃ ∈ Set.Icc (-3 * k) (-2 * k) ∧
      determinant seed k d₄ = 0 ∧ d₄ ∈ Set.Icc (-k / 10) 0 := by
  obtain ⟨d₁, h₁, hz₁⟩ := reverse_determinant_root k (-1200) (-900)
    (by norm_num) (sign_left_outer hk hmax).le
    (neg_nonneg.mp (sign_right_outer hk hmax).le)
  obtain ⟨d₂, h₂, hz₂⟩ := determinant_root (by norm_num)
    (neg_nonneg.mp (sign_left_inner hk hmax).le)
    (sign_right_inner hk hmax).le
  obtain ⟨d₃, h₃, hz₃⟩ := reverse_determinant_root k (-3 * k) (-2 * k)
    (by linarith) (sign_left_acoustic hk hmax).le
    (neg_nonneg.mp (sign_right_acoustic hk hmax).le)
  obtain ⟨d₄, h₄, hz₄⟩ := determinant_root (by linarith)
    (neg_nonneg.mp (sign_left_phase hk hmax).le)
    (sign_right_phase hk hmax).le
  exact ⟨d₁, d₂, d₃, d₄, hz₁, h₁, hz₂, h₂, hz₃, h₃, hz₄, h₄⟩

/-- A root in the strict centered band has a unit multiplier for the exact
native 1/19 step. The band is in the unscaled temporal parameter `d`. -/
theorem centered_unit_multiplier {d : ℝ} (hlo : -1444 < d) (hhi : d < 0) :
    MultiplierLaw d (unitMultiplier d) ∧ normSq (unitMultiplier d) = 1 := by
  have hsafe : 0 ≤ centeredPhaseRateSq timeStep (-d) := by
    have h₁ : 0 ≤ -d := by linarith
    have h₂ : 0 ≤ 1 + d / 1444 := by linarith
    have hprod := mul_nonneg h₁ h₂
    norm_num [centeredPhaseRateSq, timeStep] at hprod ⊢
    nlinarith
  obtain ⟨hn, hl⟩ := harmonicPhaseStep_laws timeStep (-d) hsafe
  refine ⟨?_, hn⟩
  unfold MultiplierLaw unitMultiplier
  push_cast at hl
  convert hl using 1; ring

/-- Each of the four separated real roots gives a unit temporal multiplier.
This is a complete root-location certificate once quartic completeness of the
determinant is established; it does not alone prove nonlinear stability. -/
theorem four_unit_multiplier_witnesses {k : ℝ} (hk : 0 < k) (hmax : k < 48) :
    ∃ d₁ d₂ d₃ d₄ : ℝ,
      d₁ < d₂ ∧ d₂ < d₃ ∧ d₃ < d₄ ∧
      (∀ d ∈ ({d₁, d₂, d₃, d₄} : Finset ℝ),
        determinant seed k d = 0 ∧
        MultiplierLaw d (unitMultiplier d) ∧
        normSq (unitMultiplier d) = 1) := by
  obtain ⟨d₁, d₂, d₃, d₄, hz₁, h₁, hz₂, h₂, hz₃, h₃, hz₄, h₄⟩ :=
    four_stable_root_intervals hk hmax
  have hd₄ : d₄ < 0 := by
    by_contra! hh
    have he : d₄ = 0 := by linarith [h₄.2]
    rw [he] at hz₄
    exact (sign_right_phase hk hmax).ne hz₄.symm
  refine ⟨d₁, d₂, d₃, d₄, by linarith [h₁.2, h₂.1],
    by linarith [h₂.2, h₃.1, hmax], by linarith [h₃.2, h₄.1, hk], ?_⟩
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨hz₁, centered_unit_multiplier (by linarith [h₁.1])
      (by linarith [h₁.2])⟩
  · exact ⟨hz₂, centered_unit_multiplier (by linarith [h₂.1])
      (by linarith [h₂.2])⟩
  · exact ⟨hz₃, centered_unit_multiplier (by linarith [h₃.1, hmax])
      (by linarith [h₃.2, hk])⟩
  · exact ⟨hz₄, centered_unit_multiplier (by linarith [h₄.1, hmax]) hd₄⟩

end
end C19Goldstone
