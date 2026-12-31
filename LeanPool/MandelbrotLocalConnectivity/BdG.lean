/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BdE
public import LeanPool.MandelbrotLocalConnectivity.BdF
public import LeanPool.MandelbrotLocalConnectivity.LyItf
public import LeanPool.MandelbrotLocalConnectivity.LzB
public import LeanPool.MandelbrotLocalConnectivity.PbTop
public import LeanPool.MandelbrotLocalConnectivity.BasinDisj
public import LeanPool.MandelbrotLocalConnectivity.BersRE
public import LeanPool.MandelbrotLocalConnectivity.ChartsBase
public import LeanPool.MandelbrotLocalConnectivity.Displace
public import LeanPool.MandelbrotLocalConnectivity.FbrK
public import LeanPool.MandelbrotLocalConnectivity.FbrTop
public import LeanPool.MandelbrotLocalConnectivity.HempelA
public import LeanPool.MandelbrotLocalConnectivity.HypJTop
public import LeanPool.MandelbrotLocalConnectivity.LevC
public import LeanPool.MandelbrotLocalConnectivity.LitRenTop
public import LeanPool.MandelbrotLocalConnectivity.MoriC
public import LeanPool.MandelbrotLocalConnectivity.RenRedTop
public import LeanPool.MandelbrotLocalConnectivity.RingDTop
public import LeanPool.MandelbrotLocalConnectivity.SfM
public import LeanPool.MandelbrotLocalConnectivity.SfTop
public import LeanPool.MandelbrotLocalConnectivity.Sibling21
public import LeanPool.MandelbrotLocalConnectivity.TnIF
public import LeanPool.MandelbrotLocalConnectivity.TnNC
public import LeanPool.MandelbrotLocalConnectivity.TnOF
public import LeanPool.MandelbrotLocalConnectivity.TopIdent
public import LeanPool.MandelbrotLocalConnectivity.TopSection
public import LeanPool.MandelbrotLocalConnectivity.WrB

/-! # Hybrid classes at boundary parameters

The top theorem in package P12 of `notes-review/Lyubich99-plan.md`.

The chain `sizes₀` once more, with two statements about classes `y ∈ ∂M`, `Ly.Lyu417B` and
`Ly.TransverseB T`, in the place of the five hypotheses `LyuLeaves`, `LyuCodim`, `DH4`, `Lyu411`,
`Lyu53F`.
* `chartsAtB`: the charts of [Jas26a, Section 8] over `∂M` (`HC.One.charts`); `primitive_sizeB`,
  `primitive_sizes₁`: [Jas26a, Theorem 1.1] from them, by `Ly.hyperbolic_diameterB`;
* `CopyLit`: `PrimCopyM` without the five fields; `words₁`, `cx₁`, `level₁`, `base₁`: the uses of
  `PrimCopyM` in the chain, none of which needs them;
* `CopyFacts T`: what is known about the tuning data when `TransverseB T` is used; the hypothesis
  is `CopyFacts T → TransverseB T`;
* **`mlc_lyu`**, **`mlc_lyu_yoc`**: the top theorems, with `Core`, `Ren` and with `YocCite`;
* `lyu417B_of`, `transverseB_of`, `mlc_old`: the old hypotheses imply the new ones, and `mlc₇₉`
  follows from `mlc_lyu_yoc`.

`Lyu417B`, `TransverseB` are not citations: they are proved (`Ly.lyu417B_graphs`,
`Ly.transverseB`, from `Ly.uniqLine`). -/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.Bd
open MLC.Fib MLC.StarRot MLC.Wr
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Lit
open MLC.Tun (Po Co Tuned)
open MLC.LitRen (SameOrb)
open MLC.Tn (Sys TT RR KK)
open MLC.Ly (Lyu417B TransverseB ChartsAtB NearB)

/-! ## 1. The size of the primitive copies -/

/-- the inputs of [Jas26a, Section 8] over `∂M` -/
structure Lit8B (T : TuningData) : Prop where
  lyu417 : Lyu417B
  lyu413 : HC.Lyu413
  mcm511 : HC.McM511
  renorm : HC.RenormCopy T
  trans : TransverseB T
  period : ∀ i, ¬ T.satellite i → 3 ≤ T.period i

lemma ne_zero_of_frontier {y : ℂ} (hy : y ∈ frontier M) : y ≠ 0 := by
  rintro rfl
  exact hy.2 (interior_maximal ball_quarter_subset_M isOpen_ball (mem_ball_self (by norm_num)))

/-- **[Jas26a, Section 8] over `∂M`** -/
theorem chartsAtB {T : TuningData} {b D θ L : ℝ} (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1)
    (hL : 2 * (D ^ 2 / b ^ 2) < L) (A8 : Lit8B T) (N8 : HC.New8 T b D θ) :
    ChartsAtB T (Omega T L) := fun y hy =>
  HC.One.charts hb hD hθ hL
    ⟨fun g V' V => A8.lyu417 y g V' V hy, A8.lyu413, A8.mcm511, A8.renorm, fun w i hi E V =>
      A8.trans w i hi y E V hy, A8.period⟩
    N8 (ne_zero_of_frontier hy)

/-- `MLC.primitive_size` with `near` over `∂M` only -/
theorem primitive_sizeB {T : TuningData} {Ω : List T.P → T.P → Set ℂ} {B : List T.P → T.P → ℂ → ℂ}
    {L : ℝ} (I : SizeBase T Ω B L) (hN : NearB T Ω) :
    ∃ C : ℝ, ∀ w i, ¬ T.satellite i → ∀ ψ, Unif ψ (T.main (w ++ [i])) (T.center (w ++ [i])) →
      ∀ x ∈ T.copy (w ++ [i]), ‖(x : ℂ) - T.center (w ++ [i])‖ ≤ C * ‖deriv ψ 0‖ := by
  obtain ⟨ρ, hρ1, hρ0, hρ⟩ := Ly.hyperbolic_diameterB I hN
  refine ⟨2 * L * ρ / (1 - ρ) ^ 2, fun w i hi ψ hψ x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hx
  let o : M := ⟨0, zero_mem_M⟩
  have hctr : T.center (w ++ [i]) = ((T.comp (w ++ [i]) o : M) : ℂ) := rfl
  obtain ⟨ω, hω⟩ := I.riemann w i hi _ (I.copy_sub w i hi o)
  obtain ⟨t, ht, e⟩ := hρ o y w i hi ω hω
  have hg := Koebe.growth hω.diff hω.inj (ht.trans_lt hρ1)
  rw [e, hω.zero, ← hctr] at hg
  refine hg.trans ?_
  -- Schwarz's lemma for `B ∘ ω`
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hωm : MapsTo ω (ball 0 1) (Ω w i) := fun z hz => by
    rw [← hω.image]; exact mem_image_of_mem _ hz
  have ha : T.center (w ++ [i]) ∈ Ω w i := by rw [hctr]; exact I.copy_sub w i hi o
  have hL : 0 ≤ L := (norm_nonneg _).trans (I.bound w i hi _ ha)
  have hc0 : (B w i ∘ ω) 0 = 0 := by
    rw [Function.comp_apply, hω.zero, ← hctr]; exact I.center w i hi
  have hS := Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := L) ((I.diff w i hi).comp hω.diff hωm)
    (fun z hz => by
      rw [hc0, mem_closedBall_zero_iff]; exact I.bound w i hi _ (hωm hz)) one_pos
  have hd : deriv (B w i ∘ ω) 0 = deriv (B w i) (T.center (w ++ [i])) * deriv ω 0 := by
    rw [deriv_comp]
    · rw [hω.zero, ← hctr]
    · rw [hω.zero, ← hctr]; exact (I.diff w i hi).differentiableAt ((I.isOpen w i hi).mem_nhds ha)
    · exact hω.diff.differentiableAt (isOpen_ball.mem_nhds h00)
  rw [hd, norm_mul, div_one] at hS
  have hr := I.radius w i hi ψ hψ
  have hω' : ‖deriv ω 0‖ ≤ 2 * L * ‖deriv ψ 0‖ := by
    calc ‖deriv ω 0‖ = 1 * ‖deriv ω 0‖ := (one_mul _).symm
      _ = 2 * ‖deriv ψ 0‖ * (‖deriv (B w i) (T.center (w ++ [i]))‖ * ‖deriv ω 0‖) := by
          rw [hr]; ring
      _ ≤ 2 * ‖deriv ψ 0‖ * L := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = _ := by ring
  have h1 : ‖t‖ / (1 - ‖t‖) ^ 2 ≤ ρ / (1 - ρ) ^ 2 := by
    have : (1 - ρ) ^ 2 ≤ (1 - ‖t‖) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact div_le_div₀ hρ0 ht (pow_pos (by linarith) 2) this
  calc ‖deriv ω 0‖ * ‖t‖ / (1 - ‖t‖) ^ 2 = ‖deriv ω 0‖ * (‖t‖ / (1 - ‖t‖) ^ 2) :=
      mul_div_assoc _ _ _
    _ ≤ (2 * L * ‖deriv ψ 0‖) * (ρ / (1 - ρ) ^ 2) := mul_le_mul hω' h1 (by positivity)
        (by positivity)
    _ = _ := by ring

/-- **[Jas26a, Theorem 1.1]** for `T`, from the hybrid classes over `∂M` -/
theorem primitive_sizes₁ {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop} (h31 : Height.Theorem31)
    (hQ : Funnel.QCFacts Q) (hcov : Pseudo.CoverFact Q) (hCC : CoverConf)
    (hRM : Ident.RiemannMapping) (hDC : Pseudo.DiskChart) (hCF : Pseudo.CollapseFact)
    (hJ : Prim.JordanFact) (hAF : Prim.ArcFact) (M71 : McM71) {T : TuningData} [T.Quarter]
    {𝒦 : List T.P → M → Set ℂ} {R : ℂ → ℝ → ℝ → ℂ} (hM : IsPreconnected M) (F : SizeFacts T)
    (hLR : LemniscateRiemann) (A8 : Lit8B T) (S : Prim.SmallJuliaSets T 𝒦)
    (hT : TuningClass T 𝒦) (hR : Pseudo.Rays R) (hC : CenterFacts T R) :
    ∃ C : ℝ,
      ∀ w i,
        ¬T.satellite i →
          ∀ ψ,
            Unif ψ (T.main (w ++ [i])) (T.center (w ++ [i])) →
              ∀ x ∈ T.copy (w ++ [i]), ‖(x : ℂ) - T.center (w ++ [i])‖ ≤ C * ‖deriv ψ 0‖ :=
  by
  obtain ⟨b, hb, D, hD, h⟩ := Height.apriori_of_amplification h31
  obtain ⟨b₂, hb₂, D₂, hD₂, θ, hθ, h8⟩ := new8 h31 hQ hcov hRM hDC hCF hJ hAF M71
  set L₂ := 2 * (D₂ ^ 2 / b₂ ^ 2) + 1 with hL₂
  have h0 : 0 < L₂ := by positivity
  set D' := max D (b * √L₂) with hD'
  have hL : L₂ ≤ D' ^ 2 / b ^ 2 :=
    by
    rw [le_div_iff₀ (by positivity)]
    calc
      L₂ * b ^ 2 = (b * √L₂) ^ 2 := by rw [mul_pow, Real.sq_sqrt h0.le]; ring
      _ ≤ D' ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
  have k3 := primitiveCopies hDC hCF hJ hAF hCC M71 hM F S hT hR hC
  have k4 : ChartsAtB T (Omega T (D' ^ 2 / b ^ 2 + 1)) :=
    chartsAtB hb₂ hD₂ hθ (by linarith) A8 (h8 hM F S hT hR hC)
  have hA : APriori T b D' := fun w i hi y =>
    by
    obtain ⟨d, hd, h3, h4⟩ := h T k3 w i hi y
    have h5 : D * d ≤ D' * d := mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le
    exact ⟨d, hd, fun z hz => (h3 z hz).trans h5, h4.trans h5⟩
  have hB := sizeBase hM F hLR (returnBound hb (hD.le.trans (le_max_left _ _)) hA)
  exact primitive_sizeB hB (Ly.nearB hB k4)

/-! ## 2. The chain without the five fields -/

/--
`PrimCopyM` without `leaves`, `codim`, `dh4`, `quad`, `nonsing`. All fields are proved for the
constructed tuning data (`copyLit`).
-/
structure CopyLit (T : TuningData) (𝒦 : List T.P → M → Set ℂ) (R : ℂ → ℝ → ℝ → ℂ) :
    Prop where
  lyu413 : HC.Lyu413
  card : CardSat T
  touch : SatTouch T 𝒦
  small : SmallP T 𝒦
  tuning : TuningClassP T 𝒦
  sep : ∀ w i, ¬Attached T (w ++ [i]) → StarRot.SepFact R (HC.cen T w i)

/-- What is known about the tuning data when `TransverseB T` is used. -/
structure CopyFacts (T : TuningData) : Prop where
  /--
  a parameter with a renormalization of period `p ≥ 3` and class `y` is the point `y` of SOME
  primitive copy of period `p`
  -/
  renorm : HC.RenormCopy T
  tuning : TuningFacts T
  size : SizeFacts T
  /-- so `renorm` applies to every primitive copy -/
  period : ∀ i, ¬T.satellite i → 3 ≤ T.period i
  /-- so there are finitely many copies in `renorm` -/
  fin : ∀ n, {i : T.P | T.period i = n}.Finite

/--
there are finitely many prime copies of each period, as their centers are zeros of one polynomial
-/
lemma fin_of {T : TuningData} (F : SizeFacts T) (n : ℕ) :
    {i : T.P | T.period i = n}.Finite :=
  by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Set.finite_empty.subset fun i hi => ?_
    have h1 := T.two_le_period i
    rw [show T.period i = 0 from hi] at h1; omega
  refine
    Set.Finite.of_finite_image (f := fun i => T.center [i])
      ((MilS.centers_finite hn).subset ?_) fun i _ j _ h => ?_
  · rintro _ ⟨i, hi, rfl⟩
    have h1 := F.center_per [i]
    rwa [show T.wordPeriod [i] = n by simpa [TuningData.wordPeriod] using hi] at h1
  · by_contra hij
    exact
      Set.disjoint_left.1 (T.disj i j hij) ⟨⟨0, zero_mem_M⟩, rfl⟩
        ⟨⟨0, zero_mem_M⟩, (Subtype.ext h).symm⟩

section
variable {T : TuningData} {rot : T.P → ℝ} {𝒦 : List T.P → M → Set ℂ} {R : ℂ → ℝ → ℝ → ℂ}

/-- `words_of` -/
theorem words₁ (hUn : CoverFacts.PlaneUnif) (hF : RootMap.Flower) (hDH : Quad.Charts)
    (hb : ParamFacts.RootBoundary) (hR : Pseudo.Rays R) (A' : CopyLit T 𝒦 R)
    (H : ParamFacts.HybHol) (S : ParamFacts.SatTuning T rot R) (hA : LitRen.AllCenters T) :
    LitRen.Words T := by
  have hO1 := RootMap.oneCycle hF
  have hq := NoSize.quarter A'.small A'.card S hO1
  obtain ⟨a1, a2⟩ :=
    small_tuning A'.small A'.card A'.tuning hq (NoSize.card_disj A'.small A'.card S)
  exact
    { hq := hq
      cyc := fun w μ hμ y hy =>
        transfer_exact hq H hR S a2 a1 w (by rw [hy]; exact ParamFacts.cardioid_ne hμ)
          (by rw [hy]; exact ParamFacts.cardioid_cycle μ) hμ
      mult := mult_of hq hDH H hR S a2 a1
      unif := PlaneRest.cuspUnif hUn (Gauss.area hUn)
      schottky := Near.schottky hUn
      charts := hDH
      leau := hF.leauFatou
      one := hO1
      bdry := hb
      all := hA }

/-- `Fbr.cx` -/
lemma cx₁ (hAll : LitRen.AllCenters T) (A' : CopyLit T 𝒦 Btt.Rb)
    (S : ParamFacts.SatTuning T rot Btt.Rb) (hC : Fib.Copies T Btt.Phi Btt.Rb) : Fbr.Cx T :=
  have N := MilS.mil00bL Qch.charts MilS.mil00bS
  ⟨words₁ Uz.planeUnif Flw.flower Qch.charts N.boundary Btt.rays A' Gehr.hybHol S hAll,
    fun _ hq => ParamFacts.first (N.full Fbr.base Btt.extMap MilS.itf.mil_orbit) hq, hC⟩

/-- `Lev.levelCite_of` -/
theorem level₁ {R' : ℂ → ℝ → ℝ → ℂ} (A : CopyLit T 𝒦 R')
    (S : ParamFacts.SatTuning T rot Btt.Rb) : LevelCite T :=
  by
  have hq := NoSize.quarter A.small A.card S (RootMap.oneCycle Flw.flower)
  have hd := NoSize.card_disj A.small A.card S
  intro w y hw hy
  obtain ⟨U, V, N, ψ, β, D⟩ :=
    Lev.dat_word A.tuning A.small S (fun i hi => NoSize.not_attached A.card hq hd [] hi) hq
      y hy w hw
  refine D.renorm MilS.itf.riem ?_ (McL.beta (Near.schottky Uz.planeUnif) y y.property)
  obtain ⟨i, v, rfl⟩ := List.exists_cons_of_ne_nil hw
  have h1 : T.wordPeriod (i :: v) = T.period i * T.wordPeriod v := by
    simp [TuningData.wordPeriod]
  rw [h1]; have := T.two_le_period i; have := T.one_le_wordPeriod v; nlinarith

/-- `PrimLit` without the fields about hybrid classes -/
structure PrimBase (T : TuningData) (𝒦 : List T.P → M → Set ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  renorm : Primitive.RenormAny T 𝒦
  touch : Primitive.SatTouch T 𝒦
  small : Prim.SmallJuliaSets T 𝒦
  tuning : Primitive.TuningClass T 𝒦
  star : ∀ w i, ¬ T.satellite i → Prim.StarFacts R (HC.cen T w i)

/-- `NoSize.base_of` -/
theorem base₁ (L : CopyLit T 𝒦 R) (hRen : RenormAnyP T 𝒦)
    (St : ParamFacts.SatTuning T rot R) (hO1 : RootMap.OneCycle) (H : ParamFacts.HybHol)
    (hDH : Quad.Charts) (hRM : Ident.RiemannMapping) (hR : Pseudo.Rays R) {Y : ℂ → ℂ → ℂ}
    (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) :
    (∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) ∧
      TuningFacts T ∧ SizeFacts T ∧ (∀ i, T.satellite i → rot i ≠ 0) ∧ PrimBase T 𝒦 R :=
  by
  have hq := NoSize.quarter L.small L.card St hO1
  have hd := NoSize.card_disj L.small L.card St
  obtain ⟨a1, a2⟩ := small_tuning L.small L.card L.tuning hq hd
  have F := sizeFacts_of hq hDH H hR St a2 a1
  refine
    ⟨hq, ⟨hd, unif_of F.mult⟩, F, rot_ne St, fun p c E V y hp A hy => ?_, L.touch, a1, a2,
      StarRot.star_cen hRM hR hY hRY hRL fun w i hi =>
        L.sep w i (NoSize.not_attached L.card hq hd w hi)⟩
  obtain ⟨w, i, h1, h2, h3⟩ := hRen p c E V y hp A hy
  exact ⟨w, i, h1, h2, fun hi => h3 (NoSize.attached L.card hd w hi)⟩

end

/-- `sizes₀` with `Lyu417B` and `TransverseB T` in the place of the five statements from [Lyu99],
[DH85] on hybrid classes -/
theorem sizes₁ {T : TuningData} {rot : T.P → ℝ} {𝒦 : List T.P → M → Set ℂ} (hAll :
    LitRen.AllCenters T) (hCop : Fib.Copies T Btt.Phi Btt.Rb) (A'' : CopyLit T 𝒦 Btt.Rb)
    (h417 : Lyu417B) (hTr : CopyFacts T → TransverseB T)
    (hJ : ∀ y : M, 𝒦 [] y = FJ y) (S : ParamFacts.SatTuning T rot Btt.Rb) (D :
        ParamFacts.AngleTuning T rot Btt.Phi Btt.Rb) (hhalf : ∀ i, T.satellite i → |rot i| ≤ 1 /
        2) (hD : DiskChoice T 𝒦)
    (hDou : SibRay.DouadyFact) : Out₀ T := by
  -- the surface and plane facts
  have E : BaseFacts := Fbr.base
  have hPU := E.unif
  have hRM := E.riemann
  have hSch := E.schottky
  have G : SurfaceMin := ((((((SurfaceI.mk Sf.arcBound_all).full.full).full E.schoenflies).full
      E.schoenflies).full).full).full
  have M71 := McL.mcM71
  have C := McL.mcM94P McL.almost
  have hRQ := RingD.ringQc_of_unif hPU
  have hBR := BersR.motionQc hSch
  have hMo := Slod.motionExt hSch hBR
  have hPJ := ParaJ.paraJordan schoenflies E.flower Btt.boe
  have hRL := RayL.raysLand E.flower
  have hO1 := RootMap.oneCycle E.flower
  have hC := juliaRays hRM
  have hQ := QcCompo.qSmall hRQ hPU (extRiemann hRM)
  have hH := Gauss.hempel hPU
  have hQD := Mori.qcDisk hPU hRM hRQ
  have hQcC := QcCompo.qcComp hRQ hPU (extRiemann hRM) E.schoenflies
  -- rays, portraits, `LitRen`
  have hRays := Btt.rays
  have hBoe := Btt.boe
  have hRY := Btt.hRY
  have hΦ := Btt.extMap
  have hN := MilS.mil00bL Qch.charts MilS.mil00bS
  have N' : ParamFacts.Mil00bOrbit Btt.Phi Btt.Rb := MilS.itf.mil_orbit
  have N := hN.full E hΦ N'
  have P₁ := RootP.mil00bU.full RayL.janiszewski hRays hBoe hRY hRL hΦ Btt.dh
  have P₂ := P₁.full hRM RayL.janiszewski hRays hBoe hRY hRL
  have P₃ := P₂.full E.flower RayL.janiszewski hRays hBoe hRY hRL
  have P₄ := (P₃.full RayL.janiszewski hRays hBoe hRY hRL).full E.flower hRays hBoe hRY hRL
  have W := words₁ hPU E.flower E.charts hN.boundary hRays A'' Gehr.hybHol S hAll
  have hU := Str.strUnique
  have L : LitRen T := litRen_of RectF.uniformization E.schoenflies E.flower hRays hBoe hRY hRL hN
      P₄ C Str.strExists
    (LitRen.portCopies_of' ⟨hRM, hRays, hBoe, hRY, hRL, hN, P₄, C⟩ W hΦ (fun _ hq =>
        ParamFacts.first N hq) hCop)
  have hLev := level₁ A'' S
  have A₀ := A''
  have H := Gehr.hybHol
  -- `mlc₂₇`, `mlc₂₆`
  obtain ⟨hq, hT, F, hrot, P⟩ := base₁ A'' (renormAnyP L hU M71 A''.tuning) S hO1 H E.charts
      E.riemann hRays hBoe hRY hRL
  have : T.Quarter := ⟨hq⟩
  have hd := NoSize.card_disj A₀.small A₀.card S
  have hr : Crossing.RotFacts T rot := ⟨hrot, conjFact L hLev hU M71 A₀.tuning S A₀.small F N.limb
      hhalf hq
    (fun i hi => NoSize.not_attached A₀.card hq hd [] hi) (fun i hi => NoSize.attached A₀.card hd
        [] hi)⟩
  have hPar := PlaneRest.parabolicFact E.flower
  have hF : PortraitFacts := portraitFacts hPar E.sat.unif' E.sat.gaussBonnet N N' hRays hBoe hRY
  have hA : RecordWire.PortraitAngles Btt.Yb := portraitAngles hPar E.sat.unif' E.sat.gaussBonnet
      N N' hRays hRY
  have B₀ : RayRest Btt.Yb Btt.Phi := ⟨Slod.moving hSch, hBoe, Btt.dh, hA⟩
  have h31 : Height.Theorem31 := theorem31_min E G B₀ hC
  have hLm := level_mem hq hLev
  have hFib : ∀ c l, T.Itin c l → (∀ c', T.Itin c' l → c' = c) → LCAt c := fun c l hl hu =>
    Fib.lcAt_of_rfiber hΦ Btt.conn_M c.property (Fbr.itin_fiber (cx₁ hAll A'' S hCop) c l hl hu)
  have h3 := period_three hT S D F
  have hRC : HC.RenormCopy T := renormCopy P.small P.touch P.renorm
  have hCe : CenterFacts T Btt.Rb := BasinDisj.centerFacts E.schoenflies (KahnTree.basinJordan
      E.schoenflies E.riemann E.hyp) (MFacts.modelFacts' E.plane B₀ (hC.vertex E))
      F P.small P.tuning P.star
  -- `mlc₂₁`, …, `mlc₁₅`
  have hPl := E.plane
  have B' := E.sat
  have hY := ParamFacts.ext_of_boe hBoe
  have hco := CoverFacts.centerCoord hPl.riemann hPl.cara hPl.hyp
  have hB := CoverFacts.basinFact hPl.riemann
  have B := hPl.textbook
  have hRT := B₀.full hPl
  have hCF : ArmWire.CenterFacts := ((hC.vertex E).full hPl).full B' hB hPar hRT.jordan hco.basins
      (ParamFacts.motion_of_boe hBoe)
  have hcc := ParamFacts.hasCharts hY hMo hQD (ChartsBase.hasCharts₀ hPl.riemann hPl.cara hPl.hyp)
  obtain ⟨r₁, hr₁, hRE⟩ := exists_rootExt B.riemann B'
  have hRF : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ C₁ : ℝ, 1 ≤ C₁ → Centers.RootFacts κ C₁ :=
      fun _ hκ _ _ => RootMap.rootFacts E.flower hPJ hO1 hRL hκ.1
  have h107 := fun κ (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) => ArmTen.prop_107' hCF hY hQ hMo hQD hH hcc
      hco hRL B'.leauFatou B'.charts hF hr₁ hRE hκ (hRF κ hκ)
  have hSL := ParamFacts.satLink B' H hRays S F
  have hWC := ParamFacts.wakeCycle N N' hΦ B' H hRays hRY S F
  have hl := ContainB.transported_hl hCF B'.leauFatou B'.charts hF hr₁ hRE hRQ E.schoenflies
      (extRiemann B.riemann) h107
    (fun _ hκ _ h1 h2 => Transport.motion123 hCF (transport_slodkowski hRT.slodkowski)
        hMo hQcC (PlaneRest.movingUniformization hPU) (MotionFacts.motionQI hMo hRQ hPl.unif
        hPl.riemann)
      (MotionFacts.motionModulus hMo hRQ) Displace.displacement hBoe hκ h1 h2) hSL P.small hD
  -- `mlc₁₄`, …, `mlc₈`
  obtain ⟨a, b, Wd⟩ := ParamFacts.exists_words N B' H hRays S F
  have hPa := ParamFacts.param N hΦ H hRays S D F Wd
  have hE := extRiemann B.riemann
  have h2 : ∀ θ : ℝ, 0 < θ → θ < 1 → Crossing.RecordInputsW T rot θ Btt.Phi := fun θ h1 h2 =>
    RecordWire.recordInputsW B'.unif B'.unif' B'.gaussBonnet B'.schottky B'.leauFatou B'.charts
        hRT.slodkowski hB hPar hRT.jordan hF hr₁ hRE hSL F Btt.conn_M.isPreconnected hΦ hBoe
        hRT.dh hRT.portrait hPa
      (fun κ hκ _ h1 h2 => ArmWire.prop113b hCF hBoe hκ h1 h2 (h107 κ hκ)) h1
      fun κ hκ => Sib21.prop215_actualW hCF hRT hΦ B'.leauFatou B'.charts hF hr₁ hRE hPl.riemann
          hDou N N' hRays hRY H S F hSL E.flower (TwoRiemann.riemann hPl.riemann)
          hRF hY h107 Wd hPa h1 h2 hκ
  -- `mlc₇`, …, `mlc₄`
  obtain ⟨κ, hκ, εF, hε, hεκ, HX⟩ := SatFam.exists_satComps B'.unif B'.unif' B'.gaussBonnet
      B'.schottky B'.leauFatou B'.charts hF hr₁ hRE
  obtain ⟨ψ, -, hW, hR⟩ := HX hSL
  obtain ⟨μ, U, hμ⟩ := exists_copyMult hPa.copyWake hκ hW (fun w i hw hi => (hR w i hw hi).1)
      (fun w i hw hi => (hR w i hw hi).2)
  have J : SmallReturns T rot 𝒦 μ := smallReturns B'.unif' E.schoenflies hCF.index hE
      Btt.conn_M.isPreconnected P.small hD (fun c hc => ArmWire.boe_boettcher hBoe
      (FinOrb.Gr_eq_zero hc)) hWC hSL hμ
  have J' : SmallJulias T rot μ (ell T 𝒦) := ⟨J.self, J.parent, ell_nil hE P.small hJ⟩
  obtain ⟨Cs, hCs, hL⟩ : ∃ Cs, 1 ≤ Cs ∧ LoopLengths T ψ (ell T 𝒦) Cs := by
    obtain ⟨C₂₁, c₈, εF, C, C₁₁, h1, h2, h3, h4, h5⟩ := hl κ hκ
    exact loopLengths h1 h2 h3 h4 (h5 ψ hW)
  have Sc := hμ.satCharts F hW (fun w i hw hi => (hR w i hw hi).1) Btt.conn_M.isPreconnected
  have hJu := juliaInputsW hκ hε hεκ B'.schottky hB hPar hSL hhalf Sc (fun w i hw hi => (hR w i hw
      hi).2) J' hL
  have hM := Btt.conn_M.isPreconnected
  -- [Jas26b, Theorems 1.2, 1.3]
  obtain ⟨C₀, p₀, hrec⟩ := sizeW hM (firstStep_of_chartsW hκ Sc (exponentBoundW hCs hJu))
      (Crossing.secondStep_of_inputsW hM (theta_pos hCs) hr hΦ (h2 _ (theta_pos hCs)
      (theta_lt hCs)))
  refine ⟨hT, L, hLm, hFib, ?_, rot, _, C₀, p₀, theta_pos hCs, theta_lt hCs, hrec⟩
  -- [Jas26a, Theorem 1.1]
  exact primitive_sizes₁ h31 B.qc B.covers B.conf B.riemann B.disk B.collapse B.jordan B.arc M71
      hM F (lemniscateRiemann B.riemann) ⟨h417, A''.lyu413, McM.mcm511, hRC, hTr ⟨hRC, hT, F, h3,
      fin_of F⟩, h3⟩ P.small P.tuning hRays hCe

/-! ## 3. The top theorems -/

open MLC.HC MLC.Tun

lemma copyLit (hT : DHT) : CopyLit (Tn.TT hT) (KK (Tn.TT hT)) Btt.Rb :=
  have G := Tn.good_of hT TnI.tuneRay
  ⟨TnE.lyu413, G.card, G.touch, G.small, G.tuning, fun _ _ _ => TnN.sepFact _ (Subtype.property _)⟩

/--
the sizes and the accepted facts for the constructed tuning data, from the hybrid classes over `∂M`
-/
theorem out₁_of (hT : DHT) (h417 : Lyu417B)
    (hTr : CopyFacts (Tn.TT hT) → TransverseB (Tn.TT hT)) : Out₀ (Tn.TT hT) :=
  have G := Tn.good_of hT TnI.tuneRay
  sizes₁ ((Tn.sys hT).allCenters hT) G.copies (copyLit hT) h417 hTr G.nil G.sat G.ang G.half
    G.disks TnI.douadyFact

/--
**MLC, conditional.** Not citations, and proved elsewhere (see `mlc₈₁`): `Core`, `Ren` (parts of
Yoccoz's theorem), `Lyu417B`, `TransverseB` (hybrid classes at `y ∈ ∂M`, [Lyu99]) for the
constructed tuning data. ACCEPTED: `DLSat`.
-/
theorem mlc_lyu (h1 : Core) (h2 : Ren) (hDL : ∀ b, DLSat b) (h417 : Lyu417B)
    (hTr : CopyFacts (Tn.TT Tn.dht) → TransverseB (Tn.TT Tn.dht)) :
    LocallyConnectedSpace M :=
  have O := out₁_of Tn.dht h417 hTr
  let ⟨b, _, h, _⟩ := reduction₀ (Tn.sys Tn.dht) Tn.dht O (yoc_countable O.ren h1 h2)
  h (hDL b)

/-! ## 4. The old hypotheses imply the new ones -/

end MLC.Bd
