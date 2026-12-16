/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Aff.Geometry
import LeanPool.FPPFluctuations.Gate.Aff.Prefix
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric

/-! # Approximate affine profiles in the old field (growth.tex, l.553–575) -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

/-- Eq. `aff`: for `|x − p| ≤ E/3`, `E = Λℓ`, and each `J ∈ {A, B + c, D}`,
`|J(x) − r − ξ(x)| + |V(x) − V(p) + ξ(x)| ≤ C₂ (h + δH + η(x)²/E)`, with `r = D(p)`, in the
coordinates of a tail direction. `C₂` depends only on `m, M` (in particular not on `K, P, Λ, δ`).
The side conditions `h ≤ ℓ`, `1 ≤ Λ ≤ ℓ` and the face distances `≥ 3Λℓ` are what "for large `h`"
supplies (net error `O(Λ/ℓ)`, l.551; both sources and the terminal line outside the circle). -/
theorem aff_of_regular (m M : ℝ) : ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (Fr : Frame m M) (h ℓ H Λ δ c : ℝ) (p : ℤ × ℤ) (θ : ℝ),
      1 ≤ h → h ≤ ℓ → 1 ≤ Λ → Λ ≤ ℓ →
      3 * Λ * ℓ ≤ Pt.lon (label p) → 3 * Λ * ℓ ≤ Fr.n - Pt.lon (label p) →
      Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
      ∀ x : Pt 1, dist x (label p) ≤ Λ * ℓ / 3 →
        |Fr.A x - Fr.D c (label p) - xi (label p) θ x| +
            |Fr.V x - Fr.V (label p) + xi (label p) θ x| ≤
          C₂ * (h + δ * H + eta (label p) θ x ^ 2 / (Λ * ℓ)) ∧
        |Fr.B x + c - Fr.D c (label p) - xi (label p) θ x| +
            |Fr.V x - Fr.V (label p) + xi (label p) θ x| ≤
          C₂ * (h + δ * H + eta (label p) θ x ^ 2 / (Λ * ℓ)) ∧
        |Fr.D c x - Fr.D c (label p) - xi (label p) θ x| +
            |Fr.V x - Fr.V (label p) + xi (label p) θ x| ≤
          C₂ * (h + δ * H + eta (label p) θ x ^ 2 / (Λ * ℓ)) := by
  refine ⟨34 * (2 * |M| + 4), by positivity, ?_⟩
  intro Fr h ℓ H Λ δ c p θ hh hhℓ hΛ hΛℓ hleft hright hcontact hreg htail x hx
  let o := label p
  let E := Λ * ℓ
  let r := Fr.D c o
  let X := xi o θ x
  let T := eta o θ x ^ 2 / E
  let S := (2 * M + 4) * h + 3 * (δ * H) + 3 * T
  have hM := Fr.bounds.upper_pos
  have hℓ : 0 < ℓ := by linarith
  have hΛ' : 0 < Λ := by linarith
  have hE : 0 < E := mul_pos hΛ' hℓ
  have hhE : h ≤ E := hhℓ.trans (by dsimp [E]; nlinarith [mul_nonneg (sub_nonneg.mpr hΛ) hℓ.le])
  have hT : 0 ≤ T := div_nonneg (sq_nonneg _) hE.le
  change dist x o ≤ E / 3 at hx
  change 3 * Λ * ℓ ≤ Pt.lon o at hleft
  change 3 * Λ * ℓ ≤ Fr.n - Pt.lon o at hright
  have inBall {y : Pt 1} (hy : dist y o ≤ E) : y ∈ closedBall o (2 * Λ * ℓ) :=
    mem_closedBall.mpr (hy.trans (by dsimp [E] at hE ⊢; linarith only [hE]))
  have hob := inBall (y := o) (by rw [dist_self]; exact hE.le)
  have hxb := inBall (y := x) (hx.trans (by linarith only [hE]))
  have hδH : 0 ≤ δ * H := (abs_nonneg _).trans (hreg o hob o hob)
  have bounds {y z : Pt 1} (hy : y ∈ closedBall o (2 * Λ * ℓ))
      (hz : z ∈ closedBall o (2 * Λ * ℓ)) :
      dist y z - δ * H ≤ Fr.d y z ∧ Fr.d y z ≤ dist y z + δ * H := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hreg y hy z hz)
    constructor <;> linarith only [hl, hu]
  have hxs : x ∈ strip Fr.n := by
    obtain ⟨hl, hu⟩ := abs_le.mp (gate_abs_lon_sub_le_dist x o)
    change 0 ≤ Pt.lon x ∧ Pt.lon x ≤ Fr.n
    dsimp [E] at hx hE
    constructor <;> linarith only [hl, hu, hx, hleft, hright, hE]
  have hrV : r + Fr.V o ≤ Fr.U c + h := hcontact.2.1
  obtain ⟨_, γ, t, hγ, ht, hqE, _, hdir⟩ := htail
  let q := γ.toFun t
  change dist q o = E at hqE
  have hqs : q ∈ strip Fr.n := hγ.2.2.1 t ht
  have hqb := inBall hqE.le
  have htailCost : Fr.d o q + Fr.V q ≤ Fr.V o + 1 := gate_tail_split Fr hγ ht
  have hqClose : dist (gatePt o θ E 0) q ≤ 1 := gate_axis_dist_le_one hℓ hΛ' hΛℓ hdir
  have hpq := (bounds hob hqb).1
  rw [dist_comm o q, hqE] at hpq
  have hVq : Fr.V q ≤ Fr.V o + 1 - E + δ * H := by linarith only [htailCost, hpq]
  have hVx : Fr.V x ≤ Fr.V o - X + 2 + 2 * (δ * H) + 2 * T := by
    have hvia : Fr.V x ≤ Fr.d x q + Fr.V q := toTerminal_le_add Fr.bounds hxs hqs
    have hd := (bounds hxb hqb).2
    have ht := dist_triangle x (gatePt o θ E 0) q
    have hf : dist x (gatePt o θ E 0) ≤ E - X + 2 * T := gate_dist_front_le o θ hE hx
    linarith only [hvia, hd, ht, hf, hqClose, hVq]
  have hsSource (i : Bool) : source Fr i ∈ strip Fr.n := by
    cases i <;> exact pt_zero_mem_strip (zero_le_one.trans Fr.one_le_n) _
  have hsourceRadius (i : Bool) : E ≤ dist o (source Fr i) := by
    have hsource : Pt.lon (source Fr i) = 0 := by cases i <;> rfl
    have hl := (abs_le.mp (gate_abs_lon_sub_le_dist o (source Fr i))).2
    rw [hsource, sub_zero] at hl
    dsimp [E] at hE ⊢
    linarith only [hl, hleft, hE]
  have hDA (z : Pt 1) : Fr.D c z ≤ Fr.A z := min_le_left _ _
  have hDB (z : Pt 1) : Fr.D c z ≤ Fr.B z + c := min_le_right _ _
  have hDsource (i : Bool) (z : Pt 1) : Fr.D c z ≤ Fr.d (source Fr i) z + startTime c i := by
    cases i
    · exact hDB z
    · change Fr.D c z ≤ Fr.A z + 0
      rw [add_zero]
      exact hDA z
  have hSsmall : h ≤ S := by
    dsimp [S]
    nlinarith only [hδH, hT, hh, mul_nonneg hM.le (show 0 ≤ h by linarith only [hh])]
  have hVupper : Fr.V x - Fr.V o + X ≤ S := by
    dsimp [S]
    nlinarith only [hVx, hδH, hT, hh, mul_nonneg hM.le (show 0 ≤ h by linarith only [hh])]
  -- Use the same prefix estimate for both source points and starting times.
  have incoming (i : Bool) {w : Pt 1} (hws : w ∈ strip Fr.n) (hwo : dist w o ≤ h)
      (hwin : Fr.d (source Fr i) w + startTime c i = Fr.D c w) :
      Fr.d (source Fr i) x + startTime c i - r - X ≤ 16 * S := by
    obtain ⟨y, hys, hyE, hycost⟩ := gate_exists_prefix_hit Fr (hsSource i) hws hcontact.1
      (hsourceRadius i) hwo hhE
    have hyb := inBall hyE.le
    have hwD := Fr.D_le_add c hws hcontact.1
    have hwoCost : Fr.d o w ≤ M * h := by
      refine (stripDist_le_mul_dist Fr.bounds hcontact.1 hws).trans ?_
      rw [dist_comm o w]
      exact mul_le_mul_of_nonneg_left hwo hM.le
    have hyIn : Fr.d (source Fr i) y + startTime c i + Fr.d y o ≤ r + 2 * M * h + 1 := by
      change Fr.D c w ≤ r + Fr.d o w at hwD
      linarith only [hycost, hwin, hwD, hwoCost]
    -- The comparison at the forward point forces the prefix to enter from behind.
    have hUq := Fr.U_le_D_add_V c hqs
    have htriQ : Fr.d (source Fr i) q ≤ Fr.d (source Fr i) y + Fr.d y q :=
      stripDist_triangle Fr.bounds (hsSource i) hys hqs
    have hUroute : Fr.U c ≤ Fr.d (source Fr i) y + startTime c i + Fr.d y q + Fr.V q := by
      linarith only [hUq, hDsource i q, htriQ]
    have hyo := (bounds hyb hob).1
    rw [hyE] at hyo
    have hyq := (bounds hyb hqb).2
    have hchord := dist_triangle y (gatePt o θ E 0) q
    have hgap : 2 * E - dist y (gatePt o θ E 0) ≤ S := by
      dsimp [S]
      nlinarith only [hrV, hyIn, hUroute, hyo, hyq, hVq, hchord, hqClose, hh, hT]
    have hdef := gate_back_defect_le o θ hE hyE hgap
    have hback : dist x y ≤ E + X + 7 * (E + xi o θ y) + 3 * T :=
      gate_dist_back_le o θ hE hx hyE
    have hyx := (bounds hyb hxb).2
    rw [dist_comm y x] at hyx
    have htriX : Fr.d (source Fr i) x ≤ Fr.d (source Fr i) y + Fr.d y x :=
      stripDist_triangle Fr.bounds (hsSource i) hys hxs
    have habsorb : 2 * M * h + 1 + 2 * (δ * H) + 3 * T ≤ 2 * S := by
      dsimp [S]
      nlinarith only [hh, hδH, hT, mul_nonneg hM.le (show 0 ≤ h by linarith only [hh])]
    linarith only [hyIn, hyo, hyx, htriX, hback, hdef, habsorb]
  obtain ⟨wA, hwAs, hwA, hwAt⟩ := hcontact.2.2.1
  obtain ⟨wB, hwBs, hwB, hwBt⟩ := hcontact.2.2.2
  have hwAwin : Fr.d (source Fr true) wA + startTime c true = Fr.D c wA := by
    change Fr.A wA < Fr.B wA + c at hwAt
    change Fr.A wA + 0 = min (Fr.A wA) (Fr.B wA + c)
    rw [add_zero, min_eq_left hwAt.le]
  have hwBwin : Fr.d (source Fr false) wB + startTime c false = Fr.D c wB :=
    (min_eq_right (show Fr.B wB + c ≤ Fr.A wB from LT.lt.le hwBt)).symm
  have hAup : Fr.A x - r - X ≤ 16 * S := by
    have ha := incoming true hwAs hwA hwAwin
    change Fr.A x + 0 - r - X ≤ 16 * S at ha
    simpa only [add_zero] using ha
  have hBup : Fr.B x + c - r - X ≤ 16 * S := incoming false hwBs hwB hwBwin
  have hDup : Fr.D c x - r - X ≤ 16 * S := by linarith only [hDA x, hAup]
  have hUx := Fr.U_le_D_add_V c hxs
  have hDlo : -(2 * S) ≤ Fr.D c x - r - X := by linarith only [hrV, hUx, hVupper, hSsmall]
  have hVlo : -(17 * S) ≤ Fr.V x - Fr.V o + X := by linarith only [hrV, hUx, hDup, hSsmall]
  have hSpos : 0 ≤ S := by linarith only [hSsmall, hh]
  have hVabs : |Fr.V x - Fr.V o + X| ≤ 17 * S :=
    abs_le.mpr ⟨hVlo, by linarith only [hVupper, hSpos]⟩
  have hDabs : |Fr.D c x - r - X| ≤ 16 * S :=
    abs_le.mpr ⟨by linarith only [hDlo, hSpos], hDup⟩
  have hAabs : |Fr.A x - r - X| ≤ 16 * S :=
    abs_le.mpr ⟨by linarith only [hDlo, hDA x, hSpos], hAup⟩
  have hBabs : |Fr.B x + c - r - X| ≤ 16 * S :=
    abs_le.mpr ⟨by linarith only [hDlo, hDB x, hSpos], hBup⟩
  have hSbound : S ≤ (2 * |M| + 4) * (h + δ * H + T) := by
    rw [abs_of_pos hM]
    dsimp [S]
    nlinarith only [hδH, hT, mul_nonneg hM.le hδH, mul_nonneg hM.le hT]
  have hfinal : 33 * S ≤ 34 * (2 * |M| + 4) * (h + δ * H + T) := by
    nlinarith only [hSbound, hSpos]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hAabs, hVabs, hfinal]
  · linarith only [hBabs, hVabs, hfinal]
  · linarith only [hDabs, hVabs, hfinal]

/-- l.571–575: on the box `|ξ| ≤ (P+10)ℓ`, `|η| ≤ 2Kw` the errors of `aff` are at most `γH`, for
any `γ > 0` chosen after `K, P` ("first fix `K, P` and `γ`, then choose `Λ` sufficiently large and
`δ` small and take `h` large"; R3-01). The abstract "h large" is `h ≤ εH`, `H ≤ εℓ`, `ℓ ≤ ε·(face
distance)`. -/
theorem aff_box_of_regular (m M : ℝ) : ∀ K P γ : ℝ, 0 < K → 20 ≤ P → 0 < γ →
    ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    ∀ (Fr : Frame m M) (h ℓ H c : ℝ) (p : ℤ × ℤ) (θ : ℝ),
      1 ≤ h → h ≤ ε * H → H ≤ ε * ℓ →
      ℓ ≤ ε * Pt.lon (label p) → ℓ ≤ ε * (Fr.n - Pt.lon (label p)) →
      Fr.IsContact h c p → Regular Fr (label p) Λ ℓ δ H → IsTailDir Fr (label p) Λ ℓ θ →
      ∀ x : Pt 1, |xi (label p) θ x| ≤ (P + 10) * ℓ →
        |eta (label p) θ x| ≤ 2 * K * Real.sqrt (ℓ * H) →
        |Fr.A x - Fr.D c (label p) - xi (label p) θ x| ≤ γ * H ∧
        |Fr.B x + c - Fr.D c (label p) - xi (label p) θ x| ≤ γ * H ∧
        |Fr.D c x - Fr.D c (label p) - xi (label p) θ x| ≤ γ * H ∧
        |Fr.V x - Fr.V (label p) + xi (label p) θ x| ≤ γ * H := by
  obtain ⟨C, hC, hAff⟩ := aff_of_regular m M
  intro K P γ hK hP hγ
  refine ⟨max (3 * (P + 11)) (12 * C * K ^ 2 / γ), ?_⟩
  intro Λ hΛ
  have hΛP := (le_max_left _ _).trans hΛ
  have hΛC := (le_max_right _ _).trans hΛ
  have hΛone : 1 ≤ Λ := by linarith only [hΛP, hP]
  have hΛpos : 0 < Λ := by linarith only [hΛone]
  have hδ₀ : 0 < γ / (3 * C) := by positivity
  have hεface : 0 < 1 / (3 * Λ) := by positivity
  have hεwidth : 0 < 1 / (4 * K ^ 2) := by positivity
  refine ⟨γ / (3 * C), hδ₀, ?_⟩
  intro δ hδ
  refine ⟨min (γ / (3 * C)) (min (1 / (3 * Λ)) (1 / (4 * K ^ 2))),
    lt_min hδ₀ (lt_min hεface hεwidth), ?_⟩
  intro ε hε Fr h ℓ H c p θ hh hhH hHℓ hleft hright hcontact hreg htail x hxξ hxη
  have hεpos := hε.1
  have hεsmall := hε.2.trans (min_le_left _ _)
  have hεface' := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεwidth' := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεΛ : ε * (3 * Λ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hεface'
  have hεK : ε * (4 * K ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hεwidth'
  have hεone : ε ≤ 1 := by
    refine hεface'.trans ((div_le_one (show 0 < 3 * Λ by positivity)).mpr ?_)
    linarith only [hΛone]
  have hH : 0 < H := by
    by_contra! hnon
    linarith only [mul_nonpos_of_nonneg_of_nonpos hεpos.le hnon, hhH, hh]
  have hℓ : 0 < ℓ := by
    by_contra! hnon
    linarith only [mul_nonpos_of_nonneg_of_nonpos hεpos.le hnon, hHℓ, hH]
  have hHℓ' : H ≤ ℓ := hHℓ.trans (by nlinarith only [mul_le_mul_of_nonneg_right hεone hℓ.le])
  have hhH' : h ≤ H := hhH.trans (by nlinarith only [mul_le_mul_of_nonneg_right hεone hH.le])
  have hΛℓ : Λ ≤ ℓ := by
    have hhΛ : 1 ≤ ε * H := hh.trans hhH
    apply le_of_mul_le_mul_left _ hεpos
    nlinarith only [hεΛ, hhΛ, mul_nonneg hεpos.le hΛpos.le,
      mul_le_mul_of_nonneg_left hHℓ' hεpos.le]
  have hfaces (d : ℝ) (hd : ℓ ≤ ε * d) : 3 * Λ * ℓ ≤ d := by
    have hdpos : 0 ≤ d := by
      by_contra! hneg
      linarith only [hd, hℓ, mul_nonpos_of_nonneg_of_nonpos hεpos.le hneg.le]
    calc
      3 * Λ * ℓ ≤ 3 * Λ * (ε * d) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (ε * (3 * Λ)) * d := by ring
      _ ≤ d := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hεΛ hdpos
  have hsqrt := Real.sq_sqrt (mul_nonneg hℓ.le hH.le)
  have hwidth : 2 * K * Real.sqrt (ℓ * H) ≤ ℓ := by
    apply (pow_le_pow_iff_left₀ (by positivity) hℓ.le two_ne_zero).mp
    have hKH : (4 * K ^ 2) * H ≤ ℓ := by
      calc
        _ ≤ (4 * K ^ 2) * (ε * ℓ) :=
          mul_le_mul_of_nonneg_left hHℓ (by positivity)
        _ = (ε * (4 * K ^ 2)) * ℓ := by ring
        _ ≤ ℓ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hεK hℓ.le
    rw [mul_pow, mul_pow, hsqrt]
    nlinarith only [mul_le_mul_of_nonneg_right hKH hℓ.le]
  have hdist : dist x (label p) ≤ Λ * ℓ / 3 := by
    have hdiag : dist x (label p) ≤ |xi (label p) θ x| + |eta (label p) θ x| := by
      apply (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp
      rw [dist_sq_eq_xi_eta (label p) θ, xi_self, eta_self, sub_zero, sub_zero]
      nlinarith only [sq_abs (xi (label p) θ x), sq_abs (eta (label p) θ x),
        mul_nonneg (abs_nonneg (xi (label p) θ x)) (abs_nonneg (eta (label p) θ x))]
    have hΛbox := mul_le_mul_of_nonneg_right hΛP hℓ.le
    linarith only [hdiag, hxξ, hxη, hwidth, hΛbox]
  obtain ⟨hA, hB, hD⟩ := hAff Fr h ℓ H Λ δ c p θ hh (hhH'.trans hHℓ') hΛone hΛℓ
    (hfaces _ hleft) (hfaces _ hright) hcontact hreg htail x hdist
  have hquad : eta (label p) θ x ^ 2 / (Λ * ℓ) ≤ 4 * K ^ 2 * H / Λ := by
    have hwidthNonneg : 0 ≤ 2 * K * Real.sqrt (ℓ * H) := by positivity
    have hηsq := sq_le_sq.mpr
      (show |eta (label p) θ x| ≤ |2 * K * Real.sqrt (ℓ * H)| by
        simpa only [abs_of_nonneg hwidthNonneg] using hxη)
    rw [mul_pow, mul_pow, hsqrt] at hηsq
    apply (div_le_iff₀ (mul_pos hΛpos hℓ)).mpr
    calc
      _ ≤ 4 * K ^ 2 * (ℓ * H) := by nlinarith only [hηsq]
      _ = (4 * K ^ 2 * H / Λ) * (Λ * ℓ) := by field_simp
  have hΛC' : 12 * C * K ^ 2 ≤ Λ * γ := (div_le_iff₀ hγ).mp hΛC
  have hallow : C * (h + δ * H + eta (label p) θ x ^ 2 / (Λ * ℓ)) ≤ γ * H := by
    have heps : C * h ≤ γ * H / 3 := by
      have hh' := mul_le_mul_of_nonneg_left hhH hC.le
      have hε' : ε * (3 * C) ≤ γ := (le_div_iff₀ (by positivity)).mp hεsmall
      nlinarith only [hh', mul_le_mul_of_nonneg_right hε' hH.le]
    have hdelta : C * (δ * H) ≤ γ * H / 3 := by
      have hδ' : δ * (3 * C) ≤ γ := (le_div_iff₀ (by positivity)).mp hδ.2
      nlinarith only [mul_le_mul_of_nonneg_right hδ' hH.le]
    have htrans : C * (eta (label p) θ x ^ 2 / (Λ * ℓ)) ≤ γ * H / 3 := by
      refine (mul_le_mul_of_nonneg_left hquad hC.le).trans ?_
      calc
        _ = (12 * C * K ^ 2) * H / (3 * Λ) := by ring
        _ ≤ γ * H / 3 := by
          apply (div_le_iff₀ (show 0 < 3 * Λ by positivity)).mpr
          nlinarith only [mul_le_mul_of_nonneg_right hΛC' hH.le]
    linarith only [heps, hdelta, htrans]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hA.trans hallow)
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hB.trans hallow)
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hD.trans hallow)
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hA.trans hallow)

end FPPFluctuations.Gate
