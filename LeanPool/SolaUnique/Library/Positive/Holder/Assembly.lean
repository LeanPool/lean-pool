/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Holder.Decay
public import LeanPool.SolaUnique.Library.Positive.Holder.Representative
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interior Hölder decay of weak solutions

`exists_holderRep_osc_le`: for `2 < p < n` and `κ ≥ 1` there are
`C ≥ 1` and `β ∈ (0, 1)` such that every weak solution `h` in `B(x, R) ≤ Q` of a structural
equation has finite essential extrema on every `B(x, t)`, `t < R`, the oscillation decay
`osc_{B(x,r)} h ≤ C (r/s)^β osc_{B(x,s)} h`, and a locally `β`-Hölder representative which is the
limit of the shrinking ball means at every point of `B(x, R)`.

* The first two conclusions follow from `osc_le_rpow_mul_osc` at `(x, R)`.
* For a closed ball `B̄(y, s) ⊆ B(x, R)`, a slightly larger `B(y, s')`, `s' > s`, still lies in
  `B(x, R)` (`HD3_exists_larger_ball`, through a `cthickening` of the compact closed ball in
  `EuclideanSpace ℝ (Fin n)`); the solution restricts to `B(y, s')` (`HD3_isSubsolution_mono`,
  `PLaplace.isSupersolution_mono`), and the oscillation decay estimate at `(y, s')` gives the
  oscillation-to-Hölder theorem's hypotheses at `(y, s)` with the
  same `C, β`.
* `h` is locally integrable on `B(x, R)` since it is locally in `L^p` (`HD3_locallyIntegrableOn`).
* `exists_locHolder_of_osc_decay` gives the representative.
-/

public section

section HD3Helpers

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff

namespace PLaplace.Positive

/-! ### Euclidean length and balls -/

/-- The Euclidean distance `len (a - b)` is the distance in `EuclideanSpace ℝ (Fin n)`. -/
theorem HD3_len_sub_eq_dist {n : ℕ} (a b : Fin n → ℝ) :
    len (a - b) = dist (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 b) := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, PLaplace.len_eq_euclideanNorm]

/-- A closed ball inside `B(x, R)` lies in a slightly larger open ball inside `B(x, R)`. -/
theorem HD3_exists_larger_ball {n : ℕ} {x y : Fin n → ℝ} {R s : ℝ} (hs : 0 < s)
    (hK : {z : Fin n → ℝ | len (z - y) ≤ s} ⊆ (euclidBall x R : Set (Fin n → ℝ))) :
    ∃ s' : ℝ, s < s' ∧ (euclidBall y s' : Set (Fin n → ℝ)) ⊆ euclidBall x R := by
  have hK' : closedBall (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) s ⊆
      ball (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) R := by
    intro w hw
    have hw' : WithLp.ofLp w ∈ {z : Fin n → ℝ | len (z - y) ≤ s} := by
      change len (WithLp.ofLp w - y) ≤ s
      rw [HD3_len_sub_eq_dist, WithLp.toLp_ofLp]
      exact hw
    have h2 : len (WithLp.ofLp w - x) < R := hK hw'
    rw [HD3_len_sub_eq_dist, WithLp.toLp_ofLp] at h2
    exact h2
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_closedBall (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))
      s).exists_cthickening_subset_open isOpen_ball hK'
  rw [cthickening_closedBall hδ.le hs.le] at hsub
  refine ⟨s + δ, by linarith, fun z hz => ?_⟩
  have hz' : len (z - y) < s + δ := hz
  rw [HD3_len_sub_eq_dist] at hz'
  have h3 := hsub (mem_closedBall.2 (by linarith :
    dist (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) ≤ δ + s))
  change len (z - x) < R
  rw [HD3_len_sub_eq_dist]
  exact h3

/-- A function locally in `L^p`, `p ≥ 1`, on `B(x, R)` is locally integrable there. -/
theorem HD3_locallyIntegrableOn {n : ℕ} {x : Fin n → ℝ} {R p : ℝ} {hp : 1 ≤ p}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hS : MemSobolevLoc (euclidBall x R) p hp u G) :
    LocallyIntegrableOn u (euclidBall x R : Set (Fin n → ℝ)) volume := by
  intro y hy
  have hyx : len (y - x) < R := hy
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (R - len (y - x)) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; linarith
  set K : Set (Fin n → ℝ) :=
    WithLp.ofLp '' closedBall (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) d with hKdef
  have hKc : IsCompact K := (isCompact_closedBall _ _).image (by fun_prop)
  have hBK : (euclidBall y d : Set (Fin n → ℝ)) ⊆ K := by
    intro z hz
    have hz' : len (z - y) < d := hz
    rw [HD3_len_sub_eq_dist] at hz'
    exact ⟨WithLp.toLp 2 z, mem_closedBall.2 hz'.le, rfl⟩
  have hKR : K ⊆ (euclidBall x R : Set (Fin n → ℝ)) := by
    rintro _ ⟨w, hw, rfl⟩
    change len (WithLp.ofLp w - x) < R
    rw [HD3_len_sub_eq_dist, WithLp.toLp_ofLp]
    have h1 : dist w (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) ≤ d := hw
    have h2 : dist (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 x) =
        len (y - x) := (HD3_len_sub_eq_dist y x).symm
    have h3 := dist_triangle w (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 x)
    rw [hd] at h1
    linarith
  have hcl : closure (euclidBall y d : Set (Fin n → ℝ)) ⊆ K :=
    closure_minimal hBK hKc.isClosed
  have hmem := hS.1 (euclidBall y d) (hKc.of_isClosed_subset isClosed_closure hcl)
    (hcl.trans hKR)
  have : IsFiniteMeasure (volume.restrict (euclidBall y d : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 ((measure_mono hBK).trans_lt hKc.measure_lt_top).ne
  have hy0 : y ∈ (euclidBall y d : Set (Fin n → ℝ)) := by
    change len (y - y) < d
    rw [HD3_len_sub_eq_dist, dist_self]
    exact hd0
  exact ⟨euclidBall y d, mem_nhdsWithin_of_mem_nhds ((euclidBall y d).isOpen.mem_nhds hy0),
    hmem.integrable (ENNReal.one_le_ofReal.2 hp)⟩

/-! ### Restriction of weak solutions -/

/-- A subsolution in `Q` is a subsolution in every open `V ⊆ Q`. -/
theorem HD3_isSubsolution_mono {n : ℕ} {Q V : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : IsSubsolution Q p b u G)
    (hV : (V : Set (Fin n → ℝ)) ⊆ Q) : IsSubsolution V p b u G := by
  obtain ⟨hp, ⟨hu, hG, hW⟩, htest⟩ := h
  refine ⟨hp, ⟨fun W hc hW' => hu W hc (hW'.trans hV), fun W hc hW' => hG W hc (hW'.trans hV),
    PLaplace.hasWeakGradient_mono hW hV⟩, fun φ hφ hφc hφV hφ0 => ?_⟩
  obtain ⟨h1, h2⟩ := htest φ hφ hφc (hφV.trans hV) hφ0
  have z : ∀ x ∈ (Q : Set (Fin n → ℝ)) \ V,
      dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := by
    intro x hx
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx.2 (hφV (tsupport_fderiv_subset ℝ h'))
    rw [image_eq_zero_of_notMem_tsupport hx']
    simp [dot]
  refine ⟨h1.mono_measure (Measure.restrict_mono hV le_rfl), ?_⟩
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hV z]
  exact h2

end PLaplace.Positive

end HD3Helpers

open MeasureTheory Filter Topology

namespace PLaplace.Positive

/-- Interior Hölder decay: for `2 < p < n` and `κ ≥ 1` there are `C ≥ 1` and `β ∈ (0, 1)` such
that for every structural field on `Q`, every ball `B(x, R) ≤ Q` and every weak solution `h` in
`B(x, R)`: the essential extrema of `h` on every `B(x, t)`, `t < R`, are finite;
`osc_{B(x,r)} h ≤ C (r/s)^β osc_{B(x,s)} h` for `0 < r ≤ s < R`; and some locally `β`-Hölder
`h' = h` a.e. on `B(x, R)` is the limit of the shrinking ball means of `h` at every point of
`B(x, R)`. -/
theorem exists_holderRep_osc_le (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ C β : ℝ, 1 ≤ C ∧ 0 < β ∧ β < 1 ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
        (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
        StructureOn Q p ν (κ * ν) b →
        ∀ (x : Fin n → ℝ) (R : ℝ), 0 < R → euclidBall x R ≤ Q →
        ∀ (h : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
          IsSubsolution (euclidBall x R) p b h G → IsSupersolution (euclidBall x R) p b h G →
          (∀ t : ℝ, 0 < t → t < R →
            (essSup (fun y => (h y : EReal))
                (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊥ ∧
              essSup (fun y => (h y : EReal))
                (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊤) ∧
            (essInf (fun y => (h y : EReal))
                (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊥ ∧
              essInf (fun y => (h y : EReal))
                (volume.restrict (euclidBall x t : Set (Fin n → ℝ))) ≠ ⊤)) ∧
          (∀ r s : ℝ, 0 < r → r ≤ s → s < R →
            (essSup (fun y => (h y : EReal))
                (volume.restrict (euclidBall x r : Set (Fin n → ℝ)))).toReal -
              (essInf (fun y => (h y : EReal))
                (volume.restrict (euclidBall x r : Set (Fin n → ℝ)))).toReal ≤
            C * (r / s) ^ β *
              ((essSup (fun y => (h y : EReal))
                  (volume.restrict (euclidBall x s : Set (Fin n → ℝ)))).toReal -
                (essInf (fun y => (h y : EReal))
                  (volume.restrict (euclidBall x s : Set (Fin n → ℝ)))).toReal)) ∧
          ∃ h' : (Fin n → ℝ) → ℝ,
            h' =ᵐ[volume.restrict (euclidBall x R : Set (Fin n → ℝ))] h ∧
            (∀ y ∈ (euclidBall x R : Set (Fin n → ℝ)), ∃ d L : ℝ, 0 < d ∧ 0 ≤ L ∧
              euclidBall y d ≤ euclidBall x R ∧
              ∀ z ∈ (euclidBall y d : Set (Fin n → ℝ)), ∀ w ∈ (euclidBall y d : Set (Fin n → ℝ)),
                |h' z - h' w| ≤ L * len (z - w) ^ β) ∧
            ∀ y ∈ (euclidBall x R : Set (Fin n → ℝ)),
              Tendsto (fun t : ℝ => ⨍ z in (euclidBall y t : Set (Fin n → ℝ)), h z)
                (𝓝[>] 0) (𝓝 (h' y)) := by
  obtain ⟨C, β, hC, hβ0, hβ1, hHD1⟩ := osc_le_rpow_mul_osc n p κ hp hκ
  refine ⟨C, β, hC, hβ0, hβ1, ?_⟩
  intro Q b ν hν hS x R hR hQ h G hsub hsup
  obtain ⟨hfinx, hdecx⟩ := hHD1 Q b ν hν hS x R hR hQ h G hsub hsup
  refine ⟨hfinx, hdecx, ?_⟩
  have hQR : (euclidBall x R : Set (Fin n → ℝ)) ⊆ Q := SetLike.coe_subset_coe.2 hQ
  -- The oscillation decay estimate recentred at a closed ball inside `B(x, R)`, through a
  -- slightly larger ball
  have hrec : ∀ (y : Fin n → ℝ) (s : ℝ), 0 < s →
      {z : Fin n → ℝ | len (z - y) ≤ s} ⊆ (euclidBall x R : Set (Fin n → ℝ)) →
      ∃ s' : ℝ, s < s' ∧
        (∀ t : ℝ, 0 < t → t < s' →
          (essSup (fun z => (h z : EReal))
              (volume.restrict (euclidBall y t : Set (Fin n → ℝ))) ≠ ⊥ ∧
            essSup (fun z => (h z : EReal))
              (volume.restrict (euclidBall y t : Set (Fin n → ℝ))) ≠ ⊤) ∧
          (essInf (fun z => (h z : EReal))
              (volume.restrict (euclidBall y t : Set (Fin n → ℝ))) ≠ ⊥ ∧
            essInf (fun z => (h z : EReal))
              (volume.restrict (euclidBall y t : Set (Fin n → ℝ))) ≠ ⊤)) ∧
        ∀ r s : ℝ, 0 < r → r ≤ s → s < s' →
          (essSup (fun z => (h z : EReal))
              (volume.restrict (euclidBall y r : Set (Fin n → ℝ)))).toReal -
            (essInf (fun z => (h z : EReal))
              (volume.restrict (euclidBall y r : Set (Fin n → ℝ)))).toReal ≤
          C * (r / s) ^ β *
            ((essSup (fun z => (h z : EReal))
                (volume.restrict (euclidBall y s : Set (Fin n → ℝ)))).toReal -
              (essInf (fun z => (h z : EReal))
                (volume.restrict (euclidBall y s : Set (Fin n → ℝ)))).toReal) := by
    intro y s hs hK
    obtain ⟨s', hss', hsub'⟩ := HD3_exists_larger_ball hs hK
    have hs' : 0 < s' := hs.trans hss'
    obtain ⟨hf, hd⟩ := hHD1 Q b ν hν hS y s' hs' (SetLike.coe_subset_coe.1 (hsub'.trans hQR)) h G
      (HD3_isSubsolution_mono hsub hsub') (PLaplace.isSupersolution_mono hsup hsub')
    exact ⟨s', hss', hf, hd⟩
  have hloc : LocallyIntegrableOn h (euclidBall x R : Set (Fin n → ℝ)) volume := by
    obtain ⟨_, hSob, _⟩ := hsub
    exact HD3_locallyIntegrableOn hSob
  refine exists_locHolder_of_osc_decay (C := C) hβ0 x R h hloc (fun y s hs hK => ?_)
    (fun y r s hr hrs hK => ?_)
  · obtain ⟨s', hss', hf, -⟩ := hrec y s hs hK
    exact hf s hs hss'
  · obtain ⟨s', hss', -, hd⟩ := hrec y s (hr.trans_le hrs) hK
    exact hd r s hr hrs hss'

end PLaplace.Positive

end
