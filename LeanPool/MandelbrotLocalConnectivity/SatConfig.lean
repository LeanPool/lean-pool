/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AreaMap
public import LeanPool.MandelbrotLocalConnectivity.ArcOrder
public import LeanPool.MandelbrotLocalConnectivity.SatRoot
public import LeanPool.MandelbrotLocalConnectivity.CenterDyn

/-! # The configuration at the center of an actual satellite component

`exists_config`: the structure `FinOrb.Config`, the only input of the files on [Jas26b, Section
6], from the description `AMap.SatCore` of a satellite
component. The fields are Lemmas 5.1, 5.2(a), 5.3(c) and 6.2, all proved; ACCEPTED: `Schottky`,
`BasinFact`, `ParabolicFact`, `JordanFact`,
`CuspUniformization`, `Boettcher`, `VertexRays`. -/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.SatConf
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.ArcOrder

lemma toNat_mod_lt {n : ℕ} (hn : 0 < n) (i : ℤ) : (i % n).toNat < n := by
  have hz : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 := Int.emod_nonneg i hz.ne'
  have h2 := Int.emod_lt_of_pos i hz
  omega

lemma toNat_mod_cast {n : ℕ} (hn : 0 < n) (i : ℤ) : (((i % n).toNat : ℕ) : ℤ) = i % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg i (by exact_mod_cast hn.ne'))

lemma toNat_succ {n : ℕ} (hn : 0 < n) (i : ℤ) :
    ((i + 1) % n).toNat = ((i % n).toNat + 1) % n :=
  by
  have h : (((i + 1) % n).toNat : ℤ) = ((((i % n).toNat + 1) % n : ℕ) : ℤ) := by
    rw [toNat_mod_cast hn]; push_cast; rw [toNat_mod_cast hn];
    exact (Int.ModEq.add_right 1 (Int.mod_modEq i n)).symm
  exact_mod_cast h

/-- at the center the Blaschke product is `b ↦ b²` -/
lemma Bl_center (b : ℂ) : Bl 0 b = b ^ 2 := by simp [Bl]; ring

variable {c : ℂ} {n : ℕ} {Φ : ℕ → ℂ → ℂ}

lemma center_zero (h : Coords c n 0 Φ) (hn : 0 < n) (hc : IsCycle c n (Φ 0 0) 0) : Φ 0 0 = 0 := by
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨p, hp, hp0⟩ := h.zero
  obtain ⟨i, hi, he⟩ := Finset.mem_image.1 (hc.mult_eq_zero.1 rfl)
  have hi' := Finset.mem_range.1 hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simpa using he
  · exfalso
    rw [← h.center h00 hi'] at he
    exact Set.disjoint_left.1 (h.disj i hi' 0 hn hi0.ne') ⟨0, by simp, he⟩ ⟨p, hp, hp0⟩

/--
the rays at the vertices of the component: ACCEPTED ([Mil00b], quoted in [Jas26b, Proposition
3.1(b)]) and Böttcher's theorem. `V` is a point of the
cycle of vertices at the center, `e(ν / k)` the multiplier of the parent cycle at the root.
-/
def RayFacts (c : ℂ) (k nm : ℕ) (ν : ℤ) (V : ℂ) (P : ℂ → ℂ) : Prop :=
  Boettcher c P ∧ ∀ i : ℤ, ∃ th : ℤ → ℝ, VertexRays k nm ν (lab c nm V i) P th

/-- **`Config` exists** for every satellite component; the constant depends only on `κ` and `εF`. -/
theorem exists_config (hS : Near.Schottky) (hB : BasinFact) (hP : ParabolicFact) (hJ : JordanFact)
    (hU : CuspUniformization) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ψp ψ : ℂ →
        ℂ) (nm k : ℕ) (ξ : ℂ) (V : ℂ → ℂ),
      SatCore κ εF ψp ψ nm k ξ V → ∀ (ν ν' : ℤ) (P : ℂ → ℂ), (k : ℤ) ∣ ν * ν' - 1 → RayFacts (ψ 0)
          k nm ν (V 0) P →
      ∃ (K : Config C) (s : ℕ), K.c = ψ 0 ∧ K.k = k ∧ K.nm = nm ∧ K.ν = ν ∧ K.ν' = ν' ∧ K.ζ =
          conj ξ ∧ K.μ = m nm (ψ 0) (V 0) ∧
        (∀ i, K.v i = lab (ψ 0) nm (V 0) (i + s)) ∧ K.ClosedBasins := by
  obtain ⟨cV, C, -, -, hC, H⟩ := lemma_5_3 hS hB hP hκ hεF hFκ
  refine ⟨C, hC, fun ψp ψ nm k ξ V D ν ν' P hν hR => ?_⟩
  obtain ⟨G, Z, ⟨-, hGV, -⟩, -, hder, hderk, -⟩ := H ψp ψ nm k ξ V D
  have hnm := D.nm_pos
  have hk := D.two_le
  have hn : 0 < k * nm := by positivity
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) := D.chart.diff.mono (ball_subset_ball (by linarith
      [hκ.1]))
  have hψ1 : AnalyticAt ℂ ψ 1 := D.chart.diff.analyticAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, norm_one]; linarith [hκ.1]))
  obtain ⟨Φ, hΦ⟩ := lemma_5_1a hB hn hψ.continuousOn D.cyc
  obtain ⟨y, s, hy, hyv⟩ := lemma_5_2a hP hnm hk D.prim hψ hψ1 (fun μ hμ => (hΦ μ hμ).1)
      D.V_branch D.V_lim
  obtain ⟨hy1, hy2, hy3, -⟩ := hyv 0 h0
  obtain ⟨hco, hper, hmult, hcen, -⟩ := hΦ 0 h0
  set c := ψ 0 with hc
  set n := k * nm with hnd
  have hcyw : IsCycle c n (Φ 0 0 0) 0 := ⟨hn, hper, hmult⟩
  have hz := center_zero hco hn hcyw
  rw [hz] at hcyw
  have hVp : IsCycle c nm (V 0) (m nm c (V 0)) := ⟨hnm, D.V_branch.per 0 h0, rfl⟩
  have hyc : IsCycle c nm (y 0) (m nm c (V 0)) := by rw [hy1]; exact isCycle_shift hVp s
  have hlabv : ∀ i, lab c nm (y 0) i = lab c nm (V 0) (i + s) := fun i => by rw [hy1,
      lab_shift hnm hVp.fix]
  have hmn : nm ≠ n := by rw [hnd]; intro h; nlinarith
  have hrep := vertices_repel hn hnm hmn hcyw.per (by rw [show m n c 0 = 0 from hcyw.mult]; simp)
      hVp.per
  have hμ0 : m nm c (V 0) ≠ 0 := norm_pos_iff.1 (one_pos.trans hrep)
  rw [hGV h0] at hder hderk
  have hidx := fun i : ℤ => toNat_mod_lt hn i
  -- the fields
  set w : ℤ → ℂ := lab c n 0 with hw
  set v : ℤ → ℂ := lab c nm (y 0) with hv
  set B : ℤ → ℂ → ℂ := fun i => Φ 0 (i % n).toNat with hBd
  have w_per : ∀ i, w (i + (k * nm : ℕ)) = w i := fun i => lab_per _ _ _ i
  have v_per : ∀ i, v (i + nm) = v i := fun i => lab_per _ _ _ i
  have B_per : ∀ i, B (i + (k * nm : ℕ)) = B i := fun i => by simp only [hBd]; rw [← hnd,
      Int.add_emod_right]
  have w_ne : ∀ i j, ¬ ((k * nm : ℕ) : ℤ) ∣ j - i → w j ≠ w i := fun i j hij he => hij (lab_inj
      hcyw he)
  have v_step : ∀ i, f c (v i) = v (i + 1) := fun i => lab_step hnm hyc.fix i
  have B_diff : ∀ i, DifferentiableOn ℂ (B i) (ball 0 1) := fun i => hco.diff _ (hidx i)
  have B_inj : ∀ i, InjOn (B i) (ball 0 1) := fun i => hco.inj _ (hidx i)
  have B_zero : ∀ i, B i 0 = w i := fun i => by simp only [hBd, hw, lab]; rw [hco.center h00 (hidx
      i), hz]
  have B_disj : ∀ i j, ¬ ((k * nm : ℕ) : ℤ) ∣ j - i → Disjoint (B i '' ball 0 1) (B j '' ball 0 1)
      := fun i j hij => by
    refine hco.disj _ (hidx i) _ (hidx j) fun he => hij ?_
    have h1 := congrArg (fun a : ℕ => (a : ℤ)) he
    simp only [toNat_mod_cast hn] at h1
    exact Int.ModEq.dvd h1
  have B_ne : ∀ i j, ∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 → B i z ≠ w j := fun i j z hz1 hz0 he => by
    by_cases hij : ((k * nm : ℕ) : ℤ) ∣ j - i
    · have h1 : w j = w i := Center.Data.per_congr w_per hij
      rw [h1, ← B_zero] at he
      exact hz0 (B_inj i (mem_ball_zero_iff.2 hz1) h0 he)
    · exact Set.disjoint_left.1 (B_disj i j hij) ⟨z, mem_ball_zero_iff.2 hz1, rfl⟩ ⟨0, h0,
        by rw [B_zero, he]⟩
  have B_step : ∀ i, ∀ t : ℂ, ‖t‖ < 1 → f c (B i t) = B (i + 1) (if ((k * nm : ℕ) : ℤ)
      ∣ i then t ^ 2 else t) := fun i t ht => by
    have ht' := mem_ball_zero_iff.2 ht
    simp only [hBd]
    rw [toNat_succ hn]
    split_ifs with hd
    · have h1 : (i % (n : ℤ)).toNat = 0 := by rw [Int.emod_eq_zero_of_dvd hd]; rfl
      rw [h1, zero_add, hco.step0 t ht', Bl_center]
    · refine hco.step _ (Nat.pos_of_ne_zero fun h1 => hd ?_) (hidx i) t ht'
      have h2 := toNat_mod_cast hn i
      rw [h1] at h2; exact Int.dvd_of_emod_eq_zero h2.symm
  have B_lim : ∀ i, Tendsto (fun t : ℝ => B i t) (𝓝[<] 1) (𝓝 (v i)) := fun i => by
    have h1 := (hy2 _ (hidx i)).1.radial
    have h2 : (f c)^[(i % n).toNat] (y 0) = v i := by
      simp only [hv, lab]
      refine (hy3 _ _).2 ?_
      rw [← Int.natCast_modEq_iff, toNat_mod_cast hn, toNat_mod_cast hnm]
      have h3 : (nm : ℤ) ∣ (n : ℤ) := by rw [hnd]; push_cast; exact Dvd.intro_left _ rfl
      exact ((Int.mod_modEq i n).of_dvd h3).trans (Int.mod_modEq i nm).symm
    rwa [h2] at h1
  have mult : ∀ i, HasDerivAt (f c)^[nm] (m nm c (V 0)) (v i) := fun i => by
    have h1 := lab_isCycle hyc i
    exact h1.hasDerivAt hμ0 (h1.mem 0)
  choose th hth using hR.2
  have hrays : ∀ i, VertexRays k nm ν (v i) P (th (i + s)) := fun i => by
    rw [show v i = lab c nm (V 0) (i + s) from hlabv i]; exact hth _
  have hkr : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨{
    c := c, k := k, nm := nm, ν := ν, ν' := ν', ζ := conj ξ, μ := m nm c (V 0), w := w, v := v,
        B := B
    two_le := hk, nm_pos := hnm
    prim := D.prim.map_of_injective (f := starRingEnd ℂ) (starRingEnd ℂ).injective
    inv := hν, w_per := w_per, v_per := v_per, B_per := B_per, w_ne := w_ne
    w_zero := lab_zero _ _ _
    w_step := fun i => lab_step hn hcyw.fix i
    v_step := v_step
    v_inj := fun i j h => lab_inj hyc h
    v_ne := fun i j h => hmn ?_
    B_diff := B_diff, B_inj := B_inj, B_zero := B_zero, B_ne := B_ne, B_disj := B_disj, B_step :=
        B_step, B_lim := B_lim
    mult := mult, μ_ne := hμ0, der := hder
    der_k := by rw [norm_inv, inv_pow]; exact hderk
    order := order hU hk hnm hν w_per v_per B_per w_ne v_step B_diff B_inj B_zero B_ne B_disj
        B_step B_lim mult hμ0 hR.1 hrays },
    s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlabv, fun i => ?_⟩
  · have h1 := (lab_isCycle hyc i).per
    have h2 := (lab_isCycle hcyw j).per
    rw [← h1, ← h2]; exact congrArg _ h
  · exact hJ c 0 n (B i) hn h00 (hco.cb hn h00 (hidx i))

end MLC.SatConf
