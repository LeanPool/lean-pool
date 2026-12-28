/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WuH
public import LeanPool.MandelbrotLocalConnectivity.WvV
public import LeanPool.MandelbrotLocalConnectivity.FlI
public import LeanPool.MandelbrotLocalConnectivity.WuE
public import LeanPool.MandelbrotLocalConnectivity.WzH

/-!
# Waves, E6: the strips of `Case2` and the lifts to them

`FF` = the flower, `II = Il … i 1` = the island of time 1, `SS = f^i (P_0)` = the obstacle.

* `la_fl`, `la_isl`, `la_ss`: the strips of the three sets with the lifts of all rays (`La`);
* `Stg.pull_of`: the projection of the cover of the time `s p` lifts to the strip of `E`, if `E`
  contains the projection of the island and is mapped into the flower by `f^{s n_l}`;
* **`Stg.pl_zero`**: the lift at the time 0 to the strip of the flower has the period 1;
* **`Stg.pl_one`**: the lift at the time 1 to the strip of the island has a period `k₁ ≥ 2`, if
  `pr p ∘ Pt` has not the period 1.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wz
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.Wy MLC.Wv
open MLC.HC MLC.StarRot MLC.Lit MLC.Fl MLC.Wd MLC.Tw
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- the strip of a full continuum with the lifts of the rays -/
theorem la_of {c : ℂ} (hc : c ∈ M) {E : Set ℂ} (h1 : IsCompact E) (h2 : IsConnected E)
    (h3 : IsPreconnected Eᶜ) (h4 : E.Nontrivial) (h5 : E ⊆ fill c) :
    ∃ q h Λ, La c E q h Λ :=
  by
  obtain ⟨h, q, D⟩ := exists_dsk hc h1 h2 h3 h4 h5
  obtain ⟨Λ, L⟩ := exists_la hc D
  exact ⟨q, h, Λ, L⟩

/-- the strip of the obstacle -/
theorem la_ss {c : ℂ} {SS : Set ℂ} {z z' : ℂ} {θ₁ θ₂ : ℝ} (R : Rg2 c SS z z' θ₁ θ₂)
    (hz : z ≠ z') : ∃ q h Λ, La c SS q h Λ :=
  la_of R.hc R.cpt ⟨⟨z, R.hz⟩, R.conn⟩ R.full ⟨z, R.hz, z', R.hz', hz⟩ R.sub

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

/-- the strip of the flower -/
theorem la_fl (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) :
    ∃ q h Λ, La c (Bsh c (n l) (n (l + 1)) (i + 1)) q h Λ :=
  by
  have hC := H.lvs.ch (l + 1) (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := bsh_cont hC (i + 1)
  rw [Nat.add_sub_cancel] at h1 h2 h3 h4
  exact
    la_of H.lvs.mem h1 h2 h3 h4 fun z hz => by
      rw [Tn.fill_eq]
      exact Pt.lit_gr hC (Pt.bsh_lit hC _ hz)

/-- the strip of the island -/
theorem la_isl (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) :
    ∃ q h Λ, La c (Il c (n l) (n (l + 1)) (K l) i 1) q h Λ :=
  by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := isl_facts H.lvs H.nst H.stage.one_le H.chn H.i_lt
  exact la_of H.lvs.mem h1 h2 h3 h4 h5

/-- **the lift of the projection to a strip**, at any time -/
theorem _root_.MLC.Wv.Stg.pull_of
    (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) {s : ℕ}
    {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) {E : Set ℂ} {q : ℂ → ℂ} {h' : ℝ}
    {Λ : ℝ → ℝ → ℂ} (LE : La c E q h' Λ)
    (h1 : E ⊆ (f c)^[s * n l] ⁻¹' Bsh c (n l) (n (l + 1)) (i + 1))
    (h2 : pr (s * p) '' Isl U C fs (s * p) a.e ⊆ E) :
    ∃ μ β k, Pl q h' (fun z => pr (s * p) (Pt z)) (h a.e) μ β k :=
  by
  have T := H.stage.tower
  have A := Sd.ac_of (T.holes 0) H.cov a.e
  obtain ⟨_, _, _, V⟩ := H.stage.proj.cover (s * p)
  have hc : ContinuousOn (pr (s * p)) (U (s * p)) := V.holo.continuousOn
  have hU := T.opn (s * p)
  refine
    pull LE A.h_pos (V.holo.comp HP.hol fun z hz => (HP.maps hz).1)
      (fun z hz => ⟨?_, fun h3 => ?_⟩) (fun O hO hE => ?_) (H.pt_per HP) (H.pt_inj HP)
      (F := (f c)^[s * n l]) ?_ (fun z hz => ?_) fun z hz => (H.pt_turn HP hz).2
  · -- the plane domain
    have h3 : (f c)^[n (J - 1) * (s * p)] (pr (s * p) (Pt z)) ∈ Om c 0 := by
      rw [Function.iterate_mul]; exact V.maps (HP.maps hz).1
    rw [om1, Fl.Gr_iter] at h3
    rw [om1]
    exact (le_mul_of_one_le_left (Gr_nonneg _ _) (one_le_pow₀ one_le_two)).trans_lt h3
  · have h4 : pr 0 (P a.e z) ∈ Bsh c (n l) (n (l + 1)) (i + 1) := by
      rw [← H.pt_eq HP hz]; exact h1 h3
    exact (A.maps hz).2 (mem_iUnion.2 ⟨_, (H.fl (A.maps hz).1).2 h4⟩)
  · obtain ⟨ε, e1, e2⟩ :=
      HP.low _ (hc.isOpen_inter_preimage hU hO) fun w hw =>
        ⟨Fl.isl_sub T H.stage.little (s * p) a.e hw, hE (h2 (mem_image_of_mem _ hw))⟩
    exact ⟨ε, e1, fun z hz hz' => (e2 z hz hz').2⟩
  · exact Differentiable.iterate (by unfold f; fun_prop) _
  · rw [H.pt_eq HP hz, H.pt_eq HP (Fl.add_one_mem hz), A.period z hz]

/-- **the lift at the time 0 to the strip of the flower**: the period is 1 -/
theorem _root_.MLC.Wv.Stg.pl_zero (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ
    Φ X i) {qF : ℂ → ℂ} {hF : ℝ} {ΛF : ℝ → ℝ → ℂ} (LF : La c (Bsh c (n l) (n (l + 1)) (i + 1))
    qF hF ΛF) :
    ∃ μ₀ β₀, Pl qF hF (fun z => pr 0 (P a.e z)) (h a.e) μ₀ β₀ 1 := by
  have Z := H.stage
  have A := fun i => Sd.ac_of (Z.tower.holes 0) H.cov i
  have L0 : Lifted U C L fs (0 * p) a (P a.e) := by
    rw [zero_mul]
    exact lifted_mk Z.tower Z.little (by simp) A H.wave.ne (A a.e).diff (fun z hz => ((A a.e).maps
        hz).1) (fun z _ => rfl) H.wave.near.near
  obtain ⟨μ, β, k, Q⟩ := Stg.pull_of H L0 LF (by rw [zero_mul]; exact Subset.rfl)
      ((H.isl_il 0).trans fun w hw => by have := hw.2; rwa [mem_preimage, zero_mul] at this)
  rw [zero_mul] at Q
  -- the period
  have hmid := Funnel.mid_mem (A a.e).h_pos
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ z ∈ S (h a.e), μ (z + 1) = μ z + d := int_diffX (convex_S
      _).isPreconnected (Q.hol.continuousOn.comp (by fun_prop) fun z hz => Fl.add_one_mem hz)
      Q.hol.continuousOn
    (fun z hz => LF.dsk.fib _ (Q.maps hz) _ (Q.maps (Fl.add_one_mem hz)) (by rw [Q.eq _ hz,
        Q.eq _ (Fl.add_one_mem hz), (A a.e).period z hz])) ⟨_, hmid⟩
  have h1 := Funnel.per_int (f := μ) (c := d) hd hmid k
  have h2 := Q.per _ hmid
  rw [Int.cast_natCast] at h1
  rw [h1] at h2
  have h3 : ((k * d : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; exact add_left_cancel h2
  have h4 : (k : ℤ) * d = 1 := by exact_mod_cast h3
  have h5 : (k : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h4
  obtain rfl : k = 1 := by exact_mod_cast h5
  exact ⟨μ, β, Q⟩

/-- **the lift at the time 1 to the strip of the island**: the period is at least 2 -/
theorem _root_.MLC.Wv.Stg.pl_one
    (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) {qI : ℂ → ℂ}
    {hI : ℝ} {ΛI : ℝ → ℝ → ℂ} (LI : La c (Il c (n l) (n (l + 1)) (K l) i 1) qI hI ΛI)
    {Pt : ℂ → ℂ} (HP : Lifted U C L fs (1 * p) a Pt)
    (T3 : ¬∀ z ∈ S (h a.e), pr (1 * p) (Pt (z + 1)) = pr (1 * p) (Pt z)) :
    ∃ μ₁ β₁ k₁, 2 ≤ k₁ ∧ Pl qI hI (fun z => pr (1 * p) (Pt z)) (h a.e) μ₁ β₁ k₁ :=
  by
  obtain ⟨-, -, -, -, -, h6⟩ := isl_facts H.lvs H.nst H.stage.one_le H.chn H.i_lt
  obtain ⟨μ, β, k, Q⟩ := Stg.pull_of H HP LI h6 (H.isl_il 1)
  refine ⟨μ, β, k, ?_, Q⟩
  by_contra! hk
  obtain rfl : k = 1 := by have := Q.pos; omega
  refine T3 fun z hz => ?_
  have h1 := Q.eq _ (Fl.add_one_mem hz)
  have h2 := Q.per z hz
  rw [Nat.cast_one] at h2
  rw [h2, LI.dsk.ac.period _ (Q.maps hz), Q.eq z hz] at h1
  exact h1.symm
end

end MLC.Wz
