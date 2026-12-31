/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RdL
public import LeanPool.MandelbrotLocalConnectivity.RdJ
public import LeanPool.MandelbrotLocalConnectivity.RdK

/-! # The end of Part B, VI: pieces with several marks in one hole

`pieceQc2`: B11 (`Rd.pieceQc`) for `N` marks in the holes; `h m` = the hole of the mark `m`. The
holes are the bushes of the next depth, the marks are their accesses. The proof is that of
`Rd.pieceQc`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Re
open MLC.PBw MLC.Cusp MLC.ArmLoop MLC.Gehr MLC.Rd

variable {k : ℕ} {r R : ℝ}

/--
`Mp` with any marks: `H` is `w ↦ w` in the inner halves of the collars, and its lift takes `0` to
`0` and `u m` to `v m`
-/
def Mp2 {N : ℕ} (r : ℝ) (O O' : Set ℂ) (φ φ' : Fin (k + 1) → ℂ → ℂ) (p p' : ℂ → ℂ)
    (u v : Fin N → ℂ) (H : ℂ → ℂ) : Prop :=
  InjOn H O ∧
    H '' O = O' ∧
      (∀ i, ∀ w, 1 / r < ‖w‖ → ‖w‖ ≤ 1 → H (φ i w) = φ' i w) ∧
        ∃ T : ℂ → ℂ,
          ContinuousOn T (ball 0 1) ∧
            MapsTo T (ball 0 1) (ball 0 1) ∧
              (∀ z, ‖z‖ < 1 → p' (T z) = H (p z)) ∧ T 0 = 0 ∧ ∀ m, T (u m) = v m

/-- `Pair` with any marks -/
def Pair2 {N : ℕ} (h : Fin N → Fin (k + 1)) (r R C : ℝ) (O O' : Set ℂ)
    (φ φ' : Fin (k + 1) → ℂ → ℂ) (p p' : ℂ → ℂ) (u v : Fin N → ℂ) : Prop :=
  Pie r R O φ ∧
    Pie r R O' φ' ∧
      Univ O p ∧
        Univ O' p' ∧
          p 0 = φ 0 1 ∧
            p' 0 = φ' 0 1 ∧
              ∀ m,
                p (u m) = φ (h m) 1 ∧
                  p' (v m) = φ' (h m) 1 ∧
                    ‖u m‖ < 1 ∧ ‖v m‖ < 1 ∧ dd 0 (u m) ≤ C ∧ dd 0 (v m) ≤ C

/-- **B11 with marks**: the constant depends on `k, N, h, r, R, C` only -/
theorem pieceQc2 {N : ℕ} (h : Fin N → Fin (k + 1)) (r R C : ℝ) (hr : 1 < r) : ∃ K₁ : ℝ,
    ∀ (O O' : Set ℂ) (φ φ' : Fin (k + 1) → ℂ → ℂ) (p p' : ℂ → ℂ) (u v : Fin N → ℂ),
    Pair2 h r R C O O' φ φ' p p' u v →
    (∃ H K, MQc O H K ∧ Mp2 r O O' φ φ' p p' u v H) → ∃ H, MQc O H K₁ ∧ Mp2 r O O' φ φ' p p' u v H
        := by
  by_contra hcon
  push Not at hcon
  choose O O' φ φ' p p' u v hP hex hno using fun j : ℕ => hcon (j : ℝ)
  have P1 := fun j => (hP j).1
  have P1' := fun j => (hP j).2.1
  have U := fun j => (hP j).2.2.1
  have U' := fun j => (hP j).2.2.2.1
  have b0 := fun j => (hP j).2.2.2.2.1
  have b0' := fun j => (hP j).2.2.2.2.2.1
  have cd := fun j => (hP j).2.2.2.2.2.2
  have hR : 0 < R := by
    obtain ⟨x, hx⟩ := (P1 0).opn.2.1.nonempty
    exact (norm_nonneg x).trans_lt (mem_ball_zero_iff.1 ((P1 0).opn.2.2 hx))
  obtain ⟨ρ, hρ, hρr'⟩ := exists_between hr
  obtain ⟨ρ₂, hρ2, h2r⟩ := exists_between hρr'
  have hρr := hρ2.trans h2r
  have h2 := hρ.trans hρ2
  have f := rad_facts hρ hρr
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  -- close collars
  obtain ⟨c, c0, hc⟩ := close hr P1 𝒰 h2 h2r
  obtain ⟨c', c0', hc'⟩ := close hr P1' 𝒰 h2 h2r
  obtain ⟨ε, ε0, hε⟩ := hm_of (k := k) hρ hρ2 h2r c0
  obtain ⟨ε', ε0', hε'⟩ := hm_of (k := k) hρ hρ2 h2r c0'
  obtain ⟨E, E1, E2⟩ := hc ε ε0
  obtain ⟨E', E1', E2'⟩ := hc' ε' ε0'
  obtain ⟨m, m1, m2⟩ : (E ∩ E').Nonempty := 𝒰.nonempty_of_mem (inter_mem E1 E1')
  have D1 : ∀ j ∈ E, ∃ D, Hm ρ (φ j) (φ m) D := fun j hj => hε R _ _ _ _ (P1 j) (P1 m)
      (E2 j hj m m1)
  have D1' : ∀ j ∈ E', ∃ D, Hm ρ (φ' j) (φ' m) D := fun j hj => hε' R _ _ _ _ (P1' j) (P1' m)
      (E2' j hj m m2)
  choose! D hD using D1
  choose! D' hD' using D1'
  have L1 := fun j (hj : j ∈ E) => lifts (P1 j) (P1 m) hρ hρr (hD j hj) (U j) (U m) (b0 j) (b0 m)
  have L1' := fun j (hj : j ∈ E') => lifts (P1' j) (P1' m) hρ hρr (hD' j hj) (U' j) (U' m) (b0' j)
      (b0' m)
  choose! T S t1 t2 s1 s2 ts using L1
  choose! T' S' t1' t2' s1' s2' ts' using L1'
  -- the points in a bounded part of the fibre
  have tk := fun j (hj : j ∈ E) => thick (P1 j) hρ hρr h2 (E2 j hj m m1).low
  have tk' := fun j (hj : j ∈ E') => thick (P1' j) hρ hρr h2 (E2' j hj m m2).low
  have q0 := sub_pos.2 f.2.2.2.1
  obtain ⟨C₁, hC₁⟩ := lift_bound (k := k) r (R := R) (δ := (1 - 1 / ρ) * c / 4) (δ' := (1 - 1 / ρ)
      * c / 4) hρ hρr hR (by positivity) (by positivity) C
  obtain ⟨C₁', hC₁'⟩ := lift_bound (k := k) r (R := R) (δ := (1 - 1 / ρ) * c' / 4) (δ' :=
      (1 - 1 / ρ) * c' / 4) hρ hρr hR (by positivity) (by positivity) C
  have n1 : 1 / r < ‖(1 : ℂ)‖ := by rw [norm_one]; linarith
  have n2 : ‖(1 : ℂ)‖ ≤ ρ := by rw [norm_one]; exact hρ.le
  have F : ∀ i, ∃ b, ∀ᶠ j in 𝒰, T j (u j i) = b := fun i => by
    refine const_val (U m) (x := φ m (h i) 1) (C := C₁) ?_
    filter_upwards [E1] with j hj
    obtain ⟨a1, -, a2, -, a3, -⟩ := cd j i
    have hu := mem_ball_zero_iff.2 a2
    exact ⟨mem_ball_zero_iff.1 ((t1 j hj).maps hu), hC₁ _ _ _ _ _ _ _ _ (P1 j) (P1 m) (hD j hj)
        (tk j hj) (tk m m1) (U j) (U m) (t1 j hj) (t2 j hj) _ a2 a3, by rw [(t1 j hj).eq _ hu, a1,
        gl_col (P1 j) hρ hρr (hD j hj) n1 n2]⟩
  have F' : ∀ i, ∃ b, ∀ᶠ j in 𝒰, T' j (v j i) = b := fun i => by
    refine const_val (U' m) (x := φ' m (h i) 1) (C := C₁') ?_
    filter_upwards [E1'] with j hj
    obtain ⟨-, a1, -, a2, -, a3⟩ := cd j i
    have hu := mem_ball_zero_iff.2 a2
    exact ⟨mem_ball_zero_iff.1 ((t1' j hj).maps hu), hC₁' _ _ _ _ _ _ _ _ (P1' j) (P1' m)
        (hD' j hj) (tk' j hj) (tk' m m2) (U' j) (U' m) (t1' j hj) (t2' j hj) _ a2 a3,
        by rw [(t1' j hj).eq _ hu, a1, gl_col (P1' j) hρ hρr (hD' j hj) n1 n2]⟩
  choose x hx using F
  choose y hy using F'
  have good : ∀ᶠ j in 𝒰, (j ∈ E ∧ j ∈ E') ∧ (∀ i, T j (u j i) = x i) ∧ ∀ i, T' j (v j i) = y i :=
    (show ∀ᶠ j in 𝒰, j ∈ E ∧ j ∈ E' from inter_mem E1 E1').and ((eventually_all.2 hx).and
        (eventually_all.2 hy))
  obtain ⟨n, ⟨e1, e2⟩, e3, e4⟩ := good.exists
  obtain ⟨H, K, hH, h1, h3, h4, W, w1, w2, w3, w4, w5⟩ := hex n
  have lW : Lft (ball 0 1) (ball 0 1) (p n) (p' n) H W := ⟨w1, w2, fun z hz => w3 z
      (mem_ball_zero_iff.1 hz)⟩
  obtain ⟨S₁, k1⟩ := MLC.Pb.comp_unif 4 4
  obtain ⟨S₂, k2⟩ := MLC.Pb.comp_unif K S₁
  obtain ⟨S₃, k3⟩ := MLC.Pb.comp_unif 4 S₂
  obtain ⟨S₄, k4⟩ := MLC.Pb.comp_unif 4 S₃
  obtain ⟨j, ⟨⟨g1, g2⟩, g3, g4⟩, g5⟩ := (good.and ((eventually_ge_atTop ⌈S₄⌉₊).filter_mono
      Nat.hyperfilter_le_atTop)).exists
  have M1 := fun z (hz : z ∈ O j) => gl_maps (P1 j) (P1 m) hρ hρr (hD j g1) hz
  have M2 := fun z (hz : z ∈ O m) => gl_maps (P1 m) (P1 n) hρ hρr (hD n e1).symm hz
  have M3 := fun z (hz : z ∈ O n) => (h3 ▸ mem_image_of_mem H hz : H z ∈ O' n)
  have M4 := fun z (hz : z ∈ O' n) => gl_maps (P1' n) (P1' m) hρ hρr (hD' n e2) hz
  have Q1 := k1 _ _ _ _ (gl_mqc (P1 m) (P1 n) hρ hρr (hD n e1).symm) (gl_mqc (P1 j) (P1 m)
      hρ hρr (hD j g1)) M1
  have Q2 := k2 _ _ _ _ hH Q1 fun z hz => M2 _ (M1 z hz)
  have Q3 := k3 _ _ _ _ (gl_mqc (P1' n) (P1' m) hρ hρr (hD' n e2)) Q2 fun z hz => M3 _ (M2 _ (M1 z
      hz))
  have Q4 := k4 _ _ _ _ (gl_mqc (P1' m) (P1' j) hρ hρr (hD' j g2).symm) Q3 fun z hz => M4 _ (M3 _
      (M2 _ (M1 z hz)))
  have LL := (((t1 j g1).comp (s1 n e1)).comp lW).comp (t1' n e2) |>.comp (s1' j g2)
  refine hno j _ (mqc_le Q4 ((Nat.le_ceil S₄).trans (by exact_mod_cast g5))) ⟨Q4.inj, ?_,
      fun i w a1 a2 => ?_, _, LL.cont, LL.maps, fun z hz => LL.eq z (mem_ball_zero_iff.2 hz), ?_,
      fun i => ?_⟩
  · have e : (fun z => gl r (φ' m) (φ' j) (D' j).symm (gl r (φ' n) (φ' m) (D' n) (H (gl r (φ m)
      (φ n) (D n).symm (gl r (φ j) (φ m) (D j) z))))) '' O j
        = gl r (φ' m) (φ' j) (D' j).symm '' (gl r (φ' n) (φ' m) (D' n) '' (H '' (gl r (φ m) (φ n)
            (D n).symm '' (gl r (φ j) (φ m) (D j) '' O j)))) := by simp only [image_image]
    rw [e, gl_image (P1 j) (P1 m) hρ hρr (hD j g1), gl_image (P1 m) (P1 n) hρ hρr (hD n e1).symm,
        h3, gl_image (P1' n) (P1' m) hρ hρr (hD' n e2), gl_image (P1' m) (P1' j) hρ hρr (hD' j
        g2).symm]
  · have a3 : ‖w‖ ≤ ρ := by linarith
    beta_reduce
    rw [gl_col (P1 j) hρ hρr (hD j g1) a1 a3, gl_col (P1 m) hρ hρr (hD n e1).symm a1 a3,
        h4 i w a1 a2, gl_col (P1' n) hρ hρr (hD' n e2) a1 a3, gl_col (P1' m) hρ hρr (hD' j
        g2).symm a1 a3]
  · simp only [t2 j g1, s2 n e1, w4, t2' n e2, s2' j g2]
  · have c1 := ts n e1 _ (mem_ball_zero_iff.2 (cd n i).2.2.1)
    have c2 := ts' j g2 _ (mem_ball_zero_iff.2 (cd j i).2.2.2.1)
    rw [g3 i, ← e3 i, c1, w5 i, e4 i, ← g4 i, c2]

/-- one constant for all numbers of holes and marks up to given bounds -/
theorem pieceQc3 (k₀ N₀ : ℕ) (r R C : ℝ) (hr : 1 < r) :
    ∃ K₁ : ℝ,
      ∀ k ≤ k₀,
        ∀ N ≤ N₀,
          ∀ (h : Fin N → Fin (k + 1)) (O O' : Set ℂ) (φ φ' : Fin (k + 1) → ℂ → ℂ)
            (p p' : ℂ → ℂ) (u v : Fin N → ℂ),
            Pair2 h r R C O O' φ φ' p p' u v →
              (∃ H K, MQc O H K ∧ Mp2 r O O' φ φ' p p' u v H) →
                ∃ H, MQc O H K₁ ∧ Mp2 r O O' φ φ' p p' u v H :=
  by
  choose K hK using
    fun (q : Σ (a : Fin (k₀ + 1)) (b : Fin (N₀ + 1)), Fin b.val → Fin (a.val + 1)) =>
    pieceQc2 q.2.2 r R C hr
  refine ⟨∑ q, |K q|, fun k hk N hN h O O' φ φ' p p' u v h1 h2 => ?_⟩
  obtain ⟨H, h3, h4⟩ := hK ⟨⟨k, by omega⟩, ⟨N, by omega⟩, h⟩ O O' φ φ' p p' u v h1 h2
  exact
    ⟨H,
      mqc_le h3
        ((le_abs_self _).trans
          (Finset.single_le_sum (f := fun q => |K q|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ
              (⟨⟨k, by omega⟩, ⟨N, by omega⟩, h⟩ :
                Σ (a : Fin (k₀ + 1)) (b : Fin (N₀ + 1)), Fin b.val → Fin (a.val + 1))))),
      h4⟩

end MLC.Re
