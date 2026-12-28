/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtY
public import LeanPool.MandelbrotLocalConnectivity.BuC
public import LeanPool.MandelbrotLocalConnectivity.PtL

/-! # Bushes in the normal form: `Wd` and `Ptl` for every bush of every level

Package B6 of `notes-review/PartB-blueprint.md`, the final theorem.

* `Bush`: what is proved for one bush: the filled cover `σ : 𝔻 → V`, the traces `Ytr j` of the
  next bushes and `Qtr j` of the petals, `Wd`, `Ptl`, and the facts on `σ`;
* `exists_bush`: **every bush of every level, except the last, has this form, with one constant**,
  which depends on the bound `K` of the widths, on the bound `b` of the relative periods and on a
  bound `M₁` of the height at level one;
* `exists_bush_at`: for one `c`, without `M₁`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Fl MLC.CanonProof
open MLC.Delay (Om)
open MLC.Rg (Bsh)
open MLC.Tun (Kn)
open MLC.Nc (Chain)
open MLC.PBw (Lit WidLe)

noncomputable section
namespace MLC.Pt

/-- the traces of the next bushes in the filled cover -/
def Ytr (c : ℂ) (p m m' i : ℕ) (X' : Set ℂ) (σ : ℂ → ℂ) {q : ℕ} (j : ZMod q) : Set ℂ :=
  X' ∩ σ ⁻¹' Yp c p m m' i j
/-- the traces of the petals in the filled cover -/
def Qtr (c : ℂ) (p m i : ℕ) (X' : Set ℂ) (σ : ℂ → ℂ) {q : ℕ} (j : ZMod q) : Set ℂ :=
  X' ∩ σ ⁻¹' Qp c p m i j

/--
**a bush in the normal form**: the bush `Bsh c p m i`, with the bushes of period `m'` in it; `α`
is its cusp, `σ` the filled cover; the critical value is in the hole `0`, the critical point in
the hole `-1`
-/
structure Bush (K : ℝ) (c : ℂ) (p m m' i : ℕ) (α : ℂ) (q : ℕ) [NeZero q] (X' : Set ℂ)
    (σ E : ℂ → ℂ) (hX : ℝ) (PX : ℂ → ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ)
    (P₀ u : ℂ → ℂ) (v a : ℂ) (ι e : ℂ → ℂ) : Prop where
  fill : Filled (Om c 0) (Lit c m) (Bsh c p m i) hX PX (ball 0 1) X' σ E
  wd : Wd K X' (Ytr c p m m' i X' σ) h P h₀ P₀ u hX (fun z => E (hX * I - z)) v a (-1) ι e
  ptl : Bus.Ptl X' (Ytr c p m m' i X' σ (q := q)) v (-1) ι (Qtr c p m i X' σ)
  cusp : σ 0 = α
  value : σ v = (f c)^[i - 1] c
  comm : ∀ x, ‖x‖ < 1 → (f c)^[p] (σ (ι x)) = σ (gg v x)
  off : MapsTo σ (ball 0 1 \ ⋃ j, Ytr c p m m' i X' σ (q := q) j) (Om c 0 \ Lit c m')
  union : ⋃ j, Ytr c p m m' i X' σ (q := q) j = X' ∩ σ ⁻¹' Lit c m'
  img : ∀ j : ZMod q, σ '' Ytr c p m m' i X' σ j = Yp c p m m' i j
  img' : ∀ j : ZMod q, σ '' Qtr c p m i X' σ j = Qp c p m i j
  inj : InjOn σ (X' ∪ E '' S (hX / 2))

lemma wb_mono {c : ℂ} {n : ℕ → ℕ} {K : ℝ} {M M' : ℕ} (h : Wb c n K M) (hM : M' ≤ M) :
    Wb c n K M' := fun k hk => h k (by omega)

/-- **every bush of every level has the normal form, with one constant** -/
theorem exists_bush (b : ℕ) {K : ℝ} (K0 : 0 < K) (M₁ : ℝ) :
    ∃ K' : ℝ,
      0 < K' ∧
        ∀ (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
          Chain c (N + 2) n t t' ρ y →
            Wb c n K (N + 2) →
              (∀ k ≤ N, n (k + 1) ≤ b * n k) →
                (∀ P h, AC (Bsh c (n 0) (n 1) 0) (Om c 0 \ Lit c (n 1)) P h → h ≤ M₁) →
                  ∀ i,
                    1 ≤ i →
                      i ≤ n N →
                        ∀ (q : ℕ) [NeZero q],
                          n (N + 1) = n N * q →
                            ∃ X' σ E hX PX h P h₀ P₀ u v a ι e,
                              Bush K' c (n N) (n (N + 1)) (n (N + 2)) i
                                (cu c (n (N + 1)) (y (N + 1)) i) q X' σ E hX PX h P h₀ P₀ u
                                v a ι e :=
  by
  obtain ⟨M, M0, hM⟩ := exists_top b K0
  set M' := max M M₁ with hM'
  have e0 : 0 < Real.exp (2 * π * M') := Real.exp_pos _
  refine
    ⟨4 * K + Real.exp (2 * π * M'), by positivity,
      fun c N n t t' ρ y C hW hb h1 i hi1 hi q _ hq => ?_⟩
  set K' := 4 * K + Real.exp (2 * π * M') with hK'
  have K'0 : 0 < K' := by positivity
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  obtain ⟨hX, PX, X', σ, E, v, a, ι, e, G⟩ := exists_fr C hi1 hi
  have F := G.F
  have hh := F.ac.h_pos
  have cX := fcont F
  have sX : ∀ x ∈ X', σ x ∈ Bsh c (n N) (n (N + 1)) i := fun x hx =>
    F.img ▸ mem_image_of_mem σ hx
  have T := G.T
  set Y : ZMod q → Set ℂ := Ytr c (n N) (n (N + 1)) (n (N + 2)) i X' σ with hY
  set Q : ZMod q → Set ℂ := Qtr c (n N) (n (N + 1)) i X' σ with hQ
  have Ysub :
    ∀ j : ZMod q, Yp c (n N) (n (N + 1)) (n (N + 2)) i j ⊆ Bsh c (n N) (n (N + 1)) i :=
    yp_x C
  have Qsub : ∀ j : ZMod q, Qp c (n N) (n (N + 1)) i j ⊆ Bsh c (n N) (n (N + 1)) i :=
    qp_sub C (by omega)
  have cY : ∀ j, Cont (Y j) := fun j => cont_pre F (yp_c C j) (Ysub j)
  have cQ : ∀ j, Cont (Q j) := fun j => cont_pre F (qp_c C (by omega) j) (Qsub j)
  have dY : ∀ j l, j ≠ l → Disjoint (Y j) (Y l) := fun j l hjl =>
    disjoint_left.2 fun x h1 h2 => disjoint_left.1 (yp_disj C (by omega) hq hjl) h1.2 h2.2
  have bY : ∀ j, Y j ⊆ ball 0 1 := fun j => inter_subset_left.trans F.sub
  have eU : ⋃ j, Y j = X' ∩ σ ⁻¹' Lit c (n (N + 2)) := yp_union C hq sX
  have hb' : IsConnected (ball (0 : ℂ) 1) :=
    ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball _ _).isPreconnected⟩
  have HY : Holes (ball 0 1) Y :=
    ⟨two_le_q C (by omega) hq, F.disk, fun j => (cY j).cpt, fun j => (cY j).conn, fun j =>
      (cY j).ntr, fun j => (cY j).full, bY, dY⟩
  choose h P A _ using fun j =>
    Pw.exists_annular_family isOpen_ball hb' isBounded_ball (fun j => (cY j).cpt)
      (fun j => (cY j).conn) (fun j => (cY j).full) (fun j => (cY j).ntr) dY bY j
  obtain ⟨h₀, P₀, O⟩ := outerCoverExists Uz.planeUnif ParaJ.riemann _ _ _ HY
  have z0 : (0 : ℂ) ∉ ⋃ j, Y j := fun h =>
    by
    rw [eU] at h
    have h2 : σ 0 ∈ Lit c (n (N + 2)) := h.2
    rw [G.r0] at h2; exact cu_off C (by omega) i h2
  obtain ⟨u, hu, hu0⟩ :=
    exists_base HY.isOpen (HY.preconn hER)
      ((cY 0).ntr.mono fun x hx h => h.2 (mem_iUnion.2 ⟨0, hx⟩)) (x := 0)
      ⟨mem_ball_self one_pos, z0⟩
        -- the bounds
  have hl : ∀ j, 1 / K ≤ hX ∧ 1 / (2 * K) ≤ h j := fun j =>
    fr_height C K0 hW (kap_mod j) F (by have := A j; rw [eU] at this; exact this)
  have hXl := (hl 0).1
  have hXu : hX ≤ M' := by
    rcases N with _ | N
    · obtain ⟨g, R, -, B⟩ := exists_cover C' 0
      exact
        (height_uniq C' (by change i % n 0 = 0 % n 0; rw [C.zero, Nat.mod_one, Nat.mod_one])
              F.ac B).trans
          ((h1 _ _ B).trans (le_max_right _ _))
    · exact
        (hM c N n t t' ρ y C' (wb_mono hW (by omega)) (hb N (by omega)) i PX hX F.ac).trans
          (le_max_left _ _)
  have b1 : 1 / K' ≤ 1 / (4 * K) :=
    one_div_le_one_div_of_le (by positivity) (by rw [hK']; linarith)
  have b2 : 1 / (4 * K) = 1 / K / 4 := by field_simp
  have b3 : 1 / (2 * K) = 1 / K / 2 := by field_simp
  have b4 : 0 < 1 / K := by positivity
  have b5 : 1 / K' ≤ hX / 4 := by linarith
  have big : 1 / K' ≤ diam X' :=
    by
    refine le_trans ?_ (big_of F G.z0 hXu)
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le e0 (by rw [hK']; linarith)
  have hstep : ∀ j, gg v '' Yt ι (Y j) = Y (j + 1) := fr_step C hq G
  have hcrit : ι 0 ∈ Y (-1) := fr_crit C hq G hi1
  have hv : v ∈ Y (-1 + 1) := by rw [neg_add_cancel]; exact ⟨T.v_mem,
    by rw [mem_preimage, G.rv]; exact crit_yp C hi1⟩
  have qstep :
    ∀ j : ZMod q,
      (f c)^[n N] '' Qp c (n N) (n (N + 1)) i j = Qp c (n N) (n (N + 1)) i (j + 1) :=
    qp_step C (by omega) hq
  refine
    ⟨X', σ, E, hX, PX, h, P, h₀, P₀, u, v, a, ι, e, F, ?_, ?_, G.r0, G.rv, T.comm, ?_, eU,
      fun j => pre_image F (Ysub j), fun j => pre_image F (Qsub j), rho_inj F⟩
  · exact
      ⟨K'0, ⟨HY, A, O, hu⟩, hu0, cX, F.sub, G.z0, fun j => inter_subset_left,
        outer_filled F, by linarith, big, fun j => by linarith [(hl j).2], hv, T.self.1,
        T.self.2, T.maps, fun y hy => by
          obtain ⟨x, h1, -, h2⟩ := T.onto y hy
          exact ⟨x, mem_ball1.2 h1, h2⟩, hcrit, T.a_lt, T.a_zero, T.a_sq, hstep,
        collar_mono G.ce b5, G.ed.mono (S_mono b5), fun z hz => G.em (S_mono b5 hz),
        G.ij.mono (union_subset_union_right _ (image_mono (S_mono b5)))⟩
  · refine
      ⟨cQ, fun j => ⟨G.z0, ?_⟩, fun j => inter_subset_left, fun j =>
        inter_subset_inter_right _ (preimage_mono (yp_sub C (by omega) j)),
        fun j l hjl x hx => ?_, fun j => T.step (Qsub j) (qstep j), fun x hx h2 => ?_⟩
    · rw [mem_preimage, G.r0]; exact cu_qp C (by omega) j
    · have h2 : σ x = σ 0 := by
        rw [G.r0]
        exact qp_meet C (by omega) hq hjl ⟨hx.1.2, hx.2.2⟩
      exact rho_inj F (.inl hx.1.1) (.inl G.z0) h2
    · exact
        T.sym (Qsub (-1)) (qstep (-1))
          (fun u hu => by
            obtain ⟨u', h3, h4, h5⟩ := qp_sym C (by omega) hq hi1 hi hu
            exact ⟨u', h3, h4, fun e => (h5 e).trans G.rv.symm⟩)
          hx h2
  · refine fun x hx => ⟨F.maps hx.1, fun h2 => hx.2 ?_⟩
    have hx' : x ∈ X' := F.pre ▸ ⟨hx.1, lit_mono C (by omega) h2⟩
    exact eU ▸ ⟨hx', h2⟩

/-- **for one `c`**: one constant for all levels -/
theorem exists_bush_at (c : ℂ) (n : ℕ → ℕ) (b : ℕ) {K : ℝ} (K0 : 0 < K)
    (hW : ∀ N, Wb c n K N) (hb : ∀ k, n (k + 1) ≤ b * n k) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ)
    (C : ∀ N, 1 ≤ N → Chain c N n t t' ρ y) :
    ∃ K' : ℝ,
      0 < K' ∧
        ∀ (N i : ℕ),
          1 ≤ i →
            i ≤ n N →
              ∀ (q : ℕ) [NeZero q],
                n (N + 1) = n N * q →
                  ∃ X' σ E hX PX h P h₀ P₀ u v a ι e,
                    Bush K' c (n N) (n (N + 1)) (n (N + 2)) i
                      (cu c (n (N + 1)) (y (N + 1)) i) q X' σ E hX PX h P h₀ P₀ u v a ι e :=
  by
  obtain ⟨g, R, -, B⟩ := exists_cover (C 1 le_rfl) 0
  obtain ⟨K', h1, h2⟩ := exists_bush b K0 g
  exact
    ⟨K', h1, fun N i hi1 hi q _ hq =>
      h2 c N n t t' ρ y (C _ (by omega)) (hW _) (fun k _ => hb k)
        (fun P h A => height_uniq (C 1 le_rfl) rfl A B) i hi1 hi q hq⟩

end MLC.Pt
