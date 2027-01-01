/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverV
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverU

/-! ## 39. `topo` and `crossing` for actual maps -/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
open Surf
open Walks (vis met hit mem_met met_mono hit_le hit_new hit_pos lt_of_lt_hit le_card_hit Trace)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} [NeZero p]
  {R : Frame F x₀ K (8 * p)} {o : R.Sheet} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr} {hn : ((8 * p : ℕ) : ZMod p) = 0}
  {E : D.Quads h P} {t₀ η t : ℝ} (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
  (hRU : ∀ i, R.W i ⊆ U) {Z : SegData R hn E t₀ η t} (Tu : Tuned E t₀ η)
  (hF : ContDiff ℝ (⊤ : ℕ∞) F)
  (hdet : ∀ w ∈ F^[8 * p] ⁻¹' U, 0 ≤ (fderiv ℝ F^[8 * p] w).det) {κ w Wout : ℝ}
  (hd : Height.DilLE F U (8 * p) κ) (hκ : 1 ≤ κ) (hκ' : κ ≤ 1.05) (hw : 0 < w)
  (h1 : ∀ i, lw i ≤ κ * w) (h2 : ∀ i, w / (2 * κ) ≤ lw i) (hv : ∑ a, D.XV a ≤ Wout)
  {pos : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o}
  (hpos : ∀ ℓ, IsLifts o Z ℓ fun i y => pos (i, ℓ, y))

local notation "𝐁" => Bs T H Z Tu hF hdet hd hκ hκ' hw h1 h2 hv
local notation "𝐘" => geo o hn T H hRU
local notation "𝐒" => sys T H hRU hpos
local notation "𝐏" => pas T H hRU hpos

lemma cv_disk (R : Frame F x₀ K (8 * p)) (i : ZMod p) :
    (CV F x₀ (8 * p) ∩ R.W i).encard ≤ (8 : ℕ) :=
  by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have e :
    CV F x₀ (8 * p) ∩ R.W i ⊆
      (fun k => F^[k + 1] x₀) '' {k | k < 8 * p ∧ ((k + 1 : ℕ) : ZMod p) = i} :=
    by
    rintro _ ⟨⟨k, hk, rfl⟩, h3⟩
    refine ⟨k, ⟨hk, ?_⟩, rfl⟩
    by_contra hne
    have h4 := R.nbds.sub _ (R.cyc.cv k)
    exact disjoint_left.1 (R.nbds.disj _ _ hne) (by exact_mod_cast h4) h3
  refine (encard_le_encard e).trans ((encard_image_le _ _).trans ?_)
  have h3 : InjOn (fun k => k / p) {k | k < 8 * p ∧ ((k + 1 : ℕ) : ZMod p) = i} :=
    by
    rintro k ⟨-, h3⟩ k' ⟨-, h4⟩ h5
    have h6 : ((k : ℕ) : ZMod p) = k' := by
      have := h3.trans h4.symm; push_cast at this; exact add_right_cancel this
    have h7 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h6
    simp only at h5
    rw [← Nat.div_add_mod k p, ← Nat.div_add_mod k' p, h5, h7]
  rw [← h3.encard_image]
  refine
    (encard_le_encard (t := (Finset.range 8 : Set ℕ)) ?_).trans
      (by rw [encard_coe_eq_coe_finsetCard, Finset.card_range])
  rintro _ ⟨k, ⟨hk, -⟩, rfl⟩
  exact
    Finset.mem_coe.2
      (Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk)))

omit [NeZero p] in
lemma GS_fin (R : Frame F x₀ K (8 * p)) (o : R.Sheet) (w : ℂ) : (R.GS o ⁻¹' {w}).Finite := by
  rcases (R.GS o ⁻¹' {w}).eq_empty_or_nonempty with h3 | ⟨x, hx⟩
  · rw [h3]; exact finite_empty
  have : Finite R.Mon := inferInstance
  refine (finite_range fun σ : R.Mon => R.instMulActionSg o |>.smul σ x).subset fun y hy => ?_
  obtain ⟨σ, hσ⟩ := R.GS_trans o x y (hx.trans hy.symm)
  exact ⟨σ, hσ⟩

include T H hRU in
lemma ile_gen (hP : PunctFact) (I : R.Isl o) {D : ℕ} (hD : Nat.card (R.H I.val.1) ≤ D) :
    Gen (D * 8 + 1) ((𝐘).ile I) :=
  (𝐘).gen hP I (R.nbds.cell _) (GS_fin R o) (cv_disk R _) hD
    (finite_CV F x₀ (8 * p)).isClosed

/-- the bound of Lemma 3.7 -/
def Tc (T₀ : ℕ → ℕ → ℕ → ℕ) (D v e : ℕ) : ℕ :=
  (D + D + D * D * bd T₀ (D * 8 + 1) v e) + (v * D + D + v * D * D * bd T₀ 0 0 e)

/-- `topo` -/
theorem topo {T₀ : ℕ → ℕ → ℕ → ℕ} (hT : CountFor T₀) (hP : PunctFact) {m : ℕ} {a : ℕ → ℝ}
    (I₀ : R.Isl o) (h' : Fin m → Option (R.Isl o)) (Q : Finset (Z.L × Fin (R.deg o)))
    (V : Finset (R.Isl o))
    (Ed : Finset (USeg (𝐘).arch)) (Dg : ℕ) (hV : ∀ I ∈ V, Nat.card (R.H I.val.1) ≤ Dg)
    (hQ : ∀ ℓ ∈ Q, ℓ.1 ∈ (𝐁).Long m a ∧ vv T H hRU hpos ℓ 0 = some I₀ ∧ (∀ j : Fin m,
        vv T H hRU hpos ℓ (hit (vv T H hRU hpos ℓ) (j + 1)) = h' j) ∧
      met (vv T H hRU hpos ℓ) (hit (vv T H hRU hpos ℓ) m) ⊆ V ∧ ∀ n < hit (vv T H hRU hpos ℓ) m,
          useg T H hRU hpos ℓ n ∈ Ed) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    #(Q.image ((𝐒).pcls (𝐘).rim j)) ≤ Tc T₀ Dg #V #Ed ∧ #(Q.image ((𝐒).lcls (𝐘).rim j))
        ≤ Tc T₀ Dg #V #Ed := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨ℓ₀, hℓ₀⟩
  · simp
  have hH : ∀ ℓ ∈ Q, ∀ i ≤ m, (𝐒).Hits ℓ i := fun ℓ hℓ i hi => long_hits T H hRU Tu hF hdet hd hκ
      hκ' hw h1 h2 hv hpos (hQ ℓ hℓ).1 hi
  have hMm : ∀ ℓ ∈ Q, ∀ i ≤ m, (𝐒).M ℓ i ≤ (𝐒).M ℓ m := fun ℓ hℓ i hi => by
    rcases hi.lt_or_eq with h3 | rfl
    · exact (Walks.hit_lt_hit h3 (hH ℓ hℓ m le_rfl).ex).le
    · exact le_rfl
  have hVm : ∀ ℓ ∈ Q, ∀ n ≤ (𝐒).M ℓ m, ∀ J, (𝐒).v ℓ n = some J → J ∈ V := fun ℓ hℓ n hn' J hJ =>
      (hQ ℓ hℓ).2.2.2.1 (mem_met.2 ⟨n, hn', hJ⟩)
  have hhit : ∀ ℓ ∈ Q, ∀ i, 1 ≤ i → ∀ hi : i ≤ m, (𝐒).v ℓ ((𝐒).M ℓ i) = h' ⟨i - 1, by omega⟩ :=
      fun ℓ hℓ i h3 hi => by
    have := (hQ ℓ hℓ).2.2.1 ⟨i - 1, by omega⟩
    simp only [Nat.sub_add_cancel h3] at this; exact this
  obtain ⟨I, hI, -⟩ := hit_new hj (hH ℓ₀ hℓ₀ j hjm).ex
  replace hI : (𝐒).v ℓ₀ ((𝐒).M ℓ₀ j) = some I := hI
  have hI' : ∀ ℓ ∈ Q, (𝐒).v ℓ ((𝐒).M ℓ j) = some I := fun ℓ hℓ => by rw [hhit ℓ hℓ j hj hjm,
      ← hhit ℓ₀ hℓ₀ j hj hjm, hI]
  have hb : ∀ ℓ ∈ Q, (𝐒).bef ℓ j = (𝐒).bef ℓ₀ j := fun ℓ hℓ => by
    ext J; constructor
    · rintro ⟨i, i1, i2, i3⟩; exact ⟨i, i1, i2, by rw [hhit ℓ₀ hℓ₀ i i1 (by omega),
        ← hhit ℓ hℓ i i1 (by omega), i3]⟩
    · rintro ⟨i, i1, i2, i3⟩; exact ⟨i, i1, i2, by rw [hhit ℓ hℓ i i1 (by omega),
        ← hhit ℓ₀ hℓ₀ i i1 (by omega), i3]⟩
  have hbV : (𝐒).bef ℓ₀ j ⊆ V := by
    rintro J ⟨i, i1, i2, i3⟩; exact hVm ℓ₀ hℓ₀ _ (hMm ℓ₀ hℓ₀ i (by omega)) J i3
  have hEd : ∀ ℓ ∈ Q, ∀ n < (𝐒).M ℓ j, (𝐏).cls ℓ n ∈ Ed := fun ℓ hℓ n hn' => (hQ ℓ hℓ).2.2.2.2 n
      (hn'.trans_le (hMm ℓ hℓ j hjm))
  have hc : ∀ J : R.Isl o, Finite ((𝐘).rim.Cir J) ∧ Nat.card ((𝐘).rim.Cir J) ≤ Nat.card (R.H
      J.val.1) := fun J => Geo.Cir.card (Y := 𝐘) J
  have hcD : ∀ J ∈ V, Nat.card ((𝐘).rim.Cir J) ≤ Dg := fun J hJ => (hc J).2.trans (hV J hJ)
  have hIV : I ∈ V := hVm ℓ₀ hℓ₀ _ (hMm ℓ₀ hℓ₀ j hjm) I hI
  have hI₀V : I₀ ∈ V := hVm ℓ₀ hℓ₀ 0 (Nat.zero_le _) I₀ (hQ ℓ₀ hℓ₀).2.1
  constructor
  · refine (topo_pre (𝐏) (planeCov_GS R o) hT hj Q (R := I₀) (I := I) (fun ℓ hℓ => ⟨hH ℓ hℓ j hjm,
      st_intr T H hRU hpos (hH ℓ hℓ 1 (hj.trans hjm)), (hQ ℓ hℓ).2.1, hI' ℓ hℓ, hb ℓ hℓ⟩)
      (hc _).1 (hc _).1 (hcD _ hI₀V) (hcD _ hIV) hbV (fun J hJ => ile_gen T H hRU hP J (hV J (hbV
          hJ))) hEd).trans (Nat.le_add_right _ _)
  · refine (topo_term (𝐏) (planeCov_GS R o) hT hj Q (I := I) (fun ℓ hℓ => ⟨hH ℓ hℓ j hjm,
      hI' ℓ hℓ, fun J hJ => hVm ℓ hℓ _ ((Nat.sub_le _ _).trans (hMm ℓ hℓ j hjm)) J hJ⟩)
      (fun J => (hc J).1) hcD (hcD _ hIV) hEd).trans (Nat.le_add_left _ _)

attribute [local instance] Frame.instMulActionSg Frame.instMulActionIsl

/-- the segment before a hit -/
lemma useg_hit (ℓ : Z.L × Fin (R.deg o)) {k : ℕ} (hk : 1 ≤ k) (hh : (𝐒).Hits ℓ k) :
    ∃ a : Pth (𝐘).arch,
      (a.val : unitInterval → R.Sg o) = (𝐒).term ℓ k ∧
        useg T H hRU hpos ℓ ((𝐒).M ℓ k - 1) = cl a ∧ (𝐒).v ℓ ((𝐒).M ℓ k) = (cl a).tgt :=
  by
  obtain ⟨h3, h4, h5⟩ := hit_seg T H hRU hpos ℓ hk hh
  have h6 : hit (vv T H hRU hpos ℓ) k - 1 < Z.N ℓ.1 := by omega
  have h7 := useg_some T H hRU hpos ℓ h6 (h5 _ (by omega))
  refine ⟨_, rfl, h7, ?_⟩
  rw [← h7]
  obtain ⟨i, hi⟩ : ∃ i, hit (vv T H hRU hpos ℓ) k = i + 1 :=
    ⟨hit (vv T H hRU hpos ℓ) k - 1, by omega⟩
  change
    vv T H hRU hpos ℓ (hit (vv T H hRU hpos ℓ) k) =
      (useg T H hRU hpos ℓ (hit (vv T H hRU hpos ℓ) k - 1)).tgt
  rw [hi]; rfl

lemma fl_of {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {f g₁ g₂ : Z.L × Fin (R.deg o)}
    (hg :
      ∀ g ∈ ({ g₁, g₂ } : Set (Z.L × Fin (R.deg o))),
        ∀ j,
          1 ≤ j →
            j ≤ m →
              (𝐒).pcls (𝐘).rim j g = (𝐒).pcls (𝐘).rim j f ∧
                (𝐒).lcls (𝐘).rim j g = (𝐒).lcls (𝐘).rim j f)
    (c1 : (𝐒).coord (𝐘).rim g₁ < (𝐒).coord (𝐘).rim f)
    (c2 : (𝐒).coord (𝐘).rim f < (𝐒).coord (𝐘).rim g₂) : (𝐒).Fl (𝐘).rim k f g₁ g₂ :=
  by
  have n1 : g₁ ≠ f := fun e => by rw [e] at c1; exact lt_irrefl _ c1
  have n2 : g₂ ≠ f := fun e => by rw [e] at c2; exact lt_irrefl _ c2
  have p1 : ∀ j, 1 ≤ j → j ≤ m → (𝐒).PRel (𝐘).rim j g₁ f := fun j h3 h4 =>
    (((𝐒).pcls_eq (𝐘).rim).1 (hg g₁ (by simp) j h3 h4).1).resolve_left n1
  have p2 : ∀ j, 1 ≤ j → j ≤ m → (𝐒).PRel (𝐘).rim j g₂ f := fun j h3 h4 =>
    (((𝐒).pcls_eq (𝐘).rim).1 (hg g₂ (by simp) j h3 h4).1).resolve_left n2
  exact
    ⟨fun j h3 h4 => (p1 j h3 (h4.trans hkm)).trans (p2 j h3 (h4.trans hkm)).symm,
      (((𝐒).lcls_eq (𝐘).rim).1 (hg g₁ (by simp) k hk hkm).2).resolve_left n1,
      (((𝐒).lcls_eq (𝐘).rim).1 (hg g₂ (by simp) k hk hkm).2).resolve_left n2,
      (p1 k hk hkm).same, c1, c2⟩

/--
`crossing`. `JoinsDistinct` is not needed: with a forbidden point on every circle, the annulus is
no exception in [KL09b, Lemma 2.1].
-/
theorem crossing (hR : RectFact) {m : ℕ} {a : ℕ → ℝ} {k : ℕ} (γ : R.Mon)
    {f g₁ g₂ f' g₁' g₂' : Z.L × Fin (R.deg o)} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hL :
      ∀ g ∈ ({ f, g₁, g₂, f', g₁', g₂' } : Set (Z.L × Fin (R.deg o))), g.1 ∈ (𝐁).Long m a)
    (hg :
      ∀ g ∈ ({ g₁, g₂ } : Set (Z.L × Fin (R.deg o))),
        ∀ j,
          1 ≤ j →
            j ≤ m →
              (𝐒).pcls (𝐘).rim j g = (𝐒).pcls (𝐘).rim j f ∧
                (𝐒).lcls (𝐘).rim j g = (𝐒).lcls (𝐘).rim j f)
    (hg' :
      ∀ g ∈ ({ g₁', g₂' } : Set (Z.L × Fin (R.deg o))),
        ∀ j,
          1 ≤ j →
            j ≤ m →
              (𝐒).pcls (𝐘).rim j g = (𝐒).pcls (𝐘).rim j f' ∧
                (𝐒).lcls (𝐘).rim j g = (𝐒).lcls (𝐘).rim j f')
    (c1 : (𝐒).coord (𝐘).rim g₁ < (𝐒).coord (𝐘).rim f)
    (c2 : (𝐒).coord (𝐘).rim f < (𝐒).coord (𝐘).rim g₂)
    (c1' : (𝐒).coord (𝐘).rim g₁' < (𝐒).coord (𝐘).rim f')
    (c2' : (𝐒).coord (𝐘).rim f' < (𝐒).coord (𝐘).rim g₂')
    (hdj :
      ∀ g ∈ ({ g₁, g₂ } : Set (Z.L × Fin (R.deg o))),
        ∀ g' ∈ ({ g₁', g₂' } : Set (Z.L × Fin (R.deg o))),
          ¬∃ y ∈ (𝐒).dom g, ∃ y' ∈ (𝐒).dom g', gm o Z pos g y = γ • gm o Z pos g' y')
    (hm :
      ∃ y ∈ (𝐁).piece f.1 (hit (vv T H hRU hpos f) k - 1),
        ∃ y' ∈ (𝐁).piece f'.1 (hit (vv T H hRU hpos f') k - 1),
          gm o Z pos f y = γ • gm o Z pos f' y') :
    (useg T H hRU hpos f (hit (vv T H hRU hpos f) k - 1) =
          (act o T H hRU).useg.smul γ
            (useg T H hRU hpos f' (hit (vv T H hRU hpos f') k - 1)) ∨
        useg T H hRU hpos f (hit (vv T H hRU hpos f) k - 1) =
          USeg.rev
            ((act o T H hRU).useg.smul γ
              (useg T H hRU hpos f' (hit (vv T H hRU hpos f') k - 1)))) ∧
      (useg T H hRU hpos f (hit (vv T H hRU hpos f) k - 1) =
          (act o T H hRU).useg.smul γ
            (useg T H hRU hpos f' (hit (vv T H hRU hpos f') k - 1)) →
        (∃ g' ∈ ({ g₁', g₂' } : Set (Z.L × Fin (R.deg o))),
            Trace (fun n => (vv T H hRU hpos g' n).map (γ • ·)) (vv T H hRU hpos g₁ 0)
              (fun j => vv T H hRU hpos g₁ (hit (vv T H hRU hpos g₁) j)) k) ∨
          ∃ g ∈ ({ g₁, g₂ } : Set (Z.L × Fin (R.deg o))),
            Trace (vv T H hRU hpos g) ((vv T H hRU hpos g₁' 0).map (γ • ·))
              (fun j => (vv T H hRU hpos g₁' (hit (vv T H hRU hpos g₁') j)).map (γ • ·))
              k) :=
  by
  have hH : ∀ g ∈ ({ f, g₁, g₂, f', g₁', g₂' } : Set (Z.L × Fin (R.deg o))), (𝐒).Hits g k :=
    fun g hg => long_hits T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos (hL g hg) hkm
  have hpc :
    ∀ g ∈ ({ f, g₁, g₂, f', g₁', g₂' } : Set (Z.L × Fin (R.deg o))),
      (𝐁).piece g.1 (hit (vv T H hRU hpos g) k - 1) =
        Ioo ((𝐒).c g ((𝐒).M g k - 1)) ((𝐒).d g ((𝐒).M g k - 1)) :=
    fun g hg => by
    obtain ⟨h3, h4, -⟩ := hit_seg T H hRU hpos g hk (hH g hg)
    exact ite_eq_left (show hit (vv T H hRU hpos g) k - 1 < Z.N g.1 by omega)
  rw [hpc f (by simp), hpc f' (by simp)] at hm
  obtain ⟨r1, r2⟩ :=
    Sys.crossing (Z := 𝐒) (B := (𝐘).rim) hR (planeCov_GS R o) ((act o T H hRU).sym' γ) hk
      (fl_of T H hRU hpos hk hkm hg c1 c2) (fl_of T H hRU hpos hk hkm hg' c1' c2')
      (fun g hg g' hg' y hy y' hy' e => hdj g hg g' hg' ⟨y, hy, y', hy', e⟩) hm
  obtain ⟨b, b1, b2, b3⟩ := useg_hit T H hRU hpos f hk (hH f (by simp))
  obtain ⟨b', b1', b2', b3'⟩ := useg_hit T H hRU hpos f' hk (hH f' (by simp))
  have e1 :
    (act o T H hRU).useg.smul γ (useg T H hRU hpos f' (hit (vv T H hRU hpos f') k - 1)) =
      cl ((act o T H hRU).pth γ b') :=
    by rw [show useg T H hRU hpos f' (hit (vv T H hRU hpos f') k - 1) = cl b' from b2']; rfl
  have e2 : useg T H hRU hpos f (hit (vv T H hRU hpos f) k - 1) = cl b := b2
  have e3 :
    (((act o T H hRU).pth γ b').val : unitInterval → R.Sg o) =
      (act o T H hRU).homeo γ ∘ (𝐒).term f' k :=
    by rw [← b1']; rfl
  rw [e1, e2]
  refine ⟨?_, fun e => r2 ?_⟩
  · rcases r1 with r1 | r1
    · left; rw [cl_eq, b1, e3]; exact r1
    · right
      rw [rev_cl, cl_eq, b1]
      have :
        (((act o T H hRU).pth γ b').rev.val : unitInterval → R.Sg o) =
          ((act o T H hRU).homeo γ ∘ (𝐒).term f' k) ∘ unitInterval.symm :=
        by rw [← e3]; rfl
      rw [this]; exact r1
  · rw [b3, b3', e]
    obtain ⟨J, hJ⟩ := b'.property.2.2
    rw [tgt_cl hJ,
      tgt_cl (a := (act o T H hRU).pth γ b') (I := γ • J) (((act o T H hRU).isle γ).2 hJ)];
    rfl

end MLC.SCov
