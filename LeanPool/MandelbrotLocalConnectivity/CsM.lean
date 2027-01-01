/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtW
public import LeanPool.MandelbrotLocalConnectivity.CtE
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverW

/-!
# `topo` and `crossing` for the escaping leaves

GENERATED from section 39 of `MLC/SurfaceCoverW.lean` by `notes-review/tests/count/gen_csm.py`,
except `st_intr`. The two fields of `Ct.Cover` about the topology of the Galois cover `Σ`, for the
system `sys` of the lifted leaves.
The hypothesis is that the paths reach the `m`-th (`k`-th) new island (`Sys.Hits`) in place of
`Base.Long`, so nothing here depends on `Ct.Base`. All prefixes and terminal segments end before
the last segment (`hit_seg`).
`Tb N T₀` is the bound for the number of classes at the level `n = N p`; it does not depend on `p`.
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Finset

noncomputable section
namespace MLC.Ct
open Funnel (S isOpen_S S_mono)
open MLC.Surf MLC.Tw MLC.SCov
open Walks (vis met hit mem_met met_mono hit_le hit_new hit_pos lt_of_lt_hit le_card_hit Trace)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : FrameS F x₀ K n} {o : R.Sheet} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U (K 0) lw Ce} {φ : ℂ → ℂ} {V : Set ℂ}
  {Γ : Lifts D φ V (K n)} {hn : (n : ZMod p) = 0} {t₀ η t : ℝ} (T : StripsS R U h P)
  (H : FineS R U h P t₀ η t) (hRU : ∀ i, R.W i ⊆ U) (hV : V = ft F 0 n ⁻¹' U)
  {Z : EscData R hn h P Γ t₀ η t} {pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o}
  (hpos : ∀ ℓ, LiftsS o Z ℓ fun i y => pos (i, ℓ, y))

local notation "𝐘" => geo o T H hRU
local notation "𝐒" => sys T H hRU hV hpos
local notation "𝐏" => pas T H hRU hV hpos

/-- the start of a path that reaches a new island is not inside an island -/
lemma st_intr (ℓ : Z.L × Fin (R.mdeg o)) (h3 : (𝐒).Hits ℓ 1) (I : R.Isl o) :
    (𝐒).st ℓ ∉ (𝐘).arch.intr I :=
  by
  obtain ⟨h4, h5, h6⟩ := hit_seg T H hRU hV hpos ℓ le_rfl h3
  have h7 :=
    seg_S0 T H hRU hV hpos ℓ (h6 0 h4) (y := Z.c ℓ.1 0)
      ⟨le_rfl, (Z.c_lt_d ℓ.1 ℓ.1.property 0 (Z.N_pos ℓ.1 ℓ.1.property)).le⟩
  exact ((𝐘).arch.mem_S.1 h7).2 I (by simp)

/-- the bound of Lemma 3.7 for the level `N p` -/
def Tb (N : ℕ) (T₀ : ℕ → ℕ → ℕ → ℕ) (D v e : ℕ) : ℕ :=
  (D + D + D * D * bd T₀ (D * N + 1) v e) + (v * D + D + v * D * D * bd T₀ 0 0 e)

/-- **`topo`**, for paths that reach the `m`-th new island -/
theorem topo {T₀ : ℕ → ℕ → ℕ → ℕ} (hT : CountFor T₀) {N : ℕ} (hN : n = N * p) {m : ℕ}
    (I₀ : R.Isl o) (h' : Fin m → Option (R.Isl o)) (Q : Finset (Z.L × Fin (R.mdeg o)))
    (Vs : Finset (R.Isl o))
    (Ed : Finset (USeg (𝐘).arch)) (Dg : ℕ) (hVd : ∀ I ∈ Vs, Nat.card (R.H I.val.1) ≤ Dg)
    (hQ : ∀ ℓ ∈ Q, (∀ i ≤ m, (𝐒).Hits ℓ i) ∧ vv T H hRU hV hpos ℓ 0 = some I₀ ∧ (∀ j : Fin m,
        vv T H hRU hV hpos ℓ (hit (vv T H hRU hV hpos ℓ) (j + 1)) = h' j) ∧
      met (vv T H hRU hV hpos ℓ) (hit (vv T H hRU hV hpos ℓ) m) ⊆ Vs ∧ ∀ n < hit (vv T H hRU hV
          hpos ℓ) m, useg T H hRU hV hpos ℓ n ∈ Ed) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    #(Q.image ((𝐒).pcls (𝐘).rim j)) ≤ Tb N T₀ Dg #Vs #Ed ∧ #(Q.image ((𝐒).lcls (𝐘).rim j))
        ≤ Tb N T₀ Dg #Vs #Ed := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨ℓ₀, hℓ₀⟩
  · simp
  have hH : ∀ ℓ ∈ Q, ∀ i ≤ m, (𝐒).Hits ℓ i := fun ℓ hℓ i hi => (hQ ℓ hℓ).1 i hi
  have hMm : ∀ ℓ ∈ Q, ∀ i ≤ m, (𝐒).M ℓ i ≤ (𝐒).M ℓ m := fun ℓ hℓ i hi => by
    rcases hi.lt_or_eq with h3 | rfl
    · exact (Walks.hit_lt_hit h3 (hH ℓ hℓ m le_rfl).ex).le
    · exact le_rfl
  have hVm : ∀ ℓ ∈ Q, ∀ n ≤ (𝐒).M ℓ m, ∀ J, (𝐒).v ℓ n = some J → J ∈ Vs := fun ℓ hℓ n hn' J hJ =>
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
  have hbV : (𝐒).bef ℓ₀ j ⊆ Vs := by
    rintro J ⟨i, i1, i2, i3⟩; exact hVm ℓ₀ hℓ₀ _ (hMm ℓ₀ hℓ₀ i (by omega)) J i3
  have hEd : ∀ ℓ ∈ Q, ∀ n < (𝐒).M ℓ j, (𝐏).cls ℓ n ∈ Ed := fun ℓ hℓ n hn' => (hQ ℓ hℓ).2.2.2.2 n
      (hn'.trans_le (hMm ℓ hℓ j hjm))
  have hc : ∀ J : R.Isl o, Finite ((𝐘).rim.Cir J) ∧ Nat.card ((𝐘).rim.Cir J) ≤ Nat.card (R.H
      J.val.1) := fun J => Geo.Cir.card (Y := 𝐘) J
  have hcD : ∀ J ∈ Vs, Nat.card ((𝐘).rim.Cir J) ≤ Dg := fun J hJ => (hc J).2.trans (hVd J hJ)
  have hIV : I ∈ Vs := hVm ℓ₀ hℓ₀ _ (hMm ℓ₀ hℓ₀ j hjm) I hI
  have hI₀V : I₀ ∈ Vs := hVm ℓ₀ hℓ₀ 0 (Nat.zero_le _) I₀ (hQ ℓ₀ hℓ₀).2.1
  constructor
  · refine (topo_pre (𝐏) (planeCov_GS R o) hT hj Q (R := I₀) (I := I) (fun ℓ hℓ => ⟨hH ℓ hℓ j hjm,
      st_intr T H hRU hV hpos ℓ (hH ℓ hℓ 1 (hj.trans hjm)), (hQ ℓ hℓ).2.1, hI' ℓ hℓ, hb ℓ hℓ⟩)
      (hc _).1 (hc _).1 (hcD _ hI₀V) (hcD _ hIV) hbV (fun J hJ => ile_gen o T H hRU hN J (hVd J
          (hbV hJ))) hEd).trans (Nat.le_add_right _ _)
  · refine (topo_term (𝐏) (planeCov_GS R o) hT hj Q (I := I) (fun ℓ hℓ => ⟨hH ℓ hℓ j hjm,
      hI' ℓ hℓ, fun J hJ => hVm ℓ hℓ _ ((Nat.sub_le _ _).trans (hMm ℓ hℓ j hjm)) J hJ⟩)
      (fun J => (hc J).1) hcD (hcD _ hIV) hEd).trans (Nat.le_add_left _ _)

attribute [local instance] FrameS.instMulActionSg FrameS.instMulActionIsl

/-- the segment before a hit -/
lemma useg_hit (ℓ : Z.L × Fin (R.mdeg o)) {k : ℕ} (hk : 1 ≤ k) (hh : (𝐒).Hits ℓ k) :
    ∃ a : Pth (𝐘).arch,
      (a.val : unitInterval → R.Sg o) = (𝐒).term ℓ k ∧
        useg T H hRU hV hpos ℓ ((𝐒).M ℓ k - 1) = cl a ∧ (𝐒).v ℓ ((𝐒).M ℓ k) = (cl a).tgt :=
  by
  obtain ⟨h3, h4, h5⟩ := hit_seg T H hRU hV hpos ℓ hk hh
  have h7 := useg_some T H hRU hV hpos ℓ (h5 (hit (vv T H hRU hV hpos ℓ) k - 1) (by omega))
  refine ⟨_, rfl, h7, ?_⟩
  rw [← h7]
  obtain ⟨i, hi⟩ : ∃ i, hit (vv T H hRU hV hpos ℓ) k = i + 1 :=
    ⟨hit (vv T H hRU hV hpos ℓ) k - 1, by omega⟩
  change
    vv T H hRU hV hpos ℓ (hit (vv T H hRU hV hpos ℓ) k) =
      (useg T H hRU hV hpos ℓ (hit (vv T H hRU hV hpos ℓ) k - 1)).tgt
  rw [hi]; rfl

lemma fl_of {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {f g₁ g₂ : Z.L × Fin (R.mdeg o)}
    (hg :
      ∀ g ∈ ({ g₁, g₂ } : Set (Z.L × Fin (R.mdeg o))),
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
**`crossing`**, for paths that reach the `k`-th new island. `JoinsDistinct` is not needed: with a
forbidden point on every circle, the annulus is no exception in [KL09b, Lemma 2.1].
-/
theorem crossing {m : ℕ} {k : ℕ} (γ : R.Mon) {f g₁ g₂ f' g₁' g₂' : Z.L × Fin (R.mdeg o)}
    (hk : 1 ≤ k) (hkm : k ≤ m)
    (hH : ∀ g ∈ ({ f, g₁, g₂, f', g₁', g₂' } : Set (Z.L × Fin (R.mdeg o))), (𝐒).Hits g k)
    (hg :
      ∀ g ∈ ({ g₁, g₂ } : Set (Z.L × Fin (R.mdeg o))),
        ∀ j,
          1 ≤ j →
            j ≤ m →
              (𝐒).pcls (𝐘).rim j g = (𝐒).pcls (𝐘).rim j f ∧
                (𝐒).lcls (𝐘).rim j g = (𝐒).lcls (𝐘).rim j f)
    (hg' :
      ∀ g ∈ ({ g₁', g₂' } : Set (Z.L × Fin (R.mdeg o))),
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
      ∀ g ∈ ({ g₁, g₂ } : Set (Z.L × Fin (R.mdeg o))),
        ∀ g' ∈ ({ g₁', g₂' } : Set (Z.L × Fin (R.mdeg o))),
          ¬∃ y ∈ (𝐒).dom g, ∃ y' ∈ (𝐒).dom g', gmS o Z pos g y = γ • gmS o Z pos g' y')
    (hm :
      ∃ y ∈ Z.piece f.1 (hit (vv T H hRU hV hpos f) k - 1),
        ∃ y' ∈ Z.piece f'.1 (hit (vv T H hRU hV hpos f') k - 1),
          gmS o Z pos f y = γ • gmS o Z pos f' y') :
    (useg T H hRU hV hpos f (hit (vv T H hRU hV hpos f) k - 1) =
          (act o T H hRU).useg.smul γ
            (useg T H hRU hV hpos f' (hit (vv T H hRU hV hpos f') k - 1)) ∨
        useg T H hRU hV hpos f (hit (vv T H hRU hV hpos f) k - 1) =
          USeg.rev
            ((act o T H hRU).useg.smul γ
              (useg T H hRU hV hpos f' (hit (vv T H hRU hV hpos f') k - 1)))) ∧
      (useg T H hRU hV hpos f (hit (vv T H hRU hV hpos f) k - 1) =
          (act o T H hRU).useg.smul γ
            (useg T H hRU hV hpos f' (hit (vv T H hRU hV hpos f') k - 1)) →
        (∃ g' ∈ ({ g₁', g₂' } : Set (Z.L × Fin (R.mdeg o))),
            Trace (fun n => (vv T H hRU hV hpos g' n).map (γ • ·)) (vv T H hRU hV hpos g₁ 0)
              (fun j => vv T H hRU hV hpos g₁ (hit (vv T H hRU hV hpos g₁) j)) k) ∨
          ∃ g ∈ ({ g₁, g₂ } : Set (Z.L × Fin (R.mdeg o))),
            Trace (vv T H hRU hV hpos g) ((vv T H hRU hV hpos g₁' 0).map (γ • ·))
              (fun j =>
                (vv T H hRU hV hpos g₁' (hit (vv T H hRU hV hpos g₁') j)).map (γ • ·))
              k) :=
  by
  have hpc :
    ∀ g ∈ ({ f, g₁, g₂, f', g₁', g₂' } : Set (Z.L × Fin (R.mdeg o))),
      Z.piece g.1 (hit (vv T H hRU hV hpos g) k - 1) =
        Ioo ((𝐒).c g ((𝐒).M g k - 1)) ((𝐒).d g ((𝐒).M g k - 1)) :=
    fun g hg => by
    obtain ⟨h3, h4, -⟩ := hit_seg T H hRU hV hpos g hk (hH g hg)
    exact ite_eq_left (show hit (vv T H hRU hV hpos g) k - 1 < Z.N g.1 by omega)
  rw [hpc f (by simp), hpc f' (by simp)] at hm
  obtain ⟨r1, r2⟩ :=
    Sys.crossing (Z := 𝐒) (B := (𝐘).rim) rectFact (planeCov_GS R o) ((act o T H hRU).sym' γ)
      hk (fl_of T H hRU hV hpos hk hkm hg c1 c2) (fl_of T H hRU hV hpos hk hkm hg' c1' c2')
      (fun g hg g' hg' y hy y' hy' e => hdj g hg g' hg' ⟨y, hy, y', hy', e⟩) hm
  obtain ⟨b, b1, b2, b3⟩ := useg_hit T H hRU hV hpos f hk (hH f (by simp))
  obtain ⟨b', b1', b2', b3'⟩ := useg_hit T H hRU hV hpos f' hk (hH f' (by simp))
  have e1 :
    (act o T H hRU).useg.smul γ
        (useg T H hRU hV hpos f' (hit (vv T H hRU hV hpos f') k - 1)) =
      cl ((act o T H hRU).pth γ b') :=
    by
    rw [show useg T H hRU hV hpos f' (hit (vv T H hRU hV hpos f') k - 1) = cl b' from b2'];
    rfl
  have e2 : useg T H hRU hV hpos f (hit (vv T H hRU hV hpos f) k - 1) = cl b := b2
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

end MLC.Ct
