/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZL
public import LeanPool.MandelbrotLocalConnectivity.PtZS

/-! # The paths `y₁` of `Rz.Arms`

* `exists_y₁`: in the open sector of the level `N + 1` there is a path from the deeper base point
  `y (N + 2)` to the critical value `c` that avoids `c` before its end
  (`notes-review/PartB-blueprint.md`, section 8);
* `Fam.disk_pts`, `Fam.disk_lnd`: **the disk around a petal contains one point of `Pts c (n N)`**,
  so two paths in the disk to this point, with one start, have the same class. -/

public section

open Set Filter Topology Metric Complex
open MLC.HC MLC.FinOrb MLC.LitRen MLC.Rg
open MLC.StarRot hiding St
open MLC.Btt (Rb)
open MLC.Funnel (D)
open MLC.PBw (Lnd cat)

noncomputable section
namespace MLC.Pt

/-- in a simply connected domain: a path to `c` that avoids `c` before its end -/
theorem to_pt {U : Set ℂ} (hop : IsOpen U) (hsc : IsSimplyConnected U) (hne : U ≠ univ)
    {c z : ℂ} (hc : c ∈ U) (hz : z ∈ U) (hzc : z ≠ c) :
    ∃ γ : ℝ → ℂ,
      ContinuousOn γ (Icc 0 1) ∧
        γ 0 = z ∧ γ 1 = c ∧ (∀ v ∈ Icc (0 : ℝ) 1, γ v ∈ U) ∧ ∀ v ∈ Ico (0 : ℝ) 1, γ v ≠ c :=
  by
  obtain ⟨φ, χ, f1, f2, f3, f4, f5, f6, f7⟩ :=
    Sd.riemannMapping _ hop hsc.isPathConnected.isConnected.isPreconnected hne
      (fun K hK hKc x hx hb => TwoRiemann.no_holes hop hsc hK hKc hx hb) c hc
  have u1 : ‖χ z‖ < 1 := mem_ball_zero_iff.1 (f4 hz)
  have u0 : χ z ≠ 0 := fun e => hzc (by rw [← f6 _ hz, e, f7])
  have mu : ∀ s ∈ Icc (0 : ℝ) 1, χ z * ((1 - s : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun s hs =>
    by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
    nlinarith [norm_nonneg (χ z), hs.1, hs.2]
  refine
    ⟨fun s => φ (χ z * ((1 - s : ℝ) : ℂ)), f1.continuousOn.comp (by fun_prop) mu, ?_, ?_,
      fun s hs => f2 (mu s hs), fun s hs e => ?_⟩
  · simp only [sub_zero, ofReal_one, mul_one]; exact f6 _ hz
  · simp only [sub_self, ofReal_zero, mul_zero]; exact f7
  · have h1 := congrArg χ (e.trans f7.symm)
    rw [f5 _ (mu s (Ico_subset_Icc_self hs)), f5 0 (mem_ball_self one_pos)] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact u0 h2
    · have : 1 - s = 0 := by exact_mod_cast h2
      linarith [hs.2]

namespace Lvs
variable {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  (L : Lvs c n t t' ρ y y' K)
include L

/-- the deeper base point is in the open sector -/
lemma y_sec {m : ℕ} (hm : 1 ≤ m) : y (m + 1) ∈ Sec' (Rb c) (n m) (y m) (y' m) (t m) (t' m) := by
  have h := (L.lv m hm).in_strip (L.lv (m + 1) (by omega)) (L.lt m) 0
  rwa [Nat.zero_mod, Sp, Function.iterate_zero, image_id] at h

/-- the path in the sector of the level `m` -/
theorem y₁_one {m : ℕ} (hm : 1 ≤ m) :
    ∃ γ : ℝ → ℂ,
      ContinuousOn γ (Icc 0 1) ∧
        γ 0 = y (m + 1) ∧
          γ 1 = c ∧
            (∀ v ∈ Icc (0 : ℝ) 1, γ v ∈ Sec' (Rb c) (n m) (y m) (y' m) (t m) (t' m)) ∧
              ∀ v ∈ Ico (0 : ℝ) 1, γ v ≠ c :=
  by
  obtain ⟨a1, a2, a3⟩ := sec_facts (L.lv m hm)
  have V := L.lv (m + 1) (by omega)
  have h1 : c ∈ Sec (Rb c) (y (m + 1)) (t (m + 1)) (t' (m + 1)) := V.sub (L.val (by omega))
  exact
    to_pt a1 a2 a3 (L.val hm) (L.y_sec hm) fun e => Lv.y_not (by rw [← e] at h1; exact h1)

/-- **the field `y₁_pth` of `Rz.Arms`** -/
theorem exists_y₁ (l : ℕ) :
    ∃ y₁ : ℕ → ℝ → ℂ,
      ∀ j,
        ContinuousOn (y₁ j) (Icc 0 1) ∧
          y₁ j 0 = y (l * j + 2) ∧
            y₁ j 1 = c ∧
              (∀ v ∈ Icc (0 : ℝ) 1,
                  y₁ j v ∈
                    Sec' (Rb c) (n (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1))
                      (t (l * j + 1)) (t' (l * j + 1))) ∧
                ∀ v ∈ Ico (0 : ℝ) 1, y₁ j v ≠ c :=
  by
  choose y₁ hy using fun j => L.y₁_one (m := l * j + 1) (by omega)
  exact ⟨y₁, hy⟩

end Lvs

/-! ## 2. The disk around a petal -/

namespace Fam
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (F : Fam K b c n t t' ρ y)
include F

/-- the disk is open and simply connected, and not the plane -/
theorem disk_sc {s : ℝ} (s0 : 0 < s) (hs : s < 1 / (2 * K)) {N κ : ℕ} {PX : ℂ → ℂ}
    (hA : IsRing c n N κ PX) :
    IsOpen (D (Bs c n N κ) PX s) ∧
      IsSimplyConnected (D (Bs c n N κ) PX s) ∧ D (Bs c n N κ) PX s ≠ univ :=
  by
  obtain ⟨h, A⟩ := id hA
  have cX := F.cont N κ
  have hh := F.ring_h A
  have h3 : s < h / 2 :=
    hs.trans_le (by rw [show 1 / (2 * K) = 1 / K / 2 by field_simp]; linarith)
  have C := A.collar cX.cpt cX.conn (bsh_off (F.chain (N + 1) (by omega)) κ)
  have ha : Re.pt c κ ∈ Bs c n N κ := F.orb N κ
  obtain ⟨ψ, χ, h1, h2, h3', h4, h5, h6, h7, -⟩ :=
    chart_D C (A.diff.mono (Funnel.S_mono (by linarith [A.h_pos]))) s0 h3 ha
  have e : ψ '' ball 0 1 = D (Bs c n N κ) PX s :=
    Subset.antisymm (image_subset_iff.2 h3') fun x hx => ⟨χ x, h5 hx, h7 x hx⟩
  refine
    ⟨C.nhd s s0 h3, ?_, fun h =>
      NormedSpace.unbounded_univ ℝ ℂ
        (h ▸ (C.isCompact_Dc s0 h3).isBounded.subset Funnel.D_subset_Dc)⟩
  rw [← e]
  exact
    Lev.sc_img ((convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self one_pos⟩)
      h1.continuousOn (h4.continuousOn.mono e.subset) h6

/-- **the disk around the petal `κ` contains one of the points** -/
theorem disk_pts {s : ℝ} (hs : s ≤ 1 / (2 * K)) {N κ : ℕ} (hκ : κ ∈ Icc 1 (n N))
    {PX : ℂ → ℂ} (hA : IsRing c n N κ PX) {z : ℂ} (hz : z ∈ D (Bs c n N κ) PX s)
    (h : z ∈ Re.Pts c (n N)) : z = Re.pt c κ :=
  by
  obtain ⟨κ', h', rfl⟩ := h
  by_contra hne
  have hne' : κ ≠ κ' := fun e => hne (by rw [e])
  obtain ⟨X', σ, E, hX, PX', G, -⟩ := F.fill N κ'
  exact
    disjoint_left.1 (F.sib (icc_mod hκ h' hne') hA ⟨hX, G.ac⟩ hs) hz (Or.inl (F.orb N κ'))

end Fam
end MLC.Pt
