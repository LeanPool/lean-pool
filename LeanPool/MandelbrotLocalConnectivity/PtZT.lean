/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZS
public import LeanPool.MandelbrotLocalConnectivity.RzA
public import LeanPool.MandelbrotLocalConnectivity.RzC

/-! # The paths `E` and `w` of `Re.Side`: the choices in angles, and the fields

`notes-review/PartB-blueprint.md`, section 8. The accesses `pr`, `a` are those of `Rz.Acc`
(MLC/RzB.lean); the paths of rays use `Rz.sgm`, `Rz.dn`, `Rz.al` (MLC/RzC.lean).
* `cmb`: the combinatorial data; `cmb_ok`: `Cmb.Ok`;
* `vv j κ` = from `st j κ` to the ray of the level `l * j - 1` next to which the access `κ` comes,
  and down to its landing point; `ww j κ κ'` = `vv j κ`, then `vv j κ'` backwards; for `j = 0` one
  segment;
* `angs`: all choices in angles; `angs_ok`: `Rz.Ang.Ok`;
* **`exists_E`: the paths `E` with `E_step`, `E_pth`, and `Rz.Rlz` for `E`, `ww`**; `E_uniq`: the
  class of `E j κ`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Pt
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Btt (Rb)
open MLC.PBw (Lnd cat)
open MLC.Re (pt Pts Orb Cmb far rev)
open MLC.Rz (Acc prs sgm dn al Rl Ang Rlz At)

/-! ## 1. The choices -/

/-- the combinatorial data of `Re.Side` -/
def cmb (l : ℕ) (δ₀ : ℝ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ) : Cmb
    where
  par j := prs pr (l * j) l
  st j κ := (a (l * j) κ, 2 ^ (κ - 1) * δ₀)
  g j
    κ :=
    sgm (a (l * (j + 1)) κ, 2 ^ (κ - 1) * δ₀)
      (a (l * j) (prs pr (l * j) l κ), 2 ^ (prs pr (l * j) l κ - 1) * δ₀)

/--
the end of the segment of `vv j κ`: on the ray next to which the access `κ` of the level `l * j`
comes
-/
def vq (l : ℕ) (δ₀ : ℝ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ) (j κ : ℕ) : ℝ × ℝ :=
  (a (l * j - 1) (pr (l * j - 1) κ), δ₀)

/-- half of the loop `w` -/
def vv (c : ℂ) (n : ℕ → ℕ) (y : ℕ → ℂ) (l : ℕ) (δ₀ : ℝ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (j κ : ℕ) : ℝ → ℂ :=
  cat (fun s => far c (sgm (a (l * j) κ, 2 ^ (κ - 1) * δ₀) (vq l δ₀ pr a j κ) s))
    (dn c (al c n y (l * j - 1) (pr (l * j - 1) κ)) (a (l * j - 1) (pr (l * j - 1) κ)) δ₀)

/-- **the loops `w`** -/
def ww (c : ℂ) (n : ℕ → ℕ) (y : ℕ → ℂ) (l : ℕ) (δ₀ : ℝ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ)
    (j κ κ' : ℕ) : ℝ → ℂ :=
  if j = 0 then fun s =>
    far c (sgm (a (l * j) κ, 2 ^ (κ - 1) * δ₀) (a (l * j) κ', 2 ^ (κ' - 1) * δ₀) s)
  else cat (vv c n y l δ₀ pr a j κ) (rev (vv c n y l δ₀ pr a j κ'))

/-- `vv` in angles and potentials -/
def Vd (l : ℕ) (δ₀ : ℝ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ) (j κ : ℕ) (s : ℝ) : ℝ × ℝ :=
  if s ≤ 1 / 2 then sgm (a (l * j) κ, 2 ^ (κ - 1) * δ₀) (vq l δ₀ pr a j κ) (2 * s)
  else (a (l * j - 1) (pr (l * j - 1) κ), (1 - (2 * s - 1)) * δ₀)

/-- all choices in angles and potentials -/
def angs (n : ℕ → ℕ) (t t' : ℕ → ℝ) (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ) (l : ℕ) (δ₀ : ℝ) : Ang
    where
  Q := cmb l δ₀ pr a
  W j κ κ'
    s :=
    if j = 0 then sgm (a (l * j) κ, 2 ^ (κ - 1) * δ₀) (a (l * j) κ', 2 ^ (κ' - 1) * δ₀) s
    else if s ≤ 1 / 2 then Vd l δ₀ pr a j κ (2 * s) else Vd l δ₀ pr a j κ' (1 - (2 * s - 1))
  e j
    s :=
    (a (l * j) 1 + 2 * s * ((t' (l * j + 1) - t (l * j + 1)) / 2 ^ n (l * j + 1) / 2), δ₀)
  s₀ _ := 1 / 2

lemma sgm_cont (p q : ℝ × ℝ) : Continuous (sgm p q) := by unfold sgm; fun_prop
lemma sgm_zero (p q : ℝ × ℝ) : sgm p q 0 = p := by simp [sgm]
lemma sgm_one (p q : ℝ × ℝ) : sgm p q 1 = q := by simp [sgm]
lemma sgm_pot {p q : ℝ × ℝ} {δ s : ℝ} (hp : δ ≤ p.2) (hq : δ ≤ q.2)
    (hs : s ∈ Icc (0 : ℝ) 1) : δ ≤ (sgm p q s).2 :=
  by
  have :=
    (convex_Ici δ) (mem_Ici.2 hp) (mem_Ici.2 hq) (sub_nonneg.2 hs.2) hs.1
      (sub_add_cancel _ _)
  simp only [smul_eq_mul, mem_Ici] at this
  change δ ≤ p.2 + s * (q.2 - p.2); linarith
lemma pot_le {δ₀ : ℝ} (hδ : 0 < δ₀) (k : ℕ) : δ₀ ≤ 2 ^ k * δ₀ :=
  le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)

/-! ## 2. The conditions on the choices -/

section
variable {Kw : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {Kf : ℕ → Set ℂ} {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ}

theorem cmb_ok (F : Fam Kw b c n t t' ρ y) (hn : StrictMono n) (A : Acc n t t' pr τ e x a)
    {l : ℕ} (hl : 1 ≤ l) {δ₀ : ℝ} (hδ : 0 < δ₀) : (cmb l δ₀ pr a).Ok n l b δ₀
    where
  l_pos := hl
  zero := (F.chain 1 le_rfl).zero
  mono := hn
  dvd := F.dvd
  bdd := F.bdd
  δ_pos := hδ
  par j κ hκ := A.prs_mem F.dvd (l * j) l κ hκ
  st _ _ _ := pot_le hδ _
  g _ _
    _ :=
    ⟨(sgm_cont _ _).continuousOn, sgm_zero _ _, sgm_one _ _, fun _ hs =>
      sgm_pot (pot_le hδ _) (pot_le hδ _) hs⟩

/-- the rays of `vv` are good -/
lemma vq_gd (L : Lvs c n t t' ρ y y' Kf) (A : Acc n t t' pr τ e x a) {N κ : ℕ}
    (hκ : κ ∈ Icc 1 (n (N + 2))) : Gd (t (N + 1)) (t' (N + 1)) (a N (pr N κ)) :=
  by
  obtain ⟨z, hz⟩ := A.eq N _ (A.mem N κ hκ).1
  rw [hz]
  exact gd_add (gd_up (L.four (by omega)).1 _) z

/-- and land -/
lemma vq_ld (L : Lvs c n t t' ρ y y' Kf) (A : Acc n t t' pr τ e x a) {N κ : ℕ}
    (hκ : κ ∈ Icc 1 (n (N + 2))) : Ld (Rb c) (a N (pr N κ)) (al c n y N (pr N κ)) :=
  by
  obtain ⟨h1, -⟩ := A.mem N κ hκ
  obtain ⟨z, hz⟩ := A.eq N _ h1
  have V := L.lv (N + 1) (by omega)
  have h2 := V.ld_u (pr N κ - 1)
  have h3 : al c n y N (pr N κ) = (f c)^[pr N κ - 1] (y (N + 1)) :=
    by
    have hp : 0 < n (N + 1) := V.hn
    have := h1.1
    rw [al, cu, ← Function.iterate_add_apply,
      show pr N κ + (n (N + 1) - 1) = (pr N κ - 1) + n (N + 1) by omega,
      Function.iterate_add_apply, V.fix]
  rw [h3, hz]
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (V.dyn.inj _ _ _ _ hu hu).2 ⟨rfl, z, rfl⟩

lemma lj {l j : ℕ} (hl : 1 ≤ l) (hj : j ≠ 0) : ∃ N, l * j = N + 1 :=
  ⟨l * j - 1, by have := Nat.mul_pos hl (Nat.pos_of_ne_zero hj); omega⟩

lemma vd_ok (L : Lvs c n t t' ρ y y' Kf) (A : Acc n t t' pr τ e x a) {l j : ℕ} (hl : 1 ≤ l)
    (hj : j ≠ 0) {δ₀ : ℝ} (hδ : 0 < δ₀) {κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * j + 1))) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (δ₀ ≤ (Vd l δ₀ pr a j κ s).2 ∨
        Gd (t (l * j + 1)) (t' (l * j + 1)) (Vd l δ₀ pr a j κ s).1) ∧
      At c (Vd l δ₀ pr a j κ s) (vv c n y l δ₀ pr a j κ s) :=
  by
  obtain ⟨N, hN⟩ := lj hl hj
  have e1 : l * j - 1 = N := by omega
  simp only [Vd, vv, PBw.cat, vq, e1]
  rw [hN] at hκ ⊢
  split_ifs with h
  · have h1 :=
      sgm_pot (p := (a (N + 1) κ, 2 ^ (κ - 1) * δ₀)) (q := (a N (pr N κ), δ₀)) (pot_le hδ _)
        le_rfl (s := 2 * s) ⟨by linarith [hs.1], by linarith⟩
    exact ⟨Or.inl h1, Or.inl ⟨hδ.trans_le h1, rfl⟩⟩
  · push Not at h
    refine ⟨Or.inr (L.gd (by omega) (Nat.le_succ _) (vq_gd L A hκ)), ?_⟩
    rcases hs.2.eq_or_lt with h1 | h1
    · subst h1
      refine Or.inr ⟨by norm_num, ?_⟩
      have :
        dn c (al c n y N (pr N κ)) (a N (pr N κ)) δ₀ (2 * 1 - 1) = al c n y N (pr N κ) := by
        rw [dn, Rl]; norm_num
      rw [this]; exact vq_ld L A hκ
    · have h2 : 0 < (1 - (2 * s - 1)) * δ₀ := mul_pos (by linarith) hδ
      exact Or.inl ⟨h2, by rw [dn, Rl, ite_eq_right (not_le.2 h2)]⟩

/-- the loops -/
lemma ww_ok (L : Lvs c n t t' ρ y y' Kf) (A : Acc n t t' pr τ e x a) {l j : ℕ} (hl : 1 ≤ l)
    {δ₀ : ℝ} (hδ : 0 < δ₀) {κ κ' : ℕ} (hκ : κ ∈ Icc 1 (n (l * j + 1)))
    (hκ' : κ' ∈ Icc 1 (n (l * j + 1))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (δ₀ ≤ ((angs n t t' pr a l δ₀).W j κ κ' s).2 ∨
        Gd (t (l * j + 1)) (t' (l * j + 1)) ((angs n t t' pr a l δ₀).W j κ κ' s).1) ∧
      At c ((angs n t t' pr a l δ₀).W j κ κ' s) (ww c n y l δ₀ pr a j κ κ' s) :=
  by
  simp only [angs, ww]
  by_cases hj : j = 0
  · rw [ite_eq_left hj, ite_eq_left hj]
    have h1 :=
      sgm_pot (p := (a (l * j) κ, 2 ^ (κ - 1) * δ₀)) (q :=
        (a (l * j) κ', 2 ^ (κ' - 1) * δ₀)) (pot_le hδ _) (pot_le hδ _) hs
    exact ⟨Or.inl h1, Or.inl ⟨hδ.trans_le h1, rfl⟩⟩
  · rw [ite_eq_right hj, ite_eq_right hj]
    simp only [PBw.cat]
    split_ifs with h
    · exact vd_ok L A hl hj hδ hκ ⟨by linarith [hs.1], by linarith⟩
    · push Not at h
      exact vd_ok L A hl hj hδ hκ' ⟨by linarith [hs.2], by linarith⟩

/-- **`Rz.Ang.Ok`** -/
theorem angs_ok (F : Fam Kw b c n t t' ρ y) (L : Lvs c n t t' ρ y y' Kf) (hn : StrictMono n)
    (A : Acc n t t' pr τ e x a) {l : ℕ} (hl : 1 ≤ l) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    (angs n t t' pr a l δ₀).Ok n l b δ₀ t t'
    where
  q := cmb_ok F hn A hl hδ
  W _ _ hκ _ hκ' _ _ hs := (ww_ok L A hl hδ hκ hκ' hs).1
  s₀ _ := ⟨by norm_num [angs], by norm_num [angs]⟩
  e _ _ _ := Or.inl le_rfl

/-! ## 3. The paths `E` -/

/--
**The paths `E`**: the fields `E_step`, `E_pth` of `Re.Side`, the condition `Rz.Rlz` for `E` and
`w = ww`, and what is needed for the class
-/
theorem exists_E (L : Lvs c n t t' ρ y y' Kf) (A : Acc n t t' pr τ e x a) {l : ℕ}
    (hl : 1 ≤ l) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ E : ℕ → ℕ → ℝ → ℂ,
      (∀ j,
          ∀ κ,
            1 ≤ κ →
              κ < n (l * j + 1) → ∀ t ∈ Icc (0 : ℝ) 1, E j (κ + 1) t = f c (E j κ t)) ∧
        (∀ j,
            ∀ κ ∈ Icc 1 (n (l * j + 1)),
              ContinuousOn (E j κ) (Icc 0 1) ∧
                E j κ 0 = far c ((cmb l δ₀ pr a).st j κ) ∧
                  E j κ 1 = pt c κ ∧ ∀ t ∈ Ico (0 : ℝ) 1, E j κ t ∉ Pts c (n (l * j + 1))) ∧
          Rlz (angs n t t' pr a l δ₀) c n l t t' y y' E (ww c n y l δ₀ pr a) ∧
            (∀ j,
                EP c (n (l * j + 1)) (t (l * j + 1)) (t' (l * j + 1)) (y (l * j + 1))
                  (y' (l * j + 1)) (a (l * j) 1 + δ₀ * I) (E j 1)) ∧
              ∀ j κ, E j κ = (f c)^[κ - 1] ∘ E j 1 :=
  by
  have one : ∀ j, 1 ∈ Icc 1 (n (l * j + 1)) := fun j => ⟨le_rfl, (L.lv _ (by omega)).hn⟩
  have ha : ∀ j, ∃ k : ℤ, a (l * j) 1 = t (l * j + 1) + k := fun j => by
    obtain ⟨z, hz⟩ := A.eq (l * j) 1 (one j); exact ⟨z, by rw [hz]; simp⟩
  choose β h1 h2 h3 using fun j =>
    exists_ep (L.lv (l * j + 1) (by omega)) (L.val (by omega)) (ha j) hδ
  have hE : ∀ j, (fun κ => (f c)^[κ - 1] ∘ β j) 1 = β j := fun j => rfl
  refine
    ⟨fun j κ => (f c)^[κ - 1] ∘ β j, fun j κ k1 _ s _ => ?_, fun j κ hκ => ?_,
      ⟨fun j κ hκ κ' hκ' _ s hs => (ww_ok L A hl hδ hκ hκ' hs).2, fun j s hs =>
        Or.inl ⟨hδ, h2 j s hs⟩, fun j s hs => h3 j s hs⟩,
      h1, fun j κ => rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, κ = i + 1 := ⟨κ - 1, by omega⟩
    simp only [Function.comp, Nat.add_sub_cancel]; exact Function.iterate_succ_apply' _ _ _
  · have V := L.lv (l * j + 1) (by omega)
    have X := V.dyn
    obtain ⟨i, rfl⟩ : ∃ i, κ = i + 1 := ⟨κ - 1, by have := hκ.1; omega⟩
    have hi : i < n (l * j + 1) := hκ.2
    refine
      ⟨(Pseudo.f_iter_diff c _).continuous.comp_continuousOn (h1 j).1, ?_, ?_, fun s hs =>
        ep_maps V (L.val (by omega)) hi ((h1 j).mem V s hs)⟩
    · obtain ⟨z, hz⟩ := A.eq (l * j) _ hκ
      obtain ⟨k, hk⟩ := ha j
      simp only [Function.comp, Nat.add_sub_cancel] at hz ⊢
      rw [h2 j 0 ⟨le_rfl, by norm_num⟩, mul_zero, zero_mul, add_zero, X.step_iter _ _ _ hδ]
      change _ = Rb c (a (l * j) (i + 1)) (2 ^ (i + 1 - 1) * δ₀)
      have h0 : 0 < 2 ^ i * δ₀ := by positivity
      exact (X.inj _ _ _ _ h0 h0).2 ⟨rfl, z - 2 ^ i * k, by rw [hz, hk]; push_cast; ring⟩
    · simp only [Function.comp, Nat.add_sub_cancel]; rw [(h1 j).2.1, pt_succ]

/--
**the class of `E j κ`**: every path that starts at the same point, goes in angle and potential
into the open sector, and then stays there until it ends at `c`, after `f^(κ-1)`
-/
theorem E_uniq (L : Lvs c n t t' ρ y y' Kf) (A : Acc n t t' pr τ e x a) {l j : ℕ} {δ₀ : ℝ}
    {E₁ β : ℝ → ℂ}
    (h :
      EP c (n (l * j + 1)) (t (l * j + 1)) (t' (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1))
        (a (l * j) 1 + δ₀ * I) E₁)
    (h' :
      EP c (n (l * j + 1)) (t (l * j + 1)) (t' (l * j + 1)) (y (l * j + 1)) (y' (l * j + 1))
        (a (l * j) 1 + δ₀ * I) β)
    {κ : ℕ} (hκ : κ ∈ Icc 1 (n (l * j + 1))) :
    Lnd (Pts c (n (l * j + 1)))ᶜ ((f c)^[κ - 1] ∘ β) ((f c)^[κ - 1] ∘ E₁) :=
  by
  have V := L.lv (l * j + 1) (by omega)
  obtain ⟨z, hz⟩ := A.eq (l * j) 1 ⟨le_rfl, V.hn⟩
  exact
    (h'.lnd V ⟨z, by simp [hz]⟩ h).map (Pseudo.f_iter_diff c _).continuous
      (ep_maps V (L.val (by omega)) (by have := hκ.1; have := hκ.2; omega))

end
end MLC.Pt
