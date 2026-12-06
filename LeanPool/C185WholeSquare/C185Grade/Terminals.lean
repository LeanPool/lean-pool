/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Grade.Fibers

/-!
# Terminals in grade
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter C185Square C185Multi C185Mix C185Collar
open scoped Topology
namespace C185Grade
/-- The lattice site obtained from a square side and its coordinate along that side. -/
def borderSite (N : ℕ) (p : Fin 4 × Fin (N + 1)) : Site N :=
  if p.1 = 0 then (0,p.2) else if p.1=1 then (Fin.last N,p.2)
  else if p.1=2 then (p.2,0) else (p.2,Fin.last N)
/-- The blocks containing at least one site on the boundary of the square. -/
def terminal {N : ℕ} (C : Finset (Column N)) := Finset.univ.image (blockID C ∘ borderSite N)
theorem terminal_count {N : ℕ} (C : Finset (Column N)) : (terminal C).card ≤ 4*(N+1) := by
  apply Finset.card_image_le.trans_eq; simp
theorem terminal_spec {N : ℕ} (C : Finset (Column N)) (j : BlockID N) :
    j∈terminal C ↔ ∃ v : Vert C j, v.val.1=0 ∨ v.val.1=Fin.last N ∨
      v.val.2=0 ∨ v.val.2=Fin.last N := by
  constructor
  · intro h; obtain ⟨⟨a,b⟩,_,eq⟩ := Finset.mem_image.mp h
    refine ⟨⟨borderSite N (a,b),eq⟩,?_⟩; fin_cases a <;> simp [borderSite]
  · rintro ⟨⟨⟨x,y⟩,eq⟩,h⟩
    rcases h with h|h|h|h <;> dsimp only at h
    · subst x; exact Finset.mem_image.mpr ⟨(0,y),Finset.mem_univ _,by simpa [borderSite] using eq⟩
    · subst x; exact Finset.mem_image.mpr ⟨(1,y),Finset.mem_univ _,by simpa [borderSite] using eq⟩
    · subst y; exact Finset.mem_image.mpr ⟨(2,x),Finset.mem_univ _,by simpa [borderSite] using eq⟩
    · subst y; exact Finset.mem_image.mpr ⟨(3,x),Finset.mem_univ _,by simpa [borderSite] using eq⟩

/-- Total variation error from retaining the complement of `S` and redrawing `S`. -/
def redrawLoss {N : ℕ} (C : Finset (Column N)) (S : Finset (BlockID N)) (μ ν : Measure ℝ) (s : ℝ) :=
  C185Poisson.tv (fun v : BlockWords C => (grid N ν).real (box C Finset.univ s v))
    (law ((grid N ν).prod (grid N μ)) (fun z => assembleWords C S s (portion C Sᶜ (squareField
      N s z.1)) z.2))

theorem terminal_budget (q : ℕ) (hq : 21 ≤ q)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t) (M : RunsMatch ν μ
      b c) :
    ∃ A : ℝ, 0≤A ∧ ∀ N (s : ℝ), 0<s → s≤1 → s≤r → s≤t →
      let C := columns N q hq
      ∀ S ⊆ terminal C, redrawLoss C S μ ν s ≤ (N+1 : ℝ)*(A*s^4) := by
  obtain ⟨A,hA,f⟩ := fixed_path_tv (4*q+80) K H M
  refine ⟨4*A,by positivity,?_⟩
  intro N s hs h1 hr ht C S hS
  have e := (le_abs_self _).trans (f s hs h1 ht hr)
  apply (physical_stub_cost C S μ ν s).trans
  calc
    _ ≤ ∑ _i ∈ S, A*s^4 := Finset.sum_le_sum fun j _ =>
      (fiber_contract C j _ (rail_fits N q hq j) ν μ s).trans e
    _ = (S.card : ℝ) * (A*s^4) := by simp
    _ ≤ (4*(N+1 : ℝ))*(A*s^4) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast ((Finset.card_le_card hS).trans (terminal_count C))
    _ = _ := by ring

theorem terminal_vanishes (q : ℕ) (hq : 21 ≤ q)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t) (M : RunsMatch ν μ b c)
    {s : ℕ → ℝ} {B : ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 < s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    Tendsto (fun N => let C := columns N q hq; redrawLoss C (terminal C) μ ν (s N)) atTop (𝓝 0)
      := by
  obtain ⟨A,_,bound⟩ := terminal_budget q hq H K M
  have limit : Tendsto (fun N : ℕ => (N+1:ℝ)*(A*(s N)^4)) atTop (𝓝 0) := by
    have h := (((hB.mul (hs.pow 2)).add (hs.pow 4)).mul_const A)
    simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),mul_zero,add_zero,
      zero_mul] at h
    apply h.congr' (Eventually.of_forall fun N => ?_); ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
  · exact Eventually.of_forall fun _ => div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)
  · filter_upwards [hp,hs.eventually_lt_const zero_lt_one,hs.eventually_lt_const H.radius,
      hs.eventually_lt_const K.radius] with N h h1 hr ht
    exact bound N _ h h1.le hr.le ht.le _ (by rfl)
end C185Grade
