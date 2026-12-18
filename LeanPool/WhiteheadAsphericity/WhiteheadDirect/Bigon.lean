/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Pause

/-!
# A parametrized bigon

Centre the bottom edge of the characteristic square at the origin
and scale its horizontal coordinate to [-1,1]. At radius t the second
parameter traverses the left, top and right sides of the rectangle
[-t,t] × [0,t]. Only the side at radius zero collapses.
-/

@[expose] public section

open Set Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Bigon
open Rose

/-- Coordinates on the three sides of the unit rectangle. -/
def X (s : I) : ℝ := max (-1) (min (4 * (s : ℝ) - 2) 1)
/-- The vertical height of the bigon path, vanishing at the two ends. -/
def Y (s : I) : ℝ := min 1 (min (4 * (s : ℝ)) (4 - 4 * (s : ℝ)))

private theorem first (s : I) (h : 4 * (s : ℝ) ≤ 1) :
    X s = -1 ∧ Y s = 4 * (s : ℝ) := by
  unfold X Y
  rw [min_eq_left (by linarith : 4 * (s : ℝ) - 2 ≤ 1), max_eq_left (by linarith),
    min_eq_left (by linarith : 4 * (s : ℝ) ≤ 4 - 4 * (s : ℝ)),min_eq_right h]
  exact ⟨rfl,rfl⟩

private theorem middle (s : I) (h : 1 ≤ 4 * (s : ℝ)) (k : 4 * (s : ℝ) ≤ 3) :
    X s = 4 * (s : ℝ) - 2 ∧ Y s = 1 := by
  unfold X Y
  rw [min_eq_left (by linarith : 4 * (s : ℝ) - 2 ≤ 1),max_eq_right (by linarith),
    min_eq_left (le_min h (by linarith))]
  exact ⟨rfl,rfl⟩

private theorem last (s : I) (h : 3 ≤ 4 * (s : ℝ)) :
    X s = 1 ∧ Y s = 4 - 4 * (s : ℝ) := by
  unfold X Y
  rw [min_eq_right (by linarith : 1 ≤ 4 * (s : ℝ) - 2),max_eq_right (by norm_num),
    min_eq_right (by linarith : 4 - 4 * (s : ℝ) ≤ 4 * (s : ℝ)),min_eq_right (by linarith)]
  exact ⟨rfl,rfl⟩

private theorem rim (s : I) : max |X s| (Y s) = 1 := by
  rcases le_total (4 * (s : ℝ)) 1 with h|h
  · rw [(first s h).1,(first s h).2,abs_neg,abs_one,max_eq_left h]
  rcases le_total (4 * (s : ℝ)) 3 with k|k
  · rw [(middle s h k).1,(middle s h k).2,max_eq_right]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [(last s k).1,(last s k).2,abs_one,max_eq_left (by linarith)]

private theorem recover (s : I) : 4 * (s : ℝ) = 2 + X s * (2 - Y s) := by
  rcases le_total (4 * (s : ℝ)) 1 with h|h
  · rw [(first s h).1,(first s h).2]; ring
  rcases le_total (4 * (s : ℝ)) 3 with k|k
  · rw [(middle s h k).1,(middle s h k).2]; ring
  · rw [(last s k).1,(last s k).2]; ring

private theorem cover (x y : ℝ) (hy : 0 ≤ y) (hr : max |x| y = 1) :
    ∃ s : I, X s = x ∧ Y s = y := by
  rcases max_eq_iff.mp hr with ⟨hx,h⟩|⟨he,h⟩
  · rw [hx] at h
    rcases (abs_eq zero_le_one).mp hx with rfl|rfl
    · let s : I := ⟨(4-y)/4,by constructor <;> linarith⟩
      have hs : 4 * (s : ℝ) = 4-y := by dsimp [s]; ring
      obtain ⟨ha,hb⟩ := last s (by linarith)
      exact ⟨s,ha,by rw [hb,hs]; ring⟩
    · let s : I := ⟨y/4,by constructor <;> linarith⟩
      have hs : 4 * (s : ℝ) = y := by dsimp [s]; ring
      obtain ⟨ha,hb⟩ := first s (by linarith)
      exact ⟨s,ha,hb.trans hs⟩
  · obtain ⟨hl,hu⟩ := abs_le.mp h
    let s : I := ⟨(x+2)/4,by constructor <;> linarith⟩
    have hs : 4 * (s : ℝ) = x+2 := by dsimp [s]; ring
    obtain ⟨ha,hb⟩ := middle s (by linarith) (by linarith)
    exact ⟨s,by linarith,hb.trans he.symm⟩

/-- The horizontal square coordinate of the characteristic bigon map. -/
def hor (t s : I) : I := ⟨(1 + (t : ℝ) * X s)/2,by
  have hx : |X s| ≤ 1 := (le_max_left _ _).trans_eq (rim s)
  have he : |(t : ℝ) * X s| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans hx
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> linarith⟩

/-- The vertical square coordinate of the characteristic bigon map. -/
def ver (t s : I) : I := ⟨(t : ℝ) * Y s,by
  have hy : 0 ≤ Y s := by
    have := s.property.1
    have := s.property.2
    exact le_min zero_le_one (le_min (by linarith) (by linarith))
  exact ⟨mul_nonneg t.property.1 hy,
    (mul_le_of_le_one_left hy t.property.2).trans ((le_max_right _ _).trans_eq (rim s))⟩⟩

/-- The characteristic map of the bigon into the coordinate disk. -/
def bend : C(I × I,Disk 2) :=
  TwoSphere.pack.comp ⟨fun z i => if i = 0 then hor z.1 z.2 else ver z.1 z.2,by
    apply continuous_pi
    intro i
    by_cases h : i = 0
    · simp only [h,ite_true]
      unfold hor X
      apply Continuous.subtype_mk
      fun_prop
    · simp only [h,ite_false]
      unfold ver Y
      apply Continuous.subtype_mk
      fun_prop⟩

private theorem bend_eq (t s : I) : bend (t,s) = square (hor t s) (ver t s) := rfl

private theorem bend_x (t s : I) : 2 * (U (bend (t,s)) : ℝ) - 1 = (t : ℝ) * X s := by
  rw [bend_eq,Pause.horizontal]
  dsimp [hor]
  ring

private theorem bend_y (t s : I) : (Vt (bend (t,s)) : ℝ) = (t : ℝ) * Y s := by
  rw [bend_eq,Pause.vertical]
  rfl

/-- The radial coordinate used to pull back the bigon deformation. -/
def clock : C(Disk 2,I) :=
  ⟨fun z => ⟨max |2 * (U z : ℝ) - 1| (Vt z : ℝ),by
    have := (U z).property.1
    have := (U z).property.2
    exact ⟨(abs_nonneg _).trans (le_max_left _ _),
      max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (Vt z).property.2⟩⟩,by
    apply Continuous.subtype_mk
    exact ((continuous_const.mul (continuous_subtype_val.comp continuous_U)).sub
      continuous_const).abs.max (continuous_subtype_val.comp continuous_Vt)⟩

theorem clock_bend (t s : I) : clock (bend (t,s)) = t := by
  apply Subtype.ext
  change max |2 * (U (bend (t,s)) : ℝ) - 1| (Vt (bend (t,s)) : ℝ) = (t : ℝ)
  rw [bend_x,bend_y,abs_mul,abs_of_nonneg t.property.1,← mul_max_of_nonneg _ _ t.property.1,
    rim,mul_one]

private theorem eq_of_xy (z w : Disk 2)
    (hx : 2 * (U z : ℝ) - 1 = 2 * (U w : ℝ) - 1)
    (hy : (Vt z : ℝ) = (Vt w : ℝ)) : z = w :=
  (square_uv z).symm.trans ((congrArg₂ square (Subtype.ext (by linarith : (U z : ℝ) = U w))
    (Subtype.ext hy)).trans (square_uv w))

theorem onto : Function.Surjective bend := by
  intro z
  let x := 2 * (U z : ℝ) - 1
  let y := (Vt z : ℝ)
  let t := clock z
  have ht : max |x| y = (t : ℝ) := rfl
  have hy : 0 ≤ y := (Vt z).property.1
  have hit : ∃ s : I, (t : ℝ) * X s = x ∧ (t : ℝ) * Y s = y := by
    rcases t.property.1.eq_or_lt with h|h
    · have h₁ : |x| ≤ 0 := (le_max_left _ _).trans_eq (ht.trans h.symm)
      have h₂ : y ≤ 0 := (le_max_right _ _).trans_eq (ht.trans h.symm)
      exact ⟨0,by rw [← h,zero_mul,abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _))],
        by rw [← h,zero_mul]; exact le_antisymm hy h₂⟩
    · have hr : max |x / (t : ℝ)| (y / (t : ℝ)) = 1 := by
        rw [abs_div,abs_of_nonneg h.le,max_div_div_right h.le,ht,div_self h.ne']
      obtain ⟨s,hx,hs⟩ := cover _ _ (div_nonneg hy h.le) hr
      exact ⟨s,by rw [hx,mul_div_cancel₀ _ h.ne'],by rw [hs,mul_div_cancel₀ _ h.ne']⟩
  obtain ⟨s,hx,hs⟩ := hit
  exact ⟨(t,s),eq_of_xy _ _ ((bend_x t s).trans hx) ((bend_y t s).trans hs)⟩

theorem fibre (x y : I × I) (h : bend x = bend y) :
    x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2) := by
  rcases x with ⟨t,s⟩
  rcases y with ⟨u,r⟩
  have he := congrArg clock h
  rw [clock_bend,clock_bend] at he
  subst u
  refine ⟨rfl,or_iff_not_imp_left.mpr fun hn => ?_⟩
  have ht : (t : ℝ) ≠ 0 := (show 0 < (t : ℝ) from unitInterval.pos_iff_ne_zero.mpr hn).ne'
  have hx : X s = X r := by
    apply mul_left_cancel₀ ht
    rw [← bend_x,h,bend_x]
  have hy : Y s = Y r := by
    apply mul_left_cancel₀ ht
    rw [← bend_y,h,bend_y]
  have eq := recover s
  rw [hx,hy,← recover] at eq
  exact Subtype.ext (by linarith : (s : ℝ) = r)

theorem left (t s : I) (h : 2 * (s : ℝ) = 1 - (t : ℝ)) :
    bend (t,0) = square s 0 := by
  apply eq_of_xy
  · rw [bend_x,Pause.horizontal,(first 0 (by simp)).1]
    linarith
  · rw [bend_y,Pause.vertical,(first 0 (by simp)).2]
    simp

theorem right (t s : I) (h : 2 * (s : ℝ) = 1 + (t : ℝ)) :
    bend (t,1) = square s 0 := by
  apply eq_of_xy
  · rw [bend_x,Pause.horizontal,(last 1 (by norm_num)).1]
    linarith
  · rw [bend_y,Pause.vertical,(last 1 (by norm_num)).2]
    norm_num

theorem zero (s : I) : bend (0,s) = bend (0,0) := by
  apply eq_of_xy <;> simp only [bend_x,bend_y,Set.Icc.coe_zero,zero_mul]

theorem clock_side (u v : I) (h : u = 0 ∨ u = 1 ∨ v = 1) :
    clock (square u v) = 1 := by
  apply Subtype.ext
  change max |2 * (U (square u v) : ℝ) - 1| (Vt (square u v) : ℝ) = ((1 : I) : ℝ)
  rw [Pause.horizontal,Pause.vertical,Set.Icc.coe_one]
  rcases h with rfl|rfl|rfl
  · simpa using max_eq_left v.property.2
  · norm_num [max_eq_left v.property.2]
  · have := u.property.1
    have := u.property.2
    rw [Set.Icc.coe_one,max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]

theorem one (s : I) :
    ∃ u v : I, bend (1,s) = square u v ∧ (u = 0 ∨ u = 1 ∨ v = 1) := by
  let z := bend (1,s)
  refine ⟨U z,Vt z,(square_uv z).symm,?_⟩
  have hr : max |2 * (U z : ℝ) - 1| (Vt z : ℝ) = 1 :=
    congrArg Subtype.val (clock_bend 1 s)
  rcases max_eq_iff.mp hr with ⟨hx,_⟩|⟨hy,_⟩
  · rcases (abs_eq zero_le_one).mp hx with h|h
    · exact .inr (.inl (Subtype.ext (by linarith : (U z : ℝ) = 1)))
    · exact .inl (Subtype.ext (by linarith : (U z : ℝ) = 0))
  · exact .inr (.inr (Subtype.ext hy))

end WhiteheadDirect.Bigon
