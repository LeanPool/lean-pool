/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic

/-! Passage from the vertex bounds of m:window to window heights and edge confinement. -/

public section

open Filter Set
open scoped Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem typA_mem_window_of_vertex (μ : PtNorm 1) (t r h b : ℝ) (L d : ℕ) (o : Site)
    (hr : 0 < r) (s : ℤ) {c : ℕ}
    (hc : (c : ℤ) = (o.1 : ℤ) + s * ⌊h * r / L⌋₊) {y : ℤ}
    (hy : |scaledY μ t (siteVertex L d o) r (cutSite L c y)| ≤ b) :
    y ∈ windowHeights t L d o r h b (scaleW μ r t) s := by
  have hw := scaleW_pos μ hr t
  rw [scaledY, abs_div, abs_of_pos hw, div_le_iff₀ hw] at hy
  change |relHeight t (siteVertex L d o) (_, _)| ≤ b * scaleW μ r t
  rw [← hc]
  simp only [relHeight, lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_zero] at hy ⊢
  exact hy

private theorem typA_vertex_time (L d : ℕ) (o : Site) (r h : ℝ) (hr : 0 < r)
    {s : ℕ} (hs : (s : ℝ) * L ≤ h * r) (ho : s ≤ o.1)
    {v : Vertex 1} (h₁ : ((o.1 - s : ℕ) : ℤ) * L ≤ v.1)
    (h₂ : v.1 ≤ ((o.1 + s : ℕ) : ℤ) * L) :
    |scaledU (siteVertex L d o) r v| ≤ h := by
  rw [scaledU, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  apply abs_le.mpr
  push_cast
  have h₁' : ((o.1 : ℝ) - s) * L ≤ v.1 := by
    exact_mod_cast (show ((o.1 : ℤ) - s) * L ≤ v.1 by simpa only [Int.ofNat_sub ho] using h₁)
  have h₂' : (v.1 : ℝ) ≤ ((o.1 : ℝ) + s) * L := by exact_mod_cast h₂
  simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
  change -(h * r) ≤ (v.1 : ℝ) - (o.1 : ℝ) * L ∧
    (v.1 : ℝ) - (o.1 : ℝ) * L ≤ h * r
  constructor <;> linarith only [h₁', h₂', hs]

private theorem typA_midpoint_bound (μ : PtNorm 1) (t r D : ℝ) (o : Vertex 1) (hr : 0 < r)
    {x y : Vertex 1} (dart : (latticeGraph 1).Dart) (hx : dart.fst = x) (hy : dart.snd = y)
    (h₁ : |scaledY μ t o r x| < D / 2) (h₂ : |scaledY μ t o r y| < D / 2) :
    |relHeight t o (edgeMidpoint ⟨dart.edge, dart.edge_mem⟩)| < D / 2 * scaleW μ r t := by
  have hw := scaleW_pos μ hr t
  rw [scaledY, abs_div, abs_of_pos hw, div_lt_iff₀ hw] at h₁ h₂
  have he : relHeight t o (edgeMidpoint ⟨dart.edge, dart.edge_mem⟩) =
      (lineOffset t 0 (x - o) + lineOffset t 0 (y - o)) / 2 := by
    change relHeight t o ((((dart.fst.1 + dart.snd.1 : ℤ) : ℝ) / 2),
      (((dart.fst.2 0 + dart.snd.2 0 : ℤ) : ℝ) / 2)) = _
    simp only [hx, hy, relHeight, lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Int.cast_sub, Int.cast_add, sub_zero]
    ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (abs_add_le ..).trans_lt (by linarith only [h₁, h₂])

/-- Vertex confinement across the two window cuts implies the original sample's short-option
confinement, including the edge midpoint bound on the central modified layer. -/
theorem typA_shortConfined_of_vertex (μ : PtNorm 1) (t r h b D : ℝ) (L d : ℕ)
    (pr : LayerProblem) (bL : ℝ) (o : Site) (ω : RSample)
    (hL : 1 ≤ L) (hr : 0 < r) (hbD : b < D / 2)
    (ho : ⌊h * r / L⌋₊ ≤ o.1) (hspos : 1 ≤ ⌊h * r / L⌋₊)
    (hcap : o.1 + ⌊h * r / L⌋₊ ≤ pr.m)
    (hbound : ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
      ∀ W : OptionWalk L d pr.m o.1 κ, IsShortOption μ t L d pr bL J (primaryField ω) (auxField ω) W
      →
      ∀ v ∈ W.pre.support ++ W.mid.support ++ W.post.support,
        |scaledU (siteVertex L d o) r v| ≤ h → |scaledY μ t (siteVertex L d o) r v| ≤ b) :
    ShortConfined μ t L d pr bL o (o.1 - ⌊h * r / L⌋₊) (o.1 + ⌊h * r / L⌋₊)
      (windowHeights t L d o r h b (scaleW μ r t) (-1))
      (windowHeights t L d o r h b (scaleW μ r t) 1)
      {e | |relHeight t (siteVertex L d o) (edgeMidpoint e)| < D / 2 * scaleW μ r t} ω := by
  intro J κ hκ W hW
  let s : ℕ := ⌊h * r / L⌋₊
  let a := o.1 - s
  let c := o.1 + s
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hfloor : (s : ℝ) * L ≤ h * r := by
    apply (le_div_iff₀ hL').mp
    have hs : 0 < s := lt_of_lt_of_le Nat.zero_lt_one hspos
    exact Nat.floor_le (Nat.floor_pos.mp hs |>.trans' (by norm_num))
  have ha : a ≤ o.1 := Nat.sub_le ..
  have hc : o.1 + 1 ≤ c := Nat.add_le_add_left hspos _
  have hab : a ≤ c := ha.trans (Nat.le_add_right ..)
  have hh (v : Vertex 1) (hv : v ∈ W.pre.support ++ W.mid.support ++ W.post.support)
      (ha' : (a : ℤ) * L ≤ v.1) (hc' : v.1 ≤ (c : ℤ) * L) :=
    hbound J κ hκ W hW v hv (typA_vertex_time L d o r h hr hfloor ho ha' hc')
  refine ⟨?_, ?_, ?_⟩
  · rw [OptionWalk.cutHeight, ite_eq_left ha]
    apply typA_mem_window_of_vertex μ t r h b L d o hr (-1) (c := a)
    · simp only [a, s, Int.ofNat_sub ho, neg_one_mul, sub_eq_add_neg]
    · apply hh
      · exact List.mem_append_left _ (List.mem_append_left _ (compact_walkCutHeight_mem_support hL
          (by positivity) (by exact_mod_cast ha) W.pre W.pre_layered))
      · rfl
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (by positivity)
  · rw [OptionWalk.cutHeight, ite_eq_right (show ¬c ≤ o.1 by omega)]
    apply typA_mem_window_of_vertex μ t r h b L d o hr 1 (c := c)
    · simp only [c, s, Nat.cast_add, one_mul]
    · apply hh
      · exact List.mem_append_right _ (compact_walkCutHeight_mem_support hL
          (by exact_mod_cast hc) (by exact_mod_cast hcap) W.post W.post_layered)
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (by positivity)
      · rfl
  have edge {u v : Vertex 1} {a' c' : ℤ} (p : (latticeGraph 1).Walk u v)
      (hp : IsLayeredWalk L a' c' p) (hsub : p.support ⊆ W.pre.support ++ W.mid.support ++
      W.post.support)
      (e : (latticeGraph 1).Dart) (he : e ∈ p.darts)
      (hae : (a : ℤ) ≤ layerOf L ⟨e.edge, e.edge_mem⟩)
      (hce : layerOf L ⟨e.edge, e.edge_mem⟩ < (c : ℤ)) :
      |relHeight t (siteVertex L d o) (edgeMidpoint ⟨e.edge, e.edge_mem⟩)| < D / 2 * scaleW μ r t :=
      by
    have hstrip := (inLayer_iff_mem_stripEdgeSet hL _ _).mp ⟨(hp.1 e he).1, rfl⟩
    have hend (w : Vertex 1) (hw : w ∈ s(e.fst, e.snd)) (hmem : w ∈ p.support) :
        |scaledY μ t (siteVertex L d o) r w| < D / 2 := by
      obtain ⟨hlo, hhi⟩ := hstrip.1 w hw
      exact (hh w (hsub hmem)
        ((mul_le_mul_of_nonneg_right hae (by positivity)).trans hlo)
        (hhi.trans (mul_le_mul_of_nonneg_right (by omega) (by positivity)))).trans_lt hbD
    exact typA_midpoint_bound μ t r D _ hr e rfl rfl
      (hend _ (Sym2.mem_mk_left _ _) (p.dart_fst_mem_support_of_mem_darts he))
      (hend _ (Sym2.mem_mk_right _ _) (p.dart_snd_mem_support_of_mem_darts he))
  refine ⟨?_, ?_, ?_⟩
  · intro e he h
    exact edge W.pre W.pre_layered (fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx))
      e he h ((W.pre_layered.1 e he).2.2.trans_le (by exact_mod_cast (Nat.le_add_right o.1 s)))
  · intro e he
    exact edge W.mid W.mid_layered (fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx))
      e he ((show (a : ℤ) ≤ o.1 by exact_mod_cast ha).trans (W.mid_layered.1 e he).2.1)
        ((W.mid_layered.1 e he).2.2.trans_le (by exact_mod_cast hc))
  · intro e he h
    exact edge W.post W.post_layered (fun _ hx => List.mem_append_right _ hx)
      e he ((show (a : ℤ) ≤ (o.1 : ℤ) + 1 by exact_mod_cast (ha.trans (Nat.le_succ _))).trans
        (W.post_layered.1 e he).2.1) h

/-- The window at the second site is the translate of the first window by the vertical component
of the site shift. -/
theorem typA_windowHeights_image (t r h b W : ℝ) (L d : ℕ) (o ō : Site) (σ : ℤ) :
    (fun y : ℤ => y + (ō.2 - o.2) * d) '' windowHeights t L d o r h b W σ =
      windowHeights t L d ō r h b W σ := by
  let v : ℤ := (ō.2 - o.2) * d
  have he (y : ℤ) :
      y ∈ windowHeights t L d o r h b W σ ↔ y + v ∈ windowHeights t L d ō r h b W σ := by
    unfold windowHeights
    simp only [mem_ofPred_eq, relHeight, siteVertex, cutSite, vtx, v, Int.cast_mul, Int.cast_add,
      Int.cast_sub, Int.cast_natCast]
    rw [show (y : ℝ) + ((ō.2 : ℝ) - o.2) * d - (ō.2 : ℝ) * d = (y : ℝ) - (o.2 : ℝ) * d by ring,
      show ((ō.1 : ℝ) + σ * (⌊h * r / L⌋₊ : ℕ)) * L - (ō.1 : ℝ) * L =
        ((o.1 : ℝ) + σ * (⌊h * r / L⌋₊ : ℕ)) * L - (o.1 : ℝ) * L by ring]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (he z).mp hz
  · intro hy
    refine ⟨y - v, (he (y - v)).mpr ?_, sub_add_cancel y v⟩
    simpa only [sub_add_cancel] using hy

private theorem typA_edgeMidpoint_shift (a : Vertex 1) (e : Edge 1) :
    edgeMidpoint (edgeShift a e) =
      ((edgeMidpoint e).1 + (a.1 : ℝ), (edgeMidpoint e).2 + (a.2 0 : ℝ)) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change ((((x.1 + a.1 + (y.1 + a.1) : ℤ) : ℝ) / 2),
        (((x.2 0 + a.2 0 + (y.2 0 + a.2 0) : ℤ) : ℝ) / 2)) =
      ((((x.1 + y.1 : ℤ) : ℝ) / 2) + a.1, (((x.2 0 + y.2 0 : ℤ) : ℝ) / 2) + a.2 0)
    apply Prod.ext <;> push_cast <;> ring

/-- Translating the edge strip at the first site gives the same strip at the second site. -/
theorem typA_strip_image (t D W : ℝ) (L d : ℕ) (o ō : Site) :
    edgeShift (siteShift L d o ō) '' {e | |relHeight t (siteVertex L d o) (edgeMidpoint e)| < D / 2
    * W} =
      {e | |relHeight t (siteVertex L d ō) (edgeMidpoint e)| < D / 2 * W} := by
  let f := edgeShift (siteShift L d o ō)
  ext e
  obtain ⟨e, rfl⟩ := f.surjective e
  change f e ∈ (f : Edge 1 → Edge 1) '' {e | |relHeight t (siteVertex L d o) (edgeMidpoint e)| < D /
  2 * W} ↔ _
  have hmem {S : Set (Edge 1)} : f e ∈ f '' S ↔ e ∈ S := by
    constructor
    · rintro ⟨x, hx, hxe⟩
      exact f.injective hxe ▸ hx
    · intro he
      exact ⟨e, he, rfl⟩
  rw [hmem]
  change |relHeight t (siteVertex L d o) (edgeMidpoint e)| < _ ↔
    |relHeight t (siteVertex L d ō) (edgeMidpoint (edgeShift (siteShift L d o ō) e))| < _
  rw [typA_edgeMidpoint_shift]
  have h : relHeight t (siteVertex L d ō)
      ((edgeMidpoint e).1 + ((siteShift L d o ō).1 : ℝ),
        (edgeMidpoint e).2 + ((siteShift L d o ō).2 0 : ℝ)) =
      relHeight t (siteVertex L d o) (edgeMidpoint e) := by
    simp only [relHeight, siteVertex, siteShift, cutSite, vtx, Int.cast_mul, Int.cast_sub,
    Int.cast_natCast]
    ring
  rw [h]

/-- The window error in m:window is at most `b`, uniformly over radii with polynomial
separation from the layer scale. The positive window threshold is fixed before `h`. -/
theorem typA_window_error (h₀ b CZ B' a g : ℝ)
    (hh₀ : 0 < h₀) (hb : 0 < b) (hCZ : 0 < CZ) (ha : 0 < a) (hg : 0 < g) :
    ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, 0 < h → h ≤ hbar →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ r V W : ℝ,
      let L : ℝ := (k : ℝ) ^ 19
      let n : ℝ := (k : ℝ) ^ 20
      n ^ a ≤ r / L → 0 ≤ V → g * (r / L) ^ (1 / 5 : ℝ) * V ≤ W → 0 < W →
      1 ≤ ⌊h * r / L⌋₊ ∧
        n ^ (-(h₀ / 2)) + CZ * (2 * h + L / r) ^ (1 / 20 : ℝ) +
          Real.log n ^ B' * V / W ≤ b := by
  let d := b / (3 * CZ)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d ^ (20 : ℕ) / 3, by positivity, ?_⟩
  intro h hh hhbar
  have ha' : 0 < a / 5 := by positivity
  obtain ⟨K, hK⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    ((tendsto_rpow_atTop ha).eventually_ge_atTop (1 / h) |>.and
      ((tendsto_rpow_neg_atTop (half_pos hh₀)).eventually (gt_mem_nhds (show (0 : ℝ) < b / 3 by
      positivity))) |>.and
      (repair_eventually_log_rpow_le B' ha' (show 0 < (b / 3) * g by positivity)))
  refine ⟨max 2 K, fun k hk r V W => ?_⟩
  dsimp only
  intro hr hV hVW hW
  obtain ⟨⟨hlarge, hnsmall⟩, hlog⟩ := hK k ((le_max_right ..).trans hk)
  let n : ℝ := (k : ℝ) ^ 20
  let L : ℝ := (k : ℝ) ^ 19
  have hkpos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) ((le_max_left ..).trans hk)
  have hn : 0 < n := by dsimp [n]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hrL : 1 / h ≤ r / L := hlarge.trans hr
  have hrpos : 0 < r := (div_pos_iff_of_pos_right hL).mp ((by positivity : 0 < 1 / h).trans_le hrL)
  have hge : 1 ≤ h * r / L := by
    rw [mul_div_assoc]
    exact (div_le_iff₀ hh).mp hrL |>.trans_eq (mul_comm ..)
  have hsmall : L / r ≤ h := by
    apply (div_le_iff₀ hrpos).mpr
    simpa only [one_mul] using (le_div_iff₀ hL).mp hge
  refine ⟨(Nat.le_floor_iff (by positivity)).mpr (by simpa only [Nat.cast_one, Nat.cast_pow, L]
  using hge), ?_⟩
  have ht : CZ * (2 * h + L / r) ^ (1 / 20 : ℝ) ≤ b / 3 := by
    have hh' : 2 * h + L / r ≤ d ^ 20 := by
      change h ≤ d ^ 20 / 3 at hhbar
      linarith only [hhbar, hsmall]
    have hb' : (d ^ (20 : ℕ)) ^ (1 / 20 : ℝ) = d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
      norm_num
    calc
      _ ≤ CZ * (d ^ (20 : ℕ)) ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh' (by norm_num)) hCZ.le
      _ = b / 3 := by rw [hb']; dsimp [d]; field_simp
  have hratio : n ^ (a / 5) ≤ (r / L) ^ (1 / 5 : ℝ) := by
    rw [div_eq_mul_inv a, ← one_div (5 : ℝ), Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow (by positivity) hr (by norm_num)
  have hrepair : Real.log n ^ B' * V / W ≤ b / 3 := by
    apply (div_le_iff₀ hW).mpr
    calc
      _ ≤ ((b / 3) * g * n ^ (a / 5)) * V := mul_le_mul_of_nonneg_right hlog hV
      _ ≤ ((b / 3) * g * (r / L) ^ (1 / 5 : ℝ)) * V := by
        gcongr
      _ = (b / 3) * (g * (r / L) ^ (1 / 5 : ℝ) * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hVW (by positivity)
  have hpower : n ^ (-(h₀ / 2)) ≤ b / 3 := (show n ^ (-(h₀ / 2)) < b / 3 from hnsmall).le
  linarith only [hpower, ht, hrepair]

end FPPCurvature
