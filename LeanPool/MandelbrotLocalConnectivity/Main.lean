/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RzL
public import LeanPool.MandelbrotLocalConnectivity.WzK
public import LeanPool.MandelbrotLocalConnectivity.WuG
public import LeanPool.MandelbrotLocalConnectivity.WvR
public import LeanPool.MandelbrotLocalConnectivity.WxJ
public import LeanPool.MandelbrotLocalConnectivity.Wr5K

/-! # The Mandelbrot set is locally connected -/

public section

namespace MLC

/-- the wave argument -/
theorem waveBd : Wd.WaveBd := by
  refine Wv.waveBd_of (Wv.waveArcs_of ?_ ?_ ?_ ?_ ?_)
  · intros; apply Wv.overW; exact Wv.waveLem
  · intros; exact Wv.gapEx
  · intros; exact Wv.endPos
  · intros; exact Wr5.case1
  · intros; exact Wz.case2

/-- **The Mandelbrot set is locally connected.** -/
theorem mlc_unconditional : LocallyConnectedSpace M := Bus.mlc_of_wave waveBd

end MLC
