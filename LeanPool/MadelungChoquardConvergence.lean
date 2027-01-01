/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.MadelungChoquardConvergence.NativeMomentum
public import LeanPool.MadelungChoquardConvergence.ContinuumStress
public import LeanPool.MadelungChoquardConvergence.MovingChoquardConvergence
public import LeanPool.MadelungChoquardConvergence.TauCetiMovingPotential

/-!
# Madelung dynamics and moving Choquard convergence on a cubic lattice

Source: url:https://github.com/gpartin/LeanMadelungDerivation/tree/6bccaa6d2096b5b45ddb7fbe34dbb6535e8d8635
Authors: G. D. Partin
Status: verified
Main declarations: `C19Madelung.Launch.live_local_momentum_balance`,
  `C19Madelung.MatterJet.stress_madelung`, `C19Madelung.exists_live_moving_choquard`,
  `C19Madelung.exists_live_moving_newtonian_kernel`
Tags: mathematical-physics, lattice-field-theory, continuum-limit
MSC: 35Q55, 35Q40
-/

/-
Madelung upstream source at eacf6f95195daccc10d4af3facb399c3d68647b4
https://github.com/gpartin/LeanMadelungDerivation/tree/6bccaa6d2096b5b45ddb7fbe34dbb6535e8d8635

MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
