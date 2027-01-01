/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardLiveConvergence
public import LeanPool.SchrodingerPoissonConvergence.StandingPhaseReadoutLimit
public import LeanPool.SchrodingerPoissonConvergence.TauCetiRadialPotential

/-!
# Standing Schrödinger–Poisson convergence on a cubic lattice

Source: url:https://github.com/gpartin/LeanSchrodingerPoissonDerivation/tree/c3f32afee05230e9efe7eefd585f81a0fec39e6e
Authors: G. D. Partin
Status: verified
Main declarations: `C19SchrodingerPoisson.choquard_live_slow_time_convergence`,
  `C19SchrodingerPoisson.standing_uniform_error_tends_to_zero`,
  `C19SchrodingerPoisson.standing_radial_newtonian_kernel`,
  `C19SchrodingerPoisson.choquard_native_newtonian_kernel`
Tags: mathematical-physics, lattice-field-theory, continuum-limit
MSC: 35Q55, 35Q40
-/

/-
Schrödinger–Poisson upstream source at c3f32afee05230e9efe7eefd585f81a0fec39e6e
https://github.com/gpartin/LeanSchrodingerPoissonDerivation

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

/-
Vendored mass-shell source at 27c3d0b032cb0b7c6a372ef8279217545df042cf
https://github.com/gpartin/LeanSchrodingerDerivation

MIT License

Copyright (c) 2026 G. D. Partin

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
