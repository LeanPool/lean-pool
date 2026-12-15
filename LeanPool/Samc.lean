/-
Copyright (c) 2026 Jason Cantarella and Seth Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Cantarella and Seth Nelson
-/

/-
Modified from designbynumbers/samc-lean for Lean Pool.
The original MIT copyright and permission notice follows.

MIT License

Copyright (c) 2026 Jason Cantarella and Seth Nelson

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
-/

module

public import LeanPool.Samc.Defs

-- Review-approved dependency order for the proofs.
public import LeanPool.Samc.Completion
public import LeanPool.Samc.GapTransport
public import LeanPool.Samc.EdgeSwaps
public import LeanPool.Samc.FIsT
public import LeanPool.Samc.GapStates
public import LeanPool.Samc.Main
public import LeanPool.Samc.Connected

-- Independent, kernel-checked findings about the paper's wording.
public import LeanPool.Samc.Findings

/-!
# Finite-swap connectivity of fully packed polymer configurations

Source: arxiv:2612.17966, url:https://github.com/designbynumbers/samc-lean/tree/9d483f18ec6df1595962c852909d56b33903a0d9
Authors: Jason Cantarella, Seth Nelson
Status: verified
Main declarations: `Samc.thm_samc_connected`
Tags: graph reconfiguration, polymer models, graph factors
MSC: 05C38, 05C70
-/
