/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lake
open Lake DSL

package «inkproof-axis» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

require «inkproof-scale» from git "https://github.com/paulbutcher/inkproof-scale" @ "v0.6.1"
require «inkproof-core» from git "https://github.com/paulbutcher/inkproof-core" @ "v0.13.0"
require «inkproof-float» from git "https://github.com/paulbutcher/inkproof-float" @ "v0.10.0"

@[default_target]
lean_lib InkproofAxis where
  roots := #[`Inkproof.Axis, `Inkproof.Axis.Proofs, `Inkproof.Axis.PosixZone]

@[test_driver]
script tests do
  let child ← IO.Process.spawn
    { cmd := "lake", args := #["test"], cwd := __dir__ / "test" }
  child.wait
