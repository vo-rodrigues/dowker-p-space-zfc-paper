# Lean formalization

The three statements follow the [introduction of the preprint](../sections/introduction.tex).

| Theorem | Statement | Solution |
|---|---|---|
| A | A weakly hereditarily finally dense matrix implies the existence of a collectionwise ultranormal Hausdorff Dowker space of size `ℵ₁` with nonnormal square. | [TheoremA.lean](Dowker/TheoremA.lean) |
| C | If the additivity of the meager ideal on the real line is `ℵ₁`, then such a matrix exists, and so does the space from Theorem A. | [TheoremC.lean](Dowker/TheoremC.lean) |
| D | There exists a collectionwise ultranormal, locally Lindelöf Hausdorff Dowker P-space of size `ℵ₂` and character `ℵ₁` with nonnormal square. | [TheoremD.lean](Dowker/TheoremD.lean) |

[Challenge.lean](Challenge.lean) contains the three theorem declarations with
proof holes. [Solution.lean](Solution.lean) loads the matching declarations from
the proof modules. The challenge states its definitions directly and imports
Mathlib. The formal proof uses the matching definitions in
[Statements.lean](Dowker/Statements.lean).

Theorem C reuses the development of minimal walks, oscillations, and the
category argument from an earlier version of the formalization, with a new
passage from trace guessing to the matrix. The proof modules use Mathlib as the
sole direct Lake dependency.

## Building

With Elan installed, run the following commands from this directory.
The toolchain and the Lake manifest pin Lean and Mathlib to v4.36.0.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

To inspect dependencies of the three theorems in a separate Lean file, import
the solution and use the kernel's axiom report.

```lean
import Solution

#print axioms Dowker.theoremA
#print axioms Dowker.theoremC
#print axioms Dowker.theoremD
```
