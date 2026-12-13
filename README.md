# Rota's basis conjecture for matroids of rank at most 3

This repository provides a standalone Lean 4 / Mathlib formalization of **Rota's basis conjecture for matroids of rank $n \le 3$** (`RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three`), following W. Chan (1995), *An exchange property of matroid*, Discrete Mathematics 146, 299–302. General rank $n$ remains open.

## Formalized declaration

| Module | Declaration |
| --- | --- |
| `Solution` | `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three` |

`Challenge.lean` is a self-contained statement-only file importing only `Mathlib`. `Solution.lean` proves the theorem for arbitrary matroids of rank $n \le 3$, handling parallel elements and non-representable rank-3 matroids via a $3 \times 3$ Hall matching trichotomy.

## Verification

- Root directory targets Lean `v4.33.1` (`FormalConjectures` upstream toolchain parity):
  ```bash
  lake exe cache get
  ./verify.sh
  ```
- `palomar/` directory targets Lean `v4.35.0` (Palomar Registry compatible):
  ```bash
  cd palomar
  lake exe cache get
  ./verify.sh
  ```

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
