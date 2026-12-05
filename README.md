# math

A monorepo of formalized mathematics in Lean 4. Each project lives in `projects/<name>/`
and builds as its own Lean library, all under one Lake package at the root.

| Project | What it shows |
| --- | --- |
| [floor-kernel](projects/floor-kernel/paper.pdf) ([Lean](projects/floor-kernel/FloorKernel.lean)) | For `g : ℕ → K`, the symmetric matrix `(g (⌊max i j / min i j⌋))` on labels `1, …, n` has kernel dimension at least `#P_n − 1`, where `P_n` is the set of primes `p` with `n / 2 + 1 < p ≤ n`. So its determinant vanishes when `#P_n ≥ 2`. |

## Build

Install [Elan](https://github.com/leanprover/elan). The toolchain (Lean v4.19.0) and
Mathlib version are pinned in `lean-toolchain` and `lakefile.toml`. From the repository root:

```sh
lake exe cache get
lake build
```

## Adding a project

1. Create `projects/<name>/` with its Lean sources and a `README.md`.
2. Add a `[[lean_lib]]` to `lakefile.toml` with `srcDir = "projects/<name>"`, and add it to `defaultTargets`.
