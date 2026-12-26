# Halfspaces on the Boolean cube

## Run the checks

From this directory, with [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3.9 or later installed, run

```bash
lake exe cache get
./check.sh
./second-kernel.sh
```

The first command prepares mathlib for the versions pinned by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Both Lean and mathlib use version `v4.37.0-rc2`. The scripts expect Elan's default toolchain directory. If the pinned packages are already compiled elsewhere, skip the first command and set `LEAN_PACKAGE_DIR` to the directory containing `mathlib` and its sibling packages. Set `JOBS` to limit parallelism, for example `export JOBS=2`.

[check.sh](check.sh) clears `.out`, builds the proof from source and checks the output of [Half/Audit.lean](Half/Audit.lean) against [audit.txt](audit.txt). Run [second-kernel.sh](second-kernel.sh) next, with `.out` intact. It exports the proofs and their dependencies, including mathlib, to con-leche and nanoda. The pinned toolchain supplies both kernels and `leanexport`.

## Results

[PROOF.md](PROOF.md) maps the mathematical arguments to the source files. All theorem names below belong to the `Halfspace` namespace. The cube, signs, linear forms, expectation and homogeneous weight are defined in [Half/Defs.lean](Half/Defs.lean).

| Result | Where to start |
|---|---|
| A halfspace agreeing with a nonempty signed majority wherever that majority is strict has weight **strictly greater** than $2/\pi$ on degrees zero and one. The majority may include a constant sign. | [YMain](Half/YMain.lean) · `flat_threshold`, `flat_radius`, `flat_example` |
| For a unit vector with maximum absolute entry at most $1/3000$, the affine bound is $2/\pi$ for every threshold and either fixed tie sign. A tie-free homogeneous form gains an additional $10^{-7}\sum_i a_i^4$. | [ZMain](Half/ZMain.lean) · `regular_halfspaces_threshold_3000`, `regular_halfspaces_3000` |
| Include the threshold in the coefficient list. If some part has norm $\sigma>0$ and entries bounded in absolute value by $\sigma/45000000$, the affine bound holds when all remaining entries have magnitude at most $2\sigma$. Arbitrarily many entries can reach the latter cap. | [ZaLarge](Half/ZaLarge.lean) · `large_coefficients_3000`, `exists_large_3000` |
| **Conditional reduction.** A specified fourth-power gain through an explicit finite dimension implies a uniform gain in every dimension and the affine bound for all halfspaces. The finite-dimensional hypothesis remains an assumption. | [RMain](Half/RMain.lean) · `dimBound`, `bounded_dimension_reduction` |
| One majority resolves the ties of another. A separate seven-bit example lies outside the strict majority agreement hypothesis. | [RemarksTies](Half/RemarksTies.lean) · `majority_on_ties`, `majority_on_ties_limit`, `majority_on_ties_excess`, `uncovered_seven` |

[RemarksText](Half/RemarksText.lean) proves the further quantitative statements. The majority results are `homogeneous_mean_zero`, `odd_majority_weight`, `odd_majority_limit`, `odd_majority_decreasing`, `even_majority_weight`, `even_majority_deficit`, `tie_gap_bounds`, `tie_gap_limit` and `slice_deficit`. The scope of the other theorems is recorded in `regular_dimension`, `large_dimension` and `unspecified_dimension`. The exact weight of the seven-bit example is `seven_weight`.

## Verification record

The clean build compiled **191 Lean files** in [Half](Half) with no errors or warnings. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. Both independent kernels accepted the proof export. Con-leche verified **65,592 declarations** and matched **34 theorem statements** against [Challenge.lean](Challenge.lean).

The challenge imports mathlib alone and restates the definitions and target propositions. Its `sorry` terms mark the statements to be supplied by the proof export. The proof files in `Half` do not import the challenge. The script checks the genuine export first, then uses con-leche's `--trusted` mode only for the negative comparisons.

All eleven altered challenges were rejected. Each row describes the change in one comparison.

| Scope | Change |
|---|---|
| Global bound | Replace $2/\pi$ by $3/\pi$. |
| `regular_halfspaces_threshold_explicit` | Raise the bound to $4/\pi$. |
| `flat_threshold` | Weaken the strict inequality to a non-strict one. |
| `bounded_dimension_reduction` | Raise only the affine conclusion to $4/\pi$. |
| `large_coefficients_explicit` | Replace $10^{-21}$ by $10^{-20}$. |
| `regular_halfspaces_threshold_3000` | Replace $1/3000$ by $1/2999$. |
| `large_coefficients_3000` | Replace $1/45000000$ by $1/44999999$. |
| `majority_on_ties` | Double the second block's contribution to the weight. |
| `uncovered_seven` | Change the first coefficient from 4 to 5. |
| `tie_gap_bounds` | Lower the upper endpoint from $0.55$ to $0.54$. |
| `seven_weight` | Replace $173/256$ by $172/256$. |
