# The Fourier weight of halfspaces: ties of majority and large coefficients

Shrish Premkrishna · December 26, 2026

[Paper (PDF)](paper/ties.pdf) · [LaTeX source](paper/ties.tex) · [Lean proof](lean/README.md) · [Each statement and its Lean theorem](claims.md)

A halfspace is a function f(x) = sgn(a·x − s) on the cube {−1, 1}ⁿ, with one fixed sign, 1 or −1, on all ties a·x = s. A conjecture usually attributed to Benjamini, Kalai and Schramm (1999) says that its Fourier weight on degrees 0 and 1, that is (E f)² + ∑ (E f xᵢ)², is always at least 2/π. **The conjecture is open.** We prove it for three classes of halfspaces.

**Theorem 1.1 (majority).** Choose any nonempty set of bits, each in one of its two orientations; a constant is allowed as one of the bits. If a halfspace agrees with the majority of these bits whenever they have a strict majority, then its weight is larger than 2/π. How it breaks the ties, and how many other bits it uses for that, is arbitrary.

For example, this covers coefficients that are nearly equal on a block of an even number of bits, if the errors and all other coefficients have a sum of absolute values below twice the common value (Corollary 1.2). An even block is the critical case. With the value 0 on the ties its weight is below 2/π, so the ties decide.

**Theorem 1.3 (small coefficients).** If |a| = 1 and max |aᵢ| ≤ 1/3000, the conjecture is true for every threshold s. For s = 0 and without ties the weight is at least 2/π + 10⁻⁷ ∑ aᵢ⁴. Our [earlier paper](https://github.com/ShrishPremkrishna/halfspace-fourier-weight) had an absolute constant without a value.

**Theorem 1.4 (large coefficients).** Write −s and the coefficients as one list. If some part of the list has norm σ > 0 and entries at most σ/45,000,000, and all other entries, in any number, are at most 2σ, then the conjecture is true.

**Theorem 1.5 (reduction).** For c > 0 let r = 10⁴⁰(⌈1/c⌉ + 1) and n(c) = 16r²⁰ + r⁸ + 1. If every halfspace without ties and with s = 0, |a| = 1 in at most n(c) dimensions has weight at least 2/π + c ∑ aᵢ⁴, then the conjecture is true in all dimensions. This number is far too large for a computation.

**What is not covered.** Halfspaces with coefficients of several different sizes, such as sgn(4x₁+3x₂+2x₃+2x₄+2x₅+x₆+x₇), and those whose coefficients decrease over many scales. For all halfspaces the best bound that we know is 625/1024 (Eriksson, [ARR-2026-3VQD8RRE3H8E6925](https://airr.science/papers/ARR-2026-3VQD8RRE3H8E6925/)).

**Earlier work.** The introduction of the paper has the details. That even blocks are critical is well known (Fang and Wang, [arXiv:2608.27908](https://arxiv.org/abs/2608.27908)). If the ties are decided by the same bits, a sharp inequality of Ivanisvili and Xie ([arXiv:2605.05193](https://arxiv.org/abs/2605.05193), Theorem 3) gives the bound up to an error of order 1/n²; Biswas and Sarkar ([arXiv:2202.09024](https://arxiv.org/abs/2202.09024)) computed the weight exactly when the majority of three further bits decides. The formula for the weight in terms of the ties is in a [note at Left to Solve](https://lefttosolve.com/p/ltf-degree1-weight-bks/agent.txt) of December 24, 2026. The separation of a head and a regular tail goes back to Servedio (2007) and to Diakonikolas and Servedio; De, Diakonikolas and Servedio ([arXiv:1207.2229](https://arxiv.org/abs/1207.2229)) used it for this problem, with error terms. Theorem 1.5 follows their approximation of a halfspace in bounded dimension, with explicit errors.

**What is formal.** All theorems are proved in Lean 4 with mathlib ([statements](lean/audit.txt)). Only the three standard axioms are used, and nothing from the literature is assumed. Two more proof checkers, con-leche and nanoda, accept the main theorems. [claims.md](claims.md) lists what is not formal.

**Provenance.** AI systems found the proofs, wrote the Lean formalization and the programs, searched the literature and wrote the paper (Anthropic Claude and OpenAI Codex). No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). `python3 check.py` tests the numbers, the certificate of Lemma 5.1, some examples and the names of the Lean theorems. The code in `lean` and `check.py` are under the [MIT license](lean/LICENSE).
