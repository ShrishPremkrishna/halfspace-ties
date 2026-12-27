# The Fourier weight of halfspaces: ties of majority and large coefficients

Shrish Premkrishna · December 26, 2026

[Paper (PDF)](paper/ties.pdf) · [LaTeX source](paper/ties.tex) · [Lean proof](lean/README.md) · [Each statement and its Lean theorem](claims.md)

A halfspace is a function f(x) = sgn(a·x − s) on the cube {−1, 1}ⁿ, with one fixed sign, 1 or −1, on all ties a·x = s. A conjecture usually attributed to Benjamini, Kalai and Schramm (1999) says that its Fourier weight on degrees 0 and 1, that is (E f)² + ∑ (E f xᵢ)², is always at least 2/π. **It was open when this paper was written. [A later paper](https://github.com/ShrishPremkrishna/halfspace-two-over-pi) proves it.** We prove it for three classes of halfspaces.

**Theorem 1.1 (majority).** Choose any nonempty set of bits, each in one of its two orientations. A constant is allowed as one of the bits. If a halfspace agrees with the majority of these bits whenever they have a strict majority, then its weight is larger than 2/π. On ties of the selected bits there is no further restriction on the halfspace.

For example, this covers coefficients that are nearly equal on a block of an even number of bits, if the errors, all other variable coefficients and the threshold have a sum of absolute values below twice the common value (Corollary 1.2). When majority on an even block of n bits takes the value 0 on ties, its weight falls below 2/π. The deficit multiplied by n tends to 1/π.

**Theorem 1.3 (small coefficients).** If |a| = 1 and max |aᵢ| ≤ 1/3000, the conjecture is true for every threshold s. For s = 0 and without ties the weight is at least 2/π + 10⁻⁷ ∑ aᵢ⁴. Our [earlier paper](https://github.com/ShrishPremkrishna/halfspace-fourier-weight) had an absolute constant without a value.

**Theorem 1.4 (large coefficients).** Write −s and the coefficients as one list. If some part of the list has norm σ > 0 and entries of magnitude at most σ/45,000,000, and all other entries, in any number, have magnitude at most 2σ, then the conjecture is true.

**Theorem 1.5 (reduction).** For c > 0 let r = 10⁴⁰(⌈1/c⌉ + 1) and n(c) = 16r²⁰ + r⁸ + 1. If every halfspace without ties and with s = 0, |a| = 1 in at most n(c) dimensions has weight at least 2/π + c ∑ aᵢ⁴, then the conjecture is true in all dimensions. The hypothesis up to n(c) is an assumption. The conclusion also gives a homogeneous gain with min(c/2, 10⁻⁷) in place of c.

**A seven-bit example.** The halfspace sgn(4x₁+3x₂+2x₃+2x₄+2x₅+x₆+x₇) has no ties. Its weight is 173/256, above 2/π. No nonempty signed majority, even with a constant term, agrees with it on all strict majority points. The size conditions of Theorems 1.3 and 1.4 require n ≥ 9,000,000 and n + 1 ≥ 45,000,000² respectively. The example therefore falls outside all three hypotheses. For general halfspaces Eriksson gives the lower bound 625/1024 ([ARR-2026-3VQD8RRE3H8E6925](https://airr.science/papers/ARR-2026-3VQD8RRE3H8E6925/)).

**Earlier work.** The introduction of the paper has the details. That even blocks are critical is well known (Fang and Wang, [arXiv:2608.27908](https://arxiv.org/abs/2608.27908)). Ivanisvili and Xie ([arXiv:2605.05193](https://arxiv.org/abs/2605.05193), Theorem 3) proved a sharp inequality on the balanced slice. For an even block of n ≥ 4 bits with ties decided by a zero-free linear form on the same slice, their inequality and Cauchy–Schwarz yield weight at least 2/π − 1/n². The paper proves the estimate and this consequence in Lean. Biswas and Sarkar ([arXiv:2202.09024](https://arxiv.org/abs/2202.09024)) computed the weight exactly when the majority of three further bits decides. The formula for the weight in terms of the ties is in a [note at Left to Solve](https://lefttosolve.com/p/ltf-degree1-weight-bks/agent.txt) of December 24, 2026. The separation of a head and a regular tail goes back to Servedio (2007) and to Diakonikolas and Servedio. De, Diakonikolas and Servedio ([arXiv:1207.2229](https://arxiv.org/abs/1207.2229)) used it for this problem, with error terms. Theorem 1.5 follows their approximation of a halfspace in bounded dimension, with explicit errors.

**What is formal.** The paper’s mathematical results, including its remarks, are proved in Lean 4 with mathlib. The [source index](claims.md) connects them to their proofs. The [audit](lean/audit.txt) reports only the three standard axioms. Two independent kernels, con-leche and nanoda, check the main theorems and the quantitative remarks. The literature review describes other authors’ results and their priority.

**Provenance.** AI systems found the proofs, wrote the Lean formalization and the programs, searched the literature and wrote the paper (Anthropic Claude and OpenAI Codex). No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). `python3 check.py` provides a second check of the numerical estimates, the certificates of Lemma 5.1, small examples and the names in the source index. The code in `lean` and `check.py` are under the [MIT license](lean/LICENSE).
