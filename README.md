# Multi-Block Permanental Inequalities for Unit Interval Orders

Companion repository for the paper:

> **Multi-Block Permanental Inequalities for Unit Interval Orders via Row-Factor Dominance and a Sharp Bruhat Obstruction at Order Eight**  
> Nathan Orlando Gowda (Universitas Padjadjaran)

## Overview

For the antiadjacency matrix $A \in \mathcal{A}_n$ of an $n$-element unit interval order (with row right-endpoints $d_1 \le \dots \le d_n$), every principal submatrix permanent factors as
$$\operatorname{per}(A_{S,S}) = \prod_{i \in S} \lvert \{j \in S : i \le j \le d_i\} \rvert.$$

Using this row-factor representation and a direct tail-count dominance argument, this work establishes:

1. **Conjecture 10.1 of Pan–Skandera–Wang (`arXiv:2610.04809`) and its arbitrary-$s$ generalization (Theorem 1):** For every $s \ge 1$ and every partition of $[n]$ into $s$ contiguous intervals $L_1, \dots, L_s$, the row-factor multiset of $\prod_{q=1}^s \operatorname{per}(A_{L_q,L_q})$ componentwise dominates that of $\prod_{r=0}^{s-1} \operatorname{per}(A_{[1,n]^s_r,[1,n]^s_r})$, yielding
   $$\prod_{q=1}^{s} \operatorname{per}(A_{L_q,L_q}) \;\ge\; \prod_{r=0}^{s-1} \operatorname{per}\bigl(A_{[1,n]^s_r,[1,n]^s_r}\bigr).$$
2. **Generalized singleton-removal dominance (Theorem 2):** For every $s \ge 1$ and every subset $E \subseteq [n]$ with $\lvert E \rvert \le s - 1$, $\operatorname{per}(A_{[n]\setminus E,[n]\setminus E}) \ge \prod_{r=0}^{s-1} \operatorname{per}(A_{[1,n]^s_r,[1,n]^s_r})$, extending Pan–Skandera–Wang's Theorem 5.2 from $s = 2$ to arbitrary moduli.
3. **Sharp Bruhat-injection threshold at $n = 8$ for Problem 10.3 (Theorem 3):** A Bruhat-decreasing injection $\mathfrak{B}_n^{(3)} \hookrightarrow \mathfrak{B}_n^{(2)}$ exists if and only if $n \le 7$ (establishing the modulo-$2$ versus modulo-$3$ inequality for all totally nonnegative matrices of order $n \le 7$, and exhibiting a $16$-element Hall obstruction in $\mathfrak{B}_8^{(3)}$ whose Bruhat lower shadow in $\mathfrak{B}_8^{(2)}$ has size $15$).

## Contents

- `paper/unit_interval_permanents.tex` and `paper/unit_interval_permanents.pdf` — Full manuscript.
- `lean/RowFactorDominance.lean` — Lean 4 formalization of the universal counting-dominance theorems (Theorems 1 and 2 for all $n, s \ge 1$), the tail-count-to-product lemma, Corollary 1, and the order-$7$/order-$8$ Bruhat certificates (Theorem 3).
- `lean/SharpnessChecks.lean` — Boundary examples confirming sharpness of the cut count, deletion count, and monotonicity hypotheses.
- `code/verify_permanents.py` — Independent Python verification over all Catalan unit interval orders up to $n = 7$ and the Bruhat poset checks at $n \le 9$.

## Running the Checks

```bash
lean lean/RowFactorDominance.lean
lean lean/SharpnessChecks.lean
python code/verify_permanents.py
```
