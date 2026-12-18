# ECCC Submission Metadata (https://eccc.weizmann.ac.il/)

Title:
Tight Universal Upper Bounds for All Strong Uniquely Solvable Puzzles via the $\mathbb{F}_2^2$ Group Algebra

Authors:
Arseniy Varlamov (Central University)

Keywords:
matrix multiplication, strong uniquely solvable puzzles, slice rank, finite abelian group algebras, Behrend theorem, tensor subrank, hyperdeterminant, Lean 4

Comments:
16 pages. Accompanied by a standalone Python verification script and a zero-sorry Lean 4 (v4.33.1) formalization (1,796 lines, 45 public theorems and lemmas, standard axioms only). Code and Lean 4 proofs: https://github.com/ArseniyVarlamov/strong-usp-capacity-bound

Abstract (plain LaTeX):
Strong uniquely solvable puzzles (Strong USPs) were introduced by Cohn, Kleinberg, Szegedy, and Umans (FOCS 2005) to construct fast matrix multiplication algorithms via wreath-product group algebras. Following the slice-rank disproof of the Strong USP Conjecture by Blasiak, Church, Cohn, Grochow, Naslund, Sawin, and Umans (2017), we determine the exact sharp upper bound obtainable from finite-abelian group-algebra embeddings and characterize the tensor obstructions governing non-tight Strong USPs.

First, we give a self-contained ten-line proof that every Strong USP $U \subseteq \{1, 2, 3\}^k$ (tight or non-tight, for every $k \ge 1$) satisfies $(|U|!)^{1/(|U| k)} \le (3/2)^{4/3}$ and $|U| < e \cdot (3/2)^{4k/3}$. This yields the asymptotic capacity bound $C_{\mathrm{SUSP}} \le (3/2)^{4/3} = 1.717071\dots$ and the unconditional matrix multiplication lower barrier $\omega_{\mathrm{CKSU}} \ge 10\log_3(2) - 4 = 2.309297\dots$, tightening the cyclic $\mathbb{F}_3$ bound $1.735607\dots$ ($\omega \ge 2.279977\dots$) via the isomorphism $T_{(\mathbb{F}_2^2)^{3sk}} \cong_{\mathbb{F}_2} W_3^{\otimes 6sk}$ and a three-line Behrend coordinate restriction.

Second, we prove that $(G, p) = (\mathbb{F}_2^2, 2)$ is the unique global minimizer of the group-algebra capacity bound across all infinitely many finite abelian groups $G$ ($|G| \ge 3$) and all field characteristics, via an analytic tail certificate ($c_\infty = 0.841434\dots$) corroborated by an exhaustive scan of all $180$ pairs with $3 \le |G| \le 64$.

Third, we establish a Characteristic-2 Hyperdeterminant Slice-Rank Criterion showing that every Strong USP support tensor $M(U)$ has full slice rank $|U|$ in characteristics $2$ and $0$. In contrast, explicit integer block tensors $T_6$ ($\mathrm{sr}_{\mathbb{F}}(T_6) \le 5 < 6$) and $\mathcal{B}_{3q^2}$ ($\mathrm{sr}_{\mathbb{F}}(\mathcal{B}_{3q^2}) \le 2q^2 + q\lceil q/2 \rceil < 3q^2$ for all $q \ge 2$) over the minimal non-tight support $M_{\mathrm{nt3}}$ refute block-tensor slice-rank supermultiplicativity and universal $\mathrm{Aut}(\mathrm{MM}_{\langle q \rangle})$-twisted hyperdeterminant nonvanishing, explaining why permutation-lifting is indispensable. We also prove the border-subrank collapse $\underline{Q}_{\mathbb{C}}(M_{\mathrm{nt3}}) = 2 < 3$ via the elliptic invariant $j = 13997521/225$, certify a non-tight Strong USP atlas at $k = 4, 5, 6$, and delineate the remaining open window $C \in (1.671375, 1.717071]$ below $2.371339$. The main theorems are machine-checked in Lean 4 (v4.33.1 + Mathlib, zero sorry, standard axioms only).
