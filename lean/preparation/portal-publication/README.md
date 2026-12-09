# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 1.4 on vanishing shifted Motzkin-column Hankel determinants

## Original statement

    For every positive integer $k$ and every integer $n\ge 0$, let $r$ be the remainder of $n$ modulo $k+1$. If $r\notin\{0,k-1,k\}$, prove the polynomial identity
    $$
    d_2^{(k)}(n,t) = \det\left(M_{2+i+j,k}(t)\right)_{0\le i,j<n}=0
    \quad\text{in }\mathbb{Z}[t].
    $$

## Source or original work

    Johann Cigler, Some remarks and conjectures about Hankel determinants of polynomials which are related to Motzkin paths, arXiv:2204.09910v4 (2022). Section 1, p. 8, Conjecture 1.4, the vanishing clause after (1.33).

## Definitions and assumptions

    $M_{a,b}(t)$ is the sum of the weights of length-$a$ Motzkin paths from height $0$ to height $b$ that stay at nonnegative heights. Each up-step and down-step has weight $1$, and each horizontal step has weight $t$ at every height. The recurrence is $M_{a+1,b}=M_{a,b-1}+tM_{a,b}+M_{a,b+1}$, with $M_{a,b}=0$ for $b<0$ and $M_{0,b}$ equal to $1$ at $b=0$ and $0$ otherwise. The empty determinant $d_2^{(k)}(0,t)$ equals $1$.
    
    The three displayed formulas apply at sizes $(k+1)q$, $(k+1)q+k-1$, and $(k+1)q+k$, for integers $q\ge 0$. These are precisely the classes excluded above. At $k=1$ the first two classes coincide and the remaining class covers the other residue. At $k=2$ the three classes cover all residues. For $k\ge 3$ the vanishing clause applies at remainders $1,\ldots,k-2$.
