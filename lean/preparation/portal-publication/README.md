# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Barry’s Conjecture Eleven on the parity of a modified Rueppel Hankel transform

## Original statement

    Let the Rueppel series and the integer sequence \((a_j)_{j\ge 0}\) be defined by
    \[
    r(x)=\sum_{k=0}^{\infty}x^{2^k-1},\qquad
    \sum_{j=0}^{\infty}a_jx^j=1-x+\frac{x^2}{r(x^2)}.
    \]
    For each \(n\in\mathbb N=\{0,1,2,\ldots\}\), set
    \[
    h_n=\det\bigl(a_{i+j}\bigr)_{0\le i,j\le n}.
    \]
    Prove that, for every \(n\in\mathbb N\),
    \[
    h_n\bmod 2 =
    \begin{cases}
    0 & \text{if } n\bmod 8\in\{1,6\},\\
    1 & \text{otherwise}.
    \end{cases}
    \]
    The repeating block starting at \(n=0\) is \(1,0,1,1,1,1,0,1\).

## Source or original work

    Paul Barry, Conjectures and results on some generalized Rueppel sequences, arXiv 2107.00442 version two, 4 July 2021. Section Three, Conjecture Eleven on page seven. Section One on pages one and two gives the definitions.

## Definitions and assumptions

    The series are formal over \(\mathbb Z\). Since \(r(0)=1\), the reciprocal of \(r(x^2)\) is defined in \(\mathbb Z[[x]]\). Compute the determinant over \(\mathbb Z\) and take its least nonnegative residue modulo \(2\).
