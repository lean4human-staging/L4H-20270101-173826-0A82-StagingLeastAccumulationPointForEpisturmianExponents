# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Staging test of the least accumulation point of regular episturmian exponents

## Original statement

    For each integer $d\ge2$, let $K(d)$ be the set of Diophantine exponents of the words specified below. Prove that the following finite value is the least accumulation point of $K(d)$ in $[0,+\infty]$. For $d=2$ take $(26-\sqrt{10})/9$, with no partial quotient restriction. For $d>2$ let $b_j$ be the infimum of the thresholds bounding at least $j+1$ distinct cycle values from above, for each integer $j\ge0$. Take $\sup_{j\ge0} b_j$. Distinct cycles with the same value count only once. Show that every neighborhood of this answer contains another spectrum point and that no smaller point is an accumulation point.

## Source or original work

    Jarkko Peltomäki. Initial nonrepetitive complexity of regular episturmian words and their Diophantine exponents. arXiv 2103.08351v3 (2024). Section 8, Question 8.6, second question, page 46. The cycle formula is from the subsequent derivation at https://github.com/lean4human/problems-problems/issues/32#issuecomment-8286604656

## Definitions and assumptions

    A regular directive word has runs of lengths $a_i\ge1$ on a fixed cyclic ordering of the $d$ distinct letters. Starting from the empty word, append one directive letter at a time and take the shortest palindromic extension on the right. A word belongs to this class when it has exactly the finite factors of the limiting standard word. Its exponent is the supremum of thresholds attained by arbitrarily long prefixes of length $n$ with an initial part of length $s$ followed by a periodic part of length at least its period $p>0$, using the ratio $n/(s+p)$. For $d>2$ require infinitely many $a_i\ge3$.
    
    For the formula use all nonempty finite cycles of integer pairs $(A,C)$ with $1\le A\le64$ and $0\le C\le A$, containing some $A\ge3$. Read indices cyclically. Any $d-1$ consecutive full positions ($C=A$) must be preceded by zero ($C=0$). Use the periodic solution of the following recurrences. Before a step take $1=w_0$ and $w_j>0$ for $0\le j<d$. Write $M=A+w_1$. Update by
    $$
    w'_j=(A+w_{j+1})/M\ (0\le j<d-1),\quad w'_{d-1}=1/M,\quad U'=(U+A)/M,\quad Z'=(Z+C)/M.
    $$
    Use the state before the update for the score. Let $B$ be the preceding digit $C$, let $h$ count consecutive full positions immediately following this one, capped at $d-2$, and put $T=w_{1+h}$ and $R=U+A-1$. Use the largest applicable term in the matching case.
    
    1. For $C=0$ with all next $d-1$ positions full use $R$. Otherwise for $C=0$ use $R/(A+T-Z)$ and, if $B=0$ or $A>1$, also $R-Z$.
    2. For $C=A$ use $R/(1+T-Z)$ and, if $B=0$, also $(U-Z)/T$.
    3. For $0<C=A-1$ and $B>0$ use $U/(1+T-Z)$, $(U+1-Z)/(1+T)$ and $R/(2+T-Z)$.
    4. In every other case use $R-C-Z$, $(R-C)/(A+T-C-Z)$, $(R+1-C-Z)/(A+T-C)$ and $R/(1+A+T-C-Z)$.
    
    The cycle value is one plus its maximum score. The cutoff on $A$ applies only to these finite calculations.
