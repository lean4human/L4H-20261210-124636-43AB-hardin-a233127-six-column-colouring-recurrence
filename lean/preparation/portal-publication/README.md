# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A233127 recurrence conjecture for six-column colourings with complementary-pair exclusion

## Original statement

    For each positive integer $n$, let $a(n)$ count the $n\times 6$ arrays on $\{0,1,2,3,4,5\}$ satisfying the rules below. Prove that for every integer $n\ge 9$, the following recurrence holds over the integers.
    
    $$
    \begin{aligned}
    a(n)={}&1984a(n-1)-1314816a(n-2)+411303936a(n-3)\\
           &-70111985664a(n-4)+6893422510080a(n-5)-389708152569856a(n-6)\\
           &+11733988091625472a(n-7)-145241087982698496a(n-8).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A233127 (entry dated 4 December 2013). OEIS A233127, rev. #6 (2 June 2025), FORMULA (%F), the line beginning “Empirical: a(n) = 1984*a(n-1)”. NAME (%N) defines the arrays and OFFSET (%O) gives 1,1.

## Definitions and assumptions

    The top-left entry is $0$. Any two cells sharing a horizontal or vertical edge have distinct values whose sum is different from $5$. Rows and columns have open boundaries. Read each row from left to right, starting with the top row. Every $2$, $3$, and $4$ must have an earlier $1$, and every $3$ must also have an earlier $2$. Colours may be absent.
