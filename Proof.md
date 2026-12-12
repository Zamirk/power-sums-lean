# Why fourth and eighth powers are impossible

Let $S_t(n)=\sum_{k=1}^{n}k^t$. Assume $a\ge1$, $n\ge2$ and $S_a(n)^b=S_c(n)$, where $b$ is a positive multiple of four. Write $\delta=c-ab$.

## 1. Start with the earlier bounds

The estimates in [Earlier.lean](Earlier.lean), due to @futurum-dev and @wispiANt, imply

$$
1\le\delta\le b-2,\qquad
n^{t+1}\le(t+1)S_t(n)\le n^t(n+t+1).
$$

For the strict lower bound on $c$, compare $S_{ab}(n)$ with $n^{a(b-1)} S_a(n)$. This is strictly below $S_a(n)^b$ because $n\ge2$. The upper bound on the gap follows by iterating the product estimate $S_uS_v\le S_{u+v+1}$ with a strict step.

The earlier congruences eliminate $n\equiv0,3\pmod4$ and $n\equiv1\pmod8$. For $n=2$, put $x=(1+2^a)^{b/4}$. The equality would say $x^4-1=2^c$, but its factor $x^2+1$ exceeds two and is two modulo four.

## 2. Compare the last terms modulo powers of two

Write $t=2^v m$ with $v\ge3$ and $m$ odd. The earlier lemmas F1, YE and F3 give

$$
\begin{aligned}
S_r(t)&\equiv0\pmod{2^{v-1}} && (r>0),\\
S_r(t)&\equiv m2^{v-1}\pmod{2^v} && (r>0\text{ even}),\\
S_r(t)&\equiv0\pmod{2^{v+1}} && (r\ge3\text{ odd}).
\end{aligned}
$$

For odd $X$ and $X\equiv1\pmod{2^u}$, $u\ge1$, the factorization $X^2-1=(X-1)(X+1)$ gains at least one factor of two. Squaring twice gains at least two. Raising the result to $b/4$ preserves this divisibility.

**When $n\equiv2\pmod8$ and $n>2$**, set $t=n-2$. Then

$$
S_a(n)=S_a(t)+(t+1)^a+(t+2)^a\equiv1\pmod{2^{\min(a,v-1)}}.
$$

If $c$ is even and $v\le a+2$, the left side of the proposed equality is one modulo $2^v$. On the right, $c>4a$ makes the final even term vanish modulo $2^v$. The residue of $S_c(n)$ is $1+m2^{v-1}$, a contradiction. Thus $2^{a+3}$ divides $n-2$.

If $c$ is odd and $v\le a+1$, work modulo $2^{v+1}$. The left side is again one. Now $(t+1)^2\equiv1$, so $(t+1)^c\equiv t+1$. The right side differs from one by $t$, which has exactly $v$ factors of two. Thus $2^{a+2}$ divides $n-2$.

**When $n\equiv5\pmod8$**, set $t=n+3$ and $A=t-1$. Subtract the last three terms from $S_r(t)$. For even $c$ the result is $-1$ modulo four, impossible for a square. For odd $c$, suppose $v\le a+1$. Only the term with odd base $A$ survives modulo $2^{v-1}$ for the lower exponent. Raising to $b$ gives $A^{ab}$ modulo $2^{v+1}$. Since $A^2\equiv1$ at this precision, equality would force $1\equiv-A$, contradicting $A+1=t$. Therefore $2^{a+2}$ divides $n+3$.

**When $n\equiv6\pmod8$**, set $t=n+2$. Subtract only $t^r$ and $(t-1)^r$. The even exponent fails modulo four again. For odd $c$, the same argument with $A=t-1$ now works for every $v$, since the term $(t-2)^r$ is absent. [Residues.lean](Residues.lean) implements this case by reflecting about zero and applying the earlier congruence lemma to $-t$.

## 3. Bound the gap and the search

Let $h=b-1-\delta\ge1$. Termwise comparison gives $S_c(n)\le n^{c-a}S_a(n)$. Cancel the positive factor $S_a(n)$ before using the lower bound on $S_a(n)$. This saves a factor of $a+1$ and yields

$$
n^h\le(a+1)^{b-1}.
$$

The congruences imply $n\ge2^{a+2}-3>(a+1)^2$. Hence $2h<b-1$. For odd $c$, the gap $\delta$ is odd whereas $b/2$ is even, giving $\delta>b/2$. For even $c$ we have $n\ge2^{a+3}+2>(a+1)^3$, so $3h<b-1$ and $3\delta>2(b-1)$. This too forces $\delta>b/2$. See [Bounds.lean](Bounds.lean) and [Exponents.lean](Exponents.lean).

At $b=4$ no gap remains. For any fixed eligible $b$, put $d=\lfloor\sqrt a\rfloor$. If $a\ge4(b-1)^2$ then $d\ge2(b-1)$ and

$$
(a+1)^{b-1}\le(d+1)^{2(b-1)}\le2^{2d(b-1)}\le2^a.
$$

This contradicts $2^{a+2}-3\le n\le(a+1)^{b-1}$. The explicit bounds in [Finiteness.lean](Finiteness.lean) leave a finite search for each fixed $b$.

## 4. Certify the eighth power

At $b=8$ write $q=7-\delta$, $D=a+1$ and $E=c+1=8D-q$. We have $1\le a<196$ and $q\in\{1,2\}$. From the two estimates in section 1, any $0<x\le n$ satisfies

$$
\frac{D^8 x^8}{E(x+D)^8}\le n^q\le\frac{D^8(x+E)}{E x}.
$$

[Intervals.lean](Intervals.lean) proves both after clearing denominators. For example, the lower estimate on $S_c(n)$ and upper estimate on $S_a(n)$ give $D^8 n^8\le E n^q(n+D)^8$. Use $x(n+D)\le n(x+D)$ to obtain the first inequality.

Set $M=2^{a+4-q}$. For $q=1$ the only progression is $n\equiv2\pmod M$, starting at $M+2$ since $n=2$ was excluded. For $q=2$ one also has to test $n\equiv-3\pmod M$, and the common lower bound is $M-3$.

Start with that lower bound, take the ceiling of the $q$-th root on the left and keep the larger bound. Repeat once and use the floor of the root on the right. [Numerical.lean](Numerical.lean) proves that every solution lies in the resulting table of 15 candidates. Its kernel check covers every $a$ and $q$ in the bounded range.

Finally, if $n=41u+r$, periodicity of powers modulo 41 gives

$$
S_j(n)\equiv uS_j(41)+S_j(r)\pmod{41}.
$$

[Period.lean](Period.lean) proves this rule. [Eighth.lean](Eighth.lean) checks that the two residues differ in every table entry. The Python calculation independently reproduces the table and also sums directly to $n$ in each case.

This argument does not bound $b$ itself. Additional multiples of four and exponents outside this family require further work.
