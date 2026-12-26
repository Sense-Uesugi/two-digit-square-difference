# Why do 16 and 35 exchange places?

**Sense** · Mathematical preprint · [中文版](README.zh-CN.md)

[English PDF](paper/digit-squares-en.pdf) · [中文 PDF](paper/digit-squares-zh.pdf) · [TeX sources](paper/) · [Lean proofs](DigitSquares/) · [Release 1.0](https://github.com/Sense-Uesugi/two-digit-square-difference/releases/tag/v1.0.0)

Take a two-digit decimal number, add its digits and multiply by their difference. Three short calculations suggest the question behind this note.

$$
(6+1)(6-1)=35,\qquad (5+3)(5-3)=16,\qquad (8+4)(8-4)=48.
$$

**Can any other two-digit numbers exchange places?** Does anything change if we always take the positive difference, even for a number like 61?

## The decimal result

For $x=10a+b$, let $D(x)=b^2-a^2$ and $A(x)=|b^2-a^2|$. For either rule $F$, the equations $F(x)=y$ and $F(y)=x$ have exactly three ordered solutions with both numbers between 10 and 99.

$$
\boxed{(16,35),\quad(35,16),\quad(48,48)}
$$

Thus there is one unordered pair of distinct numbers and one fixed point. The theorem concerns returns in one or two steps.

### How the digits are forced

Reversing the digits of 16 gives $A(61)=35$, but the return step is still $A(35)=16$. This distinction matters. Every number with a larger tens digit decreases under $A$. If an extra pair existed, we could label the numbers $x=10a+b$ and $y=10c+d$ with $b>a$ and $c>d$. We would have

$
b^2=a^2+10c+d,\qquad c^2=10a+b+d^2.
$

Modulo 2, $a$ and $c$ have the same parity. We need $c\ge4$, but $c=4$ would make $a\ge2$ and $c^2\ge20$. Thus $c\ge5$ and $b\ge8$. The second equation gives $b\equiv-a^2-d^2\pmod4$, which forces $b=8$ with $a,d$ even. Then $c$ is even too. The bound $64=a^2+10c+d\ge4+60+0=64$ forces $(a,c,d)=(2,6,0)$. Substitution in the second equation gives the contradiction $36=28$.

Both rules therefore reduce to the signed case. For a distinct pair, arrange the order so that $b\ge d$. Compute $x+y$ once as $10a+b+b^2-a^2$ and once as $10c+d+d^2-c^2$. Completing the squares gives

$$
(b-d)(b+d+1)=(a-5)^2-(c-5)^2.
$$

Both units digits are at least 4. A gap of two gives at least 22 on the left, while the right side is at most 16. Equal units digits would force $a=c$ or $a+c=10$. The first gives a fixed point and the second contradicts $10(a+c)=d(d-1)+c(10-c)\le97$.

The gap is exactly one. Substituting $b=d+1$ gives $(a-5)^2=2b+(c-5)^2\ge10$, forcing $a=1$. Now $2b+(c-5)^2=16$ makes $c$ odd and $b$ even, so $d$ is odd as well. The difference of two odd squares is divisible by 8. The only multiple of 8 from 10 to 19 is **16**.

For a fixed point the equation factors as $(b-a)(a+b-1)=11a$. The prime 11 must divide the second factor. This gives $a+b=12$ and $b=2a$, hence **48**.

## The surprise in base nine

The integers 16 and 48 belong to different cycles in decimal. In base nine they exchange places under the absolute rule.

$$
(17)_9=16,\qquad (53)_9=48,\qquad 7^2-1^2=48,\qquad 5^2-3^2=16.
$$

In this example both digit sums are 8. Section 5 studies **distinct pairs with equal digit sums** in any base $B$.

- The signed rule gives such pairs precisely for $B=4r-1$ with integer $r\ge4$. Their number is $\lfloor(r-2)/2\rfloor$. In particular, base $8n+7$ gives exactly $n$ such pairs for every positive integer $n$.
- For fixed $B$ and common sum $S$, the absolute value adds at most one pair. When $S=B-1$, it adds a pair exactly for $B=5k+4$ with integer $k\ge1$. The two digit strings are $(k,4k+3)$ and $(3k+2,2k+1)$, written as ordered pairs of digits.

## Check the proofs

The project uses Lean 4.37.1 and its standard library. From the repository root, run

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v DigitSquares
```

[Decimal.lean](DigitSquares/Decimal.lean) begins with integer division and remainder. Its forward proofs use identities, inequalities and congruences. The converse checks the three explicit answers. [Bases.lean](DigitSquares/Bases.lean) proves the parametrisations, gives a bijection for the count and checks the base-nine example.

For an independent type check, run `python verify.py` with Python 3 and the Lean distribution containing `leanexport` and `nanoda_bin`. The [script](verify.py) exports the theorems listed in [Audit.lean](Audit.lean) and their dependencies, then replays the export in Lean and Nanoda. The [Nanoda configuration](nanoda.json) permits only `propext`, `Classical.choice` and `Quot.sound`. No extra Python packages are needed.

To rebuild the papers, run XeLaTeX twice on each `.tex` file from the [paper](paper/) directory. The Chinese file uses `xeCJK` with Fandol fonts or a Windows fallback.

## Historical context and credit

Dave Kirkby asked which starting values reach zero in [*Square Numbers 2*](https://assets.ctfassets.net/pc40tpn1u6ef/file-21885/f4c1658574299b181792f610da714138/18185-5.Book_4_-_square_numbers_2.pdf#page=7), Investigation Bank Books 4, Eigen Publications (1986), investigation 5, p. 5. Ian C. Brown already recorded the pair and the fixed point in [*Sneaky Numbers: A Source of Investigations*](https://eric.ed.gov/?id=EJ445011), *Mathematics in School* **20**(3) (1991), 12–13. See also the [bibliographic record](https://openalex.org/W45644448).

This note offers a derivation without a table of starting values, an extension to other bases and machine-checked proofs. It makes no priority claim for the decimal observation.

**Sense** is the public name of this collaboration. A human contributor posed the problem. OpenAI Codex assisted with the mathematical argument, formalisation and writing. This repository contains a preprint.
