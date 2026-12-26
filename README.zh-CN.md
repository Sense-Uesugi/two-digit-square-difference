# 为什么恰好是 16 和 35 互换？

**Sense** · 数学短文预印本 · [English](README.md)

[中文 PDF](paper/digit-squares-zh.pdf) · [English PDF](paper/digit-squares-en.pdf) · [TeX 源稿](paper/) · [Lean 证明](DigitSquares/) · [第 1.0 版](https://github.com/Sense-Uesugi/two-digit-square-difference/releases/tag/v1.0.0)

取一个两位数，把个位与十位之和，乘以个位减去十位所得的差。试做三次计算。

$$
(6+1)(6-1)=35,\qquad (5+3)(5-3)=16,\qquad (8+4)(8-4)=48.
$$

为什么恰好是这几个数？如果把差改成绝对值，让 61 这样十位更大的数也能参与，会不会多出一组解？

## 十进制的完整答案

设 $x=10a+b$。带符号规则为 $D(x)=b^2-a^2$，绝对值规则为 $A(x)=|b^2-a^2|$。无论取哪一种规则 $F$，只要 $x,y$ 都是十进制两位数，满足 $F(x)=y$ 且 $F(y)=x$ 的有序解就只有

$$
\boxed{(16,35),\quad(35,16),\quad(48,48)}.
$$

所以不同两位数的无序互换对只有一组，不动点也只有一个。这里讨论的是一步或两步回到原数的情形。

### 为什么取绝对值也不增加解？

虽然 $A(61)=35$，但 $A(35)=16$，并不会回到 61。要证明所有这样的尝试都不成立，需要利用互换的两个方向。

记 $y=10c+d$。只要十位大于个位，变换后的数就严格变小。两步不可能都严格变小，因此若有新增解，交换次序后一定是 $b>a$ 且 $c>d$。此时

$$
b^2=a^2+10c+d,\qquad c^2=10a+b+d^2.
$$

模 2 可知 $a,c$ 同奇偶。由 $c^2\ge10$ 得 $c\ge4$，而 $c=4$ 会迫使 $a\ge2$，与 $c^2=16$ 矛盾。因此 $c\ge5$，从而 $b\ge8$。再由第二式得

$$
b\equiv -a^2-d^2\pmod4.
$$

平方数模 4 只能余 0 或 1，故 $b=8$ 且 $a,d$ 都是偶数。于是 $a\ge2$ 且 $c\ge6$，第一式变为 $64=a^2+10c+d\ge4+60+0=64$。等号迫使 $(a,c,d)=(2,6,0)$，代入第二式却得到 $36=28$。新增解因此被排除。

### 为什么一定出现 16？

对两个不同的数，不妨令 $b\ge d$。把 $x+y$ 分别写成 $10a+b+b^2-a^2$ 和 $10c+d+d^2-c^2$。对十位数字配方后得到

$$
(b-d)(b+d+1)=(a-5)^2-(c-5)^2.
$$

两个个位都至少为 4。若相差至少 2，左边至少为 22，右边却至多为 16。若两个个位相同，就有 $a=c$ 或 $a+c=10$。前者使两数相同，后者与 $10(a+c)=d(d-1)+c(10-c)\le97$ 矛盾。

因此 $b=d+1$。代回得 $(a-5)^2=2b+(c-5)^2\ge10$。由于 $1\le a\le8$，只能有 $a=1$。接着 $2b+(c-5)^2=16$ 迫使 $c$ 为奇数、$b$ 为偶数，故 $d$ 也为奇数。两个奇数的平方差一定是 8 的倍数。十位为 1 的两位数中，只有 **16** 满足这一点。

若要求一步回到原数，则 $(b-a)(a+b-1)=11a$。素数 11 只能整除第二个因子，故 $a+b=12$ 且 $b=2a$。这就得到 **48**。

## 换成九进制，16 和 48 恰好互换

这两个整数在十进制中分属不同的循环。在九进制下，绝对值让它们走到了一起。

$$
(17)_9=16,\qquad (53)_9=48,\qquad 7^2-1^2=48,\qquad 5^2-3^2=16.
$$

这里两个数的数位和都是 8。短文第五节专门研究任意进制 $B$ 下，**数位和相等且两个数不同**的互换对。

- 带符号规则下，有解当且仅当 $B=4r-1$ 且整数 $r\ge4$，无序解的组数为 $\lfloor(r-2)/2\rfloor$。特别地，对每个正整数 $n$，在 $8n+7$ 进制下恰有 $n$ 组这样的解。
- 固定进制 $B$ 和共同的数位和 $S$，改用绝对值至多新增一组解。当 $S=B-1$ 时，恰有一组新增解的充要条件是 $B=5k+4$ 且整数 $k\ge1$。按首位、末位的次序写出数位，这组解为 $(k,4k+3)$ 和 $(3k+2,2k+1)$。

## 复核证明

使用 Lean 4.37.1 及其标准库。在仓库根目录运行

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v DigitSquares
```

[Decimal.lean](DigitSquares/Decimal.lean) 从整数除法和取余定义数位，用恒等式、不等式和同余推导全部解，最后代入三个有序解验证逆向。[Bases.lean](DigitSquares/Bases.lean) 给出其他进制下的参数公式、计数所需的一一对应和九进制实例。

若要做独立类型检查，使用 Python 3 和含 `leanexport`、`nanoda_bin` 的 Lean 发行包运行 `python verify.py`。[复核脚本](verify.py) 会导出 [Audit.lean](Audit.lean) 中的全部定理及其依赖，分别交给 Lean 和 Nanoda 检查。[Nanoda 配置](nanoda.json) 只允许 `propext`、`Classical.choice`、`Quot.sound`。脚本只用 Python 标准库。

如需重排论文，在 [paper](paper/) 目录内对各个 `.tex` 文件分别运行两次 XeLaTeX。中文版使用 `xeCJK`，字体可用 Fandol 或源稿列出的 Windows 字体。

## 文献与署名

Dave Kirkby 在 [*Square Numbers 2*](https://assets.ctfassets.net/pc40tpn1u6ef/file-21885/f4c1658574299b181792f610da714138/18185-5.Book_4_-_square_numbers_2.pdf#page=7)（Investigation Bank Books 4，Eigen Publications，1986 年，第 5 项探究，第 5 页）中提出哪些初值最终会到达零的问题。Ian C. Brown 在 [*Sneaky Numbers: A Source of Investigations*](https://eric.ed.gov/?id=EJ445011)（*Mathematics in School*，1991 年第 20 卷第 3 期，第 12–13 页）中已经记录了互换对和不动点。另见[书目记录](https://openalex.org/W45644448)。

本文讨论如何从数位关系直接推导出解，并给出其他进制下的推广和形式化证明。我们不主张最先发现十进制中的这一现象。

**Sense** 为本次合作的公开署名。问题由人类合作者提出，OpenAI Codex 参与数学推导、形式化与撰写。本文为预印本。
