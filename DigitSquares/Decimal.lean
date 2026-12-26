import Std

/-!
# Two-digit returns under differences of digit squares

All quantities are integers, so subtraction is signed. The main results are
`signed_iff` and `absolute_iff`. They start with ordinary decimal integers
and recover their digits by division and remainder.
-/

namespace DigitSquares

def TwoDigit (x : Int) : Prop := 10 ≤ x ∧ x < 100

/-- The nonnegative magnitude of an integer. -/
def magnitude (z : Int) : Int := if z < 0 then -z else z

def signedStep (x : Int) : Int :=
  (x / 10 + x % 10) * (x % 10 - x / 10)

def absoluteStep (x : Int) : Int :=
  (x / 10 + x % 10) * magnitude (x % 10 - x / 10)

/-- Two directed steps, allowing a fixed point. -/
def Reciprocal (f : Int → Int) (x y : Int) : Prop :=
  TwoDigit x ∧ TwoDigit y ∧ f x = y ∧ f y = x

def Listed (x y : Int) : Prop :=
  (x = 16 ∧ y = 35) ∨ (x = 35 ∧ y = 16) ∨ (x = 48 ∧ y = 48)

private theorem sqNonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hh := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    have he : -x * -x = x*x := by grind
    omega

private theorem sqBound {x r : Int} (h₁ : -r ≤ x) (h₂ : x ≤ r) : x*x ≤ r*r := by
  have hp := Int.mul_nonneg (show 0 ≤ r-x by omega) (show 0 ≤ r+x by omega)
  have he : (r-x)*(r+x) = r*r - x*x := by grind
  omega

private theorem atLeastFour {z : Int} (hz : 0 ≤ z) (h : 10 ≤ z*z) : 4 ≤ z := by
  by_cases hh : z ≤ 3
  · have := Int.mul_self_le_mul_self hz hh
    omega
  · omega

private theorem evenSq {z : Int} (hz : z % 2 = 0) : (z*z) % 4 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : Int, z = 2*k := ⟨z / 2, by omega⟩
  have e : 2*k * (2*k) = 4*(k*k) := by grind
  omega

private theorem oddSq {z : Int} (hz : z % 2 = 1) : (z*z) % 8 = 1 := by
  -- Write any odd integer as 4k + 1 or 4k - 1.
  obtain ⟨k, hk⟩ : ∃ k : Int, z = 4*k+1 ∨ z = 4*k-1 :=
    ⟨(z+1)/4, by omega⟩
  rcases hk with rfl | rfl
  · have e : (4*k+1)*(4*k+1) = 8*(2*(k*k)+k)+1 := by grind
    omega
  · have e : (4*k-1)*(4*k-1) = 8*(2*(k*k)-k)+1 := by grind
    omega

private theorem sqMod (z : Int) : (z*z) % 4 = z % 2 := by
  by_cases h : z % 2 = 0
  · have := evenSq h
    omega
  · have := oddSq (z := z) (by omega)
    omega

/-- Decimal digit bounds for a leading digit and a units digit. -/
private def Digits (a b : Int) : Prop := 1 ≤ a ∧ a ≤ 9 ∧ 0 ≤ b ∧ b ≤ 9

private theorem digitsOf {x : Int} (hx : TwoDigit x) : Digits (x/10) (x%10) := by
  unfold TwoDigit at hx
  unfold Digits
  omega

private theorem signedFormula (a b : Int) : (a+b)*(b-a) = b*b - a*a := by grind

private theorem absFormula (a b : Int) :
    (a+b)*magnitude (b-a) = (if a ≤ b then b*b - a*a else a*a - b*b) := by
  unfold magnitude
  split
  · rw [ite_eq_right (by omega)]
    grind
  · rw [ite_eq_left (by omega)]
    grind

/-! ## Removing the absolute value (Section 2) -/

/-- A descending pair of digits would strictly decrease the number. -/
private theorem decreases {a b : Int} (h : Digits a b) : a*a - b*b < 10*a+b := by
  unfold Digits at h
  have h₁ := sqNonneg b
  have h₂ := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ 9-a by omega)
  have he : a*(9-a) = 9*a-a*a := by grind
  omega

/-- One increasing and one decreasing pair of digits is impossible in base ten. -/
private theorem mixedImpossible {a b c d : Int} (h : Digits a b) (g : Digits c d)
    (e₁ : b*b - a*a = 10*c+d) (e₂ : c*c - d*d = 10*a+b) : False := by
  unfold Digits at h g
  have ma := sqMod a
  have mb := sqMod b
  have mc := sqMod c
  have md := sqMod d
  have sameParity : a % 2 = c % 2 := by omega
  have multiple : ∃ j : Int, b + a%2 + d%2 = 4*j := by
    refine ⟨(c*c)/4 - (d*d)/4 - 5*(a/2) - 2*(a%2), ?_⟩
    clear ma mb e₁
    omega
  clear ma mb mc md
  have cd := sqNonneg d
  have hc := atLeastFour (z := c) (by omega) (by omega)
  have hc5 : 5 ≤ c := by
    by_cases he : c = 4
    · subst c
      omega
    · omega
  have aa := sqNonneg a
  have hb8 : 8 ≤ b := by
    by_cases hb : b ≤ 7
    · have := Int.mul_self_le_mul_self (a := b) (by omega) hb
      omega
    · omega
  -- Modulo four, b ≡ -(a² + d²), so b is 8 and both a and d are even.
  obtain ⟨j, hj⟩ := multiple
  have hf : b = 8 ∧ a % 2 = 0 ∧ d % 2 = 0 := by
    have : j = 2 := by omega
    omega
  obtain ⟨rfl, ha, hd⟩ := hf
  have a2 : 2 ≤ a := by omega
  have a4 := Int.mul_self_le_mul_self (by decide) a2
  have ht : a*a = 4 ∧ c = 6 ∧ d = 0 := by omega
  have aeq : a = 2 := by
    by_cases hh : 3 ≤ a
    · have := Int.mul_self_le_mul_self (by decide) hh
      omega
    · omega
  obtain ⟨_, rfl, rfl⟩ := ht
  subst a
  omega

private theorem absToSigned {a b c d : Int} (h : Digits a b) (g : Digits c d)
    (e₁ : (a+b)*magnitude (b-a) = 10*c+d)
    (e₂ : (c+d)*magnitude (d-c) = 10*a+b) :
    b*b - a*a = 10*c+d ∧ d*d - c*c = 10*a+b := by
  rw [absFormula] at e₁ e₂
  split at e₁ <;> split at e₂
  · exact ⟨e₁, e₂⟩
  · exact False.elim (mixedImpossible h g e₁ e₂)
  · exact False.elim (mixedImpossible g h e₂ e₁)
  · have := decreases h
    have := decreases g
    omega

/-! ## A pair of distinct numbers (Section 3) -/

private theorem increasing {a b c d : Int} (h : Digits a b) (g : Digits c d)
    (e : b*b - a*a = 10*c+d) : a < b ∧ 4 ≤ b := by
  unfold Digits at h g
  have := sqNonneg a
  constructor
  · by_cases hba : b ≤ a
    · have := Int.mul_self_le_mul_self (by omega) hba
      omega
    · omega
  · exact atLeastFour (by omega) (by omega)

/-- Compare the two expansions of x + y, completing the squares in a and c. -/
private theorem balance {a b c d : Int}
    (e₁ : b*b - a*a = 10*c+d) (e₂ : d*d - c*c = 10*a+b) :
    (b-d)*(b+d+1) = (a-5)*(a-5) - (c-5)*(c-5) := by
  have h : (b-d)*(b+d+1) - ((a-5)*(a-5) - (c-5)*(c-5)) =
      (b*b - a*a - (10*c+d)) - (d*d - c*c - (10*a+b)) := by grind only
  omega

private theorem adjacent {a b c d : Int} (h : Digits a b) (g : Digits c d)
    (e₁ : b*b - a*a = 10*c+d) (e₂ : d*d - c*c = 10*a+b)
    (hne : 10*a+b ≠ 10*c+d) (ho : d ≤ b) : b-d = 1 := by
  have ha := increasing h g e₁
  have hc := increasing g h e₂
  have key := balance e₁ e₂
  unfold Digits at h g
  have ss := sqNonneg (c-5)
  have ht : d < b := by
    by_cases he : b = d
    · subst b
      have hf : (a-c)*(a+c-10) = (a-5)*(a-5) - (c-5)*(c-5) := by grind only
      have hz : (a-c)*(a+c-10) = 0 := by
        rw [Int.sub_self, Int.zero_mul] at key
        omega
      have hor := Int.mul_eq_zero.mp hz
      have bd := Int.mul_le_mul (show d ≤ 9 by omega) (show d-1 ≤ 8 by omega)
          (by omega) (by decide)
      have id₁ : d*(d-1) = d*d-d := by grind only
      have id₂ : (c-5)*(c-5) = c*c-10*c+25 := by grind only
      omega
    · omega
  have top := sqBound (x := a-5) (r := 4) (by omega) (by omega)
  by_cases big : 2 ≤ b-d
  · have low := Int.mul_le_mul big (show 11 ≤ b+d+1 by omega) (by decide) (by omega)
    omega
  · omega

/-- With the larger units digit first the pair is forced, including its order. -/
private theorem distinctOrdered {a b c d : Int} (h : Digits a b) (g : Digits c d)
    (e₁ : b*b - a*a = 10*c+d) (e₂ : d*d - c*c = 10*a+b)
    (hne : 10*a+b ≠ 10*c+d) (ho : d ≤ b) :
    10*a+b = 16 ∧ 10*c+d = 35 := by
  have hgap := adjacent h g e₁ e₂ hne ho
  have key := balance e₁ e₂
  rw [hgap, Int.one_mul] at key
  have ha := increasing h g e₁
  have hc := increasing g h e₂
  unfold Digits at h g
  have ss := sqNonneg (c-5)
  have ha1 : a = 1 := by
    by_cases he : 2 ≤ a
    · have := sqBound (x := a-5) (r := 3) (by omega) (by omega)
      omega
    · omega
  subst a
  have hm := sqMod (c-5)
  have parity : c % 2 = 1 ∧ d % 2 = 1 := by omega
  have mc := oddSq parity.1
  have md := oddSq parity.2
  have hb : b = 6 := by omega
  subst b
  omega

/-! ## The fixed point (Section 4) -/

/-- The elementary primality check for 11. A nontrivial factorisation
would have a factor 2 or 3, because 4 * 4 > 11. -/
private theorem factorsEleven {m n : Nat} (he : m*n = 11) : m = 1 ∨ n = 1 := by
  have small : ∀ i j : Nat, i ≤ 3 → i*j = 11 → i = 1 := by
    intro i j hi hij
    have hp : i ≠ 0 := by
      intro hz
      subst i
      omega
    by_cases h : i = 1
    · exact h
    · have ht : i = 2 ∨ i = 3 := by omega
      rcases ht with rfl | rfl <;> omega
  by_cases hm : m ≤ 3
  · exact Or.inl (small m n hm he)
  · by_cases hn : n ≤ 3
    · exact Or.inr (small n m hn (by rw [Nat.mul_comm, he]))
    · have := Nat.mul_le_mul (show 4 ≤ m by omega) (show 4 ≤ n by omega)
      omega

private theorem elevenDvdSecond {p q : Int} (hp : 1 ≤ p) (hb : p < 11)
    (hd : 11 ∣ p*q) : 11 ∣ q := by
  have h : 11 ∣ p.natAbs*q.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natAbs_dvd_natAbs.mpr hd
  obtain ⟨u, v, hu, hv, he⟩ := Nat.dvd_mul.mp h
  have hu' := Nat.le_of_dvd (show 0 < p.natAbs by omega) hu
  rcases factorsEleven he with rfl | rfl
  · have hv' : v = 11 := by omega
    rw [hv'] at hv
    exact Int.natAbs_dvd_natAbs.mp hv
  · omega

private theorem fixed {a b : Int} (h : Digits a b) (e : b*b - a*a = 10*a+b) :
    10*a+b = 48 := by
  have ha := increasing h h e
  unfold Digits at h
  have hf : (b-a)*(a+b-1) = 11*a := by
    have : (b-a)*(a+b-1) = (b*b-a*a) - (b-a) := by grind only
    omega
  have hd := elevenDvdSecond (p := b-a) (q := a+b-1) (by omega) (by omega) ⟨a, hf⟩
  have hs : a+b-1 = 11 := by omega
  rw [hs] at hf
  omega

/-! ## Theorem 1, including the converse and both orders -/

private theorem classify {a b c d : Int} (h : Digits a b) (g : Digits c d)
    (e₁ : b*b - a*a = 10*c+d) (e₂ : d*d - c*c = 10*a+b) :
    Listed (10*a+b) (10*c+d) := by
  unfold Listed
  by_cases he : 10*a+b = 10*c+d
  · have := fixed h (e₁.trans he.symm)
    omega
  · by_cases ho : d ≤ b
    · exact Or.inl (distinctOrdered h g e₁ e₂ he ho)
    · have h' := distinctOrdered g h e₂ e₁ (Ne.symm he) (by omega)
      exact Or.inr (Or.inl ⟨h'.2, h'.1⟩)

private theorem decimalExpansion (x : Int) : 10*(x/10)+x%10 = x := by omega

/-- Signed differences of squares, on actual two-digit integers. -/
theorem signed_iff (x y : Int) : Reciprocal signedStep x y ↔ Listed x y := by
  constructor
  · rintro ⟨hx, hy, hxy, hyx⟩
    unfold signedStep at hxy hyx
    rw [signedFormula] at hxy hyx
    have h := classify (digitsOf hx) (digitsOf hy)
      (hxy.trans (decimalExpansion y).symm) (hyx.trans (decimalExpansion x).symm)
    rw [decimalExpansion, decimalExpansion] at h
    exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      unfold Reciprocal TwoDigit <;> decide

/-- Absolute differences of squares, without any assumption on digit order. -/
theorem absolute_iff (x y : Int) : Reciprocal absoluteStep x y ↔ Listed x y := by
  constructor
  · rintro ⟨hx, hy, hxy, hyx⟩
    have e := absToSigned (digitsOf hx) (digitsOf hy)
      (hxy.trans (decimalExpansion y).symm) (hyx.trans (decimalExpansion x).symm)
    have h := classify (digitsOf hx) (digitsOf hy) e.1 e.2
    rw [decimalExpansion, decimalExpansion] at h
    exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      unfold Reciprocal TwoDigit <;> decide

theorem same_returns (x y : Int) :
    Reciprocal absoluteStep x y ↔ Reciprocal signedStep x y :=
  (absolute_iff x y).trans (signed_iff x y).symm

/-- Putting the smaller number first counts the unordered pair exactly once. -/
theorem unique_exchange (x y : Int) :
    (x < y ∧ Reciprocal absoluteStep x y) ↔ (x = 16 ∧ y = 35) := by
  rw [absolute_iff]
  unfold Listed
  omega

theorem unique_fixed_point (x : Int) :
    (TwoDigit x ∧ absoluteStep x = x) ↔ x = 48 := by
  have h := absolute_iff x x
  unfold Reciprocal Listed at h
  constructor
  · rintro ⟨ht, he⟩
    have := h.mp ⟨ht, ht, he, he⟩
    omega
  · rintro rfl
    unfold TwoDigit
    decide

end DigitSquares
