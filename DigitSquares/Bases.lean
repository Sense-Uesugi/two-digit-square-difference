import DigitSquares.Decimal

/-!
# Equal digit sums in arbitrary bases (Proposition 2)

Ordering the leading digits counts each unordered pair once. We work with
digits directly, with their full bounds included in the propositions.
-/

namespace DigitSquares.Bases

/-- Two legal base-B numerals (a,b) and (c,d) with a < c and equal sums. -/
structure Common (B a b c d : Int) : Prop where
  base : 2 ≤ B
  first : 1 ≤ a
  order : a < c
  last : c < B
  units₁ : 0 ≤ b ∧ b < B
  units₂ : 0 ≤ d ∧ d < B
  sums : a+b = c+d

def Signed (B a b c d : Int) : Prop :=
  Common B a b c d ∧ b*b - a*a = B*c+d ∧ d*d - c*c = B*a+b

def Absolute (B a b c d : Int) : Prop :=
  Common B a b c d ∧ magnitude (b*b - a*a) = B*c+d ∧ magnitude (d*d - c*c) = B*a+b

def Extra (B a b c d : Int) : Prop :=
  Absolute B a b c d ∧ ¬ Signed B a b c d

/-- Every signed solution survives the absolute value. -/
theorem signed_to_absolute {B a b c d : Int} (h : Signed B a b c d) :
    Absolute B a b c d := by
  obtain ⟨h, e₁, e₂⟩ := h
  have hB : 0 < B := by have := h.base; omega
  have ha := h.first
  have ho := h.order
  have hb := h.units₁
  have hd := h.units₂
  have := Int.mul_pos hB (show 0 < a by omega)
  have := Int.mul_pos hB (show 0 < c by omega)
  refine ⟨h, ?_, ?_⟩ <;> unfold magnitude <;> split <;> omega

/-! ## Equal sums for signed differences -/

private theorem sums_forced {B a b c d S : Int} (h : Signed B a b c d)
    (hs : a+b = S) : B-1 = 2*S ∧ 2*(a+c) = S-1 := by
  obtain ⟨⟨_, ha, ho, _, hb, _, he⟩, e₁, e₂⟩ := h
  have hS : S ≠ 0 := by omega
  have hb' : b = S-a := by omega
  have hd' : d = S-c := by omega
  subst b d
  have hprod : (B-1-2*S)*(c-a) = 0 := by
    have : (B-1-2*S)*(c-a) =
        (B*c+(S-c) - ((S-a)*(S-a)-a*a)) -
        (B*a+(S-a) - ((S-c)*(S-c)-c*c)) := by grind only
    omega
  have hB : B-1 = 2*S := by
    have := Int.mul_eq_zero.mp hprod
    omega
  have hsum : S*(S-1-2*(a+c)) = 0 := by
    have temp : B = 2*S+1 := by omega
    rw [temp] at e₁
    have : S*(S-1-2*(a+c)) = (S-a)*(S-a)-a*a - ((2*S+1)*c+(S-c)) := by grind only
    omega
  have hz := Int.mul_eq_zero.mp hsum
  omega

/-- The free parameter is precisely the leading digit a in the stated interval. -/
theorem signed_family (B a b c d : Int) :
    Signed B a b c d ↔
      ∃ r : Int, 4 ≤ r ∧ B = 4*r-1 ∧ 1 ≤ a ∧ a ≤ (r-2)/2 ∧
        c = r-1-a ∧ b = 2*r-1-a ∧ d = 2*r-1-c := by
  constructor
  · intro h
    have := sums_forced h (S := a+b) rfl
    obtain ⟨⟨_, ha, ho, _, _, _, he⟩, _, _⟩ := h
    exact ⟨a+c+1, by omega⟩
  · rintro ⟨r, hr, hB, ha, hu, hc, hb, hd⟩
    subst B b d c
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> omega
    · grind only
    · grind only

theorem signed_exists (B : Int) :
    (∃ a b c d, Signed B a b c d) ↔ ∃ r : Int, 4 ≤ r ∧ B = 4*r-1 := by
  constructor
  · rintro ⟨a, b, c, d, h⟩
    obtain ⟨r, hr, he, _⟩ := (signed_family ..).mp h
    exact ⟨r, hr, he⟩
  · rintro ⟨r, hr, hB⟩
    refine ⟨1, 2*r-2, r-2, r+1, (signed_family ..).mpr ?_⟩
    exact ⟨r, by omega⟩

/-- The four digits of a solution, with the smaller numeral first. -/
abbrev Solution (B : Int) :=
  {q : Int × Int × Int × Int // Signed B q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- A bijection from Fin ⌊(r-2)/2⌋ proves the exact count for each admissible base. -/
theorem signed_count (r : Int) (hr : 4 ≤ r) :
    ∃ f : Fin ((r-2)/2).toNat → Solution (4*r-1),
      (∀ i j, f i = f j → i = j) ∧ (∀ z, ∃ i, f i = z) := by
  let f : Fin ((r-2)/2).toNat → Solution (4*r-1) := fun i =>
    let a : Int := (i.val : Int)+1
    ⟨(a, 2*r-1-a, r-1-a, r+a), (signed_family ..).mpr ⟨r, by
      dsimp [a]
      have hi := i.isLt
      omega⟩⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have he := congrArg (fun z : Solution (4*r-1) => z.val.1) h
    change (i.val : Int)+1 = (j.val : Int)+1 at he
    apply Fin.ext
    omega
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    change Signed (4*r-1) a b c d at h
    obtain ⟨t, ht, he, ha, hu, hc, hb, hd⟩ := (signed_family ..).mp h
    refine ⟨⟨(a-1).toNat, by omega⟩, ?_⟩
    apply Subtype.ext
    simp only [f, Prod.mk.injEq]
    omega

/-- For each positive n, base 8n + 7 has exactly n such signed pairs. -/
theorem prescribed_count (n : Nat) (hn : 1 ≤ n) :
    ∃ f : Fin n → Solution (8*(n : Int)+7),
      (∀ i j, f i = f j → i = j) ∧ (∀ z, ∃ i, f i = z) := by
  have h := signed_count (2*(n : Int)+2) (by omega)
  have h₁ : ((2*(n : Int)+2-2)/2).toNat = n := by omega
  have h₂ : 4*(2*(n : Int)+2)-1 = 8*(n : Int)+7 := by omega
  rw [h₁, h₂] at h
  exact h

/-! ## What changes for the absolute rule? -/

/-- The smaller numeral must have the positive sign. An extra solution
is exactly one whose second signed difference is negative. -/
theorem extra_iff (B a b c d : Int) :
    Extra B a b c d ↔
      Common B a b c d ∧ b*b-a*a = B*c+d ∧ c*c-d*d = B*a+b := by
  constructor
  · rintro ⟨⟨h, h₁, h₂⟩, hn⟩
    have he : b*b-a*a = B*c+d := by
      unfold magnitude at h₁
      split at h₁
      · obtain ⟨hB, ha, ho, hc, hb, hd, _⟩ := h
        have hlt := Int.mul_lt_mul_of_pos_right (show a < B by omega)
            (show 0 < a by omega)
        have hle := Int.mul_le_mul_of_nonneg_left (show a ≤ c by omega)
            (show 0 ≤ B by omega)
        have := Int.mul_nonneg hb.1 hb.1
        omega
      · exact h₁
    refine ⟨h, he, ?_⟩
    unfold magnitude at h₂
    split at h₂
    · omega
    · exact False.elim (hn ⟨h, he, h₂⟩)
  · rintro ⟨h, h₁, h₂⟩
    have pos := Int.mul_pos (show 0 < B from Int.lt_of_lt_of_le (by decide) h.base)
        (show 0 < a from h.first)
    have hb := h.units₁
    have hd := h.units₂
    have hc := Int.mul_pos (show 0 < B from Int.lt_of_lt_of_le (by decide) h.base)
        (show 0 < c from Int.lt_trans h.first h.order)
    refine ⟨⟨h, ?_, ?_⟩, ?_⟩
    · unfold magnitude
      split <;> omega
    · unfold magnitude
      split <;> omega
    · rintro ⟨_, _, he⟩
      omega

/-- Equation (4) of the note. -/
theorem extra_linear {B a b c d S : Int} (h : Extra B a b c d) (hs : a+b = S) :
    (2*S)*a + (B-1)*c = S*(S-1) ∧ (2*S)*c - (B-1)*a = S*(S+1) := by
  obtain ⟨⟨_, _, _, _, _, _, he⟩, e₁, e₂⟩ := (extra_iff ..).mp h
  have hb : b = S-a := by omega
  have hd : d = S-c := by omega
  subst b d
  constructor
  · have : (2*S)*a + (B-1)*c - S*(S-1) = (B*c+(S-c)) - ((S-a)*(S-a)-a*a) := by
      grind only
    omega
  · have : (2*S)*c - (B-1)*a - S*(S+1) = (c*c-(S-c)*(S-c)) - (B*a+(S-a)) := by
      grind only
    omega

private theorem solveLinear {u v x y p q : Int} (hp : u*x+v*y = p) (hq : u*y-v*x = q) :
    (u*u+v*v)*x = u*p-v*q ∧ (u*u+v*v)*y = v*p+u*q := by
  rw [← hp, ← hq]
  constructor <;> grind only

/-- The determinant is positive, so a given base and sum allow at most
one pair added by the absolute value. -/
theorem extra_unique {B S a b c d a' b' c' d' : Int}
    (h : Extra B a b c d) (hs : a+b = S)
    (h' : Extra B a' b' c' d') (hs' : a'+b' = S) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have hB := h.1.1.base
  have ha := h.1.1.first
  have hb := h.1.1.units₁
  have he := h.1.1.sums
  have he' := h'.1.1.sums
  have hu : 0 < 2*S := by omega
  have hv : 0 < B-1 := by omega
  have det : (2*S)*(2*S)+(B-1)*(B-1) ≠ 0 := by
    have := Int.mul_pos hu hu
    have := Int.mul_pos hv hv
    omega
  have l := extra_linear h hs
  have l' := extra_linear h' hs'
  have s := solveLinear l.1 l.2
  have s' := solveLinear l'.1 l'.2
  have xa := Int.eq_of_mul_eq_mul_left det (s.1.trans s'.1.symm)
  have xc := Int.eq_of_mul_eq_mul_left det (s.2.trans s'.2.symm)
  omega

/-- On the line S = B - 1 the first leading digit is the parameter k. -/
theorem extra_family (B a b c d : Int) :
    (Extra B a b c d ∧ a+b = B-1) ↔
      1 ≤ a ∧ B = 5*a+4 ∧ b = 4*a+3 ∧ c = 3*a+2 ∧ d = 2*a+1 := by
  constructor
  · rintro ⟨h, hs⟩
    have he := h.1.1.sums
    have ha := h.1.1.first
    have hB := h.1.1.base
    have nz : B-1 ≠ 0 := by omega
    obtain ⟨e₁, e₂⟩ := extra_linear h hs
    have h₁ : 2*a+c = (B-1)-1 := by
      apply Int.eq_of_mul_eq_mul_left nz
      rw [← e₁]
      grind only
    have h₂ : 2*c-a = (B-1)+1 := by
      apply Int.eq_of_mul_eq_mul_left nz
      rw [← e₂]
      grind only
    omega
  · rintro ⟨ha, hB, hb, hc, hd⟩
    subst B b c d
    refine ⟨(extra_iff ..).mpr ⟨?_, ?_, ?_⟩, by omega⟩
    · constructor <;> omega
    · grind only
    · grind only

theorem extra_exists (B : Int) :
    (∃ a b c d, Extra B a b c d ∧ a+b = B-1) ↔ ∃ k : Int, 1 ≤ k ∧ B = 5*k+4 := by
  constructor
  · rintro ⟨a, b, c, d, h⟩
    have hc := (extra_family ..).mp h
    exact ⟨a, hc.1, hc.2.1⟩
  · rintro ⟨k, hk, he⟩
    exact ⟨k, 4*k+3, 3*k+2, 2*k+1, (extra_family ..).mpr ⟨hk, he, rfl, rfl, rfl⟩⟩

/-- (17)₉ and (53)₉ represent the decimal values 16 and 48. -/
theorem base_nine : Extra 9 1 7 5 3 ∧ 9*1+7 = (16 : Int) ∧ 9*5+3 = (48 : Int) := by
  exact ⟨((extra_family 9 1 7 5 3).mpr (by decide)).1, by decide⟩

end DigitSquares.Bases
