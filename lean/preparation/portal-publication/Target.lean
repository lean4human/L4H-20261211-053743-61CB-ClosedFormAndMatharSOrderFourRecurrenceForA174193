import Mathlib

open PowerSeries

-- Source (note.tex, eq:series): P(x)=1-8x+13x^2+24x^3-48x^4
noncomputable def matharP : PowerSeries ℚ :=
  1 - 8 * X + 13 * X ^ 2 + 24 * X ^ 3 - 48 * X ^ 4

-- Source (note.tex, eq:series): B(x)=1-6x+x^2+34x^3-26x^4-4x^5
noncomputable def matharB : PowerSeries ℚ :=
  1 - 6 * X + X ^ 2 + 34 * X ^ 3 - 26 * X ^ 4 - 4 * X ^ 5

-- Source: the square root s satisfies s(0)=1, s^2=1-4x
def IsSqrtOneSubFourX (s : PowerSeries ℚ) : Prop :=
  coeff 0 s = 1 ∧ s ^ 2 = 1 - 4 * X

-- Source (eq:series), with the denominator 2x^2(1-x)(1-4x)^2 cleared
-- (equivalent in the integral domain ℚ[[x]]).
def IsSeriesA (s A : PowerSeries ℚ) : Prop :=
  2 * X ^ 2 * (1 - X) * (1 - 4 * X) ^ 2 * A = matharP - matharB * s

-- Source: F(t)=t^4-5t^3+10t^2+14t-8
def matharF (t : ℚ) : ℚ := t ^ 4 - 5 * t ^ 3 + 10 * t ^ 2 + 14 * t - 8

-- Source (eq:closed)
def aClosed (n : ℕ) : ℚ :=
  matharF n * (Nat.centralBinom n : ℚ) / (2 * ((n : ℚ) + 1) * ((n : ℚ) + 2) * (2 * (n : ℚ) - 1)) - 1

def wishpool_target_prop : Prop :=
  -- existence and uniqueness of the series A in ℚ[[x]]
  (∃ s A : PowerSeries ℚ, IsSqrtOneSubFourX s ∧ IsSeriesA s A) ∧
  (∀ s₁ A₁ s₂ A₂ : PowerSeries ℚ, IsSqrtOneSubFourX s₁ → IsSeriesA s₁ A₁ →
      IsSqrtOneSubFourX s₂ → IsSeriesA s₂ A₂ → A₁ = A₂) ∧
  ∀ s A : PowerSeries ℚ, IsSqrtOneSubFourX s → IsSeriesA s A →
    (∀ n : ℕ, coeff n A = aClosed n) ∧
    (∀ n : ℕ, 4 ≤ n →
      let a : ℕ → ℚ := fun k => coeff k A
      let m : ℚ := n
      0 = -(m + 2) * (404489 * m - 1866368) * a n
        + (3147815 * m ^ 2 - 8680082 * m - 14098754) * a (n - 1)
        + 2 * (-2336439 * m ^ 2 + 652022 * m + 14514849) * a (n - 2)
        + 8 * (-1044770 * m ^ 2 + 10585023 * m - 20370553) * a (n - 3)
        + 8 * (642982 * m - 2004177) * (2 * m - 9) * a (n - 4))
