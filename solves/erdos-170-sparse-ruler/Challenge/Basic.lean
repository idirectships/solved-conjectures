import Std

namespace Erdős170

def numerator : Nat := 149366098869817523990409
def denominator : Nat := 51200000000000000000000

/-- The list represents its set of marks exactly once. Addition specifies the
    orientation of a measured distance, including distance zero. -/
def CompleteRestricted (n : Nat) (marks : List Nat) : Prop :=
  marks.Nodup ∧ (∀ x : Nat, x ∈ marks → x ≤ n) ∧
    ∀ d : Nat, d ≤ n → ∃ y : Nat, y ∈ marks ∧ ∃ x : Nat, x ∈ marks ∧ y + d = x

/-- Integer form of convergence of |A_n|²/n to numerator/denominator.
    The absolute error is eventually at most 1/k for each positive k. -/
def ExactLimit (family : Nat → List Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → 0 < n →
    let lhs := k * denominator * (family n).length ^ 2
    let rhs := k * numerator * n
    lhs ≤ rhs + denominator * n ∧ rhs ≤ lhs + denominator * n

/-- Standalone target for the padded family. The two theorems below
    prove the rational threshold comparisons. -/
def FamilyStatement : Prop :=
  ∃ family : Nat → List Nat,
    (∀ n : Nat, 0 < n → CompleteRestricted n (family n)) ∧
    ExactLimit family ∧
    (∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      100000 * (family n).length ^ 2 ≤ 291731 * n)

theorem cost_below_eventual_bound :
    100000 * numerator < 291731 * denominator := by decide

theorem eventual_bound_below_target : 25 * 291731 < 73 * 100000 := by decide

end Erdős170
