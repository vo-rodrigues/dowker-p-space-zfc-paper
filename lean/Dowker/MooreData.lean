module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Interval.Set.Basic

public section

namespace Dowker

/-- The lower-trace and coherent-function data used in Moore's oscillation argument.
The first argument of `e` is the column index. The first argument of `L` is the
smaller endpoint of the walk. -/
structure OscillationData (X : Type*) [LinearOrder X] where
  e : X → X → ℕ
  L : X → X → Finset X
  traceBelow : ∀ {a b x}, x ∈ L a b → x < a
  traceNonempty : ∀ {a b}, (∃ x, x < a) → a < b → (L a b).Nonempty
  traceConcat : ∀ {a d b}, (∃ x, x < a) → a < d → d < b →
    (∀ x ∈ L d b, ∀ y ∈ L a d, x < y) → L a b = L d b ∪ L a d
  traceTail : ∀ {d}, (∃ x, x < d) → (∀ x < d, ∃ y < d, x < y) →
    ∀ η < d, ∃ γ < d, ∀ x, γ < x → x < d → ∀ z ∈ L x d, η < z
  eFinite : ∀ b n, {x | x < b ∧ e b x ≤ n}.Finite
  eCoherent : ∀ {d b c}, d ≤ b → d ≤ c → {x | x < d ∧ e b x ≠ e c x}.Finite
  eCountable : ∀ d, {f : Set.Iio d → ℕ | ∃ b, d ≤ b ∧ f = fun x : Set.Iio d ↦ e b x}.Countable

end Dowker
