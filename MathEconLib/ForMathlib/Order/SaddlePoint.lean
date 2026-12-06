/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import Mathlib.Order.SaddlePoint

/-!
# Saddle values

Mathlib's `IsSaddlePointOn X Y f a b` puts the minimizing argument `a` first: `f a y ≤ f x b` for
all `x ∈ X` and `y ∈ Y`. Any two saddle points whose coordinates lie in the feasible sets have the
same value, so the value of a saddle point does not depend on which one is chosen.

## Main statements

* `IsSaddlePointOn.value_eq`: Two saddle points with feasible coordinates have the same value.

## Tags

saddle point, minimax, game value
-/

@[expose] public section

variable {E F β : Type*} {X : Set E} {Y : Set F} {f : E → F → β}

/-- Two saddle points of `f` on `X × Y` whose coordinates lie in `X` and `Y` have the same value.
The interchangeability lemmas `IsSaddlePointOn.swap_left` and `IsSaddlePointOn.swap_right` give
the mixed pairs; this lemma compares the values themselves. -/
theorem IsSaddlePointOn.value_eq [PartialOrder β] {a a' : E} {b b' : F} (ha : a ∈ X)
    (hb : b ∈ Y) (ha' : a' ∈ X) (hb' : b' ∈ Y) (h : IsSaddlePointOn X Y f a b)
    (h' : IsSaddlePointOn X Y f a' b') :
    f a b = f a' b' :=
  le_antisymm ((h a' ha' b hb).trans (h' a' ha' b hb))
    ((h' a ha b' hb').trans (h a ha b' hb'))
