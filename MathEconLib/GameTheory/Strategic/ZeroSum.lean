/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.ForMathlib.Order.SaddlePoint
public import MathEconLib.GameTheory.Strategic.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Zero-sum games: Nash equilibria are saddle points

In a two-player game where player 1's payoff is the negation of player 0's, player 0 maximizes
and player 1 minimizes the same function. A profile is then a Nash equilibrium exactly when it is
a saddle point of player 0's payoff: no unilateral deviation by player 0 raises it and no
unilateral deviation by player 1 lowers it. The profile supplies the incumbent actions, so the
equivalence needs no finiteness, topology, or nonemptiness assumptions, and the two players may
have different action types.

## Main statements

* `StrategicGame.isNash_iff_saddle_of_zeroSum`: In a zero-sum two-player game, Nash equilibrium
  is equivalent to the two saddle inequalities for player 0's payoff.
* `StrategicGame.isNash_iff_isSaddlePointOn_of_zeroSum`: The same statement in terms of
  Mathlib's `IsSaddlePointOn`, with the minimizing action first.
* `StrategicGame.payoff_zero_eq_of_isSaddlePointOn`: Any two profiles whose actions form saddle
  points of player 0's payoff give player 0 the same payoff.
* `StrategicGame.payoff_eq_of_isNash_of_zeroSum`: In a zero-sum two-player game, every player
  receives the same payoff in any two Nash equilibria.

## Tags

zero-sum game, saddle point, nash equilibrium
-/

@[expose] public section

namespace MathEconLib.GameTheory.StrategicGame

variable {A : Fin 2 → Type*} {V : Type*}

/-- In a two-player game where player 1's payoff is the negation of player 0's, a profile is Nash
exactly when player 0 cannot raise and player 1 cannot lower player 0's payoff by a unilateral
deviation. -/
theorem isNash_iff_saddle_of_zeroSum [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
    (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) (s : ∀ i, A i) :
    G.IsNash s ↔
      (∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s) ∧
      ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁) := by
  simp only [isNash_iff, Fin.forall_fin_two, hG, Pi.neg_apply, neg_le_neg_iff]

/-- Replacing the second coordinate of a two-player profile is the same as rebuilding the profile
from player 0's incumbent action and the new action of player 1. -/
private lemma piFinTwoEquiv_symm_mk_zero (s : ∀ i, A i) (a₁ : A 1) :
    (piFinTwoEquiv A).symm (s 0, a₁) = Function.update s 1 a₁ := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [piFinTwoEquiv]

/-- Replacing the first coordinate of a two-player profile is the same as rebuilding the profile
from the new action of player 0 and player 1's incumbent action. -/
private lemma piFinTwoEquiv_symm_mk_one (s : ∀ i, A i) (a₀ : A 0) :
    (piFinTwoEquiv A).symm (a₀, s 1) = Function.update s 0 a₀ := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [piFinTwoEquiv]

/-- In a two-player zero-sum game, a profile is Nash exactly when its actions form a saddle point
of player 0's payoff, viewed as a function of player 1's minimizing action and then player 0's
maximizing action. -/
theorem isNash_iff_isSaddlePointOn_of_zeroSum [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    (s : ∀ i, A i) :
    G.IsNash s ↔ IsSaddlePointOn Set.univ Set.univ
      (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁)))
      (s 1) (s 0) := by
  rw [G.isNash_iff_saddle_of_zeroSum hG]
  simp only [IsSaddlePointOn, Set.mem_univ, forall_const, piFinTwoEquiv_symm_mk_zero,
    piFinTwoEquiv_symm_mk_one]
  constructor
  · rintro ⟨h₀, h₁⟩ a₁ a₀
    exact (h₀ a₀).trans (h₁ a₁)
  · intro h
    refine ⟨fun a₀ ↦ ?_, fun a₁ ↦ ?_⟩
    · simpa using h (s 1) a₀
    · simpa using h a₁ (s 0)

/-- Two profiles whose actions form saddle points of player 0's payoff, with player 1's minimizing
action first, give player 0 the same payoff. This needs no zero-sum assumption. -/
theorem payoff_zero_eq_of_isSaddlePointOn [PartialOrder V] (G : StrategicGame (Fin 2) A V)
    {s s' : ∀ i, A i}
    (hs : IsSaddlePointOn Set.univ Set.univ
      (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁))) (s 1) (s 0))
    (hs' : IsSaddlePointOn Set.univ Set.univ
      (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁))) (s' 1) (s' 0)) :
    G.payoff 0 s = G.payoff 0 s' := by
  rw [← (piFinTwoEquiv A).symm_apply_apply s, ← (piFinTwoEquiv A).symm_apply_apply s']
  exact (hs.value_eq (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hs' :)

/-- In a two-player zero-sum game, each player receives the same payoff in any two Nash
equilibria. -/
theorem payoff_eq_of_isNash_of_zeroSum [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
    (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) {s s' : ∀ i, A i}
    (hs : G.IsNash s) (hs' : G.IsNash s') (i : Fin 2) :
    G.payoff i s = G.payoff i s' := by
  have h₀ := G.payoff_zero_eq_of_isSaddlePointOn
    ((G.isNash_iff_isSaddlePointOn_of_zeroSum hG s).1 hs)
    ((G.isNash_iff_isSaddlePointOn_of_zeroSum hG s').1 hs')
  revert i
  simp [Fin.forall_fin_two, hG, h₀]

end MathEconLib.GameTheory.StrategicGame
