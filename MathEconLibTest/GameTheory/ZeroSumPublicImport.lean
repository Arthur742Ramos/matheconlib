/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib

/-!
# Public zero-sum saddle-point interface

Import only the library umbrella, so the worked examples cannot supply a missing public export.
These checks pin the zero-sum equivalence between Nash equilibria and saddle points of player 0's
payoff, for pure actions, finite weights, and probability measures, over a generic payoff type
with the assumptions each theorem states. Each equivalence is used in both directions, and the
negation lemmas behind the mixed versions are pinned too. Saddle values are pinned for saddle
points with differently typed coordinates, minimizer first; for two-player games through
`piFinTwoEquiv` without a zero-sum assumption; and for pure and finite mixed Nash equilibria of
zero-sum games. A concrete game gives the two players different action types.
-/

@[expose] public section

open MathEconLib.GameTheory MathEconLib.Probability MeasureTheory

namespace MathEconLibTest.GameTheory.ZeroSumPublicImport

/-- Two saddle points with feasible coordinates have the same value. The minimizing coordinate
comes first, and its type may differ from the maximizing one. -/
example {E F β : Type*} [PartialOrder β] {X : Set E} {Y : Set F} {f : E → F → β} {a a' : E}
    {b b' : F} (ha : a ∈ X) (hb : b ∈ Y) (ha' : a' ∈ X) (hb' : b' ∈ Y)
    (h : IsSaddlePointOn X Y f a b) (h' : IsSaddlePointOn X Y f a' b') :
    f a b = f a' b' :=
  h.value_eq ha hb ha' hb' h'

section Generic

variable {A : Fin 2 → Type*} {V : Type*}

/-- Saddle points of player 0's payoff, with player 1's minimizing action first, give player 0
the same payoff; no zero-sum assumption is needed. -/
example [PartialOrder V] (G : StrategicGame (Fin 2) A V) {s s' : ∀ i, A i}
    (hs : IsSaddlePointOn Set.univ Set.univ
      (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁))) (s 1) (s 0))
    (hs' : IsSaddlePointOn Set.univ Set.univ
      (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁))) (s' 1) (s' 0)) :
    G.payoff 0 s = G.payoff 0 s' :=
  G.payoff_zero_eq_of_isSaddlePointOn hs hs'

section Pure

variable [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]

/-- Pure Nash equilibrium of a zero-sum game gives the saddle inequalities. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) {s : ∀ i, A i}
    (hs : G.IsNash s) :
    (∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s) ∧
      ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁) :=
  (G.isNash_iff_saddle_of_zeroSum hG s).1 hs

/-- The saddle inequalities give pure Nash equilibrium of a zero-sum game. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) {s : ∀ i, A i}
    (h₀ : ∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s)
    (h₁ : ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁)) :
    G.IsNash s :=
  (G.isNash_iff_saddle_of_zeroSum hG s).2 ⟨h₀, h₁⟩

/-- Mathlib's saddle-point view puts player 1's minimizing action first. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) (s : ∀ i, A i) :
    G.IsNash s ↔ IsSaddlePointOn Set.univ Set.univ
      (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁)))
      (s 1) (s 0) :=
  G.isNash_iff_isSaddlePointOn_of_zeroSum hG s

/-- Each player receives the same payoff in any two pure Nash equilibria of a zero-sum game. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) {s s' : ∀ i, A i}
    (hs : G.IsNash s) (hs' : G.IsNash s') (i : Fin 2) :
    G.payoff i s = G.payoff i s' :=
  G.payoff_eq_of_isNash_of_zeroSum hG hs hs' i

end Pure

section Finite

variable [∀ i, Fintype (A i)] [AddCommGroup V] [Module ℝ V]

/-- Finite expectation commutes with negation. -/
example {α : Type*} [Fintype α] (d : FinDist α) (f : α → V) : d.expect (-f) = -d.expect f :=
  d.expect_neg f

/-- Finite expected payoffs of a zero-sum game are zero-sum. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) :
    G.finiteExpectedPayoff 1 = -G.finiteExpectedPayoff 0 :=
  G.finiteExpectedPayoff_one_eq_neg_of_zeroSum hG

variable [PartialOrder V] [IsOrderedAddMonoid V]

/-- Finite mixed Nash equilibrium of a zero-sum game gives the saddle inequalities. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.FiniteMixedStrategy A} (hσ : G.IsFiniteMixedNash σ) :
    (∀ τ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ) ∧
      ∀ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ) :=
  (G.isFiniteMixedNash_iff_saddle_of_zeroSum hG σ).1 hσ

/-- The finite saddle inequalities give finite mixed Nash equilibrium of a zero-sum game. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.FiniteMixedStrategy A}
    (h₀ : ∀ τ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ)
    (h₁ : ∀ τ : FinDist (A 1),
      G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) :
    G.IsFiniteMixedNash σ :=
  (G.isFiniteMixedNash_iff_saddle_of_zeroSum hG σ).2 ⟨h₀, h₁⟩

/-- Each player receives the same finite expected payoff in any two finite mixed Nash equilibria
of a zero-sum game. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    {σ σ' : StrategicGame.FiniteMixedStrategy A} (hσ : G.IsFiniteMixedNash σ)
    (hσ' : G.IsFiniteMixedNash σ') (i : Fin 2) :
    G.finiteExpectedPayoff i σ = G.finiteExpectedPayoff i σ' :=
  G.finiteMixedExtension.payoff_eq_of_isNash_of_zeroSum
    (G.finiteExpectedPayoff_one_eq_neg_of_zeroSum hG) hσ hσ' i

end Finite

section Measurable

variable [∀ i, MeasurableSpace (A i)] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Integrated payoffs of a zero-sum game are zero-sum. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) :
    G.mixedExtension.payoff 1 = -G.mixedExtension.payoff 0 :=
  G.mixedExtension_payoff_one_eq_neg_of_zeroSum hG

variable [PartialOrder V] [IsOrderedAddMonoid V]

/-- With integrable unilateral payoffs, mixed Nash equilibrium of a zero-sum game gives the saddle
inequalities for integrated payoffs. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.MixedStrategy A}
    (hint : ∀ i τ, Integrable (G.payoff i)
      (Measure.pi (fun j ↦ (Function.update σ i τ j : Measure (A j)))))
    (hσ : G.IsMixedNash σ) :
    (∀ τ : ProbabilityMeasure (A 0),
      G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ) ∧
      ∀ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ) :=
  (G.isMixedNash_iff_saddle_of_zeroSum hG σ hint).1 hσ

/-- With integrable unilateral payoffs, the saddle inequalities for integrated payoffs give mixed
Nash equilibrium of a zero-sum game. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.MixedStrategy A}
    (hint : ∀ i τ, Integrable (G.payoff i)
      (Measure.pi (fun j ↦ (Function.update σ i τ j : Measure (A j)))))
    (h₀ : ∀ τ : ProbabilityMeasure (A 0),
      G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ)
    (h₁ : ∀ τ : ProbabilityMeasure (A 1),
      G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ)) :
    G.IsMixedNash σ :=
  (G.isMixedNash_iff_saddle_of_zeroSum hG σ hint).2 ⟨h₀, h₁⟩

end Measurable

end Generic

/-! ### Different action types -/

/-- Player 0 has one action and player 1 chooses a Boolean; player 0 receives one when player 1
chooses `true`, and player 1 receives the negation. -/
def unitBoolGame : StrategicGame (Fin 2) ![Unit, Bool] ℝ where
  payoff i s :=
    if i = 0 then (bif (s 1 : Bool) then 1 else 0) else (bif (s 1 : Bool) then -1 else 0)

/-- The profile in which player 1 chooses `false`. -/
def unitFalse : ∀ i, ![Unit, Bool] i := (piFinTwoEquiv _).symm ((), false)

/-- Player 1's payoff in `unitBoolGame` is the negation of player 0's. -/
lemma unitBoolGame_zeroSum : unitBoolGame.payoff 1 = -unitBoolGame.payoff 0 := by
  funext s
  simp only [unitBoolGame, Pi.neg_apply, one_ne_zero, ite_false, ite_true]
  generalize (s 1 : Bool) = b
  cases b <;> norm_num

/-- The saddle inequalities show that player 1 choosing `false` is a Nash equilibrium. -/
example : unitBoolGame.IsNash unitFalse := by
  refine (unitBoolGame.isNash_iff_saddle_of_zeroSum unitBoolGame_zeroSum _).2 ⟨?_, ?_⟩
  · intro a₀
    simp [unitBoolGame, unitFalse, piFinTwoEquiv]
  · intro a₁
    have h : (unitFalse 1 : Bool) = false := rfl
    simp only [unitBoolGame, Function.update_self, h]
    cases a₁ <;> norm_num

end MathEconLibTest.GameTheory.ZeroSumPublicImport
