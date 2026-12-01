/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.RochetEfficiency
public import MathEconLibExamples.Mechanism.SecondPricePivot
import Mathlib.Tactic.NormNum

/-!
# Rochet payments for the two-bidder second-price allocation

Bidder zero wins ties between nonnegative bids. Feasible maximization gives cyclic monotonicity
of this allocation, so anchored Rochet transfers implement it. The specified second-price
payments have their own truthfulness proof in `SecondPricePivot.isDSIC`.

Against a bid of one, bidder zero loses at zero, wins the tie at one and still wins at two.
The path through the tie bounds the zero-anchored payment at two above by one. The truthful
pivot payment relative to its charge at zero supplies the matching lower bound.
-/

public section

namespace MathEconLib.Examples.Mechanism.SecondPriceRochet

open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism.Quasilinear
open SecondPricePivot
open scoped NNReal

/-- Fixing either rival bid gives a cyclically monotone slice of the welfare maximizer. -/
theorem winner_sliceCyclicallyMonotone : SliceCyclicallyMonotone bidderValue winner :=
  sliceCyclicallyMonotone_of_isTotalValueMaximizingOn (M := auction) winner_maximizes

/-- Rochet transfers at any anchor implement the auction's allocation. -/
theorem isDSIC_rochet_winner (a : Fin 2 → ℝ≥0) :
    DirectMechanism.IsDSIC environment (rochet bidderValue winner a) :=
  isDSIC_rochet winner_sliceCyclicallyMonotone a

/-- At bids `(2, 1)`, the Rochet payment from bidder zero, anchored at zero, is one. -/
theorem payment_rochet_two_one :
    let r : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then 2 else 1
    (rochet bidderValue winner (fun _ ↦ 0)).payment 0 r = 1 := by
  intro r
  apply le_antisymm
  · rw [payment_rochet]
    refine ((winner_sliceCyclicallyMonotone 0 r).pathPotential_le
      (Quiver.Complete.path 2 [] 0) (Quiver.Complete.path 0 [1] 2)).trans_eq ?_
    norm_num [misreportLoss, bidderValue, winner, Function.update, r]
  · have h := payment_sub_le_payment_rochet (v := bidderValue) SecondPricePivot.isDSIC
      (fun _ ↦ 0) 0 r
    have hwin : auction.payment 0 r = 1 := two_one.2.1
    have hzero : auction.payment 0 (Function.update r 0 0) = 0 := by
      rw [SecondPricePivot.payment]
      norm_num [winner, Function.update, r]
    rw [hwin, hzero, sub_zero] at h
    exact h

end MathEconLib.Examples.Mechanism.SecondPriceRochet
