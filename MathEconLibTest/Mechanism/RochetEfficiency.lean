/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLibExamples.Mechanism.SecondPriceRochet
import MathEconLib.Mechanism
import MathEconLibExamples.Mechanism.FeasibleEfficiency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Feasible efficiency and normalized implementing payments

The unit allocation is cyclically monotone even though the unrestricted quantity domain has
no maximizer. The two-bidder example agrees with the pivot payment at bids `(2, 1)`. A buyer
with values zero and two buys only at two. Prices one and two both implement this allocation
and charge zero at the low report. The anchored Rochet price is two. At price three the high
type strictly prefers the low report.
-/

open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

namespace MathEconLibTest.Mechanism.RochetEfficiency

open MathEconLib.Examples.Mechanism.FeasibleEfficiency
  MathEconLib.Mechanism.Auctions.FirstAndSecondPay in
example : SliceCyclicallyMonotone (fun i t x ↦ t * x i) (rule 1).outcome ∧
    ¬ IsTotalValueMaximizingOn (privateValues 1) (rule 1) Set.univ :=
  ⟨sliceCyclicallyMonotone_of_isTotalValueMaximizingOn rule_one_isTotalValueMaximizingOn,
    not_isTotalValueMaximizingOn_univ _⟩

open MathEconLib.Examples.Mechanism.SecondPricePivot
  MathEconLib.Examples.Mechanism.SecondPriceRochet in
open scoped NNReal in
/-- Bidder zero's zero-anchored Rochet payment agrees with the pivot charge at bids `(2, 1)`. -/
public theorem payment_rochet_eq_pivot_two_one :
    let r : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then 2 else 1
    (rochet bidderValue winner (fun _ ↦ 0)).payment 0 r = auction.payment 0 r :=
  payment_rochet_two_one.trans two_one.2.1.symm

private def value (_ : Unit) (t sale : Bool) : ℝ := if t && sale then 2 else 0

private abbrev low : Unit → Bool := fun _ ↦ false
private abbrev high : Unit → Bool := fun _ ↦ true

private noncomputable def posted (p : ℝ) : DirectMechanism Unit (fun _ ↦ Bool) Bool where
  outcome r := r ()
  transfer _ r := if r () then -p else 0

private theorem posted_maximizes (p : ℝ) :
    IsTotalValueMaximizingOn (.ofPrivate value) (posted p) Set.univ := by
  rw [isTotalValueMaximizingOn_iff]
  intro r
  refine ⟨Set.mem_univ _, fun o _ ↦ ?_⟩
  cases h : r () <;> cases o <;> simp [QuasilinearEnvironment.totalValue, posted, value, h]

private theorem isDSIC_posted (p : ℝ) (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2) :
    IsDSIC (.ofPrivate value) (posted p) := by
  rw [isDSIC_ofPrivate_iff]
  rintro ⟨⟩ r t
  cases h : r () <;> cases t <;> simp [posted, value, h] <;> linarith

example : IsDSIC (.ofPrivate value) (posted 1) ∧ IsDSIC (.ofPrivate value) (posted 2) ∧
    (posted 1).outcome = (posted 2).outcome ∧
    (posted 1).payment () low = 0 ∧ (posted 2).payment () low = 0 ∧
    (posted 1).payment () high = 1 ∧ (posted 2).payment () high = 2 := by
  refine ⟨isDSIC_posted 1 (by norm_num) (by norm_num), isDSIC_posted 2 (by norm_num) le_rfl,
    rfl, ?_⟩
  simp [posted, low, high]

example : (rochet value (posted 2).outcome low).payment () high = 2 := by
  have hic := isDSIC_posted 2 (by norm_num) le_rfl
  have hcyc := sliceCyclicallyMonotone_of_isTotalValueMaximizingOn (posted_maximizes 2)
  apply le_antisymm
  · simpa [misreportLoss, value, posted, low, high] using (payment_rochet_bounds hcyc low high ()).2
  · calc
      (2 : ℝ) = (posted 2).payment () high -
          (posted 2).payment () (Function.update high () (low ())) := by simp [posted, low, high]
      _ ≤ _ := payment_sub_le_payment_rochet hic low () high

example : IsTotalValueMaximizingOn (.ofPrivate value) (posted 3) Set.univ ∧
    ¬ IsDSIC (.ofPrivate value) (posted 3) := by
  refine ⟨posted_maximizes 3, ?_⟩
  intro hic
  have h := hic.slice () low true false
  norm_num [posted, value] at h

end MathEconLibTest.Mechanism.RochetEfficiency
