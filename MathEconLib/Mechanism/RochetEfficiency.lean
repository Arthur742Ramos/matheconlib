/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.Core.Efficiency
public import MathEconLib.Mechanism.CyclicMonotonicity
import Mathlib.Tactic.Linarith

/-!
# Cyclic monotonicity of efficient private-value rules

Fix the other agents' reports, let `f t` be the selected outcome and let `W` be opponents'
welfare. Optimality at `t` and feasibility of `f s` give
`W (f s) - W (f t) ≤ v i t (f t) - v i t (f s)`. The welfare differences telescope along every
closed path of reports. Rochet's characterization then supplies implementing transfers.

## References

Jean-Charles Rochet (1987), *A necessary and sufficient condition for rationalizability in a
quasi-linear context*, *Journal of Mathematical Economics* **16**(2), 191–200.
[DOI](https://doi.org/10.1016/0304-4068(87)90007-3).
-/

public section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

/-- Selecting a reported total-value maximizer on a fixed feasible set makes each private-value
slice cyclically monotone. Only the selected outcomes enter the conclusion. -/
theorem sliceCyclicallyMonotone_of_isTotalValueMaximizingOn
    {I : Type*} {T : I → Type*} {O : Type*} [Fintype I] [DecidableEq I]
    {v : (i : I) → T i → O → ℝ} {M : DirectMechanism I T O} {F : Set O}
    (hmax : IsTotalValueMaximizingOn (.ofPrivate v) M F) :
    SliceCyclicallyMonotone v M.outcome := by
  intro i r
  let E := QuasilinearEnvironment.ofPrivate v
  let f (t : T i) := M.outcome (Function.update r i t)
  have splitValue (t : T i) (o : O) :
      E.totalValue (Function.update r i t) o = v i t o + E.welfareExcl i r o := by
    rw [← E.value_add_welfareExcl i,
      E.welfareExcl_update (QuasilinearEnvironment.isPrivateValues_ofPrivate v)]
    simp only [E, QuasilinearEnvironment.value_ofPrivate, Function.update_self]
  apply Quiver.hasNoNegativeCycle_of_potential
    (φ := fun t : Quiver.Complete (T i) ↦ -E.welfareExcl i r (f t.as))
  intro s t _
  have hsel := (isTotalValueMaximizingOn_iff _ M F).mp hmax
  have hle : E.totalValue (Function.update r i t.as) (f s.as) ≤
      E.totalValue (Function.update r i t.as) (f t.as) :=
    (hsel (Function.update r i t.as)).2 _ (hsel (Function.update r i s.as)).1
  rw [splitValue, splitValue] at hle
  change _ ≤ v i t.as (f t.as) - v i t.as (f s.as)
  linarith only [hle]

end MathEconLib.Mechanism.DirectMechanism.Quasilinear
