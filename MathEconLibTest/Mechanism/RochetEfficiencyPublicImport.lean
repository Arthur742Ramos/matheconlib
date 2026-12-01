/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.Mechanism

/-!
# Feasible efficiency and Rochet implementability through the public mechanism API

Only the set of agents is finite. An anchor is supplied for the explicit construction and
the transfer-existence statement allows arbitrary type spaces.
-/

open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} {O : Type*} [Fintype I] [DecidableEq I]
variable {v : (i : I) → T i → O → ℝ} {M : DirectMechanism I T O} {F : Set O}
variable (hmax : IsTotalValueMaximizingOn (.ofPrivate v) M F)

example : SliceCyclicallyMonotone v M.outcome :=
  sliceCyclicallyMonotone_of_isTotalValueMaximizingOn hmax

example : ∃ τ : I → Profile T → ℝ, IsDSIC (.ofPrivate v) ⟨M.outcome, τ⟩ :=
  (exists_isDSIC_iff_sliceCyclicallyMonotone v M.outcome).2
    (sliceCyclicallyMonotone_of_isTotalValueMaximizingOn hmax)

example (a : Profile T) : IsDSIC (.ofPrivate v) (rochet v M.outcome a) :=
  isDSIC_rochet (sliceCyclicallyMonotone_of_isTotalValueMaximizingOn hmax) a
