/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.ForMathlib.Analysis.InnerProductSpace.Approachability
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Topology.Sion
import Mathlib.Tactic.Linarith

/-!
# Blackwell approachability with finite actions

The sufficient direction of Blackwell (1956), *An analog of the minimax theorem for
vector payoffs*, Theorem 3 (https://doi.org/10.2140/pjm.1956.6.1), for expected
payoffs against realized opponent actions. No learner action is sampled.

The strategy replays a chronological history to reconstruct the cumulative payoff.
The initial response uses the reference point. Later responses use the projection
of the current average. The bound holds at every positive horizon.
-/

@[expose] public noncomputable section

namespace MathEconLib.GameTheory.Approachability

open MathEconLib.Probability

variable {A B E : Type*} [Fintype A] [Fintype B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Each opponent mixture admits a learner mixture with expected payoff in the target. -/
def IsResponsive (g : A → B → E) (S : Set E) : Prop :=
  ∀ q : FinDist B, ∃ p : FinDist A, p.expect (fun a ↦ q.expect (g a)) ∈ S

/-- A mixed action given the opponent's past moves, oldest first. -/
abbrev LearnerStrategy (A B : Type*) [Fintype A] := List B → FinDist A

/-- Only moves strictly before date `t` enter the decision at `t`. -/
def LearnerStrategy.play (σ : LearnerStrategy A B) (b : ℕ → B) (t : ℕ) : FinDist A :=
  σ (List.ofFn fun i : Fin t ↦ b i)

private lemma convexWeights (D : Type*) [Fintype D] :
    Convex ℝ (Set.range fun d : FinDist D ↦ d.val) := by
  rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩ s t hs ht hst
  refine ⟨FinDist.mixture ⟨s, hs, by linarith⟩ d e, funext fun a ↦ ?_⟩
  have ht' : 1 - s = t := by linarith
  simpa [ht'] using FinDist.mixture_pmf ⟨s, hs, by linarith⟩ d e a

/- Apply the same Sion theorem as StrategicGame's finite minimax result directly to
the two simplices. This permits action types in unrelated universes. -/
private lemma scalarResponse [Nonempty B] (f : A → B → ℝ)
    (h : ∀ q : FinDist B, ∃ p : FinDist A, p.expect (fun a ↦ q.expect (f a)) ≤ 0) :
    ∃ p : FinDist A, ∀ b, p.expect (fun a ↦ f a b) ≤ 0 := by
  classical
  -- Responsiveness supplies a point of the learner simplex even without [Nonempty A].
  obtain ⟨p₀, _⟩ := h FinDist.uniform
  let F (p : A → ℝ) (q : B → ℝ) := ∑ a, p a * ∑ b, q b * f a b
  let L (q : B → ℝ) : (A → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ F p q
      map_add' := by intros; simp [F, add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [F, Finset.mul_sum, mul_assoc] }
  let M (p : A → ℝ) : (B → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := F p
      map_add' := by intros; simp [F, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intros
        simp only [F, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]
        simp only [mul_left_comm] }
  have left (q : B → ℝ) : Continuous fun p ↦ F p q := by unfold F; fun_prop
  have right (p : A → ℝ) : Continuous (F p) := by unfold F; fun_prop
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hs⟩ := Sion.exists_isSaddlePointOn
    (X := Set.range fun d : FinDist A ↦ d.val) (Y := Set.range fun d : FinDist B ↦ d.val) (f := F)
    ⟨_, p₀, rfl⟩ (convexWeights A) (isCompact_range continuous_subtype_val)
    (fun q _ ↦ (left q).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun q _ ↦ ((L q).convexOn (convexWeights A)).quasiconvexOn)
    (convexWeights B) ⟨_, FinDist.uniform, rfl⟩ (isCompact_range continuous_subtype_val)
    (fun p _ ↦ (right p).upperSemicontinuous.upperSemicontinuousOn _)
    (fun p _ ↦ ((M p).concaveOn (convexWeights B)).quasiconcaveOn)
  obtain ⟨p', hp'⟩ := h q
  refine ⟨p, fun b ↦ ?_⟩
  have hle : FinDist.expect p (fun a ↦ (FinDist.pure b).expect (f a)) ≤ 0 :=
    (hs _ ⟨p', rfl⟩ _ ⟨FinDist.pure b, rfl⟩).trans hp'
  simpa only [FinDist.expect_pure] using hle

private lemma inner_expect (p : FinDist A) (f : A → E) (u v : E) :
    inner ℝ u (p.expect f - v) = p.expect (fun a ↦ inner ℝ u (f a - v)) := by
  have he : p.expect f - v = p.expect (fun a ↦ f a - v) := by
    rw [FinDist.expect_sub, FinDist.expect_const]
  rw [he]
  simp only [FinDist.expect_eq_sum, inner_sum, real_inner_smul_right, smul_eq_mul]

private lemma norm_expect (p : FinDist A) (f : A → E) (z : E) {R : ℝ}
    (hf : ∀ a, ‖f a - z‖ ≤ R) : ‖p.expect f - z‖ ≤ R := by
  have he : p.expect f - z = p.expect (fun a ↦ f a - z) := by
    rw [FinDist.expect_sub, FinDist.expect_const]
  rw [he, FinDist.expect_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, p.pmf a * R := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul, Real.norm_of_nonneg (p.nonneg a)]
      exact mul_le_mul_of_nonneg_left (hf a) (p.nonneg a)
    _ = R := by rw [← Finset.sum_mul, p.sum_one, one_mul]

variable [CompleteSpace E] [Nonempty B] {g : A → B → E} {S : Set E}

private lemma reply (h : IsResponsive g S) (hc : IsClosed S) (hv : Convex ℝ S)
    {z : E} (hz : z ∈ S) (y : E) :
    ∃ v ∈ S, ∃ p : FinDist A, ‖y - v‖ = Metric.infDist y S ∧ ‖v - z‖ ≤ ‖y - z‖ ∧
      ∀ b, inner ℝ (y - v) (p.expect (g · b) - v) ≤ 0 := by
  obtain ⟨v, hvs, hp⟩ := exists_norm_eq_iInf_of_complete_convex ⟨z, hz⟩ hc.isComplete hv y
  have normal := (norm_eq_iInf_iff_real_inner_le_zero hv hvs).mp hp
  obtain ⟨p, ha⟩ := scalarResponse (fun a b ↦ inner ℝ (y - v) (g a b - v)) (by
    intro q
    obtain ⟨p, hm⟩ := h q
    exact ⟨p, by simpa only [inner_expect] using normal _ hm⟩)
  refine ⟨v, hvs, p, ?_, ?_, fun b ↦ by rw [inner_expect]; exact ha b⟩
  · rw [hp, Metric.infDist_eq_iInf]
    exact iInf_congr fun _ ↦ (dist_eq_norm _ _).symm
  · have hn := normal z hz
    rw [← neg_sub v z, inner_neg_right] at hn
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← sub_add_sub_cancel y v z, norm_add_sq_real]
    linarith [sq_nonneg ‖y - v‖]

omit [CompleteSpace E] in
private lemma average_ball (x : ℕ → E) (z : E) {R : ℝ} (hx : ∀ t, ‖x t - z‖ ≤ R)
    (t : ℕ) (ht : 0 < t) : ‖average x t - z‖ ≤ R := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ ht'
  rw [← Real.norm_of_nonneg ht'.le, ← norm_smul, smul_sub, smul_average,
    Real.norm_of_nonneg ht'.le, Nat.cast_smul_eq_nsmul]
  have he : ∑ _i ∈ Finset.range t, z = t • z := by simp
  rw [← he, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hx i).trans_eq ?_)
  simp

/-- A responsive closed convex target admits one strategy for all horizons. The radius
bounds pure payoffs relative to a point of the target, even when the target is unbounded. -/
theorem IsResponsive.exists_infDist_average_le (h : IsResponsive g S)
    (hclosed : IsClosed S) (hconvex : Convex ℝ S)
    {z : E} (hz : z ∈ S) {R : ℝ} (hR : ∀ a b, ‖g a b - z‖ ≤ R) :
    ∃ σ : LearnerStrategy A B, ∀ (b : ℕ → B) (T : ℕ), 0 < T →
      Metric.infDist (average (fun t ↦ (σ.play b t).expect (g · (b t))) T) S ≤
        2 * R / Real.sqrt T := by
  classical
  choose v hv p hp using reply h hclosed hconvex hz
  let state (s : ℕ × E) := if s.1 = 0 then z else (s.1 : ℝ)⁻¹ • s.2
  let step (s : ℕ × E) (b : B) : ℕ × E :=
    (s.1 + 1, s.2 + (p (state s)).expect (g · b))
  let σ : LearnerStrategy A B := fun l ↦ p (state (l.foldl step (0, 0)))
  refine ⟨σ, fun b T hT ↦ ?_⟩
  let x (t : ℕ) := (σ.play b t).expect (g · (b t))
  let y (t : ℕ) := if t = 0 then z else average x t
  have hist (t : ℕ) : (List.ofFn fun i : Fin t ↦ b i).foldl step (0, 0) =
      (t, ∑ i ∈ Finset.range t, x i) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, Finset.sum_range_succ]
      change step ((List.ofFn fun i : Fin t ↦ b i).foldl step (0, 0)) (b t) = _
      dsimp only [step, x, LearnerStrategy.play, σ]
      rw [ih]
      rfl
  have play (t : ℕ) : σ.play b t = p (y t) := by
    unfold LearnerStrategy.play σ
    rw [hist]
    rfl
  have hx (t : ℕ) : ‖x t - z‖ ≤ R := norm_expect _ _ z (fun a ↦ hR a (b t))
  have hy (t : ℕ) : ‖y t - z‖ ≤ R := by
    unfold y
    split
    · simpa using (norm_nonneg _).trans (hx 0)
    · exact average_ball x z hx _ (Nat.pos_of_ne_zero ‹_›)
  refine infDist_average_le_div_sqrt (x := x) (π := fun t ↦ v (y t))
    (fun t ↦ hv _) (fun t ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) hT
  · have h₁ := (hp (y t)).2.1.trans (hy t)
    rw [← sub_sub_sub_cancel_right (x t) (v (y t)) z, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hx t) h₁)
  · simpa only [y, ite_eq_right ht.ne'] using (hp (y t)).1
  · dsimp only [x]
    rw [play]
    simpa only [y, ite_eq_right ht.ne'] using (hp (y t)).2.2 (b t)

end MathEconLib.GameTheory.Approachability
