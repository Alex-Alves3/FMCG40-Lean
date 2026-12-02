-- ============================================================
-- FMCG 4.0 Formal Mathematical Framework
-- Adaptive expansion of the verified shortlist (Experiment 4)
-- Theorems T24 to T28, extending FMCG40/Chain.lean
-- ============================================================
--
-- Conventions:
--   * FMCG40/Basic.lean and FMCG40/Chain.lean are imported and left
--     untouched; T19 and `selection_theorem_C1` keep their statements
--     over a fixed shortlist Ω₂₀.
--   * The engine verifies candidates in policy order, in batches:
--     P 0 = the top K, P 1 = the top 2K, ..., up to the whole finite
--     strategy space. It stops at the first batch that contains a
--     strategy accepted by V and returns the f-best accepted strategy
--     of that batch. P is abstract: the theorems hold for any family
--     of batches that satisfies the stated hypotheses.

import FMCG40.Chain

namespace FMCG40

open Classical in
/-- Adaptive selection Γ_ad: the selection of Equation A.28 on the first
    batch P n that meets 𝒞(x), or `none` if no batch does. -/
noncomputable def adaptiveSelect {X Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (V : X → Ω → Verdict) (x : X) (P : ℕ → Finset Ω) (f : Ω → ℝ) : Option Ω :=
  if h : ∃ n, (P n ∩ compliantSet V x).Nonempty then
    selectStrategy V x (P (Nat.find h)) f
  else none

/-- T24. Safety: whatever Γ_ad returns is accepted by the verifier. -/
theorem adaptiveSelect_safe {X Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (V : X → Ω → Verdict) (x : X) (P : ℕ → Finset Ω) (f : Ω → ℝ) (ω : Ω)
    (h : adaptiveSelect V x P f = some ω) : V x ω = Verdict.SAT := by
  unfold adaptiveSelect at h
  by_cases hex : ∃ n, (P n ∩ compliantSet V x).Nonempty
  · rw [dif_pos hex] at h
    exact (selectStrategy_safe V x _ f ω h).2
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

/-- T25. Completeness over the full finite space: if some batch is the
    whole space and some strategy is accepted by V, Γ_ad returns a
    strategy. -/
theorem adaptiveSelect_complete {X Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (V : X → Ω → Verdict) (x : X) (P : ℕ → Finset Ω) (f : Ω → ℝ)
    (hcover : ∃ N, P N = Finset.univ)
    (hne : (compliantSet V x).Nonempty) :
    adaptiveSelect V x P f ≠ none := by
  obtain ⟨N, hN⟩ := hcover
  obtain ⟨ω, hω⟩ := hne
  have hex : ∃ n, (P n ∩ compliantSet V x).Nonempty :=
    ⟨N, ⟨ω, Finset.mem_inter.mpr ⟨hN ▸ Finset.mem_univ ω, hω⟩⟩⟩
  unfold adaptiveSelect
  rw [dif_pos hex]
  intro hnone
  rw [selectStrategy_eq_none_iff] at hnone
  exact (Finset.nonempty_iff_ne_empty.mp (Nat.find_spec hex)) hnone

/-- T26. Γ_ad returns `none` exactly when no strategy of the whole space
    is accepted by V (the explicit "no compliant strategy" result). -/
theorem adaptiveSelect_eq_none_iff {X Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (V : X → Ω → Verdict) (x : X) (P : ℕ → Finset Ω) (f : Ω → ℝ)
    (hcover : ∃ N, P N = Finset.univ) :
    adaptiveSelect V x P f = none ↔ compliantSet V x = ∅ := by
  constructor
  · intro hnone
    by_contra hC
    exact adaptiveSelect_complete V x P f hcover
      (Finset.nonempty_iff_ne_empty.mpr hC) hnone
  · intro hC
    unfold adaptiveSelect
    have hex : ¬ ∃ n, (P n ∩ compliantSet V x).Nonempty := by
      rintro ⟨n, hn⟩
      rw [hC, Finset.inter_empty] at hn
      exact Finset.not_nonempty_empty hn
    rw [dif_neg hex]

/-- T27. Optimality over the whole compliant set: if every batch is
    closed upwards under f (a prefix of the f-order), the strategy
    returned by Γ_ad maximises f over all of 𝒞(x), not only over a
    shortlist. -/
theorem adaptiveSelect_optimal {X Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (V : X → Ω → Verdict) (x : X) (P : ℕ → Finset Ω) (f : Ω → ℝ)
    (hup : ∀ n ω ω', ω ∈ P n → f ω < f ω' → ω' ∈ P n) (ω : Ω)
    (h : adaptiveSelect V x P f = some ω) :
    IsArgmaxOn f (compliantSet V x) ω := by
  unfold adaptiveSelect at h
  by_cases hex : ∃ n, (P n ∩ compliantSet V x).Nonempty
  · rw [dif_pos hex] at h
    obtain ⟨⟨hmem, hmax⟩, _⟩ := selectStrategy_safe V x _ f ω h
    obtain ⟨hP, hC⟩ := Finset.mem_inter.mp hmem
    refine ⟨hC, fun ω' hω' => ?_⟩
    by_contra hlt
    have hin : ω' ∈ P (Nat.find hex) := hup _ ω ω' hP (lt_of_not_ge hlt)
    exact hlt (hmax ω' (Finset.mem_inter.mpr ⟨hin, hω'⟩))
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

/-- T28. Compatibility with the fixed shortlist: when the first batch
    P 0 (the top K) meets 𝒞(x), Γ_ad returns exactly what the fixed-K
    selection of Equation A.28 returns on P 0. -/
theorem adaptiveSelect_eq_fixed {X Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (V : X → Ω → Verdict) (x : X) (P : ℕ → Finset Ω) (f : Ω → ℝ)
    (h0 : (P 0 ∩ compliantSet V x).Nonempty) :
    adaptiveSelect V x P f = selectStrategy V x (P 0) f := by
  have hex : ∃ n, (P n ∩ compliantSet V x).Nonempty := ⟨0, h0⟩
  unfold adaptiveSelect
  rw [dif_pos hex, (Nat.find_eq_zero hex).mpr h0]

end FMCG40
