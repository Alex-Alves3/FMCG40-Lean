-- ============================================================
-- FMCG 4.0 Formal Mathematical Framework
-- Independent trace checker for the Experiment 4 verifier
-- Theorems T29 and T30 (new module; existing files untouched)
-- ============================================================
--
-- Direct encoding of the input facts of one (product, strategy)
-- decision, of rules C1 to C10 as written in the constraint
-- programme (asp_verifier.RULES, rule-text SHA-256 1aafc9b6…), and
-- of the rule-status / verdict part of the checker
-- (trace_checker.py). Hashes and the trace format are not modelled.
--
-- T29: if the checker accepts a trace whose verdict is SAT, no rule
--      is violated for the encoded facts.
-- T30: the same, stated rule by rule in the words of C1 to C10.

import Mathlib.Tactic

namespace FMCG40.TraceChecker

inductive Price | economy | mid | midPremium | premium
  deriving DecidableEq, Repr
inductive Promo | tradePromo | sampling | influencer | socialMedia | none
  deriving DecidableEq, Repr
inductive Channel | groceryMass | specialtyRetail | ecommerce | dtc | foodservice
  deriving DecidableEq, Repr
inductive Texture | liquid | solid | powder | gel | paste
  deriving DecidableEq, Repr
inductive Processing | fresh | frozen | dried | fermented | baked
  deriving DecidableEq, Repr
inductive Sourcing | commodity | mid | premium
  deriving DecidableEq, Repr

/-- price_index/2 and cost_index/2 facts. -/
def priceIndex : Price → ℕ
  | .economy => 80 | .mid => 100 | .midPremium => 125 | .premium => 150
def costIndex : Sourcing → ℕ
  | .commodity => 55 | .mid => 70 | .premium => 90

/-- The input facts of one decision. `exclusive` encodes the presence of
    the fact exclusive(specialty_retail, ecommerce), never emitted by the
    engine but read by C10. -/
structure Facts where
  price : Price
  promo : Promo
  channel : Channel
  texture : Texture
  processing : Processing
  sourcing : Sourcing
  sku : ℕ
  sensory : ℕ
  sensoryCut : ℕ
  marketUS : Bool
  exclusive : Bool

/-- margin(M) :- ..., M = 100 - (100 * K) / I (non-negative operands). -/
def margin (f : Facts) : ℤ :=
  100 - ((100 * costIndex f.sourcing / priceIndex f.price : ℕ) : ℤ)

inductive RuleId | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10
  deriving DecidableEq, Repr

/-- violated(c) for each rule, as written in the programme. -/
def violated : RuleId → Facts → Bool
  | .c1, f => (f.price == .midPremium || f.price == .premium) && decide (margin f < 35)
  | .c2, f => f.promo == .tradePromo && f.price == .economy
  | .c3, f => f.texture == .paste &&
      !(f.channel == .specialtyRetail || f.channel == .ecommerce || f.channel == .dtc)
  | .c4, f => f.sourcing == .commodity && f.price == .premium
  | .c5, f => f.sku == 2 && f.channel == .groceryMass
  | .c6, f => decide (f.sensory > f.sensoryCut) && !(f.promo == .sampling || f.promo == .influencer)
  | .c7, f => f.processing == .fresh && f.channel == .foodservice
  | .c8, f => f.marketUS && !f.marketUS          -- compliant(fda) :- market(us)
  | .c9, f => f.channel == .ecommerce && decide (f.sku < 2)
  | .c10, f => f.channel == .specialtyRetail && f.channel == .ecommerce && f.exclusive

def allRules : List RuleId := [.c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9, .c10]

theorem mem_allRules (r : RuleId) : r ∈ allRules := by
  cases r <;> simp [allRules]

/-- The status/verdict part of the checker: every claimed status equals the
    re-derived one, and the verdict is SAT exactly when no rule is claimed
    violated. -/
def checkerAccepts (f : Facts) (claimed : RuleId → Bool) (verdictSat : Bool) : Bool :=
  allRules.all (fun r => claimed r == violated r f) &&
    (verdictSat == allRules.all (fun r => !claimed r))

/-- T29. An accepted trace with verdict SAT has no violated rule. -/
theorem accepted_sat_no_violation (f : Facts) (claimed : RuleId → Bool)
    (h : checkerAccepts f claimed true = true) : ∀ r, violated r f = false := by
  intro r
  simp only [checkerAccepts, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hstat, hsat⟩ := h
  have hc : claimed r = violated r f := hstat r (mem_allRules r)
  have hn := (List.all_eq_true.mp hsat.symm) r (mem_allRules r)
  rw [← hc]
  simpa using hn

/-- T30. The same conclusion in the words of C1 to C10. -/
theorem accepted_sat_satisfies_C1_to_C10 (f : Facts) (claimed : RuleId → Bool)
    (h : checkerAccepts f claimed true = true) :
    ((f.price = .midPremium ∨ f.price = .premium) → 35 ≤ margin f) ∧
    (f.promo = .tradePromo → f.price ≠ .economy) ∧
    (f.texture = .paste → f.channel = .specialtyRetail ∨ f.channel = .ecommerce ∨ f.channel = .dtc) ∧
    (f.sourcing = .commodity → f.price ≠ .premium) ∧
    (f.sku = 2 → f.channel ≠ .groceryMass) ∧
    (f.sensory > f.sensoryCut → f.promo = .sampling ∨ f.promo = .influencer) ∧
    (f.processing = .fresh → f.channel ≠ .foodservice) ∧
    (f.marketUS = true → f.marketUS = true) ∧
    (f.channel = .ecommerce → 2 ≤ f.sku) ∧
    ¬ (f.channel = .specialtyRetail ∧ f.channel = .ecommerce ∧ f.exclusive = true) := by
  have hv := accepted_sat_no_violation f claimed h
  have h1 := hv .c1; have h2 := hv .c2; have h3 := hv .c3; have h4 := hv .c4
  have h5 := hv .c5; have h6 := hv .c6; have h7 := hv .c7; have h9 := hv .c9
  have h10 := hv .c10
  simp only [violated, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Bool.not_eq_eq_eq_not, beq_eq_false_iff_ne, ne_eq] at h1 h2 h3 h4 h5 h6 h7 h9 h10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x => x, ?_, ?_⟩
  · intro hp; rcases h1 with h1 | h1
    · exact absurd hp (by simpa [not_or] using h1)
    · exact not_lt.mp h1
  · intro hp he; rcases h2 with h2 | h2 <;> simp_all
  · intro hp; rcases h3 with h3 | h3
    · simp_all
    · simpa [or_assoc] using h3
  · intro hp he; rcases h4 with h4 | h4 <;> simp_all
  · intro hp he; rcases h5 with h5 | h5 <;> simp_all
  · intro hp; rcases h6 with h6 | h6
    · exact absurd hp h6
    · simpa using h6
  · intro hp he; rcases h7 with h7 | h7 <;> simp_all
  · intro hp; rcases h9 with h9 | h9
    · exact absurd hp h9
    · omega
  · rintro ⟨ha, hb, hc⟩; rw [ha] at hb; exact absurd hb (by decide)

end FMCG40.TraceChecker
