# Named results

## Auctions

Follow the declaration links for exact hypotheses. Proposed names are unverified.

### Equilibrium payment formula

**Merged** · Vijay Krishna, *Auction Theory*, 2nd ed. (2010), §3.1, equation (3.2), p. 28

Lean gives the integrated payment formula for strict-highest-bid allocation under Bayesian incentive compatibility and zero utility at the lowest type. The integral starts at the lower endpoint of the type interval.

- [`MathEconLib.Auction.payment_formula_strictHighestBid`](https://mathecon.dev/docs/MathEconLib/Auction/RevenueEquivalence.html#MathEconLib.Auction.payment_formula_strictHighestBid)

### Expected revenue equals the expected second-highest value

**Merged** · Vijay Krishna, *Auction Theory*, 2nd ed. (2010), §2.4, equations (2.6)–(2.7), pp. 18–19

Lean extends the textbook comparison via revenue equivalence. The theorem assumes strict-highest-bid allocation, Bayesian incentive compatibility, zero utility at the lowest type, and measurable, integrable payments.

- [`MathEconLib.Auction.total_revenue`](https://mathecon.dev/docs/MathEconLib/Auction/RevenueEquivalence.html#MathEconLib.Auction.total_revenue)

### Revenue equivalence

**Merged** · Vijay Krishna, *Auction Theory*, 2nd ed. (2010), §3.1, Proposition 3.1, p. 28

Two Bayesian incentive-compatible symmetric independent private-value auctions have equal expected revenue when interim allocations and type distributions match. The Lean theorem specifies common endpoints, zero utility at the lowest type, and measurability and integrability conditions.

- [`MathEconLib.Auction.revenue_equivalence`](https://mathecon.dev/docs/MathEconLib/Auction/RevenueEquivalence.html#MathEconLib.Auction.revenue_equivalence)

### Winning probability under strict-highest-bid allocation

**Merged** · Vijay Krishna, *Auction Theory*, 2nd ed. (2010), §2.2, p. 13

The common-CDF formula gives F(s)^(n−1) against truthful opponents. Lean explicitly assumes independent, identically distributed, atomless types and strict-highest-bid allocation.

- [`MathEconLib.Auction.q_eq_pow`](https://mathecon.dev/docs/MathEconLib/Auction/SymmetricIPV.html#MathEconLib.Auction.q_eq_pow)
