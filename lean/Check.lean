import AsianHedge
import LowestPrice
import Models
import TwoDates

-- hedging, highest price (Theorem 2)
#print axioms AsianHedge.asian_iff_simple
#print axioms AsianHedge.asian_iff_simple_general
#print axioms AsianHedge.price_le_of_simple
#print axioms AsianHedge.convexity_needed
#print axioms AsianHedge.nonneg_weights_needed
-- hedging, lowest price (Theorem 4)
#print axioms AsianHedge.lowest_two
#print axioms AsianHedge.lowest_one
-- prices for finitely many averaging dates and prices with finitely many values (Theorems 1 and 3)
#print axioms AsianHedge.highest_price
#print axioms AsianHedge.highest_price_general
#print axioms AsianHedge.lowest_price
-- two quoted maturities, general laws (Corollary 1, Stebegg's Conjecture 5.4)
#print axioms AsianTwoDates.stebegg_conjecture
#print axioms AsianTwoDates.exists_martingaleLaw
