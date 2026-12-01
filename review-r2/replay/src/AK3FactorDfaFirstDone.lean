import AK3FactorDfaFirstShard00
import AK3FactorDfaFirstShard01
import AK3FactorDfaFirstShard02
import AK3FactorDfaFirstShard03
import AK3FactorDfaFirstShard04
import AK3FactorDfaFirstShard05
import AK3FactorDfaFirstShard06
import AK3FactorDfaFirstShard07
import AK3FactorDfaFirstShard08
import AK3FactorDfaFirstShard09
import AK3FactorDfaFirstShard10
import AK3FactorDfaFirstShard11
import AK3FactorDfaFirstShard12
import AK3FactorDfaFirstShard13
import AK3FactorDfaFirstShard14
import AK3FactorDfaFirstShard15
import AK3FactorDfaFirstShard16
import AK3FactorDfaFirstShard17
import AK3FactorDfaFirstShard18
import AK3FactorDfaFirstShard19
import AK3FactorDfaFirstShard20
import AK3FactorDfaFirstShard21
import AK3FactorDfaFirstShard22
import AK3FactorDfaFirstShard23
import AK3FactorDfaFirstShard24
import AK3FactorDfaFirstShard25
import AK3FactorDfaFirstShard26
import AK3FactorDfaFirstShard27
import AK3FactorDfaFirstShard28
import AK3FactorDfaFirstShard29

namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 28000
set_option maxHeartbeats 20000000

theorem all_slices0 (j : Nat) (h : j < 30) : slice0 j = true := by
  interval_cases j

  · exact firstShard00
  · exact firstShard01
  · exact firstShard02
  · exact firstShard03
  · exact firstShard04
  · exact firstShard05
  · exact firstShard06
  · exact firstShard07
  · exact firstShard08
  · exact firstShard09
  · exact firstShard10
  · exact firstShard11
  · exact firstShard12
  · exact firstShard13
  · exact firstShard14
  · exact firstShard15
  · exact firstShard16
  · exact firstShard17
  · exact firstShard18
  · exact firstShard19
  · exact firstShard20
  · exact firstShard21
  · exact firstShard22
  · exact firstShard23
  · exact firstShard24
  · exact firstShard25
  · exact firstShard26
  · exact firstShard27
  · exact firstShard28
  · exact firstShard29

/-- The table and its two residue outputs compute the original first test
for every word, with no bound on its length or free reduction. -/
theorem first_dfa_exact (w : List Int) (hw : inAlphabet w) (r : Nat) :
    first w r = output M0 (runMachine M0 w) (r%2) :=
  first_from_dfa all_slices0 w hw r

#print axioms first_dfa_exact
end AK3.FactorLower.Shortlist

