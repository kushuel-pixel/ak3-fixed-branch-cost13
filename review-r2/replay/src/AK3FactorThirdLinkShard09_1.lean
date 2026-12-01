import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard09
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert09_1 : checkLinkSlice cand09 linkMask09 20 20 = true := by decide +kernel
#print axioms linkCert09_1
end AK3.FactorLower.Shortlist
