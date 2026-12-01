import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard19
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert19_1 : checkLinkSlice cand19 linkMask19 20 20 = true := by decide +kernel
#print axioms linkCert19_1
end AK3.FactorLower.Shortlist
