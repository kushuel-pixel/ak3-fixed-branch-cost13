import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard19
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert19_2 : checkLinkSlice cand19 linkMask19 40 20 = true := by decide +kernel
#print axioms linkCert19_2
end AK3.FactorLower.Shortlist
