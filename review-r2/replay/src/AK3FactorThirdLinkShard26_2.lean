import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard26
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert26_2 : checkLinkSlice cand26 linkMask26 40 20 = true := by decide +kernel
#print axioms linkCert26_2
end AK3.FactorLower.Shortlist
