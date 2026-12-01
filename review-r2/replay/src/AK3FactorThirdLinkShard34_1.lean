import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard34
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert34_1 : checkLinkSlice cand34 linkMask34 20 20 = true := by decide +kernel
#print axioms linkCert34_1
end AK3.FactorLower.Shortlist
