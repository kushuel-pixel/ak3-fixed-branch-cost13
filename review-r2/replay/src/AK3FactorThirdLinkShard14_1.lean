import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard14
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert14_1 : checkLinkSlice cand14 linkMask14 20 20 = true := by decide +kernel
#print axioms linkCert14_1
end AK3.FactorLower.Shortlist
