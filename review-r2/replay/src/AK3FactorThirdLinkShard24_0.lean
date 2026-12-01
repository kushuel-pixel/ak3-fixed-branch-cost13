import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard24
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem linkCert24_0 : checkLinkSlice cand24 linkMask24 0 20 = true := by decide +kernel
#print axioms linkCert24_0
end AK3.FactorLower.Shortlist
