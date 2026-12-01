import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard20
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert20_0 : checkSlice cand20 cutMask20 0 20 = true := by decide +kernel
#print axioms cutCert20_0
end AK3.FactorLower.Shortlist
