import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard20
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert20_1 : checkSlice cand20 cutMask20 20 20 = true := by decide +kernel
#print axioms cutCert20_1
end AK3.FactorLower.Shortlist
