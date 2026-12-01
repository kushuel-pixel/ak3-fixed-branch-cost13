import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard20
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert20_2 : checkSlice cand20 cutMask20 40 20 = true := by decide +kernel
#print axioms cutCert20_2
end AK3.FactorLower.Shortlist
