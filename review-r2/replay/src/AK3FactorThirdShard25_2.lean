import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard25
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert25_2 : checkSlice cand25 cutMask25 40 20 = true := by decide +kernel
#print axioms cutCert25_2
end AK3.FactorLower.Shortlist
