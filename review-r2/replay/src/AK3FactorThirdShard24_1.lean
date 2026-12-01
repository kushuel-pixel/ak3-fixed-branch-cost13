import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard24
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert24_1 : checkSlice cand24 cutMask24 20 20 = true := by decide +kernel
#print axioms cutCert24_1
end AK3.FactorLower.Shortlist
