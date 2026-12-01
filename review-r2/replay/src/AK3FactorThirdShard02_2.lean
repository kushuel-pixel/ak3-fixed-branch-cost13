import AK3FactorThirdBatch
import AK3FactorDfaCandidateShard02
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem cutCert02_2 : checkSlice cand02 cutMask02 40 20 = true := by decide +kernel
#print axioms cutCert02_2
end AK3.FactorLower.Shortlist
