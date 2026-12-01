import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix320 : List Int := [6,1,6,6,1,1]
private def w320_0 : List Int := [1,6,1,-6,-1,-1,6,1,6,6,1,1]
private theorem k320_0 : ClosedSkeleton12 w320_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_1 : List Int := [-1,6,6,1,-6,-1,6,1,6,6,1,1]
private theorem k320_1 : ClosedSkeleton12 w320_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w320_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_1 28 (by decide +kernel))
private def w320_2 : List Int := [-6,-6,-6,-6,-6,-1,6,1,6,6,1,1]
private theorem k320_2 : ClosedSkeleton12 w320_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_3 : List Int := [6,1,1,1,1,1,6,1,6,6,1,1]
private theorem k320_3 : ClosedSkeleton12 w320_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_4 : List Int := [-1,-6,1,-6,1,1,6,1,6,6,1,1]
private theorem k320_4 : ClosedSkeleton12 w320_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_5 : List Int := [1,-6,-6,1,-6,1,6,1,6,6,1,1]
private theorem k320_5 : ClosedSkeleton12 w320_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w320_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w320_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w320_5 28 (by decide +kernel))
private def w320_6 : List Int := [-1,-1,-1,6,-1,6,6,1,6,6,1,1]
private theorem k320_6 : ClosedSkeleton12 w320_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_7 : List Int := [1,1,1,6,-1,6,6,1,6,6,1,1]
private theorem k320_7 : ClosedSkeleton12 w320_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w320_8 : List Int := [6,-1,6,6,6,6,6,1,6,6,1,1]
private theorem k320_8 : ClosedSkeleton12 w320_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket320 : List (List Int) := [w320_0,w320_1,w320_2,w320_3,w320_4,w320_5,w320_6,w320_7,w320_8]
private theorem cov320 : dfaShardWords suffix320 6 = bucket320 := by decide +kernel
theorem close320 (v : List Int) (hv : v ∈ dfaShardWords suffix320 6) : ClosedSkeleton12 v := by
  rw [cov320] at hv
  simp only [bucket320,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k320_0
  · exact hv.symm ▸ k320_1
  · exact hv.symm ▸ k320_2
  · exact hv.symm ▸ k320_3
  · exact hv.symm ▸ k320_4
  · exact hv.symm ▸ k320_5
  · exact hv.symm ▸ k320_6
  · exact hv.symm ▸ k320_7
  · exact hv.symm ▸ k320_8
#print axioms close320
end AK3.Cost13.Batch
