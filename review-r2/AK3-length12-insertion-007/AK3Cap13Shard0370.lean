import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix370 : List Int := [-6,-1,6,1,-6,1]
private def w370_0 : List Int := [6,-1,-1,-1,6,-1,-6,-1,6,1,-6,1]
private theorem k370_0 : ClosedSkeleton12 w370_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w370_1 : List Int := [6,1,1,1,6,-1,-6,-1,6,1,-6,1]
private theorem k370_1 : ClosedSkeleton12 w370_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w370_2 : List Int := [-1,-1,-1,-6,1,1,-6,-1,6,1,-6,1]
private theorem k370_2 : ClosedSkeleton12 w370_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w370_3 : List Int := [1,1,1,-6,1,1,-6,-1,6,1,-6,1]
private theorem k370_3 : ClosedSkeleton12 w370_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w370_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w370_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w370_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w370_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w370_3 28 (by decide +kernel))
private def w370_4 : List Int := [-6,1,-6,-6,-6,1,-6,-1,6,1,-6,1]
private theorem k370_4 : ClosedSkeleton12 w370_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w370_5 : List Int := [-6,1,6,6,6,1,-6,-1,6,1,-6,1]
private theorem k370_5 : ClosedSkeleton12 w370_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w370_6 : List Int := [1,1,1,1,1,-6,-6,-1,6,1,-6,1]
private theorem k370_6 : ClosedSkeleton12 w370_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w370_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w370_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w370_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w370_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w370_6 28 (by decide +kernel))
private def w370_7 : List Int := [6,6,-1,-6,-6,-6,-6,-1,6,1,-6,1]
private theorem k370_7 : ClosedSkeleton12 w370_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket370 : List (List Int) := [w370_0,w370_1,w370_2,w370_3,w370_4,w370_5,w370_6,w370_7]
private theorem cov370 : dfaShardWords suffix370 6 = bucket370 := by decide +kernel
theorem close370 (v : List Int) (hv : v ∈ dfaShardWords suffix370 6) : ClosedSkeleton12 v := by
  rw [cov370] at hv
  simp only [bucket370,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k370_0
  · exact hv.symm ▸ k370_1
  · exact hv.symm ▸ k370_2
  · exact hv.symm ▸ k370_3
  · exact hv.symm ▸ k370_4
  · exact hv.symm ▸ k370_5
  · exact hv.symm ▸ k370_6
  · exact hv.symm ▸ k370_7
#print axioms close370
end AK3.Cost13.Batch
