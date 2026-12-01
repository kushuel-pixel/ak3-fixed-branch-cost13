import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix367 : List Int := [1,-6,-6,1,-6,1]
private def w367_0 : List Int := [1,6,-1,-6,1,1,1,-6,-6,1,-6,1]
private theorem k367_0 : ClosedSkeleton12 w367_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_1 : List Int := [6,6,1,1,-6,1,1,-6,-6,1,-6,1]
private theorem k367_1 : ClosedSkeleton12 w367_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_2 : List Int := [-1,-1,-1,-1,6,1,1,-6,-6,1,-6,1]
private theorem k367_2 : ClosedSkeleton12 w367_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_3 : List Int := [-6,1,1,6,6,1,1,-6,-6,1,-6,1]
private theorem k367_3 : ClosedSkeleton12 w367_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_4 : List Int := [-6,-1,-6,-1,-1,-6,1,-6,-6,1,-6,1]
private theorem k367_4 : ClosedSkeleton12 w367_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_5 : List Int := [6,6,-1,-6,1,-6,1,-6,-6,1,-6,1]
private theorem k367_5 : ClosedSkeleton12 w367_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_6 : List Int := [1,1,6,1,-6,-6,1,-6,-6,1,-6,1]
private theorem k367_6 : ClosedSkeleton12 w367_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_7 : List Int := [-1,6,1,-6,-6,-6,1,-6,-6,1,-6,1]
private theorem k367_7 : ClosedSkeleton12 w367_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_8 : List Int := [-6,-1,-6,-1,-1,6,1,-6,-6,1,-6,1]
private theorem k367_8 : ClosedSkeleton12 w367_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w367_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w367_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_8 28 (by decide +kernel))
private def w367_9 : List Int := [6,6,-1,-6,1,6,1,-6,-6,1,-6,1]
private theorem k367_9 : ClosedSkeleton12 w367_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w367_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w367_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w367_9 28 (by decide +kernel))
private def w367_10 : List Int := [1,1,6,1,6,6,1,-6,-6,1,-6,1]
private theorem k367_10 : ClosedSkeleton12 w367_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w367_11 : List Int := [-1,6,1,6,6,6,1,-6,-6,1,-6,1]
private theorem k367_11 : ClosedSkeleton12 w367_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket367 : List (List Int) := [w367_0,w367_1,w367_2,w367_3,w367_4,w367_5,w367_6,w367_7,w367_8,w367_9,w367_10,w367_11]
private theorem cov367 : dfaShardWords suffix367 6 = bucket367 := by decide +kernel
theorem close367 (v : List Int) (hv : v ∈ dfaShardWords suffix367 6) : ClosedSkeleton12 v := by
  rw [cov367] at hv
  simp only [bucket367,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k367_0
  · exact hv.symm ▸ k367_1
  · exact hv.symm ▸ k367_2
  · exact hv.symm ▸ k367_3
  · exact hv.symm ▸ k367_4
  · exact hv.symm ▸ k367_5
  · exact hv.symm ▸ k367_6
  · exact hv.symm ▸ k367_7
  · exact hv.symm ▸ k367_8
  · exact hv.symm ▸ k367_9
  · exact hv.symm ▸ k367_10
  · exact hv.symm ▸ k367_11
#print axioms close367
end AK3.Cost13.Batch
