import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix253 : List Int := [-6,-1,-6,1,1,1]
private def w253_0 : List Int := [-6,1,1,-6,-1,-1,-6,-1,-6,1,1,1]
private theorem k253_0 : ClosedSkeleton12 w253_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_1 : List Int := [1,1,-6,-6,-1,-1,-6,-1,-6,1,1,1]
private theorem k253_1 : ClosedSkeleton12 w253_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_2 : List Int := [1,6,1,1,-6,-1,-6,-1,-6,1,1,1]
private theorem k253_2 : ClosedSkeleton12 w253_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_3 : List Int := [6,1,6,1,-6,-1,-6,-1,-6,1,1,1]
private theorem k253_3 : ClosedSkeleton12 w253_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_3 28 (by decide +kernel))
private def w253_4 : List Int := [-6,1,-6,-1,6,-1,-6,-1,-6,1,1,1]
private theorem k253_4 : ClosedSkeleton12 w253_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w253_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_4 28 (by decide +kernel))
private def w253_5 : List Int := [6,1,-6,1,6,-1,-6,-1,-6,1,1,1]
private theorem k253_5 : ClosedSkeleton12 w253_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w253_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w253_5 28 (by decide +kernel))
private def w253_6 : List Int := [6,6,-1,6,6,1,-6,-1,-6,1,1,1]
private theorem k253_6 : ClosedSkeleton12 w253_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_7 : List Int := [-1,6,6,6,6,1,-6,-1,-6,1,1,1]
private theorem k253_7 : ClosedSkeleton12 w253_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_8 : List Int := [1,1,6,-1,-1,-6,-6,-1,-6,1,1,1]
private theorem k253_8 : ClosedSkeleton12 w253_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_9 : List Int := [1,6,-1,-6,-1,-6,-6,-1,-6,1,1,1]
private theorem k253_9 : ClosedSkeleton12 w253_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_10 : List Int := [-6,-1,6,6,1,-6,-6,-1,-6,1,1,1]
private theorem k253_10 : ClosedSkeleton12 w253_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w253_11 : List Int := [-1,-6,-6,1,-6,-6,-6,-1,-6,1,1,1]
private theorem k253_11 : ClosedSkeleton12 w253_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket253 : List (List Int) := [w253_0,w253_1,w253_2,w253_3,w253_4,w253_5,w253_6,w253_7,w253_8,w253_9,w253_10,w253_11]
private theorem cov253 : dfaShardWords suffix253 6 = bucket253 := by decide +kernel
theorem close253 (v : List Int) (hv : v ∈ dfaShardWords suffix253 6) : ClosedSkeleton12 v := by
  rw [cov253] at hv
  simp only [bucket253,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k253_0
  · exact hv.symm ▸ k253_1
  · exact hv.symm ▸ k253_2
  · exact hv.symm ▸ k253_3
  · exact hv.symm ▸ k253_4
  · exact hv.symm ▸ k253_5
  · exact hv.symm ▸ k253_6
  · exact hv.symm ▸ k253_7
  · exact hv.symm ▸ k253_8
  · exact hv.symm ▸ k253_9
  · exact hv.symm ▸ k253_10
  · exact hv.symm ▸ k253_11
#print axioms close253
end AK3.Cost13.Batch
