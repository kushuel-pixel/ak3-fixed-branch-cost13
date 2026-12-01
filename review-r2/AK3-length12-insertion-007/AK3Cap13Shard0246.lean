import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix246 : List Int := [-1,-6,1,1,1,1]
private def w246_0 : List Int := [-1,-1,-6,-6,-1,-1,-1,-6,1,1,1,1]
private theorem k246_0 : ClosedSkeleton12 w246_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_1 : List Int := [-6,1,-6,-1,-6,-1,-1,-6,1,1,1,1]
private theorem k246_1 : ClosedSkeleton12 w246_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_2 : List Int := [6,1,-6,1,-6,-1,-1,-6,1,1,1,1]
private theorem k246_2 : ClosedSkeleton12 w246_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_3 : List Int := [-6,-1,-6,-1,6,-1,-1,-6,1,1,1,1]
private theorem k246_3 : ClosedSkeleton12 w246_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w246_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w246_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w246_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w246_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w246_3 28 (by decide +kernel))
private def w246_4 : List Int := [-1,6,1,1,6,-1,-1,-6,1,1,1,1]
private theorem k246_4 : ClosedSkeleton12 w246_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_5 : List Int := [-1,6,-1,-6,-1,-6,-1,-6,1,1,1,1]
private theorem k246_5 : ClosedSkeleton12 w246_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_6 : List Int := [1,6,-1,6,-1,-6,-1,-6,1,1,1,1]
private theorem k246_6 : ClosedSkeleton12 w246_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_7 : List Int := [-1,-6,-1,-6,1,-6,-1,-6,1,1,1,1]
private theorem k246_7 : ClosedSkeleton12 w246_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_8 : List Int := [-6,1,6,6,1,-6,-1,-6,1,1,1,1]
private theorem k246_8 : ClosedSkeleton12 w246_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_9 : List Int := [-6,-6,-1,-1,-6,-6,-1,-6,1,1,1,1]
private theorem k246_9 : ClosedSkeleton12 w246_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_10 : List Int := [6,-1,-6,-6,-1,6,-1,-6,1,1,1,1]
private theorem k246_10 : ClosedSkeleton12 w246_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w246_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w246_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w246_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w246_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w246_10 28 (by decide +kernel))
private def w246_11 : List Int := [6,-1,6,6,-1,6,-1,-6,1,1,1,1]
private theorem k246_11 : ClosedSkeleton12 w246_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_12 : List Int := [6,1,1,1,1,6,-1,-6,1,1,1,1]
private theorem k246_12 : ClosedSkeleton12 w246_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w246_13 : List Int := [-1,-6,1,-6,1,6,-1,-6,1,1,1,1]
private theorem k246_13 : ClosedSkeleton12 w246_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket246 : List (List Int) := [w246_0,w246_1,w246_2,w246_3,w246_4,w246_5,w246_6,w246_7,w246_8,w246_9,w246_10,w246_11,w246_12,w246_13]
private theorem cov246 : dfaShardWords suffix246 6 = bucket246 := by decide +kernel
theorem close246 (v : List Int) (hv : v ∈ dfaShardWords suffix246 6) : ClosedSkeleton12 v := by
  rw [cov246] at hv
  simp only [bucket246,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k246_0
  · exact hv.symm ▸ k246_1
  · exact hv.symm ▸ k246_2
  · exact hv.symm ▸ k246_3
  · exact hv.symm ▸ k246_4
  · exact hv.symm ▸ k246_5
  · exact hv.symm ▸ k246_6
  · exact hv.symm ▸ k246_7
  · exact hv.symm ▸ k246_8
  · exact hv.symm ▸ k246_9
  · exact hv.symm ▸ k246_10
  · exact hv.symm ▸ k246_11
  · exact hv.symm ▸ k246_12
  · exact hv.symm ▸ k246_13
#print axioms close246
end AK3.Cost13.Batch
