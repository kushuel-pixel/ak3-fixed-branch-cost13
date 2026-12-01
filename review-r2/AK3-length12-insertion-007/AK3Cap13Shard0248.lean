import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix248 : List Int := [-6,-6,1,1,1,1]
private def w248_0 : List Int := [1,-6,-1,-1,-1,-1,-6,-6,1,1,1,1]
private theorem k248_0 : ClosedSkeleton12 w248_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w248_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w248_0 28 (by decide +kernel))
private def w248_1 : List Int := [-6,-6,-6,1,-6,-1,-6,-6,1,1,1,1]
private theorem k248_1 : ClosedSkeleton12 w248_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w248_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w248_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_1 28 (by decide +kernel))
private def w248_2 : List Int := [6,6,6,1,-6,-1,-6,-6,1,1,1,1]
private theorem k248_2 : ClosedSkeleton12 w248_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w248_3 : List Int := [1,-6,1,1,1,1,-6,-6,1,1,1,1]
private theorem k248_3 : ClosedSkeleton12 w248_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w248_4 : List Int := [-6,-6,-6,1,-6,1,-6,-6,1,1,1,1]
private theorem k248_4 : ClosedSkeleton12 w248_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w248_5 : List Int := [6,6,6,1,-6,1,-6,-6,1,1,1,1]
private theorem k248_5 : ClosedSkeleton12 w248_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w248_6 : List Int := [-1,-1,-1,-1,-1,-6,-6,-6,1,1,1,1]
private theorem k248_6 : ClosedSkeleton12 w248_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w248_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w248_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w248_6 28 (by decide +kernel))
private def w248_7 : List Int := [-6,1,1,6,-1,-6,-6,-6,1,1,1,1]
private theorem k248_7 : ClosedSkeleton12 w248_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w248_8 : List Int := [6,1,6,-1,-6,-6,-6,-6,1,1,1,1]
private theorem k248_8 : ClosedSkeleton12 w248_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket248 : List (List Int) := [w248_0,w248_1,w248_2,w248_3,w248_4,w248_5,w248_6,w248_7,w248_8]
private theorem cov248 : dfaShardWords suffix248 6 = bucket248 := by decide +kernel
theorem close248 (v : List Int) (hv : v ∈ dfaShardWords suffix248 6) : ClosedSkeleton12 v := by
  rw [cov248] at hv
  simp only [bucket248,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k248_0
  · exact hv.symm ▸ k248_1
  · exact hv.symm ▸ k248_2
  · exact hv.symm ▸ k248_3
  · exact hv.symm ▸ k248_4
  · exact hv.symm ▸ k248_5
  · exact hv.symm ▸ k248_6
  · exact hv.symm ▸ k248_7
  · exact hv.symm ▸ k248_8
#print axioms close248
end AK3.Cost13.Batch
