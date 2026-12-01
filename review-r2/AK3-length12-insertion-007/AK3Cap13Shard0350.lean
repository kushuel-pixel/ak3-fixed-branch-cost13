import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix350 : List Int := [6,6,6,-1,-6,1]
private def w350_0 : List Int := [-1,-1,-6,-6,-1,-1,6,6,6,-1,-6,1]
private theorem k350_0 : ClosedSkeleton12 w350_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_1 : List Int := [-6,1,-6,-1,-6,-1,6,6,6,-1,-6,1]
private theorem k350_1 : ClosedSkeleton12 w350_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_2 : List Int := [6,1,-6,1,-6,-1,6,6,6,-1,-6,1]
private theorem k350_2 : ClosedSkeleton12 w350_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_2 28 (by decide +kernel))
private def w350_3 : List Int := [-6,-1,-6,-1,6,-1,6,6,6,-1,-6,1]
private theorem k350_3 : ClosedSkeleton12 w350_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_4 : List Int := [-1,6,1,1,6,-1,6,6,6,-1,-6,1]
private theorem k350_4 : ClosedSkeleton12 w350_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_5 : List Int := [1,-6,-1,-1,-6,1,6,6,6,-1,-6,1]
private theorem k350_5 : ClosedSkeleton12 w350_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_6 : List Int := [1,-6,1,1,-6,1,6,6,6,-1,-6,1]
private theorem k350_6 : ClosedSkeleton12 w350_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w350_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_6 28 (by decide +kernel))
private def w350_7 : List Int := [-6,-1,6,-1,6,1,6,6,6,-1,-6,1]
private theorem k350_7 : ClosedSkeleton12 w350_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_8 : List Int := [1,6,6,6,6,1,6,6,6,-1,-6,1]
private theorem k350_8 : ClosedSkeleton12 w350_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_9 : List Int := [6,-1,-6,-6,-1,6,6,6,6,-1,-6,1]
private theorem k350_9 : ClosedSkeleton12 w350_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_10 : List Int := [6,-1,6,6,-1,6,6,6,6,-1,-6,1]
private theorem k350_10 : ClosedSkeleton12 w350_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w350_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w350_10 28 (by decide +kernel))
private def w350_11 : List Int := [6,1,1,1,1,6,6,6,6,-1,-6,1]
private theorem k350_11 : ClosedSkeleton12 w350_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w350_12 : List Int := [-1,-6,1,-6,1,6,6,6,6,-1,-6,1]
private theorem k350_12 : ClosedSkeleton12 w350_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket350 : List (List Int) := [w350_0,w350_1,w350_2,w350_3,w350_4,w350_5,w350_6,w350_7,w350_8,w350_9,w350_10,w350_11,w350_12]
private theorem cov350 : dfaShardWords suffix350 6 = bucket350 := by decide +kernel
theorem close350 (v : List Int) (hv : v ∈ dfaShardWords suffix350 6) : ClosedSkeleton12 v := by
  rw [cov350] at hv
  simp only [bucket350,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k350_0
  · exact hv.symm ▸ k350_1
  · exact hv.symm ▸ k350_2
  · exact hv.symm ▸ k350_3
  · exact hv.symm ▸ k350_4
  · exact hv.symm ▸ k350_5
  · exact hv.symm ▸ k350_6
  · exact hv.symm ▸ k350_7
  · exact hv.symm ▸ k350_8
  · exact hv.symm ▸ k350_9
  · exact hv.symm ▸ k350_10
  · exact hv.symm ▸ k350_11
  · exact hv.symm ▸ k350_12
#print axioms close350
end AK3.Cost13.Batch
