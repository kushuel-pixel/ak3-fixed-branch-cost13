import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix802 : List Int := [-6,-1,6,6,-1,6]
private def w802_0 : List Int := [-6,-6,1,6,1,1,-6,-1,6,6,-1,6]
private theorem k802_0 : ClosedSkeleton12 w802_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w802_1 : List Int := [-1,6,-1,-6,-6,1,-6,-1,6,6,-1,6]
private theorem k802_1 : ClosedSkeleton12 w802_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w802_2 : List Int := [1,1,6,-1,6,1,-6,-1,6,6,-1,6]
private theorem k802_2 : ClosedSkeleton12 w802_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w802_3 : List Int := [1,6,6,-1,-1,-6,-6,-1,6,6,-1,6]
private theorem k802_3 : ClosedSkeleton12 w802_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w802_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w802_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w802_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w802_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w802_3 28 (by decide +kernel))
private def w802_4 : List Int := [-1,-1,6,6,-1,-6,-6,-1,6,6,-1,6]
private theorem k802_4 : ClosedSkeleton12 w802_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w802_5 : List Int := [1,6,6,1,1,-6,-6,-1,6,6,-1,6]
private theorem k802_5 : ClosedSkeleton12 w802_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w802_6 : List Int := [-1,-1,6,6,1,-6,-6,-1,6,6,-1,6]
private theorem k802_6 : ClosedSkeleton12 w802_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w802_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-1,6,6,-1,6]
private theorem k802_7 : ClosedSkeleton12 w802_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w802_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-1,6,6,-1,6]
private theorem k802_8 : ClosedSkeleton12 w802_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket802 : List (List Int) := [w802_0,w802_1,w802_2,w802_3,w802_4,w802_5,w802_6,w802_7,w802_8]
private theorem cov802 : dfaShardWords suffix802 6 = bucket802 := by decide +kernel
theorem close802 (v : List Int) (hv : v ∈ dfaShardWords suffix802 6) : ClosedSkeleton12 v := by
  rw [cov802] at hv
  simp only [bucket802,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k802_0
  · exact hv.symm ▸ k802_1
  · exact hv.symm ▸ k802_2
  · exact hv.symm ▸ k802_3
  · exact hv.symm ▸ k802_4
  · exact hv.symm ▸ k802_5
  · exact hv.symm ▸ k802_6
  · exact hv.symm ▸ k802_7
  · exact hv.symm ▸ k802_8
#print axioms close802
end AK3.Cost13.Batch
