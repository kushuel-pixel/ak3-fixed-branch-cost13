import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix800 : List Int := [6,6,1,6,-1,6]
private def w800_0 : List Int := [1,6,1,-6,-1,-1,6,6,1,6,-1,6]
private theorem k800_0 : ClosedSkeleton12 w800_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w800_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_0 28 (by decide +kernel))
private def w800_1 : List Int := [-1,6,6,1,-6,-1,6,6,1,6,-1,6]
private theorem k800_1 : ClosedSkeleton12 w800_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w800_2 : List Int := [-6,-6,-6,-6,-6,-1,6,6,1,6,-1,6]
private theorem k800_2 : ClosedSkeleton12 w800_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w800_3 : List Int := [6,1,1,1,1,1,6,6,1,6,-1,6]
private theorem k800_3 : ClosedSkeleton12 w800_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w800_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w800_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w800_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w800_3 28 (by decide +kernel))
private def w800_4 : List Int := [-1,-6,1,-6,1,1,6,6,1,6,-1,6]
private theorem k800_4 : ClosedSkeleton12 w800_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w800_5 : List Int := [1,-6,-6,1,-6,1,6,6,1,6,-1,6]
private theorem k800_5 : ClosedSkeleton12 w800_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w800_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w800_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_5 28 (by decide +kernel))
private def w800_6 : List Int := [-1,-1,-1,6,-1,6,6,6,1,6,-1,6]
private theorem k800_6 : ClosedSkeleton12 w800_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w800_7 : List Int := [1,1,1,6,-1,6,6,6,1,6,-1,6]
private theorem k800_7 : ClosedSkeleton12 w800_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w800_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w800_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_7 28 (by decide +kernel))
private def w800_8 : List Int := [6,-1,6,6,6,6,6,6,1,6,-1,6]
private theorem k800_8 : ClosedSkeleton12 w800_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket800 : List (List Int) := [w800_0,w800_1,w800_2,w800_3,w800_4,w800_5,w800_6,w800_7,w800_8]
private theorem cov800 : dfaShardWords suffix800 6 = bucket800 := by decide +kernel
theorem close800 (v : List Int) (hv : v ∈ dfaShardWords suffix800 6) : ClosedSkeleton12 v := by
  rw [cov800] at hv
  simp only [bucket800,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k800_0
  · exact hv.symm ▸ k800_1
  · exact hv.symm ▸ k800_2
  · exact hv.symm ▸ k800_3
  · exact hv.symm ▸ k800_4
  · exact hv.symm ▸ k800_5
  · exact hv.symm ▸ k800_6
  · exact hv.symm ▸ k800_7
  · exact hv.symm ▸ k800_8
#print axioms close800
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix801 : List Int := [-1,-1,6,6,-1,6]
private def w801_0 : List Int := [6,-1,-6,1,-6,-1,-1,-1,6,6,-1,6]
private theorem k801_0 : ClosedSkeleton12 w801_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w801_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w801_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w801_0 28 (by decide +kernel))
private def w801_1 : List Int := [6,-1,6,1,-6,-1,-1,-1,6,6,-1,6]
private theorem k801_1 : ClosedSkeleton12 w801_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w801_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-1,6,6,-1,6]
private theorem k801_2 : ClosedSkeleton12 w801_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w801_3 : List Int := [-1,6,1,-6,-1,-6,-1,-1,6,6,-1,6]
private theorem k801_3 : ClosedSkeleton12 w801_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w801_4 : List Int := [-1,6,1,6,-1,-6,-1,-1,6,6,-1,6]
private theorem k801_4 : ClosedSkeleton12 w801_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w801_5 : List Int := [1,6,-1,-6,1,-6,-1,-1,6,6,-1,6]
private theorem k801_5 : ClosedSkeleton12 w801_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w801_6 : List Int := [6,6,1,1,-6,-6,-1,-1,6,6,-1,6]
private theorem k801_6 : ClosedSkeleton12 w801_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w801_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w801_6 28 (by decide +kernel))
private def w801_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-1,6,6,-1,6]
private theorem k801_7 : ClosedSkeleton12 w801_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket801 : List (List Int) := [w801_0,w801_1,w801_2,w801_3,w801_4,w801_5,w801_6,w801_7]
private theorem cov801 : dfaShardWords suffix801 6 = bucket801 := by decide +kernel
theorem close801 (v : List Int) (hv : v ∈ dfaShardWords suffix801 6) : ClosedSkeleton12 v := by
  rw [cov801] at hv
  simp only [bucket801,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k801_0
  · exact hv.symm ▸ k801_1
  · exact hv.symm ▸ k801_2
  · exact hv.symm ▸ k801_3
  · exact hv.symm ▸ k801_4
  · exact hv.symm ▸ k801_5
  · exact hv.symm ▸ k801_6
  · exact hv.symm ▸ k801_7
#print axioms close801
end AK3.Cost13.Batch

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

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix803 : List Int := [6,-1,6,6,-1,6]
private def w803_0 : List Int := [1,-6,-1,-1,-1,-1,6,-1,6,6,-1,6]
private theorem k803_0 : ClosedSkeleton12 w803_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w803_1 : List Int := [-6,-6,-6,1,-6,-1,6,-1,6,6,-1,6]
private theorem k803_1 : ClosedSkeleton12 w803_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w803_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_1 28 (by decide +kernel))
private def w803_2 : List Int := [6,6,6,1,-6,-1,6,-1,6,6,-1,6]
private theorem k803_2 : ClosedSkeleton12 w803_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w803_3 : List Int := [1,-6,1,1,1,1,6,-1,6,6,-1,6]
private theorem k803_3 : ClosedSkeleton12 w803_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w803_4 : List Int := [-6,-6,-6,1,-6,1,6,-1,6,6,-1,6]
private theorem k803_4 : ClosedSkeleton12 w803_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w803_5 : List Int := [6,6,6,1,-6,1,6,-1,6,6,-1,6]
private theorem k803_5 : ClosedSkeleton12 w803_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_5 28 (by decide +kernel))
private def w803_6 : List Int := [6,-1,-1,6,-1,6,6,-1,6,6,-1,6]
private theorem k803_6 : ClosedSkeleton12 w803_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w803_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w803_6 28 gates3 roots3) links3 (by decide +kernel)))
private def w803_7 : List Int := [-6,-1,6,-1,6,6,6,-1,6,6,-1,6]
private theorem k803_7 : ClosedSkeleton12 w803_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w803_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w803_7 28 (by decide +kernel))
private def w803_8 : List Int := [1,6,6,6,6,6,6,-1,6,6,-1,6]
private theorem k803_8 : ClosedSkeleton12 w803_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket803 : List (List Int) := [w803_0,w803_1,w803_2,w803_3,w803_4,w803_5,w803_6,w803_7,w803_8]
private theorem cov803 : dfaShardWords suffix803 6 = bucket803 := by decide +kernel
theorem close803 (v : List Int) (hv : v ∈ dfaShardWords suffix803 6) : ClosedSkeleton12 v := by
  rw [cov803] at hv
  simp only [bucket803,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k803_0
  · exact hv.symm ▸ k803_1
  · exact hv.symm ▸ k803_2
  · exact hv.symm ▸ k803_3
  · exact hv.symm ▸ k803_4
  · exact hv.symm ▸ k803_5
  · exact hv.symm ▸ k803_6
  · exact hv.symm ▸ k803_7
  · exact hv.symm ▸ k803_8
#print axioms close803
end AK3.Cost13.Batch
