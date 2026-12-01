import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix123 : List Int := [-1,-6,-6,1,-6,-1]
private def w123_0 : List Int := [6,-1,-6,-6,-1,-1,-1,-6,-6,1,-6,-1]
private theorem k123_0 : ClosedSkeleton12 w123_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_1 : List Int := [6,-1,6,6,-1,-1,-1,-6,-6,1,-6,-1]
private theorem k123_1 : ClosedSkeleton12 w123_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_2 : List Int := [1,-6,-6,1,-6,-1,-1,-6,-6,1,-6,-1]
private theorem k123_2 : ClosedSkeleton12 w123_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_3 : List Int := [-6,-1,6,-1,-1,6,-1,-6,-6,1,-6,-1]
private theorem k123_3 : ClosedSkeleton12 w123_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_4 : List Int := [1,-6,-6,-6,-1,6,-1,-6,-6,1,-6,-1]
private theorem k123_4 : ClosedSkeleton12 w123_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_5 : List Int := [1,6,6,6,-1,6,-1,-6,-6,1,-6,-1]
private theorem k123_5 : ClosedSkeleton12 w123_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_6 : List Int := [-1,-6,-6,-6,1,6,-1,-6,-6,1,-6,-1]
private theorem k123_6 : ClosedSkeleton12 w123_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w123_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w123_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w123_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w123_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w123_6 28 (by decide +kernel))
private def w123_7 : List Int := [6,6,-1,6,1,6,-1,-6,-6,1,-6,-1]
private theorem k123_7 : ClosedSkeleton12 w123_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_8 : List Int := [-1,6,6,6,1,6,-1,-6,-6,1,-6,-1]
private theorem k123_8 : ClosedSkeleton12 w123_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_9 : List Int := [-6,-1,-1,-1,6,6,-1,-6,-6,1,-6,-1]
private theorem k123_9 : ClosedSkeleton12 w123_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_10 : List Int := [-6,1,1,1,6,6,-1,-6,-6,1,-6,-1]
private theorem k123_10 : ClosedSkeleton12 w123_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w123_11 : List Int := [1,1,-6,1,6,6,-1,-6,-6,1,-6,-1]
private theorem k123_11 : ClosedSkeleton12 w123_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket123 : List (List Int) := [w123_0,w123_1,w123_2,w123_3,w123_4,w123_5,w123_6,w123_7,w123_8,w123_9,w123_10,w123_11]
private theorem cov123 : dfaShardWords suffix123 6 = bucket123 := by decide +kernel
theorem close123 (v : List Int) (hv : v ∈ dfaShardWords suffix123 6) : ClosedSkeleton12 v := by
  rw [cov123] at hv
  simp only [bucket123,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k123_0
  · exact hv.symm ▸ k123_1
  · exact hv.symm ▸ k123_2
  · exact hv.symm ▸ k123_3
  · exact hv.symm ▸ k123_4
  · exact hv.symm ▸ k123_5
  · exact hv.symm ▸ k123_6
  · exact hv.symm ▸ k123_7
  · exact hv.symm ▸ k123_8
  · exact hv.symm ▸ k123_9
  · exact hv.symm ▸ k123_10
  · exact hv.symm ▸ k123_11
#print axioms close123
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix124 : List Int := [1,-6,-6,1,-6,-1]
private def w124_0 : List Int := [6,-1,-6,-6,1,1,1,-6,-6,1,-6,-1]
private theorem k124_0 : ClosedSkeleton12 w124_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_1 : List Int := [6,-1,6,6,1,1,1,-6,-6,1,-6,-1]
private theorem k124_1 : ClosedSkeleton12 w124_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_2 : List Int := [-1,6,6,1,-6,1,1,-6,-6,1,-6,-1]
private theorem k124_2 : ClosedSkeleton12 w124_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_3 : List Int := [-6,-6,-6,-6,-6,1,1,-6,-6,1,-6,-1]
private theorem k124_3 : ClosedSkeleton12 w124_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_4 : List Int := [-6,1,-6,-1,-1,6,1,-6,-6,1,-6,-1]
private theorem k124_4 : ClosedSkeleton12 w124_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_5 : List Int := [6,6,1,-6,1,6,1,-6,-6,1,-6,-1]
private theorem k124_5 : ClosedSkeleton12 w124_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w124_6 : List Int := [-1,-1,6,1,6,6,1,-6,-6,1,-6,-1]
private theorem k124_6 : ClosedSkeleton12 w124_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket124 : List (List Int) := [w124_0,w124_1,w124_2,w124_3,w124_4,w124_5,w124_6]
private theorem cov124 : dfaShardWords suffix124 6 = bucket124 := by decide +kernel
theorem close124 (v : List Int) (hv : v ∈ dfaShardWords suffix124 6) : ClosedSkeleton12 v := by
  rw [cov124] at hv
  simp only [bucket124,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k124_0
  · exact hv.symm ▸ k124_1
  · exact hv.symm ▸ k124_2
  · exact hv.symm ▸ k124_3
  · exact hv.symm ▸ k124_4
  · exact hv.symm ▸ k124_5
  · exact hv.symm ▸ k124_6
#print axioms close124
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix125 : List Int := [-6,-6,-6,1,-6,-1]
private def w125_0 : List Int := [-6,-6,-1,-1,-1,-1,-6,-6,-6,1,-6,-1]
private theorem k125_0 : ClosedSkeleton12 w125_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_0 28 (by decide +kernel))
private def w125_1 : List Int := [-1,-6,-1,-1,-6,-1,-6,-6,-6,1,-6,-1]
private theorem k125_1 : ClosedSkeleton12 w125_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_2 : List Int := [-1,-1,-1,-6,-6,-1,-6,-6,-6,1,-6,-1]
private theorem k125_2 : ClosedSkeleton12 w125_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_3 : List Int := [1,1,1,-6,-6,-1,-6,-6,-6,1,-6,-1]
private theorem k125_3 : ClosedSkeleton12 w125_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_4 : List Int := [-6,-1,6,1,6,-1,-6,-6,-6,1,-6,-1]
private theorem k125_4 : ClosedSkeleton12 w125_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_4 28 (by decide +kernel))
private def w125_5 : List Int := [6,6,6,6,1,1,-6,-6,-6,1,-6,-1]
private theorem k125_5 : ClosedSkeleton12 w125_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w125_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w125_5 28 (by decide +kernel))
private def w125_6 : List Int := [1,6,-1,-1,-6,1,-6,-6,-6,1,-6,-1]
private theorem k125_6 : ClosedSkeleton12 w125_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_7 : List Int := [-6,1,-6,1,6,1,-6,-6,-6,1,-6,-1]
private theorem k125_7 : ClosedSkeleton12 w125_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_8 : List Int := [6,-1,-1,-1,-1,-6,-6,-6,-6,1,-6,-1]
private theorem k125_8 : ClosedSkeleton12 w125_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_9 : List Int := [-1,-6,1,-6,-1,-6,-6,-6,-6,1,-6,-1]
private theorem k125_9 : ClosedSkeleton12 w125_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_10 : List Int := [1,6,1,-6,1,-6,-6,-6,-6,1,-6,-1]
private theorem k125_10 : ClosedSkeleton12 w125_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_11 : List Int := [-6,-6,1,1,-6,-6,-6,-6,-6,1,-6,-1]
private theorem k125_11 : ClosedSkeleton12 w125_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w125_12 : List Int := [6,1,1,-6,-6,-6,-6,-6,-6,1,-6,-1]
private theorem k125_12 : ClosedSkeleton12 w125_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket125 : List (List Int) := [w125_0,w125_1,w125_2,w125_3,w125_4,w125_5,w125_6,w125_7,w125_8,w125_9,w125_10,w125_11,w125_12]
private theorem cov125 : dfaShardWords suffix125 6 = bucket125 := by decide +kernel
theorem close125 (v : List Int) (hv : v ∈ dfaShardWords suffix125 6) : ClosedSkeleton12 v := by
  rw [cov125] at hv
  simp only [bucket125,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k125_0
  · exact hv.symm ▸ k125_1
  · exact hv.symm ▸ k125_2
  · exact hv.symm ▸ k125_3
  · exact hv.symm ▸ k125_4
  · exact hv.symm ▸ k125_5
  · exact hv.symm ▸ k125_6
  · exact hv.symm ▸ k125_7
  · exact hv.symm ▸ k125_8
  · exact hv.symm ▸ k125_9
  · exact hv.symm ▸ k125_10
  · exact hv.symm ▸ k125_11
  · exact hv.symm ▸ k125_12
#print axioms close125
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix126 : List Int := [-1,-1,6,1,-6,-1]
private def w126_0 : List Int := [6,6,6,6,-1,-1,-1,-1,6,1,-6,-1]
private theorem k126_0 : ClosedSkeleton12 w126_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_1 : List Int := [-6,-6,-1,-6,-6,-1,-1,-1,6,1,-6,-1]
private theorem k126_1 : ClosedSkeleton12 w126_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_2 : List Int := [-6,-6,-1,6,6,-1,-1,-1,6,1,-6,-1]
private theorem k126_2 : ClosedSkeleton12 w126_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w126_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_2 28 (by decide +kernel))
private def w126_3 : List Int := [-1,-1,6,-1,-1,-6,-1,-1,6,1,-6,-1]
private theorem k126_3 : ClosedSkeleton12 w126_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w126_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_3 28 (by decide +kernel))
private def w126_4 : List Int := [-1,6,-1,6,-1,-6,-1,-1,6,1,-6,-1]
private theorem k126_4 : ClosedSkeleton12 w126_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w126_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_4 28 (by decide +kernel))
private def w126_5 : List Int := [1,-6,-1,-6,1,-6,-1,-1,6,1,-6,-1]
private theorem k126_5 : ClosedSkeleton12 w126_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_5 28 (by decide +kernel))
private def w126_6 : List Int := [1,-6,1,-6,1,-6,-1,-1,6,1,-6,-1]
private theorem k126_6 : ClosedSkeleton12 w126_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_7 : List Int := [6,-1,-1,-6,-6,-6,-1,-1,6,1,-6,-1]
private theorem k126_7 : ClosedSkeleton12 w126_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_8 : List Int := [-1,6,-1,-6,-1,6,-1,-1,6,1,-6,-1]
private theorem k126_8 : ClosedSkeleton12 w126_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w126_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w126_8 28 (by decide +kernel))
private def w126_9 : List Int := [1,6,-1,6,-1,6,-1,-1,6,1,-6,-1]
private theorem k126_9 : ClosedSkeleton12 w126_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_10 : List Int := [-1,-6,-1,-6,1,6,-1,-1,6,1,-6,-1]
private theorem k126_10 : ClosedSkeleton12 w126_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_11 : List Int := [-6,1,6,6,1,6,-1,-1,6,1,-6,-1]
private theorem k126_11 : ClosedSkeleton12 w126_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_12 : List Int := [1,-6,-6,1,6,6,-1,-1,6,1,-6,-1]
private theorem k126_12 : ClosedSkeleton12 w126_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w126_13 : List Int := [6,-1,-1,6,6,6,-1,-1,6,1,-6,-1]
private theorem k126_13 : ClosedSkeleton12 w126_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w126_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w126_13 28 (by decide +kernel))
def bucket126 : List (List Int) := [w126_0,w126_1,w126_2,w126_3,w126_4,w126_5,w126_6,w126_7,w126_8,w126_9,w126_10,w126_11,w126_12,w126_13]
private theorem cov126 : dfaShardWords suffix126 6 = bucket126 := by decide +kernel
theorem close126 (v : List Int) (hv : v ∈ dfaShardWords suffix126 6) : ClosedSkeleton12 v := by
  rw [cov126] at hv
  simp only [bucket126,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k126_0
  · exact hv.symm ▸ k126_1
  · exact hv.symm ▸ k126_2
  · exact hv.symm ▸ k126_3
  · exact hv.symm ▸ k126_4
  · exact hv.symm ▸ k126_5
  · exact hv.symm ▸ k126_6
  · exact hv.symm ▸ k126_7
  · exact hv.symm ▸ k126_8
  · exact hv.symm ▸ k126_9
  · exact hv.symm ▸ k126_10
  · exact hv.symm ▸ k126_11
  · exact hv.symm ▸ k126_12
  · exact hv.symm ▸ k126_13
#print axioms close126
end AK3.Cost13.Batch
