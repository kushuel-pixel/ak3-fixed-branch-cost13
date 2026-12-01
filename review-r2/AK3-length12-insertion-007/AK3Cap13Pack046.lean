import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix187 : List Int := [1,6,6,-1,6,-1]
private def w187_0 : List Int := [-6,1,-6,-6,1,1,1,6,6,-1,6,-1]
private theorem k187_0 : ClosedSkeleton12 w187_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_1 : List Int := [-1,-6,-1,6,1,1,1,6,6,-1,6,-1]
private theorem k187_1 : ClosedSkeleton12 w187_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w187_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w187_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w187_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w187_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w187_1 28 (by decide +kernel))
private def w187_2 : List Int := [-6,-1,-1,-6,-6,1,1,6,6,-1,6,-1]
private theorem k187_2 : ClosedSkeleton12 w187_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_3 : List Int := [6,6,-1,-1,6,1,1,6,6,-1,6,-1]
private theorem k187_3 : ClosedSkeleton12 w187_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_4 : List Int := [-1,6,6,-1,6,1,1,6,6,-1,6,-1]
private theorem k187_4 : ClosedSkeleton12 w187_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_5 : List Int := [-6,-6,1,-6,-1,-6,1,6,6,-1,6,-1]
private theorem k187_5 : ClosedSkeleton12 w187_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w187_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w187_5 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w187_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w187_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w187_5 28 (by decide +kernel))
private def w187_6 : List Int := [6,1,-6,1,1,-6,1,6,6,-1,6,-1]
private theorem k187_6 : ClosedSkeleton12 w187_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_7 : List Int := [1,1,-6,-1,-6,-6,1,6,6,-1,6,-1]
private theorem k187_7 : ClosedSkeleton12 w187_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_8 : List Int := [-1,-1,-1,-6,1,6,1,6,6,-1,6,-1]
private theorem k187_8 : ClosedSkeleton12 w187_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_9 : List Int := [1,1,1,-6,1,6,1,6,6,-1,6,-1]
private theorem k187_9 : ClosedSkeleton12 w187_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w187_10 : List Int := [-6,1,6,6,6,6,1,6,6,-1,6,-1]
private theorem k187_10 : ClosedSkeleton12 w187_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket187 : List (List Int) := [w187_0,w187_1,w187_2,w187_3,w187_4,w187_5,w187_6,w187_7,w187_8,w187_9,w187_10]
private theorem cov187 : dfaShardWords suffix187 6 = bucket187 := by decide +kernel
theorem close187 (v : List Int) (hv : v ∈ dfaShardWords suffix187 6) : ClosedSkeleton12 v := by
  rw [cov187] at hv
  simp only [bucket187,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k187_0
  · exact hv.symm ▸ k187_1
  · exact hv.symm ▸ k187_2
  · exact hv.symm ▸ k187_3
  · exact hv.symm ▸ k187_4
  · exact hv.symm ▸ k187_5
  · exact hv.symm ▸ k187_6
  · exact hv.symm ▸ k187_7
  · exact hv.symm ▸ k187_8
  · exact hv.symm ▸ k187_9
  · exact hv.symm ▸ k187_10
#print axioms close187
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix188 : List Int := [6,6,6,-1,6,-1]
private def w188_0 : List Int := [-6,-6,-6,-6,-1,-1,6,6,6,-1,6,-1]
private theorem k188_0 : ClosedSkeleton12 w188_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_1 : List Int := [-1,-6,-6,-6,-6,-1,6,6,6,-1,6,-1]
private theorem k188_1 : ClosedSkeleton12 w188_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_2 : List Int := [6,6,1,1,1,1,6,6,6,-1,6,-1]
private theorem k188_2 : ClosedSkeleton12 w188_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_3 : List Int := [1,1,6,6,1,1,6,6,6,-1,6,-1]
private theorem k188_3 : ClosedSkeleton12 w188_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_4 : List Int := [-6,-1,6,1,-6,1,6,6,6,-1,6,-1]
private theorem k188_4 : ClosedSkeleton12 w188_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_5 : List Int := [6,-1,-6,1,6,1,6,6,6,-1,6,-1]
private theorem k188_5 : ClosedSkeleton12 w188_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_6 : List Int := [6,-1,6,1,6,1,6,6,6,-1,6,-1]
private theorem k188_6 : ClosedSkeleton12 w188_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_7 : List Int := [-1,-1,-1,6,6,1,6,6,6,-1,6,-1]
private theorem k188_7 : ClosedSkeleton12 w188_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w188_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w188_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w188_7 28 (by decide +kernel))
private def w188_8 : List Int := [1,1,1,6,6,1,6,6,6,-1,6,-1]
private theorem k188_8 : ClosedSkeleton12 w188_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_9 : List Int := [1,6,1,6,-1,6,6,6,6,-1,6,-1]
private theorem k188_9 : ClosedSkeleton12 w188_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_10 : List Int := [6,1,6,6,-1,6,6,6,6,-1,6,-1]
private theorem k188_10 : ClosedSkeleton12 w188_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_11 : List Int := [-1,6,-1,-6,1,6,6,6,6,-1,6,-1]
private theorem k188_11 : ClosedSkeleton12 w188_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w188_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w188_11 28 (by decide +kernel))
private def w188_12 : List Int := [1,6,-1,6,1,6,6,6,6,-1,6,-1]
private theorem k188_12 : ClosedSkeleton12 w188_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w188_13 : List Int := [-6,-1,-1,6,6,6,6,6,6,-1,6,-1]
private theorem k188_13 : ClosedSkeleton12 w188_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket188 : List (List Int) := [w188_0,w188_1,w188_2,w188_3,w188_4,w188_5,w188_6,w188_7,w188_8,w188_9,w188_10,w188_11,w188_12,w188_13]
private theorem cov188 : dfaShardWords suffix188 6 = bucket188 := by decide +kernel
theorem close188 (v : List Int) (hv : v ∈ dfaShardWords suffix188 6) : ClosedSkeleton12 v := by
  rw [cov188] at hv
  simp only [bucket188,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k188_0
  · exact hv.symm ▸ k188_1
  · exact hv.symm ▸ k188_2
  · exact hv.symm ▸ k188_3
  · exact hv.symm ▸ k188_4
  · exact hv.symm ▸ k188_5
  · exact hv.symm ▸ k188_6
  · exact hv.symm ▸ k188_7
  · exact hv.symm ▸ k188_8
  · exact hv.symm ▸ k188_9
  · exact hv.symm ▸ k188_10
  · exact hv.symm ▸ k188_11
  · exact hv.symm ▸ k188_12
  · exact hv.symm ▸ k188_13
#print axioms close188
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix189 : List Int := [1,1,1,1,6,-1]
private def w189_0 : List Int := [-6,1,1,1,1,1,1,1,1,1,6,-1]
private theorem k189_0 : ClosedSkeleton12 w189_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w189_1 : List Int := [1,1,-6,1,1,1,1,1,1,1,6,-1]
private theorem k189_1 : ClosedSkeleton12 w189_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w189_2 : List Int := [1,-6,-6,-6,1,-6,1,1,1,1,6,-1]
private theorem k189_2 : ClosedSkeleton12 w189_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w189_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w189_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_2 28 (by decide +kernel))
private def w189_3 : List Int := [1,6,6,6,1,-6,1,1,1,1,6,-1]
private theorem k189_3 : ClosedSkeleton12 w189_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w189_4 : List Int := [-1,6,-1,-1,-1,6,1,1,1,1,6,-1]
private theorem k189_4 : ClosedSkeleton12 w189_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w189_5 : List Int := [-1,6,1,1,1,6,1,1,1,1,6,-1]
private theorem k189_5 : ClosedSkeleton12 w189_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w189_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w189_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_5 28 (by decide +kernel))
private def w189_6 : List Int := [-6,-6,-6,-1,6,6,1,1,1,1,6,-1]
private theorem k189_6 : ClosedSkeleton12 w189_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w189_7 : List Int := [6,6,6,-1,6,6,1,1,1,1,6,-1]
private theorem k189_7 : ClosedSkeleton12 w189_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w189_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w189_7 28 (by decide +kernel))
def bucket189 : List (List Int) := [w189_0,w189_1,w189_2,w189_3,w189_4,w189_5,w189_6,w189_7]
private theorem cov189 : dfaShardWords suffix189 6 = bucket189 := by decide +kernel
theorem close189 (v : List Int) (hv : v ∈ dfaShardWords suffix189 6) : ClosedSkeleton12 v := by
  rw [cov189] at hv
  simp only [bucket189,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k189_0
  · exact hv.symm ▸ k189_1
  · exact hv.symm ▸ k189_2
  · exact hv.symm ▸ k189_3
  · exact hv.symm ▸ k189_4
  · exact hv.symm ▸ k189_5
  · exact hv.symm ▸ k189_6
  · exact hv.symm ▸ k189_7
#print axioms close189
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix190 : List Int := [-6,1,1,1,6,-1]
private def w190_0 : List Int := [-1,-1,-1,-1,-1,-1,-6,1,1,1,6,-1]
private theorem k190_0 : ClosedSkeleton12 w190_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_1 : List Int := [-6,1,1,6,-1,-1,-6,1,1,1,6,-1]
private theorem k190_1 : ClosedSkeleton12 w190_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w190_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w190_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_1 28 (by decide +kernel))
private def w190_2 : List Int := [6,1,6,-1,-6,-1,-6,1,1,1,6,-1]
private theorem k190_2 : ClosedSkeleton12 w190_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_3 : List Int := [1,-6,-1,-1,6,-1,-6,1,1,1,6,-1]
private theorem k190_3 : ClosedSkeleton12 w190_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_4 : List Int := [1,-6,1,1,6,-1,-6,1,1,1,6,-1]
private theorem k190_4 : ClosedSkeleton12 w190_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_5 : List Int := [1,1,1,1,1,1,-6,1,1,1,6,-1]
private theorem k190_5 : ClosedSkeleton12 w190_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_6 : List Int := [6,6,-1,-6,-6,1,-6,1,1,1,6,-1]
private theorem k190_6 : ClosedSkeleton12 w190_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w190_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w190_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w190_6 28 (by decide +kernel))
private def w190_7 : List Int := [1,6,1,-6,-1,-6,-6,1,1,1,6,-1]
private theorem k190_7 : ClosedSkeleton12 w190_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_8 : List Int := [6,-1,-6,-6,1,-6,-6,1,1,1,6,-1]
private theorem k190_8 : ClosedSkeleton12 w190_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_9 : List Int := [6,-1,6,6,1,-6,-6,1,1,1,6,-1]
private theorem k190_9 : ClosedSkeleton12 w190_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w190_10 : List Int := [-1,6,6,1,-6,-6,-6,1,1,1,6,-1]
private theorem k190_10 : ClosedSkeleton12 w190_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w190_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w190_10 28 (by decide +kernel))
private def w190_11 : List Int := [-6,-6,-6,-6,-6,-6,-6,1,1,1,6,-1]
private theorem k190_11 : ClosedSkeleton12 w190_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket190 : List (List Int) := [w190_0,w190_1,w190_2,w190_3,w190_4,w190_5,w190_6,w190_7,w190_8,w190_9,w190_10,w190_11]
private theorem cov190 : dfaShardWords suffix190 6 = bucket190 := by decide +kernel
theorem close190 (v : List Int) (hv : v ∈ dfaShardWords suffix190 6) : ClosedSkeleton12 v := by
  rw [cov190] at hv
  simp only [bucket190,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k190_0
  · exact hv.symm ▸ k190_1
  · exact hv.symm ▸ k190_2
  · exact hv.symm ▸ k190_3
  · exact hv.symm ▸ k190_4
  · exact hv.symm ▸ k190_5
  · exact hv.symm ▸ k190_6
  · exact hv.symm ▸ k190_7
  · exact hv.symm ▸ k190_8
  · exact hv.symm ▸ k190_9
  · exact hv.symm ▸ k190_10
  · exact hv.symm ▸ k190_11
#print axioms close190
end AK3.Cost13.Batch
