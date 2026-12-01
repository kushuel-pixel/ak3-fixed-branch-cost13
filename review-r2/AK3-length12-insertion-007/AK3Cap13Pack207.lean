import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix832 : List Int := [-6,1,6,1,1,6]
private def w832_0 : List Int := [1,6,1,-6,-1,-1,-6,1,6,1,1,6]
private theorem k832_0 : ClosedSkeleton12 w832_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w832_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w832_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w832_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w832_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w832_0 28 (by decide +kernel))
private def w832_1 : List Int := [-1,6,6,1,-6,-1,-6,1,6,1,1,6]
private theorem k832_1 : ClosedSkeleton12 w832_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_2 : List Int := [-6,-6,-6,-6,-6,-1,-6,1,6,1,1,6]
private theorem k832_2 : ClosedSkeleton12 w832_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w832_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w832_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w832_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w832_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w832_2 28 (by decide +kernel))
private def w832_3 : List Int := [6,1,1,1,1,1,-6,1,6,1,1,6]
private theorem k832_3 : ClosedSkeleton12 w832_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_4 : List Int := [-1,-6,1,-6,1,1,-6,1,6,1,1,6]
private theorem k832_4 : ClosedSkeleton12 w832_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_5 : List Int := [1,-6,-6,1,-6,1,-6,1,6,1,1,6]
private theorem k832_5 : ClosedSkeleton12 w832_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_6 : List Int := [-1,-1,-1,6,-1,-6,-6,1,6,1,1,6]
private theorem k832_6 : ClosedSkeleton12 w832_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_7 : List Int := [1,1,1,6,-1,-6,-6,1,6,1,1,6]
private theorem k832_7 : ClosedSkeleton12 w832_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w832_8 : List Int := [6,-1,-6,-6,-6,-6,-6,1,6,1,1,6]
private theorem k832_8 : ClosedSkeleton12 w832_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket832 : List (List Int) := [w832_0,w832_1,w832_2,w832_3,w832_4,w832_5,w832_6,w832_7,w832_8]
private theorem cov832 : dfaShardWords suffix832 6 = bucket832 := by decide +kernel
theorem close832 (v : List Int) (hv : v ∈ dfaShardWords suffix832 6) : ClosedSkeleton12 v := by
  rw [cov832] at hv
  simp only [bucket832,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k832_0
  · exact hv.symm ▸ k832_1
  · exact hv.symm ▸ k832_2
  · exact hv.symm ▸ k832_3
  · exact hv.symm ▸ k832_4
  · exact hv.symm ▸ k832_5
  · exact hv.symm ▸ k832_6
  · exact hv.symm ▸ k832_7
  · exact hv.symm ▸ k832_8
#print axioms close832
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix833 : List Int := [6,1,6,1,1,6]
private def w833_0 : List Int := [1,6,1,-6,-1,-1,6,1,6,1,1,6]
private theorem k833_0 : ClosedSkeleton12 w833_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_1 : List Int := [-1,6,6,1,-6,-1,6,1,6,1,1,6]
private theorem k833_1 : ClosedSkeleton12 w833_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w833_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_1 28 (by decide +kernel))
private def w833_2 : List Int := [-6,-6,-6,-6,-6,-1,6,1,6,1,1,6]
private theorem k833_2 : ClosedSkeleton12 w833_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_3 : List Int := [6,1,1,1,1,1,6,1,6,1,1,6]
private theorem k833_3 : ClosedSkeleton12 w833_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_4 : List Int := [-1,-6,1,-6,1,1,6,1,6,1,1,6]
private theorem k833_4 : ClosedSkeleton12 w833_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w833_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w833_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w833_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w833_4 28 (by decide +kernel))
private def w833_5 : List Int := [1,-6,-6,1,-6,1,6,1,6,1,1,6]
private theorem k833_5 : ClosedSkeleton12 w833_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_6 : List Int := [-1,-1,-1,6,-1,6,6,1,6,1,1,6]
private theorem k833_6 : ClosedSkeleton12 w833_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_7 : List Int := [1,1,1,6,-1,6,6,1,6,1,1,6]
private theorem k833_7 : ClosedSkeleton12 w833_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w833_8 : List Int := [6,-1,6,6,6,6,6,1,6,1,1,6]
private theorem k833_8 : ClosedSkeleton12 w833_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket833 : List (List Int) := [w833_0,w833_1,w833_2,w833_3,w833_4,w833_5,w833_6,w833_7,w833_8]
private theorem cov833 : dfaShardWords suffix833 6 = bucket833 := by decide +kernel
theorem close833 (v : List Int) (hv : v ∈ dfaShardWords suffix833 6) : ClosedSkeleton12 v := by
  rw [cov833] at hv
  simp only [bucket833,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k833_0
  · exact hv.symm ▸ k833_1
  · exact hv.symm ▸ k833_2
  · exact hv.symm ▸ k833_3
  · exact hv.symm ▸ k833_4
  · exact hv.symm ▸ k833_5
  · exact hv.symm ▸ k833_6
  · exact hv.symm ▸ k833_7
  · exact hv.symm ▸ k833_8
#print axioms close833
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix834 : List Int := [-1,6,6,1,1,6]
private def w834_0 : List Int := [6,6,-1,-6,-6,-1,-1,6,6,1,1,6]
private theorem k834_0 : ClosedSkeleton12 w834_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w834_1 : List Int := [6,1,-6,-6,-1,-6,-1,6,6,1,1,6]
private theorem k834_1 : ClosedSkeleton12 w834_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w834_2 : List Int := [-1,6,-1,6,1,-6,-1,6,6,1,1,6]
private theorem k834_2 : ClosedSkeleton12 w834_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w834_3 : List Int := [1,6,6,-1,-6,-6,-1,6,6,1,1,6]
private theorem k834_3 : ClosedSkeleton12 w834_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w834_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w834_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w834_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w834_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w834_3 28 (by decide +kernel))
private def w834_4 : List Int := [1,6,6,1,-6,-6,-1,6,6,1,1,6]
private theorem k834_4 : ClosedSkeleton12 w834_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w834_5 : List Int := [-1,-1,-6,-1,-1,6,-1,6,6,1,1,6]
private theorem k834_5 : ClosedSkeleton12 w834_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w834_6 : List Int := [-1,-1,-6,1,1,6,-1,6,6,1,1,6]
private theorem k834_6 : ClosedSkeleton12 w834_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket834 : List (List Int) := [w834_0,w834_1,w834_2,w834_3,w834_4,w834_5,w834_6]
private theorem cov834 : dfaShardWords suffix834 6 = bucket834 := by decide +kernel
theorem close834 (v : List Int) (hv : v ∈ dfaShardWords suffix834 6) : ClosedSkeleton12 v := by
  rw [cov834] at hv
  simp only [bucket834,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k834_0
  · exact hv.symm ▸ k834_1
  · exact hv.symm ▸ k834_2
  · exact hv.symm ▸ k834_3
  · exact hv.symm ▸ k834_4
  · exact hv.symm ▸ k834_5
  · exact hv.symm ▸ k834_6
#print axioms close834
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix835 : List Int := [1,6,6,1,1,6]
private def w835_0 : List Int := [6,1,6,-1,-6,1,1,6,6,1,1,6]
private theorem k835_0 : ClosedSkeleton12 w835_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w835_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w835_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w835_0 28 (by decide +kernel))
private def w835_1 : List Int := [1,-6,-1,-1,6,1,1,6,6,1,1,6]
private theorem k835_1 : ClosedSkeleton12 w835_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w835_2 : List Int := [1,-6,1,1,6,1,1,6,6,1,1,6]
private theorem k835_2 : ClosedSkeleton12 w835_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w835_3 : List Int := [-1,6,1,-6,-1,-6,1,6,6,1,1,6]
private theorem k835_3 : ClosedSkeleton12 w835_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w835_4 : List Int := [-1,6,1,6,-1,-6,1,6,6,1,1,6]
private theorem k835_4 : ClosedSkeleton12 w835_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w835_5 : List Int := [1,6,-1,-6,1,-6,1,6,6,1,1,6]
private theorem k835_5 : ClosedSkeleton12 w835_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w835_6 : List Int := [6,6,1,1,-6,-6,1,6,6,1,1,6]
private theorem k835_6 : ClosedSkeleton12 w835_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w835_6 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w835_6 28 (by decide +kernel))
private def w835_7 : List Int := [-6,-1,-1,-1,-1,6,1,6,6,1,1,6]
private theorem k835_7 : ClosedSkeleton12 w835_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket835 : List (List Int) := [w835_0,w835_1,w835_2,w835_3,w835_4,w835_5,w835_6,w835_7]
private theorem cov835 : dfaShardWords suffix835 6 = bucket835 := by decide +kernel
theorem close835 (v : List Int) (hv : v ∈ dfaShardWords suffix835 6) : ClosedSkeleton12 v := by
  rw [cov835] at hv
  simp only [bucket835,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k835_0
  · exact hv.symm ▸ k835_1
  · exact hv.symm ▸ k835_2
  · exact hv.symm ▸ k835_3
  · exact hv.symm ▸ k835_4
  · exact hv.symm ▸ k835_5
  · exact hv.symm ▸ k835_6
  · exact hv.symm ▸ k835_7
#print axioms close835
end AK3.Cost13.Batch
